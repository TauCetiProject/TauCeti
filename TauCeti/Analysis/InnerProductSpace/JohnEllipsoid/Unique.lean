/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Positive.Determinant

/-!
# Uniqueness of the maximal-volume ellipsoid

Let `T` and `U` be maximal-volume ellipsoids from a finite-dimensional inner product space `E` to a
normed space `F` over `ℝ` or `ℂ`. This file shows that they have the same image of the unit ball:
`‖T⁻¹ y‖ = ‖U⁻¹ y‖` for every `y`. So the ellipsoid of John's theorem depends only on `F`.

The reason is a trace bound. Let `T` be a maximal-volume ellipsoid and `P` an operator on `E` such
that `T ∘ P` is a contraction. Each contact point `u` of `T` satisfies `‖P† u‖ ≤ 1`, and John's
decomposition of the identity gives `tr (P P†) = ∑ cᵢ ‖P† uᵢ‖² ≤ n`. If `T ∘ P` is maximal too, then
`det (P P†) = 1`, and the equality case of the inequality between determinant and trace gives
`P P† = 1`.

## Main declarations

* `ContinuousLinearEquiv.IsMaxVolumeEllipsoid.re_trace_self_comp_adjoint_le_finrank`: the trace
  bound.
* `ContinuousLinearEquiv.IsMaxVolumeEllipsoid.norm_symm_apply_eq_norm_symm_apply`: uniqueness.

## References

* K. Ball, *An Elementary Introduction to Modern Convex Geometry*, Lecture 3, Theorem 3.1.
* H. Chen and A. Moriwaki, *Arakelov geometry over adelic curves*, arXiv:1903.10798v1,
  Theorem 1.2.54, for the uniqueness over `ℝ` and `ℂ`.
-/

public section

open Module RCLike InnerProductSpace
open scoped InnerProductSpace InnerProduct

namespace ContinuousLinearEquiv.IsMaxVolumeEllipsoid

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 E] {T U : E ≃L[𝕜] F}

/-- If `T` is a maximal-volume ellipsoid and `T ∘ P` is a contraction, then the adjoint of `P` does
not increase the norm of a contact point `u` of `T`. -/
private theorem norm_adjoint_apply_le_one [CompleteSpace E] (hT : T.IsMaxVolumeEllipsoid)
    {P : E →L[𝕜] E} (hP : ‖(T : E →L[𝕜] F) ∘L P‖ ≤ 1) {u : E} (hu : ‖u‖ = 1) (hTu : ‖T u‖ = 1) :
    ‖(P†) u‖ ≤ 1 := by
  have h : toDual 𝕜 E ((P†) u) =
      ((innerSL 𝕜 u) ∘L (T.symm : F →L[𝕜] E)) ∘L ((T : E →L[𝕜] F) ∘L P) := by
    ext x
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [← (toDual 𝕜 E).norm_map, h]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hT.norm_innerSL_comp_symm_le_one hu hTu) hP (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1))

/-- **The trace bound.** If `T` is a maximal-volume ellipsoid and `T ∘ P` is a contraction, then
the trace of `P P†`, the square of the Hilbert–Schmidt norm of `P`, is at most the dimension. -/
theorem re_trace_self_comp_adjoint_le_finrank [CompleteSpace E] (hT : T.IsMaxVolumeEllipsoid)
    {P : E →L[𝕜] E} (hP : ‖(T : E →L[𝕜] F) ∘L P‖ ≤ 1) :
    re (LinearMap.trace 𝕜 E (P ∘L P† : E →L[𝕜] E)) ≤ finrank 𝕜 E := by
  obtain ⟨m, u, c, hu, hc, hcsum, hid⟩ := hT.exists_sum_rankOne_eq_id
  have h : ((P ∘L P† : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      ∑ i, (c i : 𝕜) • (rankOne 𝕜 (P ((P†) (u i))) (u i) : E →ₗ[𝕜] E) := by
    ext x
    have := congr(P ((P†) ($hid x)))
    simpa using this.symm
  have hinner (i : Fin m) : ⟪u i, P ((P†) (u i))⟫_𝕜 = ⟪(P†) (u i), (P†) (u i)⟫_𝕜 :=
    (ContinuousLinearMap.adjoint_inner_left P _ _).symm
  rw [h, ← hcsum]
  simp only [map_sum, _root_.map_smul, trace_rankOne, hinner, smul_eq_mul, re_ofReal_mul,
    inner_self_eq_norm_sq]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hc i).le
    (pow_le_one₀ (norm_nonneg _) (hT.norm_adjoint_apply_le_one hP (hu i).1 (hu i).2))

/-- If `T` and `T ∘ P` are contractions, `T` is a maximal-volume ellipsoid and `det P` has norm
one, then `P P† = 1`. -/
private theorem self_comp_adjoint_eq_one [CompleteSpace E] (hT : T.IsMaxVolumeEllipsoid)
    {P : E →L[𝕜] E} (hP : ‖(T : E →L[𝕜] F) ∘L P‖ ≤ 1) (hdet : ‖P.det‖ = 1) : P ∘L P† = 1 := by
  have h : (P ∘L P†).det = 1 := by
    rw [ContinuousLinearMap.det_comp, ContinuousLinearMap.det_adjoint, star_def, mul_conj, hdet]
    simp
  rw [ContinuousLinearMap.det] at h
  exact ContinuousLinearMap.coe_injective <|
    (ContinuousLinearMap.isPositive_self_comp_adjoint P).toLinearMap
      |>.eq_one_of_re_det_eq_one_of_re_trace_le_finrank (by rw [h, one_re])
        (hT.re_trace_self_comp_adjoint_le_finrank hP)

/-- **Uniqueness of the maximal-volume ellipsoid.** Two maximal-volume ellipsoids `T` and `U` from
an inner product space `E` to a normed space `F` define the same norm `y ↦ ‖T⁻¹ y‖` on `F`, the one
whose closed unit ball is the ellipsoid. -/
theorem norm_symm_apply_eq_norm_symm_apply (hT : T.IsMaxVolumeEllipsoid)
    (hU : U.IsMaxVolumeEllipsoid) (y : F) : ‖T.symm y‖ = ‖U.symm y‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  set P : E →L[𝕜] E := (T.symm : F →L[𝕜] E) ∘L (U : E →L[𝕜] F)
  have hTP : (T : E →L[𝕜] F) ∘L P = U := by
    ext x
    simp [P]
  have hP : P ∘L P† = 1 :=
    hT.self_comp_adjoint_eq_one (by rw [hTP]; exact hU.norm_le_one) (hT.norm_det_eq_one hU)
  have hinj : Function.Injective P := T.symm.injective.comp U.injective
  have hsymm : (P†) (T.symm y) = U.symm y := hinj <| by
    calc P ((P†) (T.symm y)) = T.symm y := by simpa using congr($hP (T.symm y))
      _ = P (U.symm y) := by simp [P]
  rw [← hsymm]
  exact ((P†).norm_map_iff_adjoint_comp_self.2
    (by rwa [ContinuousLinearMap.adjoint_adjoint]) (T.symm y)).symm

end ContinuousLinearEquiv.IsMaxVolumeEllipsoid
