/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Bounds for two-forms pulled back through a Euclidean retract

Let `M` be a compact manifold realized as a retract in a normed space `E'`: a map `e : M → E'` with
values in an open set `V` and a map `R : E' → M`, `C¹` on `V`, with `R ∘ e = id`. Every closed
manifold is one, by a tubular neighbourhood of a Whitney embedding
(`IsCompact.exists_euclidean_retraction`). A two-form `φ` on `M` is then controlled through the
form `R^* φ` on `V`, and its integrand along a map `u` of the plane into `M` through the derivative
of the composite `e ∘ u`.

## Main results

* `TauCeti.IsSmoothForm.exists_forall_norm_apply_mfderiv_le_of_isCompact`: over a compact set, the
  pullback of a continuous two-form by a `C¹` map is a bounded two-form.
* `TauCeti.IsSmoothForm.exists_forall_norm_apply_mfderiv_le_sq`: the integrand of a two-form over
  `u` is at most `A ‖d(e ∘ u)‖²`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapter 6 (tubular
  neighbourhoods).
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {φ : RoughForm I M F 2} {e : M → E'} {R : E' → M} {V K : Set E'}

/-- **The pullback of a continuous two-form is bounded over compact sets.** Let `R` be a map from a
normed space `E'` into a manifold `M`, `C¹` on an open set `V`, and `φ` a continuous two-form on
`M`. Over a compact subset `K` of `V` there is a constant `A ≥ 0` with
`‖φ(dR v, dR w)‖ ≤ A ‖v‖ ‖w‖`. -/
theorem IsSmoothForm.exists_forall_norm_apply_mfderiv_le_of_isCompact [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hV : IsOpen V) (hR : ContMDiffOn 𝓘(ℝ, E') I 1 R V)
    (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ A, 0 ≤ A ∧ ∀ y ∈ K, ∀ v w : E', ‖φ (R y) ![mfderiv 𝓘(ℝ, E') I R y v,
      mfderiv 𝓘(ℝ, E') I R y w]‖ ≤ A * ‖v‖ * ‖w‖ := by
  -- The pullback is a continuous family of alternating forms on `E'` over `V`.
  let ψ : E' → E' [⋀^Fin 2]→L[ℝ] F := TauCeti.mpullback 𝓘(ℝ, E') I R φ
  have hψ : ContinuousOn ψ V := fun y hy ↦
    (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      ((hφ.contMDiff (R y)).mpullback_form (hR.contMDiffAt (hV.mem_nhds hy))
        (by norm_num)).contMDiffWithinAt).continuousWithinAt
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hψ.mono hKV)
  refine ⟨max A 0, le_max_right _ _, fun y hy v w ↦ ?_⟩
  calc ‖φ (R y) ![mfderiv 𝓘(ℝ, E') I R y v, mfderiv 𝓘(ℝ, E') I R y w]‖
      = ‖ψ y ![v, w]‖ := congrArg norm (mpullback_apply_pair R φ y v w).symm
    _ ≤ ‖ψ y‖ * ∏ i, ‖(![v, w] : Fin 2 → E') i‖ := (ψ y).le_opNorm _
    _ = ‖ψ y‖ * ‖v‖ * ‖w‖ := by simp [Fin.prod_univ_two, mul_assoc]
    _ ≤ max A 0 * ‖v‖ * ‖w‖ := by gcongr; exact (hA y hy).trans (le_max_left _ _)

/-- **The integrand of a two-form is quadratic in the derivative.** Let `M` be a compact manifold
which is a retract of an open subset `V` of a normed space, through `e : M → V` and `R : V → M` of
class `C¹` with `R ∘ e = id`. For every continuous two-form `φ` on `M` there is a constant `A ≥ 0`
such that `‖φ(∂ₛu, ∂ₜu)‖ ≤ A ‖d(e ∘ u)‖²` for every map `u` of the plane into `M`, at every point
where `u` is differentiable. -/
theorem IsSmoothForm.exists_forall_norm_apply_mfderiv_le_sq [IsManifold I 1 M] [CompactSpace M]
    (hφ : IsSmoothForm I 0 φ) (he : ContMDiff I 𝓘(ℝ, E') 1 e) (hV : IsOpen V)
    (heV : ∀ x, e x ∈ V) (hR : ContMDiffOn 𝓘(ℝ, E') I 1 R V) (hRe : ∀ x, R (e x) = x) :
    ∃ A, 0 ≤ A ∧ ∀ (u : ℝ × ℝ → M) (z : ℝ × ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      ‖φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤
        A * ‖fderiv ℝ (e ∘ u) z‖ ^ 2 := by
  obtain ⟨A, hA₀, hA⟩ := hφ.exists_forall_norm_apply_mfderiv_le_of_isCompact hV hR
    (isCompact_range he.continuous) (range_subset_iff.2 heV)
  refine ⟨A, hA₀, fun u z hu ↦ ?_⟩
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E') (e ∘ u) z :=
    (he.mdifferentiableAt one_ne_zero).comp z hu
  have hRu : R ∘ e ∘ u = u := funext fun w ↦ hRe (u w)
  have hd (v : ℝ × ℝ) := mfderiv_comp_apply z
    ((hR.contMDiffAt (hV.mem_nhds (heV (u z)))).mdifferentiableAt one_ne_zero) hL v
  rw [hRu, mfderiv_eq_fderiv] at hd
  have h := hA (e (u z)) (mem_range_self _) (fderiv ℝ (e ∘ u) z (1, 0)) (fderiv ℝ (e ∘ u) z (0, 1))
  rw [hRe] at h
  rw [hd, hd]
  refine h.trans ?_
  have h₁ : ‖fderiv ℝ (e ∘ u) z (1, 0)‖ ≤ ‖fderiv ℝ (e ∘ u) z‖ := by
    simpa using (fderiv ℝ (e ∘ u) z).le_opNorm (1, 0)
  have h₂ : ‖fderiv ℝ (e ∘ u) z (0, 1)‖ ≤ ‖fderiv ℝ (e ∘ u) z‖ := by
    simpa using (fderiv ℝ (e ∘ u) z).le_opNorm (0, 1)
  rw [sq, ← mul_assoc]
  gcongr

end TauCeti
