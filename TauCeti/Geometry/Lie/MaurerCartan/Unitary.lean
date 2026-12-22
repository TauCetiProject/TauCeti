/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Maurer–Cartan form of a unitary group

Let `R` be a finite-dimensional real normed star algebra, so that its unitary elements form a Lie
group `unitary R` whose Lie algebra is identified with the skew-adjoint elements of `R` by the
differential of the inclusion at the identity (`Unitary.lieAlgebraEquiv`). Under this
identification the left Maurer–Cartan form `θ_g (w) = d(L_{g⁻¹})_g w`
(`TauCeti.leftMaurerCartanForm`) is the familiar `g⁻¹ dg = g⋆ dg` of a matrix group:

`θ_g (w) = g⋆ · w`,

with the tangent vector `w` at `g` read in `R` through the differential of the inclusion
(`Unitary.coe_lieAlgebraEquiv_leftMaurerCartanForm_apply`). Along a map `u : M → unitary R` this
reads `θ (du (v)) = u⋆ · d(u)(v)`, with `u` read in `R`
(`Unitary.coe_lieAlgebraEquiv_leftMaurerCartanForm_apply_mfderiv`). This is the form in which the
transformation law `A' = Ad(g⁻¹) A + g^* θ` of local potentials of connection forms becomes
`A' = g⁻¹ A g + g⁻¹ dg` for the orthogonal and unitary groups.

## Main results

* `Unitary.coe_lieAlgebraEquiv_leftMaurerCartanForm_apply`: `θ_g (w) = g⋆ w` in `R`.
* `Unitary.coe_lieAlgebraEquiv_leftMaurerCartanForm_apply_mfderiv`: `θ (du (v)) = u⋆ du (v)`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4 (the canonical one-form of a Lie group, and `g⁻¹ dg` for linear groups).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Unitary

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [StarRing R] [ContinuousStar R] [StarModule ℝ R]

/-- **The Maurer–Cartan form of a unitary group is `g⋆ dg`.** Under the identification
`Unitary.lieAlgebraEquiv` of the Lie algebra of `unitary R` with the skew-adjoint elements of `R`,
the left Maurer–Cartan form at `g` sends a tangent vector `w` to `g⋆ w`, where `w` is read in `R`
through the differential of the inclusion `unitary R → R`. -/
theorem coe_lieAlgebraEquiv_leftMaurerCartanForm_apply (g : unitary R)
    (w : TangentSpace (model R) g) :
    (lieAlgebraEquiv R ((leftMaurerCartanForm (model R) (unitary R)).val g ![w]) : R) =
      star (g : R) * mvfderiv (model R) (Subtype.val : unitary R → R) g w := by
  have hval (h : unitary R) :
      MDifferentiableAt (model R) 𝓘(ℝ, R) (Subtype.val : unitary R → R) h :=
    contMDiff_val.mdifferentiableAt (by simp)
  have hL : MDifferentiableAt (model R) (model R) (g⁻¹ * ·) g :=
    ((contMDiff_mul_left (I := model R) (n := 1)) _).mdifferentiableAt one_ne_zero
  -- The form takes values in the trivial bundle with fibre the Lie algebra, a type synonym of
  -- `GroupLieAlgebra (model R) (unitary R)`, so the evaluations are joined by transitivity.
  refine (congrArg (fun ξ : GroupLieAlgebra (model R) (unitary R) ↦ (lieAlgebraEquiv R ξ : R))
    (leftMaurerCartanForm_apply g w)).trans <| (coe_lieAlgebraEquiv_apply _).trans ?_
  -- Left translation by `g⁻¹` is multiplication by `g⋆` in `R`.
  let L : R →L[ℝ] R := ContinuousLinearMap.mul ℝ R (star (g : R))
  have hcomp : (Subtype.val : unitary R → R) ∘ (g⁻¹ * ·) = L ∘ Subtype.val := by
    funext h
    simp [L, ← Unitary.star_eq_inv]
  have h₁ := mvfderiv_comp_apply_of_eq g (hval 1) hL (inv_mul_cancel g) w
  have h₂ := mvfderiv_comp_apply_of_differentiableAt L.differentiableAt (hval g) w
  rw [L.fderiv] at h₂
  -- The tangent spaces at `g⁻¹ * g` and at `1` are type synonyms, so the chain rules are joined by
  -- transitivity rather than rewriting.
  refine h₁.symm.trans ?_
  rw [hcomp]
  exact h₂

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **The Maurer–Cartan form of a unitary group along a map is `u⋆ du`.** For a map
`u : M → unitary R` differentiable at `y`, the left Maurer–Cartan form on the velocity `du (v)`
is `u(y)⋆ · d(u)(v)` in `R`, with `u` read in `R`. -/
theorem coe_lieAlgebraEquiv_leftMaurerCartanForm_apply_mfderiv {u : M → unitary R} {y : M}
    (hu : MDifferentiableAt IM (model R) u y) (v : TangentSpace IM y) :
    (lieAlgebraEquiv R ((leftMaurerCartanForm (model R) (unitary R)).val (u y)
        ![mfderiv IM (model R) u y v]) : R) =
      star (u y : R) * mvfderiv IM (fun x ↦ (u x : R)) y v := by
  rw [coe_lieAlgebraEquiv_leftMaurerCartanForm_apply]
  congr 1
  exact (mvfderiv_comp_apply y (contMDiff_val.mdifferentiableAt (by simp)) hu v).symm

end Unitary
