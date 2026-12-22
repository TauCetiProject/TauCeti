/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.Multivector.PoissonMap

/-!
# Examples: Poisson maps between planes

Let `π = ∂_x ∧ ∂_p` be the canonical bivector field on the plane `ℝ × ℝ`.

* The first projection of `(ℝ² × ℝ², π + π)` is a Poisson map to `(ℝ², π)`, and not to `(ℝ², 2π)`.
* The diagonal `ℝ² → ℝ² × ℝ²` is not a Poisson map from `(ℝ², π)` to `(ℝ² × ℝ², π + (-π))`.
* The exchange of coordinates `(x, p) ↦ (p, x)` is anti-Poisson: it is a Poisson map to the opposite
  `(ℝ², -π)`, and not to `(ℝ², π)`.
* The identity is anti-Poisson from `(M, π)` to `(M, -π)`, for every bivector field `π`.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

section ConstWedge

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- The value of the constant bivector field `∂_u ∧ ∂_v` on two covectors. -/
theorem constWedge_apply (u v z : E) (α : Fin 2 → (E →L[ℝ] ℝ)) :
    constWedge u v z α = α 0 u * α 1 v - α 1 u * α 0 v := by
  rw [← constWedge_poissonBracket_apply u v (α 0) (α 1) z, poissonBracket_apply]
  -- What remains after `simp` is `NormedSpace.fromTangentSpace z w = w`, true by definition.
  refine congrArg _ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> ext w <;> simp <;> rfl

/-- Exchanging `u` and `v` changes the sign of `∂_u ∧ ∂_v`. -/
theorem constWedge_swap (u v : E) : constWedge v u = -constWedge u v := by
  ext z α
  refine (constWedge_apply v u z α).trans
    (Eq.trans ?_ (congrArg (fun r : ℝ ↦ -r) (constWedge_apply u v z α)).symm)
  ring

/-- A linear map `A` is a Poisson map from `(E, ∂_u ∧ ∂_v)` to `(E', ∂_{A u} ∧ ∂_{A v})`. -/
theorem isPoissonMap_constWedge (A : E →L[ℝ] E') (u v : E) :
    IsPoissonMap (.ofContDiff A A.contDiff) (constWedge u v) (constWedge (A u) (A v)) := by
  refine (isRelated_iff_of_coe_eq (f := A) (ContMDiffMap.coe_ofContDiff ..)).2 fun z α ↦ ?_
  rw [A.mfderiv_eq]
  exact (constWedge_apply u v z _).trans (constWedge_apply (A u) (A v) (A z) α).symm

end ConstWedge

/-- The coordinate covectors `dx` and `dp` on the plane. -/
abbrev planeCovectors : Fin 2 → (ℝ × ℝ →L[ℝ] ℝ) :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]

/-- The canonical bivector field `∂_x ∧ ∂_p` takes the value `1` on `dx`, `dp`. -/
theorem planeBivector_apply_planeCovectors (z : ℝ × ℝ) : planeBivector z planeCovectors = 1 :=
  (constWedge_apply _ _ z planeCovectors).trans (by simp)

/-- The canonical bivector field `∂_x ∧ ∂_p` on the plane is nonzero. -/
theorem planeBivector_ne_zero : planeBivector ≠ 0 := by
  intro h
  have h₁ := planeBivector_apply_planeCovectors 0
  rw [h] at h₁
  exact zero_ne_one h₁

/-- The first projection of `(ℝ² × ℝ², π + π)` is a Poisson map to `(ℝ², π)`. -/
example : IsPoissonMap ContMDiffMap.fst (planeBivector.prod planeBivector) planeBivector :=
  isRelated_fst _ _

/-- The first projection of `(ℝ² × ℝ², π + π)` is not a Poisson map to `(ℝ², 2π)`. -/
example : ¬ IsPoissonMap ContMDiffMap.fst (planeBivector.prod planeBivector)
    ((2 : ℝ) • planeBivector) := by
  refine isRelated_fst_iff.not.2 fun h ↦ ?_
  have h₁ : planeBivector 0 planeCovectors = 2 * planeBivector 0 planeCovectors :=
    congrArg (fun π : MultivectorField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 ↦ π 0 planeCovectors) h
  rw [planeBivector_apply_planeCovectors] at h₁
  norm_num at h₁

/-- The diagonal is not a Poisson map from `(ℝ², π)` to `(ℝ² × ℝ², π + (-π))`. -/
example : ¬ IsPoissonMap (ContMDiffMap.id.prodMk ContMDiffMap.id) planeBivector
    (planeBivector.prod (-planeBivector)) :=
  isRelated_diag_prod_neg_iff.not.2 planeBivector_ne_zero

/-- The exchange of coordinates `(x, p) ↦ (p, x)` of the plane. -/
abbrev planeSwap : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯ :=
  .ofContDiff (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (ContinuousLinearMap.contDiff _)

/-- The exchange of coordinates is a Poisson map from `(ℝ², π)` to its opposite `(ℝ², -π)`. -/
theorem isPoissonMap_planeSwap : IsPoissonMap planeSwap planeBivector (-planeBivector) := by
  rw [← constWedge_swap]
  exact isPoissonMap_constWedge
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) (0, 1)

/-- The exchange of coordinates is not a Poisson map from `(ℝ², π)` to itself. -/
example : ¬ IsPoissonMap planeSwap planeBivector planeBivector := by
  intro h
  have h₁ : planeBivector 0 planeCovectors = -planeBivector 0 planeCovectors :=
    congrArg (fun π : MultivectorField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 ↦ π 0 planeCovectors)
      (h.eq_of_surjective isPoissonMap_planeSwap (by
        rw [ContMDiffMap.coe_ofContDiff]
        exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).surjective))
  rw [planeBivector_apply_planeCovectors] at h₁
  norm_num at h₁

/-- The identity is anti-Poisson from `(M, π)` to `(M, -π)`: it is a Poisson map to the opposite
of `(M, -π)`. -/
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (π : MultivectorField I M 2) : IsPoissonMap .id π (-(-π)) :=
  isRelated_id_iff.2 (neg_neg π).symm

end TauCeti.MultivectorField
