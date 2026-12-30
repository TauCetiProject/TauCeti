/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.Multivector.Poisson.Map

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

/-- A linear map `A` is a Poisson map from `(E, ∂_u ∧ ∂_v)` to `(E', ∂_{A u} ∧ ∂_{A v})`. -/
theorem isPoissonMap_constWedge (A : E →L[ℝ] E') (u v : E) :
    IsPoissonMap (.ofContDiff A A.contDiff) (constWedge u v) (constWedge (A u) (A v)) := by
  refine (isRelated_iff_of_coe_eq (f := A) (ContMDiffMap.coe_ofContDiff ..)).2 fun z α ↦ ?_
  rw [A.mfderiv_eq]
  exact (constWedge_apply u v z _).trans (constWedge_apply (A u) (A v) (A z) α).symm

end ConstWedge

/-- The first projection of `(ℝ² × ℝ², π + π)` is a Poisson map to `(ℝ², π)`. -/
example : IsPoissonMap ContMDiffMap.fst (planeBivector.prod planeBivector) planeBivector :=
  isRelated_fst _ _

/-- The first projection of `(ℝ² × ℝ², π + π)` is not a Poisson map to `(ℝ², 2π)`. -/
example : ¬ IsPoissonMap ContMDiffMap.fst (planeBivector.prod planeBivector)
    ((2 : ℝ) • planeBivector) := by
  refine isRelated_fst_iff.not.2 fun h ↦ ?_
  have h₁ : planeBivector 0 planeCovectors = ((2 : ℝ) • planeBivector) 0 planeCovectors :=
    congrArg (fun π : MultivectorField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 ↦ π 0 planeCovectors) h
  rw [ContMDiffSection.coe_smul, Pi.smul_apply] at h₁
  -- `smul_apply` does not rewrite here: `planeCovectors` are covectors of `ℝ × ℝ`, which is the
  -- tangent space at `0` only by definition.
  have h₂ := h₁.trans (_root_.smul_apply ..)
  rw [smul_eq_mul, planeBivector_apply_planeCovectors] at h₂
  norm_num at h₂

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
  have h₁ : planeBivector 0 planeCovectors = (-planeBivector) 0 planeCovectors :=
    congrArg (fun π : MultivectorField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 ↦ π 0 planeCovectors)
      (h.eq_of_surjective isPoissonMap_planeSwap (by
        rw [ContMDiffMap.coe_ofContDiff]
        exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).surjective))
  rw [ContMDiffSection.coe_neg, Pi.neg_apply] at h₁
  -- As above, `neg_apply` does not rewrite at `planeCovectors`.
  have h₂ := h₁.trans (_root_.neg_apply ..)
  rw [planeBivector_apply_planeCovectors] at h₂
  norm_num at h₂

/-- The identity is anti-Poisson from `(M, π)` to `(M, -π)`: it is a Poisson map to the opposite
of `(M, -π)`. -/
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (π : MultivectorField I M 2) : IsPoissonMap .id π (-(-π)) :=
  isRelated_id_iff.2 (neg_neg π).symm

end TauCeti.MultivectorField
