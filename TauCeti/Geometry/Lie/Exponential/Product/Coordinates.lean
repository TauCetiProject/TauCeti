/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Algebra.Monoid

/-!
# Ordered exponential product coordinates

An ordered basis of the Lie algebra gives coordinates of the second kind at the identity:
its coordinate map is the ordered product of the basis one-parameter subgroups.

## Main results

* `lieExpProd_def`: the product of the one-parameter subgroups at the given times.
* `lieExpProd_mem`: a submonoid containing every factor contains the product.
* `lieExpProd_zero` and `lieExpProd_single`: evaluation at zero and on a coordinate axis.
* `contMDiff_lieExpProd`: the product is smooth for any ordered family.
* `mfderiv_lieExpProd_zero_apply`: its differential at zero sends `t` to `∑ i, t i • v i`.
* `isLocalDiffeomorphAt_lieExpProd_zero`: for a basis the product is a local diffeomorphism at zero.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 20.8 and Theorem 4.5.
-/

public section

open Set
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]


/-- The product `lieExp (t 0 • v 0) * ⋯ * lieExp (t (n - 1) • v (n - 1))` of the one-parameter
subgroups of `v 0, …, v (n - 1)` at independent times: coordinates of the second kind. -/
noncomputable def lieExpProd {n : ℕ} (v : Fin n → LeftInvariantDerivation I G)
    (t : Fin n → ℝ) : G :=
  ((List.finRange n).map fun i ↦ lieExp (t i • v i)).prod

/-- The coordinate map evaluated at `t` is the ordered product of the factors
`lieExp (t i • v i)`; the body of `lieExpProd` is not exposed to importing modules. -/
theorem lieExpProd_def {n : ℕ} (v : Fin n → LeftInvariantDerivation I G) (t : Fin n → ℝ) :
    lieExpProd v t = ((List.finRange n).map fun i ↦ lieExp (t i • v i)).prod :=
  (rfl)

/-- A submonoid containing each factor `lieExp (t i • v i)` contains their ordered product. -/
theorem lieExpProd_mem {S : Type*} [SetLike S G] [SubmonoidClass S G] {s : S} {n : ℕ}
    {v : Fin n → LeftInvariantDerivation I G} {t : Fin n → ℝ}
    (h : ∀ i, lieExp (t i • v i) ∈ s) : lieExpProd v t ∈ s :=
  list_prod_mem fun _ hg ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact h i

@[simp] theorem lieExpProd_zero {n : ℕ} (v : Fin n → LeftInvariantDerivation I G) :
    lieExpProd v 0 = 1 := by simp [lieExpProd]

/-- The product of the given one-parameter subgroups is smooth in the time coordinates. -/
theorem contMDiff_lieExpProd {n : ℕ} (v : Fin n → LeftInvariantDerivation I G) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) I ∞ (lieExpProd v) := by
  refine contMDiff_list_prod _ fun i _ ↦ ?_
  have hline := (contMDiff_oneParameterSubgroup (I := I) (v i)).comp
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contMDiff
  simpa only [Function.comp_def, oneParameterSubgroup_apply] using hline

/-- Along the `i`-th coordinate axis the product is the one-parameter subgroup of `v i`. -/
@[simp]
theorem lieExpProd_single {n : ℕ} (v : Fin n → LeftInvariantDerivation I G) (i : Fin n)
    (s : ℝ) : lieExpProd v (Pi.single i s) = lieExp (s • v i) := by
  rw [lieExpProd, List.prod_map_eq_pow_single i, List.count_finRange, pow_one, Pi.single_eq_same]
  intro j hj _
  rw [Pi.single_eq_of_ne hj, zero_smul, lieExp_zero]

/-- The differential at `0` of the product sends the `i`-th coordinate vector to `v i`, read in
the tangent space at the identity. -/
private theorem mfderiv_lieExpProd_single {n : ℕ} (v : Fin n → LeftInvariantDerivation I G)
    (i : Fin n) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) I (lieExpProd v) 0 (Pi.single i 1) =
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (v i) := by
  have hcomp := (((contMDiff_lieExpProd v).mdifferentiableAt (x := Pi.single i 0)
    (by simp)).hasMFDerivAt).comp 0
      (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).hasMFDerivAt
  have hfun : lieExpProd v ∘ Pi.single i = fun s : ℝ ↦ mulInvariantExp (I := I) (G := G)
      (s • leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (v i)) := by
    funext s
    simp only [Function.comp_apply, lieExpProd_single, lieExp_eq_mulInvariantExp, map_smul]
  have hexp : HasMFDerivAt 𝓘(ℝ, ℝ) I (lieExpProd v ∘ Pi.single i) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (v i))) := by
    rw [hfun]
    exact hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) _
  have h := congrArg (fun L : ℝ →L[ℝ] _ ↦ L 1) (hcomp.mfderiv.symm.trans hexp.mfderiv)
  rw [Pi.single_zero] at h
  -- The tangent space `TangentSpace I (lieExpProd v 0)` of the differential and the tangent space
  -- `GroupLieAlgebra I G` at `1` of the exponential line are the model space `E` only by unfolding
  -- `TangentSpace`, since `lieExpProd v 0 = 1` is not definitional. Rewriting with
  -- `ContinuousLinearMap.comp_apply` or `ContinuousLinearMap.smulRight_apply` builds motives that
  -- are not type correct across this identification, so both sides are evaluated by `change`:
  -- `comp` and `smulRight` applied to a vector reduce to the application and to `1 • _`.
  change mfderiv 𝓘(ℝ, Fin n → ℝ) I (lieExpProd v) 0 (Pi.single i 1) =
    (1 : ℝ) • leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint (v i) at h
  rwa [one_smul] at h

/-- The differential at `0` of the product sends a tangent vector `t` to the combination
`∑ i, t i • v i`, read in the tangent space at the identity. -/
theorem mfderiv_lieExpProd_zero_apply {n : ℕ} (v : Fin n → LeftInvariantDerivation I G)
    (t : Fin n → ℝ) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) I (lieExpProd v) 0 t =
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (∑ i, t i • v i) := by
  let eG := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have h : (mfderiv 𝓘(ℝ, Fin n → ℝ) I (lieExpProd v) 0).toLinearMap =
      eG.toLinearMap ∘ₗ Fintype.linearCombination ℝ v :=
    (Pi.basisFun ℝ (Fin n)).ext fun i ↦ by
      rw [Pi.basisFun_apply]
      -- As in `mfderiv_lieExpProd_single`, the codomain `TangentSpace I (lieExpProd v 0)` is
      -- `GroupLieAlgebra I G` only by unfolding `TangentSpace`, so `LinearMap.comp_apply` and
      -- `ContinuousLinearMap.coe_coe` cannot rewrite here (their motives are not type correct);
      -- the two linear-map applications are unfolded by `change`.
      change mfderiv 𝓘(ℝ, Fin n → ℝ) I (lieExpProd v) 0 (Pi.single i 1) =
        eG (Fintype.linearCombination ℝ v (Pi.single i 1))
      rw [Fintype.linearCombination_apply_single, one_smul]
      exact mfderiv_lieExpProd_single v i
  rw [← Fintype.linearCombination_apply]
  exact LinearMap.congr_fun h t

/-- The differential at `0` of the product of the one-parameter subgroups of a linearly
independent family is injective. -/
private theorem injective_mfderiv_lieExpProd {n : ℕ} {v : Fin n → LeftInvariantDerivation I G}
    (hv : LinearIndependent ℝ v) :
    Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) I (lieExpProd v) 0) := fun s t hst ↦ by
  have h := (mfderiv_lieExpProd_zero_apply v s).symm.trans (hst.trans
    (mfderiv_lieExpProd_zero_apply v t))
  refine linearIndependent_iff_injective_fintypeLinearCombination.mp hv ?_
  exact (Fintype.linearCombination_apply ℝ v s).trans ((LinearEquiv.injective _ h).trans
    (Fintype.linearCombination_apply ℝ v t).symm)

/-- An ordered basis of the Lie algebra gives local coordinates of the second kind at the
identity. The coordinate map takes the ordered product of the basis one-parameter subgroups. -/
theorem isLocalDiffeomorphAt_lieExpProd_zero {n : ℕ}
    (v : Module.Basis (Fin n) ℝ (LeftInvariantDerivation I G)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℝ) I ∞ (lieExpProd v) 0 := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ E := by
    exact (v.equivFun.symm.trans
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
        ).toLinearEquiv).finrank_eq
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (contMDiff_lieExpProd v).contMDiffOn
    isOpen_univ (mem_univ 0) BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_lieExpProd v.linearIndependent) hdim

end TauCeti
