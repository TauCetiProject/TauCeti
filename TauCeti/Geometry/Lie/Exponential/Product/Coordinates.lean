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

The ordered product of the one-parameter subgroups of a finite family `v` in the Lie algebra,
indexed by a finite linear order, at independent times. When `v` is a basis it gives coordinates
of the second kind at the identity.

## Main results

* `lieExpProd_def`: the product of the one-parameter subgroups at the given times.
* `lieExpProd_mem`: a submonoid containing every factor contains the product.
* `lieExpProd_zero` and `lieExpProd_single`: evaluation at zero and on a coordinate axis.
* `contMDiff_lieExpProd`: the product is smooth for any ordered family.
* `mfderiv_lieExpProd_zero_apply`: its differential at zero sends `t` to `∑ i, t i • v i`.
* `Module.Basis.isLocalDiffeomorphAt_lieExpProd_zero`: for a basis the product is a local
  diffeomorphism at zero.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 20.8 and Theorem 4.5.
* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), Theorem 3.1, step (1).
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
  {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The ordered exponential product `lieExp (t i₁ • v i₁) * ⋯ * lieExp (t iₙ • v iₙ)` of the
one-parameter subgroups of `v`, with the indices `i₁ < ⋯ < iₙ` in increasing order, at independent
times `t`. When `v` is a basis it gives local coordinates of the second kind at the identity
(`Module.Basis.isLocalDiffeomorphAt_lieExpProd_zero`). -/
noncomputable def lieExpProd (v : ι → LeftInvariantDerivation I G) (t : ι → ℝ) : G :=
  ((Finset.univ.sort (· ≤ ·)).map fun i ↦ lieExp (t i • v i)).prod

/-- The ordered exponential product at `t` is the product of the factors `lieExp (t i • v i)` in
increasing order of `i`; the body of `lieExpProd` is not exposed to importing modules. -/
theorem lieExpProd_def (v : ι → LeftInvariantDerivation I G) (t : ι → ℝ) :
    lieExpProd v t = ((Finset.univ.sort (· ≤ ·)).map fun i ↦ lieExp (t i • v i)).prod :=
  (rfl)

/-- A submonoid containing each factor `lieExp (t i • v i)` contains their ordered product. -/
theorem lieExpProd_mem {S : Type*} [SetLike S G] [SubmonoidClass S G] {s : S}
    {v : ι → LeftInvariantDerivation I G} {t : ι → ℝ}
    (h : ∀ i, lieExp (t i • v i) ∈ s) : lieExpProd v t ∈ s := by
  rw [lieExpProd_def]
  exact list_prod_mem fun _ hg ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact h i

/-- The ordered exponential product at zero times is the identity. -/
@[simp] theorem lieExpProd_zero (v : ι → LeftInvariantDerivation I G) :
    lieExpProd v 0 = 1 := by simp [lieExpProd_def]

/-- The product of the given one-parameter subgroups is smooth in the time coordinates. -/
theorem contMDiff_lieExpProd (v : ι → LeftInvariantDerivation I G) :
    ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ (lieExpProd v) := by
  rw [funext (lieExpProd_def v)]
  refine contMDiff_list_prod _ fun i _ ↦ ?_
  have hline := (contMDiff_oneParameterSubgroup (I := I) (v i)).comp
    (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).contMDiff
  simpa only [Function.comp_def, oneParameterSubgroup_apply] using hline

/-- Along the `i`-th coordinate axis the product is the one-parameter subgroup of `v i`. -/
@[simp]
theorem lieExpProd_single (v : ι → LeftInvariantDerivation I G) (i : ι) (s : ℝ) :
    lieExpProd v (Pi.single i s) = lieExp (s • v i) := by
  rw [lieExpProd_def, List.prod_map_eq_pow_single i,
    List.count_eq_one_of_mem (Finset.sort_nodup _ _) (by simp)]
  · simp
  · intro j hj _
    simp [hj]

/-- The differential at `0` of the product sends the `i`-th coordinate vector to `v i`, read in
the tangent space at the identity. -/
private theorem mfderiv_lieExpProd_single (v : ι → LeftInvariantDerivation I G) (i : ι) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (lieExpProd v) 0 (Pi.single i 1) =
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (v i) := by
  set X := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint (v i)
  set L := ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℝ) i
  have hfun : lieExpProd v ∘ L = fun s : ℝ ↦ mulInvariantExp (I := I) (G := G) (s • X) := by
    funext s
    simp [L, lieExp_eq_mulInvariantExp, X]
  have hexp := (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) X).mfderiv
  rw [← hfun] at hexp
  have hcomp := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((contMDiff_lieExpProd v).mdifferentiableAt (by simp)) L.mdifferentiableAt
    (map_zero L) (1 : ℝ)
  rw [hexp, ContinuousLinearMap.mfderiv_eq] at hcomp
  -- `hcomp` is an equation in the tangent space at `lieExpProd v 0`, `hX` one in the tangent space
  -- `GroupLieAlgebra I G` at `1`; both tangent spaces are the model space `E`.
  have hX : (1 : ℝ →L[ℝ] ℝ).smulRight X 1 = X := by simp
  exact hcomp.symm.trans hX

/-- The differential at `0` of the product sends a tangent vector `t` to the combination
`∑ i, t i • v i`, read in the tangent space at the identity. -/
theorem mfderiv_lieExpProd_zero_apply (v : ι → LeftInvariantDerivation I G) (t : ι → ℝ) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (lieExpProd v) 0 t =
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (∑ i, t i • v i) := by
  set eG := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- The differential is typed into the tangent space at the identity, `GroupLieAlgebra I G`, so
  -- that it can be compared with `eG` by extensionality on the standard basis.
  set D : (ι → ℝ) →L[ℝ] GroupLieAlgebra I G := mfderiv 𝓘(ℝ, ι → ℝ) I (lieExpProd v) 0
  have h : D.toLinearMap = eG.toLinearMap ∘ₗ Fintype.linearCombination ℝ v :=
    (Pi.basisFun ℝ ι).ext fun i ↦ by
      simp only [ContinuousLinearMap.coe_coe, Pi.basisFun_apply, LinearMap.comp_apply,
        Fintype.linearCombination_apply_single, one_smul, LinearEquiv.coe_toLinearMap]
      exact mfderiv_lieExpProd_single v i
  have ht : (eG.toLinearMap ∘ₗ Fintype.linearCombination ℝ v) t = eG (∑ i, t i • v i) := by
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearEquiv.coe_toLinearMap]
  exact (LinearMap.congr_fun h t).trans ht

/-- An ordered basis of the Lie algebra gives local coordinates of the second kind at the
identity: the ordered exponential product of the basis is a local diffeomorphism at zero. -/
theorem _root_.Module.Basis.isLocalDiffeomorphAt_lieExpProd_zero
    (v : Module.Basis ι ℝ (LeftInvariantDerivation I G)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ι → ℝ) I ∞ (lieExpProd v) 0 := by
  let eG := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- The differential at zero is the coordinate equivalence of `v` followed by `eG`.
  let e : TangentSpace 𝓘(ℝ, ι → ℝ) (0 : ι → ℝ) ≃L[ℝ] TangentSpace I (lieExpProd v 0) :=
    (v.equivFun.symm.trans eG).toContinuousLinearEquiv
  refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_lieExpProd v).contMDiffOn
    isOpen_univ (mem_univ 0) BoundarylessManifold.isInteriorPoint (by simp) (e := e) ?_
  have ht (t : ι → ℝ) : v.equivFun.symm.trans eG t = eG (∑ i, t i • v i) := by
    rw [LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply]
  ext t
  exact (ht t).trans (mfderiv_lieExpProd_zero_apply v t).symm

end TauCeti
