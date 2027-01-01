/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Family
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.LinearAlgebra.Prod.Pi
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# The cotangent space and additive subgroups of distinct weights

Let `D(X) → G` be a closed immersion of a diagonalizable group into an affine group `G` over a
commutative ring `R` whose cotangent space at the identity is finite, and let `x i : 𝔾ₐ → G` be
finitely many closed immersions which `D(X)` normalizes through distinct nontrivial characters
`α i`. This file proves that the restriction map from the cotangent space of `G` at the identity to
the product of those of `D(X)` and of the copies of `𝔾ₐ` is surjective. So these subgroups are
independent to first order. The cotangent space of `G` need not be projective.

By Nakayama's lemma it is enough to prove this on the fibres at the primes of `R`. Over a field the
dual statement is that the images of `Lie D(X)` and of the `Lie 𝔾ₐ` in `Lie G` are independent, and
this holds because they lie in different weight spaces.

## Main results

* `BialgHom.surjective_cotangentSpaceFamilyMap_of_hasConjugationWeight`: the restriction map is
  surjective.

## References

* B. Conrad, *Reductive group schemes*, §4.1.
-/

public section

open TauCeti TauCeti.Bialgebra
open scoped TensorProduct

universe u v w

namespace BialgHom

/-- Over a field, elements of the adjoint weight spaces of the weight `1` and of distinct weights
`α i ≠ 1` whose sum is zero are all zero. -/
private theorem eq_zero_of_add_sum_eq_zero {k : Type u} {H : Type v} {X : Type w} [Field k]
    [CommRing H] [HopfAlgebra k H] [Module.Finite k (CotangentSpace k H)] [CommGroup X]
    {ι : Type*} [Fintype ι] {π : H →ₐc[k] MonoidAlgebra k X} {α : ι → X}
    (hα : Function.Injective α) (hα₁ : ∀ i, α i ≠ 1) {y : Module.Dual k (CotangentSpace k H)}
    {z : ι → Module.Dual k (CotangentSpace k H)} (hy : y ∈ Derivation.adjointWeightSpace π 1)
    (hz : ∀ i, z i ∈ Derivation.adjointWeightSpace π (α i)) (h : y + ∑ i, z i = 0) :
    y = 0 ∧ ∀ i, z i = 0 := by
  classical
  have hind := (Derivation.isInternal_adjointWeightSpace π).submodule_iSupIndep.comp
    (f := fun o : Option ι ↦ o.elim 1 α) (by
      rintro (_ | i) (_ | j) hij
      exacts [rfl, (hα₁ j hij.symm).elim, (hα₁ i hij).elim, congrArg some (hα hij)])
  let w (o : Option ι) := o.elim y z
  have hw : ∀ o, w o ∈ Derivation.adjointWeightSpace π (o.elim 1 α) :=
    Option.forall.mpr ⟨hy, hz⟩
  have key (o : Option ι) : w o = 0 := by
    refine Submodule.disjoint_def.mp (hind o) _ (hw o) ?_
    have hs : w o + ∑ j ∈ Finset.univ.erase o, w j = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ o), Fintype.sum_option]
      exact h
    rw [eq_neg_of_add_eq_zero_left hs]
    exact neg_mem (sum_mem fun j hj ↦ Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj) (hw j)))
  exact ⟨key none, fun i ↦ key (some i)⟩

section BaseChange

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] (S : Type*) [Field S] [Algebra R S] {π : H →ₐc[R] MonoidAlgebra R X}

/-- The tangent vectors of `D(X)` have weight `1` after base change to a field. -/
private theorem dualCotangentMap_baseChange_mem_adjointWeightSpace_one
    [Module.Finite R (CotangentSpace R H)]
    (θ : Module.Dual S (CotangentSpace S (S ⊗[R] MonoidAlgebra R X))) :
    Derivation.dualCotangentMap (Bialgebra.TensorProduct.map (.id S S) π) θ ∈
      Derivation.adjointWeightSpace (π.monoidAlgebraBaseChange S) 1 := by
  refine (π.monoidAlgebraBaseChange S).range_dualCotangentMap_self_le_adjointWeightSpace_one ?_
  rw [monoidAlgebraBaseChange_def]
  exact (range_dualCotangentMap_bialgEquiv_comp _ _).ge ⟨θ, rfl⟩

/-- The tangent vectors of `𝔾ₐ` have the weight of its conjugation action after base change to a
field. -/
private theorem dualCotangentMap_baseChange_mem_adjointWeightSpace
    [Module.Finite R (CotangentSpace R H)] {x : H →ₐc[R] SymmetricAlgebra R R} {α : X}
    (hx : x.HasConjugationWeight π α)
    (η : Module.Dual S (CotangentSpace S (S ⊗[R] SymmetricAlgebra R R))) :
    Derivation.dualCotangentMap (Bialgebra.TensorProduct.map (.id S S) x) η ∈
      Derivation.adjointWeightSpace (π.monoidAlgebraBaseChange S) α :=
  (hx.baseChange S).range_dualCotangentMap_le
    ((range_dualCotangentMap_bialgEquiv_comp _ _).ge ⟨η, rfl⟩)

/-- The differential of a closed immersion stays injective after base change to a field. -/
private theorem dualCotangentMap_baseChange_injective {L : Type*} [CommRing L] [Bialgebra R L]
    {g : H →ₐc[R] L} (hg : Function.Surjective g) :
    Function.Injective (Derivation.dualCotangentMap (Bialgebra.TensorProduct.map (.id S S) g)) :=
  dualCotangentMap_injective_of_surjective _
    (LinearMap.lTensor_surjective S (g := g.toLinearMap) hg)

/-- Under the identification of the cotangent space of a base change with the base change of the
cotangent space, the differential of `g` is precomposition with the map that `g` induces. -/
private theorem dualCotangentMap_comp_cotangentSpaceBaseChangeEquiv_symm {L : Type*} [CommRing L]
    [Bialgebra R L] (g : H →ₐc[R] L) (ψ : S ⊗[R] CotangentSpace R L →ₗ[S] S) :
    Derivation.dualCotangentMap (Bialgebra.TensorProduct.map (.id S S) g)
        (ψ ∘ₗ (cotangentSpaceBaseChangeEquiv R S L).symm.toLinearMap) =
      (ψ ∘ₗ (cotangentSpaceMap g).baseChange S) ∘ₗ
        (cotangentSpaceBaseChangeEquiv R S H).symm.toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := (cotangentSpaceBaseChangeEquiv R S H).surjective z
  rw [Derivation.dualCotangentMap_eq_dualMap, LinearMap.dualMap_apply]
  simp [← cotangentSpaceBaseChangeEquiv_baseChange_cotangentSpaceMap]

/-- A linear form on a base change of `W × ∏ U i`, composed with the base change of
`M → W × ∏ U i`, is the sum of its components. -/
private theorem comp_baseChange_prod_pi {M W ι : Type*} {U : ι → Type*} [Fintype ι]
    [DecidableEq ι] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)] (f : M →ₗ[R] W) (g : ∀ i, M →ₗ[R] U i)
    (ψ : S ⊗[R] (W × ∀ i, U i) →ₗ[S] S) :
    ψ ∘ₗ (f.prod (LinearMap.pi g)).baseChange S =
      (ψ ∘ₗ (LinearMap.inl R W (∀ i, U i)).baseChange S) ∘ₗ f.baseChange S +
        ∑ i, (ψ ∘ₗ (LinearMap.inr R W (∀ i, U i) ∘ₗ LinearMap.single R U i).baseChange S) ∘ₗ
          (g i).baseChange S := by
  refine TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (LinearMap.ext fun m ↦ ?_))
  have h := LinearMap.congr_fun
    (LinearMap.comp_prod_pi (ψ.restrictScalars R ∘ₗ TensorProduct.mk R S _ 1) f g) m
  simpa [LinearMap.sum_apply] using h

/-- A linear form on a base change of `W × ∏ U i` is zero if its components are. -/
private theorem eq_zero_of_comp_inl_of_comp_single {W ι : Type*} {U : ι → Type*} [Finite ι]
    [DecidableEq ι] [AddCommGroup W] [Module R W] [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    {ψ : S ⊗[R] (W × ∀ i, U i) →ₗ[S] S}
    (h₁ : ψ ∘ₗ (LinearMap.inl R W (∀ i, U i)).baseChange S = 0)
    (h₂ : ∀ i, ψ ∘ₗ (LinearMap.inr R W (∀ i, U i) ∘ₗ LinearMap.single R U i).baseChange S = 0) :
    ψ = 0 := by
  refine TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (LinearMap.prod_ext ?_ (LinearMap.pi_ext' fun i ↦ ?_)))
  · ext w
    simpa using LinearMap.congr_fun h₁ (1 ⊗ₜ w)
  · ext w
    simpa using LinearMap.congr_fun (h₂ i) (1 ⊗ₜ w)

/-- The dual of the base change to a field of the restriction map to a diagonalizable subgroup and
additive subgroups of distinct nontrivial weights is injective. -/
private theorem dualMap_baseChange_cotangentSpaceFamilyMap_injective
    [Module.Finite R (CotangentSpace R H)]
    {ι : Type*} [Finite ι] {x : ι → H →ₐc[R] SymmetricAlgebra R R} {α : ι → X}
    (hπ : Function.Surjective π) (hxs : ∀ i, Function.Surjective (x i))
    (hx : ∀ i, (x i).HasConjugationWeight π (α i)) (hα : Function.Injective α)
    (hα₁ : ∀ i, α i ≠ 1) :
    Function.Injective ((π.cotangentSpaceFamilyMap x).baseChange S).dualMap := by
  classical
  have := Fintype.ofFinite ι
  rw [injective_iff_map_eq_zero]
  intro ψ hψ
  rw [LinearMap.dualMap_apply', cotangentSpaceFamilyMap_def, comp_baseChange_prod_pi] at hψ
  -- The components of `ψ` are tangent vectors of `D(X)` and of the copies of `𝔾ₐ` whose images in
  -- the Lie algebra of `G` have sum zero.
  have h := congrArg
    (LinearMap.lcomp S S (cotangentSpaceBaseChangeEquiv R S H).symm.toLinearMap) hψ
  rw [map_add, map_sum, map_zero] at h
  simp only [LinearMap.lcomp_apply',
    ← dualCotangentMap_comp_cotangentSpaceBaseChangeEquiv_symm] at h
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_sum_eq_zero hα hα₁
    (dualCotangentMap_baseChange_mem_adjointWeightSpace_one S _)
    (fun i ↦ dualCotangentMap_baseChange_mem_adjointWeightSpace S (hx i) _) h
  refine eq_zero_of_comp_inl_of_comp_single S ?_ fun i ↦ ?_
  · refine (LinearMap.cancel_right (cotangentSpaceBaseChangeEquiv R S _).symm.surjective).mp ?_
    rw [LinearMap.zero_comp]
    exact dualCotangentMap_baseChange_injective S hπ (h₁.trans (map_zero _).symm)
  · refine (LinearMap.cancel_right (cotangentSpaceBaseChangeEquiv R S _).symm.surjective).mp ?_
    rw [LinearMap.zero_comp]
    exact dualCotangentMap_baseChange_injective S (hxs i) ((h₂ i).trans (map_zero _).symm)

end BaseChange

/-- **Additive subgroups of distinct weights are independent to first order.** Let `D(X) → G` be a
closed immersion into an affine group over a commutative ring whose cotangent space at the identity
is finite, and let `x i : 𝔾ₐ → G` be finitely many closed immersions which `D(X)` normalizes through
distinct nontrivial characters `α i`. Then the cotangent space of `G` at the identity maps onto the
product of those of `D(X)` and of the copies of `𝔾ₐ`. -/
theorem surjective_cotangentSpaceFamilyMap_of_hasConjugationWeight {R : Type u} {H : Type v}
    {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Module.Finite R (CotangentSpace R H)] [CommGroup X]
    {ι : Type*} [Finite ι] {π : H →ₐc[R] MonoidAlgebra R X}
    {x : ι → H →ₐc[R] SymmetricAlgebra R R} {α : ι → X} (hπ : Function.Surjective π)
    (hxs : ∀ i, Function.Surjective (x i)) (hx : ∀ i, (x i).HasConjugationWeight π (α i))
    (hα : Function.Injective α) (hα₁ : ∀ i, α i ≠ 1) :
    Function.Surjective (π.cotangentSpaceFamilyMap x) := by
  have : Module.Finite R (CotangentSpace R (MonoidAlgebra R X)) :=
    .of_surjective _ (cotangentSpaceMap_surjective hπ)
  refine (LinearMap.surjective_iff_forall_surjective_lTensor_residueField _).mpr fun p ↦ ?_
  rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.dualMap_injective_iff]
  exact dualMap_baseChange_cotangentSpaceFamilyMap_injective _ hπ hxs hx hα hα₁

end BialgHom
