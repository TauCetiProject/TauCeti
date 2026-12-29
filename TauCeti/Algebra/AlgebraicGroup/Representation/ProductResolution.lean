/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.EnoughFree
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Bounded
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Diagonal
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits

/-!
# Resolutions of representations of finite products of groups

Let `G i` be a finite family of affine group schemes over a commutative ring `R`, and suppose that
the tensor powers of a representation `U i` of `G i` give enough free comodules
(`TauCeti.FGComoduleCat.ContainsEnoughFree`). Then the same holds for the product of the `G i` and
the representation `W = ⨁ i, U i`, where the product acts on `U i` through the projection to `G i`.
The tensor powers of `W` are the finite sums of exterior products of tensor powers of the `U i`.

So over every `R`-algebra `A`, in the universe of `R`, every representation of the product on a
finite projective module has a left resolution by retracts of finite sums of tensor powers of
`A ⊗ W`, in which only finitely many weights occur. The representation `W` over `R` does not depend
on `A`.

## Main results

* `TauCeti.FGComoduleCat.ContainsEnoughFree.iteratedTensorProduct`: a class of representations of
  the product which is closed under tensor products and finite sums contains enough free comodules,
  if it contains the inflations of enough free comodules of each `G i`.
* `TauCeti.FGComoduleCat.ContainsEnoughFree.tensorPowRetractHull_iteratedTensorProduct`: the case of
  the tensor powers of `W`.
* `TauCeti.FGComoduleCat.ContainsEnoughFree.exists_isLeftResolution_baseChange`: resolutions over
  all `R`-algebras.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1.
-/

public section

open CategoryTheory MonoidalCategory Limits CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u

variable {R : Type u} [CommRing R]

/-- If every element of the bialgebra `B` is a scalar, then the corestriction along `f : B → C` of a
`B`-comodule on a finite free `R`-module is a finite sum of copies of the unit. -/
private theorem isSumOfUnits_corestrict_of_algebraMap_surjective {B C : Type u} [CommRing B]
    [Bialgebra R B] [CommRing C] [Bialgebra R C] (f : B →ₐc[R] C)
    (hB : Function.Surjective (algebraMap R B)) (M : FGComoduleCat.{u, u, u} R B)
    [Module.Free R M] : IsSumOfUnits ((corestrict f.toCoalgHom).obj M) :=
  (corestrict.{u, u, u, u} f.toCoalgHom).map_isSumOfUnits <|
    isSumOfUnits_of_fixedSubcomodule_eq_top
      (Comodule.fixedSubcomodule_eq_top_of_algebraMap_surjective (M := M) hB)

/-- **Enough free comodules for a finite product.** Let `𝒰 i` be a class of representations of `G i`
which contains enough free comodules, and let `𝒲` be a class of representations of the product of
the `G i` which contains the inflations of the objects of `𝒰 i` for all `i`. If `𝒲` is closed under
tensor products and finite sums and contains the unit, then `𝒲` contains enough free comodules. -/
theorem ContainsEnoughFree.iteratedTensorProduct {ι : Type*} [Finite ι]
    {H : ι → CommHopfAlgCat.{u} R} {𝒰 : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i))}
    (h : ∀ i, ContainsEnoughFree (𝒰 i))
    {𝒲 : ObjectProperty (FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H))} [𝒲.IsMonoidal]
    [𝒲.IsClosedUnderFiniteProducts]
    (h𝒲 : ∀ i M, 𝒰 i M → 𝒲 ((corestrict (includeFactor R H i).hom.toCoalgHom).obj M)) :
    ContainsEnoughFree 𝒲 := by
  -- An object isomorphic to `X` is a product of the family with the single member `X`.
  have : 𝒲.IsClosedUnderIsomorphisms := ⟨fun e hX ↦
    𝒲.prop_of_isLimit_fan (Fan.isLimitMkOfUnique e.symm Unit) fun _ ↦ hX⟩
  have key := iteratedTensorProductDesc_induction R H (includeFactor R H)
    (P := fun X g ↦ ContainsEnoughFree (𝒲.inverseImage (corestrict g.hom.toCoalgHom)))
    (fun X g e ↦ ?_) (fun X Y g g' hX hY ↦ ?_) (fun i ↦ (h i).mono (h𝒲 i))
  · rw [iteratedTensorProductDesc_includeFactor] at key
    exact key.mono fun M hM ↦ 𝒲.prop_of_iso ((corestrictId R _).app M) hM
  · have : Module.Finite R X := .equiv e.symm.toLinearEquiv
    have : Module.Free R X := .of_equiv e.symm.toLinearEquiv
    refine .of_finite_of_projective fun n ↦ ?_
    obtain ⟨κ, _, ⟨i⟩⟩ := isSumOfUnits_iff.mp <|
      isSumOfUnits_corestrict_of_algebraMap_surjective g.hom (fun x ↦
        ⟨e x, (e.symm.commutes (e x)).symm.trans (e.symm_apply_apply x)⟩) (free R X (Fin n → R))
    exact 𝒲.prop_of_iso i.symm (𝒲.prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦ 𝒲.prop_unit)
  · refine hX.externalTensor hY fun M N hM hN ↦ ?_
    rw [ObjectProperty.prop_inverseImage_iff, tensorProductDesc_hom]
    exact 𝒲.prop_of_iso (pairFusion _ _ M N).symm (ObjectProperty.prop_tensor hM hN)

/-- If for each `i` the retracts of finite sums of tensor powers of `U i` contain enough free
comodules, then so do the retracts of finite sums of tensor powers of `⨁ i, U i`, as a
representation of the product. -/
theorem ContainsEnoughFree.tensorPowRetractHull_iteratedTensorProduct {ι : Type*} [Finite ι]
    {H : ι → CommHopfAlgCat.{u} R} {U : ∀ i, FGComoduleCat.{u, u, u} R (H i)}
    (h : ∀ i, ContainsEnoughFree (tensorPowRetractHull (U i))) :
    ContainsEnoughFree (tensorPowRetractHull
      (⨁ fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i))) :=
  .iteratedTensorProduct h fun i _ hM ↦
    tensorPowRetractHull_le_iff.mpr
      ((tensorPowRetractHull _).prop_of_retract
        ⟨biproduct.ι (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i)) i,
          biproduct.π _ i, biproduct.ι_π_self _ i⟩ (tensorPowRetractHull_self _)) _
      (tensorPowRetractHull_obj (corestrict (includeFactor R H i).hom.toCoalgHom) hM)

/-- If the retracts of finite sums of tensor powers of `U` contain enough free comodules, then so do
those of `A ⊗[R] U`, for every `R`-algebra `A` in the universe of `R`. -/
theorem ContainsEnoughFree.tensorPowRetractHull_baseChange {C : Type u} [CommRing C]
    [Bialgebra R C] {U : FGComoduleCat.{u, u, u} R C}
    (h : ContainsEnoughFree (tensorPowRetractHull U)) (A : Type u) [CommRing A] [Algebra R A] :
    ContainsEnoughFree
      (tensorPowRetractHull ((FGComoduleCat.baseChange.{u, u, u, u} R C A).obj U)) :=
  h.baseChange fun _ hM ↦ tensorPowRetractHull_obj (FGComoduleCat.baseChange R C A) hM

/-- **Resolutions by tensor powers over all `R`-algebras.** Suppose that the retracts of finite sums
of tensor powers of `U` contain enough free comodules. Then for every `R`-algebra `A` in the
universe of `R`, every representation `V` over `A` on a finite projective module has a left
resolution whose terms are finite projective modules and retracts of finite sums of tensor powers of
`A ⊗[R] U`. For every homomorphism from a diagonalizable group over `A`, only finitely many weights
occur in the resolution. -/
theorem ContainsEnoughFree.exists_isLeftResolution_baseChange {C : Type u} [CommRing C]
    [Bialgebra R C] {U : FGComoduleCat.{u, u, u} R C}
    (h : ContainsEnoughFree (tensorPowRetractHull U)) (A : Type u) [CommRing A] [Algebra R A]
    (V : FGComoduleCat.{u, u, u} A (A ⊗[R] C)) (hV : isProjective A _ V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] C)) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧
        (∀ n, tensorPowRetractHull ((FGComoduleCat.baseChange.{u, u, u, u} R C A).obj U) (K.X n) ∧
          isProjective A _ (K.X n)) ∧
        ∀ {X : Type*} (f : A ⊗[R] C →ₗc[A] MonoidAlgebra A X),
          ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ := by
  obtain ⟨K, ε, hε, hK, E, hE, hKE⟩ :=
    (h.tensorPowRetractHull_baseChange A).exists_isLeftResolution V hV
  refine ⟨K, ε, hε, hK, fun f ↦ ?_⟩
  obtain ⟨S, hS⟩ := DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot f hE
  refine ⟨S, fun n ↦ ?_⟩
  have := (isProjective_iff _).mp (hK n).2
  exact hS _ (hKE n)

end TauCeti.FGComoduleCat
