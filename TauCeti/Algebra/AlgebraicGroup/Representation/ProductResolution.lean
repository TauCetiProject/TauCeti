/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.EnoughFree
public import TauCeti.CategoryTheory.Monoidal.ListTensor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Bounded
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Diagonal
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits

/-!
# Resolutions of representations of finite products of groups

Let `G i` be a finite family of affine group schemes over a commutative ring `R`, and let `𝒰 i` be a
class of representations of `G i` which contains enough free comodules
(`TauCeti.FGComoduleCat.ContainsEnoughFree`). Then the finite sums of exterior products `⊠ i, M i`
with `M i` in `𝒰 i` contain enough free comodules for the product of the `G i`. For, if `D i` is a
finite projective coalgebra for each `i` and the family is not empty, then a finite free comodule
over the tensor product of the `D i` is an exterior product of finite free comodules over the `D i`.
The sums are needed for the empty family, where the only exterior product is the unit.

So over every `R`-algebra `A`, in the universe of `R`, every representation of the product on a
finite projective module has a left resolution by extensions of scalars to `A` of finite sums of
exterior products over `R`, in which only finitely many weights occur.

If the objects of `𝒰 i` are retracts of finite sums of tensor powers of a representation `U i`, then
the finite sums of exterior products are retracts of finite sums of tensor powers of `⨁ i, U i`,
where the product acts on `U i` through the projection to `G i`.

## Main definitions

* `TauCeti.FGComoduleCat.sumsOfExteriorProducts`: finite sums of exterior products of
  representations in given classes.

## Main results

* `TauCeti.FGComoduleCat.ContainsEnoughFree.sumsOfExteriorProducts`: finite sums of exterior
  products contain enough free comodules, if the classes of the factors do.
* `TauCeti.FGComoduleCat.sumsOfExteriorProducts_le_tensorPowRetractHull`: comparison with the tensor
  powers of `⨁ i, U i`.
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

section ExteriorProduct

variable {ι : Type*} [Finite ι] {H : ι → CommHopfAlgCat.{u} R}

/-- The class of finite direct sums of tensor products of inflations `infl_i (M i)`, for `i` in the
list `l`, with `M i` in `𝒰 i`. -/
private def sumsOfListTensor (𝒰 : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i)))
    (l : List ι) : ObjectProperty (FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H)) :=
  fun X ↦ ∃ (κ : Type) (_ : Finite κ) (M : κ → ∀ i, FGComoduleCat.{u, u, u} R (H i)),
    (∀ k i, 𝒰 i (M k i)) ∧ Nonempty (X ≅ ⨁ fun k ↦
      listTensor (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (M k i)) l)

private instance (𝒰 : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i))) (l : List ι) :
    (sumsOfListTensor 𝒰 l).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨κ, hκ, M, hM, ⟨e'⟩⟩ ↦ ⟨κ, hκ, M, hM, ⟨e.symm ≪≫ e'⟩⟩⟩

/-- **Finite sums of exterior products.** Let `𝒰 i` be a class of representations of `G i` for each
`i` in the finite set `ι`. A representation of the product of the `G i` belongs to
`sumsOfExteriorProducts 𝒰` if it is isomorphic to a finite direct sum of exterior products
`⊠ i, M i` with `M i` in `𝒰 i`. The exterior product is the tensor product of the inflations of the
`M i` along the projections to the `G i`, in the order of a list which contains each `i` exactly
once. -/
def sumsOfExteriorProducts (𝒰 : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i))) :
    ObjectProperty (FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H)) := fun X ↦
  ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧ sumsOfListTensor 𝒰 l X

variable {𝒰 : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i))}

/-- Unfolding `sumsOfExteriorProducts`. -/
theorem sumsOfExteriorProducts_iff {X : FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H)} :
    sumsOfExteriorProducts 𝒰 X ↔ ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧
      ∃ (κ : Type) (_ : Finite κ) (M : κ → ∀ i, FGComoduleCat.{u, u, u} R (H i)),
        (∀ k i, 𝒰 i (M k i)) ∧ Nonempty (X ≅ ⨁ fun k ↦
          listTensor (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (M k i)) l) :=
  .rfl

/-- The class of finite sums of exterior products is closed under isomorphisms. -/
instance : (sumsOfExteriorProducts 𝒰).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨l, hl, hl', h⟩ ↦ ⟨l, hl, hl', (sumsOfListTensor 𝒰 l).prop_of_iso e h⟩⟩

/-- A class of representations of the product which is closed under tensor products and finite sums
and contains the unit contains the finite sums of exterior products of objects of the `𝒰 i`, if it
contains the inflations of the objects of `𝒰 i` for all `i`. -/
theorem sumsOfExteriorProducts_le
    {𝒲 : ObjectProperty (FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H))} [𝒲.IsMonoidal]
    [𝒲.IsClosedUnderFiniteProducts]
    (h : ∀ i M, 𝒰 i M → 𝒲 ((corestrict (includeFactor R H i).hom.toCoalgHom).obj M)) :
    sumsOfExteriorProducts 𝒰 ≤ 𝒲 := by
  -- An object isomorphic to `X` is a product of the family with the single member `X`.
  have : 𝒲.IsClosedUnderIsomorphisms := ⟨fun e hX ↦
    𝒲.prop_of_isLimit_fan (Fan.isLimitMkOfUnique e.symm Unit) fun _ ↦ hX⟩
  rintro X ⟨l, -, -, κ, _, M, hM, ⟨e⟩⟩
  exact 𝒲.prop_of_iso e.symm <| 𝒲.prop_of_isLimit_fan (biproduct.isLimit _) fun k ↦
    𝒲.prop_listTensor fun i _ ↦ h i _ (hM k i)

/-- If the objects of `𝒰 i` are retracts of finite sums of tensor powers of `U i` for all `i`, then
finite sums of exterior products of objects of the `𝒰 i` are retracts of finite sums of tensor
powers of the sum of the inflations of the `U i`. -/
theorem sumsOfExteriorProducts_le_tensorPowRetractHull {U : ∀ i, FGComoduleCat.{u, u, u} R (H i)}
    (h : ∀ i, 𝒰 i ≤ tensorPowRetractHull (U i)) :
    sumsOfExteriorProducts 𝒰 ≤ tensorPowRetractHull
      (⨁ fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i)) :=
  sumsOfExteriorProducts_le fun i _ hM ↦
    tensorPowRetractHull_le_iff.mpr
      ((tensorPowRetractHull _).prop_of_retract
        ⟨biproduct.ι (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i)) i,
          biproduct.π _ i, biproduct.ι_π_self _ i⟩ (tensorPowRetractHull_self _)) _
      (tensorPowRetractHull_obj (corestrict (includeFactor R H i).hom.toCoalgHom) (h i _ hM))

/-- **Enough free comodules for a finite product.** If for each `i` the class `𝒰 i` of
representations of `G i` contains enough free comodules, then so does the class of finite sums of
exterior products of objects of the `𝒰 i`, for the product of the `G i`. -/
theorem ContainsEnoughFree.sumsOfExteriorProducts (h : ∀ i, ContainsEnoughFree (𝒰 i)) :
    ContainsEnoughFree (sumsOfExteriorProducts 𝒰) := by
  classical
  have key := iteratedTensorProductDesc_induction R H (includeFactor R H)
    (P := fun l X g ↦
      ContainsEnoughFree ((sumsOfListTensor 𝒰 l).inverseImage (corestrict g.hom.toCoalgHom)))
    (fun X g e ↦ ?_) (fun i l Y g hi hY ↦ ?_)
  · obtain ⟨l, hl, hl', key⟩ := key
    rw [iteratedTensorProductDesc_includeFactor] at key
    exact key.mono fun M hM ↦
      ⟨l, hl, hl', (sumsOfListTensor 𝒰 l).prop_of_iso ((corestrictId R _).app M) hM⟩
  · have : Module.Finite R X := .equiv e.symm.toLinearEquiv
    have : Module.Free R X := .of_equiv e.symm.toLinearEquiv
    -- The exterior products over the empty list are the unit, whatever the representations are.
    choose M hM using fun i ↦ (h i).nonempty.exists_prop
    refine .of_finite_of_projective fun n ↦ ?_
    obtain ⟨κ, hκ, ⟨i⟩⟩ := isSumOfUnits_iff.mp <|
      isSumOfUnits_corestrict_of_algebraMap_surjective g.hom (fun x ↦
        ⟨e x, (e.symm.commutes (e x)).symm.trans (e.symm_apply_apply x)⟩) (free R X (Fin n → R))
    exact ⟨κ, hκ, fun _ ↦ M, fun _ ↦ hM, ⟨i⟩⟩
  · refine (h i).externalTensor hY fun M N hM ⟨κ, hκ, M', hM', ⟨e⟩⟩ ↦ ?_
    rw [ObjectProperty.prop_inverseImage_iff, tensorProductDesc_hom]
    refine ⟨κ, hκ, fun k ↦ Function.update (M' k) i M,
      fun k ↦ (Function.forall_update_iff _ _).mpr ⟨hM, fun j _ ↦ hM' k j⟩,
      ⟨pairFusion _ _ M N ≪≫ (Iso.refl _ ⊗ᵢ e) ≪≫ leftDistributor _ _ ≪≫
        biproduct.mapIso fun k ↦ eqToIso ?_⟩⟩
    beta_reduce
    rw [listTensor_cons, Function.update_self]
    exact congrArg _ (listTensor_congr fun j hj ↦ by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])

end ExteriorProduct

/-- **Resolutions over all `R`-algebras.** Suppose that the class `𝒲` of representations over `R`
contains enough free comodules. Then for every `R`-algebra `A` in the universe of `R`, every
representation `V` over `A` on a finite projective module has a left resolution whose terms are
finite projective modules and extensions of scalars `A ⊗[R] W` of objects `W` of `𝒲`. For every
homomorphism from a diagonalizable group over `A`, only finitely many weights occur in the
resolution. -/
theorem ContainsEnoughFree.exists_isLeftResolution_baseChange {C : Type u} [CommRing C]
    [Bialgebra R C] {𝒲 : ObjectProperty (FGComoduleCat.{u, u, u} R C)}
    (h : ContainsEnoughFree 𝒲) (A : Type u) [CommRing A] [Algebra R A]
    (V : FGComoduleCat.{u, u, u} A (A ⊗[R] C)) (hV : isProjective A _ V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] C)) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧
        (∀ n, 𝒲.map (FGComoduleCat.baseChange.{u, u, u, u} R C A) (K.X n) ∧
          isProjective A _ (K.X n)) ∧
        ∀ {X : Type*} (f : A ⊗[R] C →ₗc[A] MonoidAlgebra A X),
          ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ := by
  obtain ⟨K, ε, hε, hK, E, hE, hKE⟩ :=
    (h.baseChange (A := A) fun _ ↦ 𝒲.prop_map_obj _).exists_isLeftResolution V hV
  refine ⟨K, ε, hε, hK, fun f ↦ ?_⟩
  obtain ⟨S, hS⟩ := DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot f hE
  refine ⟨S, fun n ↦ ?_⟩
  have := (isProjective_iff _).mp (hK n).2
  exact hS _ (hKE n)

end TauCeti.FGComoduleCat
