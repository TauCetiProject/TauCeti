/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.EnoughFree
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
public import TauCeti.CategoryTheory.Monoidal.ListTensor
import TauCeti.Algebra.Algebra.Operations
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Submodule
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.LeftResolution
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Diagonal
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
import TauCeti.CategoryTheory.Monoidal.Braided.ListTensor
import TauCeti.CategoryTheory.ObjectProperty.Biproducts
import TauCeti.CategoryTheory.ObjectProperty.ColimitsOfShape

/-!
# Resolutions of representations of finite products of groups

Let `G i` be a finite family of affine group schemes over a commutative ring `R`, and let `𝒰 i` be a
class of representations of `G i` which contains enough free comodules
(`CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules`). Then the finite sums of exterior
products `⊠ i, M i` with `M i` in `𝒰 i` contain enough free comodules for the product of the `G i`.
For, if `D i` is a finite projective coalgebra for each `i` and the family is not empty, then a
finite free comodule over the tensor product of the `D i` is an exterior product of finite free
comodules over the `D i`. The sums are needed for the empty family, where the only exterior product
is the unit.

So over every `R`-algebra `A`, every representation of the product on a finite projective module has
a left resolution by extensions of scalars to `A` of finite sums of exterior products over `R`, in
which only finitely many weights occur. This is
`CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules.exists_isLeftResolution_baseChange`.

If the objects of `𝒰 i` are retracts of finite sums of tensor powers of a representation `U i`, then
the finite sums of exterior products are retracts of finite sums of tensor powers of `⨁ i, U i`,
where the product acts on `U i` through the projection to `G i`. The resolutions in this case are
stated in `TauCeti.FGComoduleCat.exists_isLeftResolution_sumsOfExternalTensors`. The same holds for
the larger thick tensor hulls (`TauCeti.FGComoduleCat.tensorThickHull`), with resolutions in
`TauCeti.FGComoduleCat.exists_isLeftResolution_sumsOfExternalTensors_tensorThickHull`. This version
applies to `GLₙ` over every commutative ring.

## Main definitions

* `TauCeti.FGComoduleCat.sumsOfExternalTensors`: finite sums of exterior products of
  representations in given classes.

## Main results

* `TauCeti.FGComoduleCat.sumsOfExternalTensors_le`: the finite sums of exterior products, a class
  which is closed under finite sums, lie in every such class which contains the exterior products.
* `CategoryTheory.ObjectProperty.ContainsFreeComodulesOver.sumsOfExternalTensors`: finite sums of
  exterior products contain the free comodules over a product of subcoalgebras, if the classes of
  the factors contain the free comodules over these subcoalgebras.
* `CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules.sumsOfExternalTensors`: finite sums of
  exterior products contain enough free comodules, if the classes of the factors do.
* `TauCeti.FGComoduleCat.sumsOfExternalTensors_le_tensorPowRetractHull`,
  `TauCeti.FGComoduleCat.sumsOfExternalTensors_le_tensorThickHull`: comparison with the tensor
  powers of `⨁ i, U i`.
* `TauCeti.FGComoduleCat.exists_isLeftResolution_sumsOfExternalTensors`: resolutions of the
  representations of the product over every `R`-algebra in the universe of `R`, if the tensor powers
  of a representation `U i` of each `G i` give enough free comodules.
* `TauCeti.FGComoduleCat.exists_isLeftResolution_sumsOfExternalTensors_tensorThickHull`: the same
  for the thick tensor hulls of the `U i`.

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

section ExternalTensor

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

private theorem sumsOfListTensor_le_of_perm
    (𝒰 : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i))) {l l' : List ι} (h : l.Perm l') :
    sumsOfListTensor 𝒰 l ≤ sumsOfListTensor 𝒰 l' :=
  fun _ ⟨κ, hκ, M, hM, ⟨e⟩⟩ ↦
    ⟨κ, hκ, M, hM, ⟨e ≪≫ biproduct.mapIso fun _ ↦ listTensorPermIso _ h⟩⟩

/-- **Finite sums of exterior products.** Let `𝒰 i` be a class of representations of `G i` for each
`i` in the finite set `ι`. A representation of the product of the `G i` belongs to
`sumsOfExternalTensors 𝒰` if it is isomorphic to a finite direct sum of exterior products
`⊠ i, M i`, that is, external tensor products, with `M i` in `𝒰 i`. The exterior product is the
tensor product of the inflations of the `M i` along the projections to the `G i`, in the order of a
list which contains each `i` exactly once. The list may depend on the representation, but every such
list gives the same class (`List.Nodup.sumsOfExternalTensors_iff`). -/
def sumsOfExternalTensors (𝒰 : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i))) :
    ObjectProperty (FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H)) := fun X ↦
  ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧ sumsOfListTensor 𝒰 l X

variable {𝒰 : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i))}

/-- Unfolding `sumsOfExternalTensors`. -/
theorem sumsOfExternalTensors_iff {X : FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H)} :
    sumsOfExternalTensors 𝒰 X ↔ ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧
      ∃ (κ : Type) (_ : Finite κ) (M : κ → ∀ i, FGComoduleCat.{u, u, u} R (H i)),
        (∀ k i, 𝒰 i (M k i)) ∧ Nonempty (X ≅ ⨁ fun k ↦
          listTensor (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (M k i)) l) :=
  .rfl

/-- The finite sums of exterior products can be described with one fixed list `l` which contains
each `i` exactly once, since the tensor product of representations is symmetric. -/
theorem _root_.List.Nodup.sumsOfExternalTensors_iff {l : List ι} (hl : l.Nodup)
    (hl' : ∀ i, i ∈ l) {X : FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H)} :
    sumsOfExternalTensors 𝒰 X ↔
      ∃ (κ : Type) (_ : Finite κ) (M : κ → ∀ i, FGComoduleCat.{u, u, u} R (H i)),
        (∀ k i, 𝒰 i (M k i)) ∧ Nonempty (X ≅ ⨁ fun k ↦
          listTensor (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (M k i)) l) :=
  ⟨fun ⟨_, hm, hm', h⟩ ↦ sumsOfListTensor_le_of_perm 𝒰
    ((List.perm_ext_iff_of_nodup hm hl).mpr fun i ↦ iff_of_true (hm' i) (hl' i)) _ h,
    fun h ↦ ⟨l, hl, hl', h⟩⟩

/-- The class of finite sums of exterior products is closed under isomorphisms. -/
instance : (sumsOfExternalTensors 𝒰).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨l, hl, hl', h⟩ ↦ ⟨l, hl, hl', (sumsOfListTensor 𝒰 l).prop_of_iso e h⟩⟩

/-- The class of finite sums of exterior products is closed under finite sums. -/
instance : (sumsOfExternalTensors 𝒰).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_prop_biproduct _ fun J _ X hX ↦ by
    classical
    obtain ⟨l, hl, hl'⟩ := Finite.exists_univ_list ι
    choose κ _ M hM e using fun j ↦ (hl.sumsOfExternalTensors_iff hl').mp (hX j)
    exact (hl.sumsOfExternalTensors_iff hl').mpr ⟨Σ j, κ j, inferInstance,
      fun k ↦ M k.1 k.2, fun k ↦ hM k.1 k.2,
      ⟨biproduct.mapIso (fun j ↦ (e j).some) ≪≫ biproductBiproductIso _ fun j k ↦ listTensor
        (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (M j k i)) _⟩⟩

/-- An exterior product of objects of the `𝒰 i` is a finite sum of exterior products. -/
theorem sumsOfExternalTensors_listTensor {M : ∀ i, FGComoduleCat.{u, u, u} R (H i)}
    (hM : ∀ i, 𝒰 i (M i)) {l : List ι} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    sumsOfExternalTensors 𝒰
      (listTensor (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (M i)) l) :=
  ⟨l, hl, hl', PUnit, inferInstance, fun _ ↦ M, fun _ ↦ hM, ⟨(biproductUniqueIso fun _ : PUnit ↦
    listTensor (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (M i)) l).symm⟩⟩

/-- The class of finite sums of exterior products is monotone in the classes `𝒰 i`. -/
theorem sumsOfExternalTensors_mono {𝒰' : ∀ i, ObjectProperty (FGComoduleCat.{u, u, u} R (H i))}
    (h : ∀ i, 𝒰 i ≤ 𝒰' i) : sumsOfExternalTensors 𝒰 ≤ sumsOfExternalTensors 𝒰' :=
  fun _ ⟨l, hl, hl', κ, hκ, M, hM, e⟩ ↦ ⟨l, hl, hl', κ, hκ, M, fun k i ↦ h i _ (hM k i), e⟩

/-- A class of representations of the product which is closed under finite sums contains the finite
sums of exterior products of objects of the `𝒰 i`, if it contains the exterior products. -/
theorem sumsOfExternalTensors_le
    {𝒲 : ObjectProperty (FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H))}
    [𝒲.IsClosedUnderFiniteProducts]
    (h : ∀ M : ∀ i, FGComoduleCat.{u, u, u} R (H i), (∀ i, 𝒰 i (M i)) →
      ∀ l : List ι, l.Nodup → (∀ i, i ∈ l) →
        𝒲 (listTensor (fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (M i)) l)) :
    sumsOfExternalTensors 𝒰 ≤ 𝒲 := by
  have := 𝒲.isClosedUnderIsomorphisms_of_isClosedUnderLimitsOfShape (Discrete PUnit.{1})
  rintro X ⟨l, hl, hl', κ, _, M, hM, ⟨e⟩⟩
  exact 𝒲.prop_of_iso e.symm <| 𝒲.prop_of_isLimit_fan (biproduct.isLimit _) fun k ↦
    h (M k) (hM k) l hl hl'

/-- A class of representations of the product which is closed under finite sums and tensor products
and contains the unit contains the finite sums of exterior products of objects of the `𝒰 i`, if it
contains the inflations of the objects of the `𝒰 i`. -/
theorem sumsOfExternalTensors_le_of_isMonoidal
    {𝒲 : ObjectProperty (FGComoduleCat.{u, u, u} R (iteratedTensorProduct R H))}
    [𝒲.IsClosedUnderFiniteProducts] [𝒲.IsMonoidal]
    (h : ∀ i M, 𝒰 i M → 𝒲 ((corestrict (includeFactor R H i).hom.toCoalgHom).obj M)) :
    sumsOfExternalTensors 𝒰 ≤ 𝒲 :=
  sumsOfExternalTensors_le fun M hM _ _ _ ↦ 𝒲.prop_listTensor fun i _ ↦ h i (M i) (hM i)

/-- If the objects of `𝒰 i` are retracts of finite sums of tensor powers of `U i` for all `i`, then
finite sums of exterior products of objects of the `𝒰 i` are retracts of finite sums of tensor
powers of the sum of the inflations of the `U i`. -/
theorem sumsOfExternalTensors_le_tensorPowRetractHull {U : ∀ i, FGComoduleCat.{u, u, u} R (H i)}
    (h : ∀ i, 𝒰 i ≤ tensorPowRetractHull (U i)) :
    sumsOfExternalTensors 𝒰 ≤ tensorPowRetractHull
      (⨁ fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i)) :=
  sumsOfExternalTensors_le_of_isMonoidal fun i M hM ↦ tensorPowRetractHull_le_iff.mpr
    ((tensorPowRetractHull _).prop_of_retract ((biproduct.bicone fun i ↦
      (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i)).retract i)
        (tensorPowRetractHull_self _)) _
    (tensorPowRetractHull_obj (corestrict (includeFactor R H i).hom.toCoalgHom) (h i M hM))

/-- If the objects of `𝒰 i` lie in the thick tensor hull of `U i` for all `i`, then finite sums of
exterior products of objects of the `𝒰 i` lie in the thick tensor hull of the sum of the inflations
of the `U i`. -/
theorem sumsOfExternalTensors_le_tensorThickHull {U : ∀ i, FGComoduleCat.{u, u, u} R (H i)}
    (h : ∀ i, 𝒰 i ≤ tensorThickHull (U i)) :
    sumsOfExternalTensors 𝒰 ≤ tensorThickHull
      (⨁ fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i)) :=
  sumsOfExternalTensors_le_of_isMonoidal fun i M hM ↦ tensorThickHull_le_iff.mpr
    ((tensorThickHull _).prop_of_retract ((biproduct.bicone fun i ↦
      (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i)).retract i)
        (tensorThickHull_self _)) _
    (tensorThickHull_map (corestrict (includeFactor R H i).hom.toCoalgHom)
      (·.corestrict (includeFactor R H i).hom.toCoalgHom) (h i M hM))

/-- **Free comodules over a product of subcoalgebras.** If for each `i` the class `𝒰 i` of
representations of `G i` contains the free comodules over `S i`, then the class of finite sums of
exterior products of objects of the `𝒰 i` contains the free comodules over the product of the
`S i` in the coordinate ring of the product of the `G i`. -/
theorem _root_.CategoryTheory.ObjectProperty.ContainsFreeComodulesOver.sumsOfExternalTensors
    {S : ∀ i, Submodule R (H i)} (h : ∀ i, (𝒰 i).ContainsFreeComodulesOver (S i)) :
    (sumsOfExternalTensors 𝒰).ContainsFreeComodulesOver
      (∏ᶠ i, (S i).map (includeFactor R H i).hom.toAlgHom.toLinearMap) := by
  classical
  have key := iteratedTensorProductDesc_induction R H (includeFactor R H)
    (P := fun l X g ↦ ∃ T : Submodule R X,
      T.map g.hom.toAlgHom.toLinearMap =
        (l.map fun i ↦ (S i).map (includeFactor R H i).hom.toAlgHom.toLinearMap).prod ∧
      ((sumsOfListTensor 𝒰 l).inverseImage
        (corestrict g.hom.toCoalgHom)).ContainsFreeComodulesOver T)
    (fun X g e ↦ ?_) (fun i l Y g hi hY ↦ ?_)
  · obtain ⟨l, hl, hl', T, hT, key⟩ := key
    rw [iteratedTensorProductDesc_includeFactor,
      TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id] at hT key
    rw [BialgHom.id_toAlgHom, AlgHom.toLinearMap_id, Submodule.map_id,
      hl.prod_map_eq_finprod fun i _ ↦ hl' i] at hT
    rw [BialgHom.id_toCoalgHom] at key
    exact (hT ▸ key).mono fun M hM ↦
      ⟨l, hl, hl', (sumsOfListTensor 𝒰 l).prop_of_iso ((corestrictId R _).app M) hM⟩
  · have : Module.Finite R X := .equiv e.symm.toLinearEquiv
    have : Module.Free R X := .of_equiv e.symm.toLinearEquiv
    -- The exterior products over the empty list are the unit, whatever the representations are.
    choose M hM using fun i ↦ (h i).nonempty.exists_prop
    have he := (bijective_algebraMap_of_linearEquiv e.symm.toLinearEquiv).surjective
    refine ⟨1, Submodule.map_one _, Submodule.one_eq_top_iff.mpr he ▸ .top fun n ↦ ?_⟩
    obtain ⟨κ, hκ, ⟨i⟩⟩ := isSumOfUnits_iff.mp <|
      (corestrict.{u, u, u, u} g.hom.toCoalgHom).map_isSumOfUnits <|
        isSumOfUnits_of_fixedSubcomodule_eq_top (X := free R X (Fin n → R))
          he.fixedSubcomodule_eq_top
    exact ⟨κ, hκ, fun _ ↦ M, fun _ ↦ hM, ⟨i⟩⟩
  · obtain ⟨T, hT, hY⟩ := hY
    refine ⟨_, ?_, (h i).externalTensor hY fun M N hM ⟨κ, hκ, M', hM', ⟨e⟩⟩ ↦ ?_⟩
    · rw [map_tensorProductDesc_range_mapIncl, hT, List.map_cons, List.prod_cons]
    rw [ObjectProperty.prop_inverseImage_iff, tensorProductDesc_hom, BialgHom.comp_toCoalgHom,
      Bialgebra.toCoalgHom_mulBialgHom, Bialgebra.TensorProduct.map_toCoalgHom]
    refine ⟨κ, hκ, fun k ↦ Function.update (M' k) i M,
      fun k ↦ (Function.forall_update_iff _ _).mpr ⟨hM, fun j _ ↦ hM' k j⟩,
      ⟨CoalgHom.pairFusion _ _ M N ≪≫ (Iso.refl _ ⊗ᵢ e) ≪≫ leftDistributor _ _ ≪≫
        biproduct.mapIso fun k ↦ eqToIso ?_⟩⟩
    beta_reduce
    rw [listTensor_cons, Function.update_self]
    exact congrArg _ (listTensor_congr fun j hj ↦ by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])

/-- **Enough free comodules for a finite product.** If for each `i` the class `𝒰 i` of
representations of `G i` contains enough free comodules, then so does the class of finite sums of
exterior products of objects of the `𝒰 i`, for the product of the `G i`. -/
theorem _root_.CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules.sumsOfExternalTensors
    (h : ∀ i, (𝒰 i).ContainsEnoughFreeComodules) :
    (sumsOfExternalTensors 𝒰).ContainsEnoughFreeComodules := by
  simp_rw [ObjectProperty.containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver] at h ⊢
  intro N hN
  obtain ⟨M, hM, hNM⟩ := exists_fg_le_finprod_map_includeFactor R H hN
  choose S hMS hS using fun i ↦ h i (M i) (hM i)
  exact ⟨_, hNM.trans (finprod_le_finprod (Set.toFinite _) (Set.toFinite _)
    fun i ↦ Submodule.map_mono (hMS i)), .sumsOfExternalTensors hS⟩

/-- **Resolutions by exterior products over a finite product.** Let `U i` be a representation of
`G i` for each `i` in the finite set `ι`, such that the retracts of finite sums of tensor powers of
`U i` contain enough free comodules. Let `A` be an `R`-algebra in the universe of `R`. Then every
representation `V` over `A` of the product of the `G i` on a finite projective module has a left
resolution `K` by representations on finite projective modules, such that:

* Each `K.X n` is `A ⊗[R] X` for a finite sum `X` of exterior products `⊠ i, M i` over `R`, where
  `M i` is a retract of a finite sum of tensor powers of `U i`, on a finite projective module.
* So each `K.X n` is a retract of a finite sum of tensor powers of `A ⊗[R] W`, where `W` is the
  direct sum over `i` of the inflations of the `U i`.
* Along every coalgebra map to a monoid algebra only finitely many weights occur in `K`. -/
theorem exists_isLeftResolution_sumsOfExternalTensors {U : ∀ i, FGComoduleCat.{u, u, u} R (H i)}
    (h : ∀ i, (tensorPowRetractHull (U i)).ContainsEnoughFreeComodules) (A : Type u) [CommRing A]
    [Algebra R A] (V : FGComoduleCat.{u, u, u} A (A ⊗[R] iteratedTensorProduct R H))
    (hV : isProjective A _ V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] iteratedTensorProduct R H)) ℕ)
      (ε : K.X 0 ⟶ V), FGComoduleCat.IsLeftResolution ε ∧
        (∀ n, isProjective A _ (K.X n) ∧
          (sumsOfExternalTensors fun i ↦ tensorPowRetractHull (U i) ⊓ isProjective R (H i)).map
            (FGComoduleCat.baseChange.{u, u, u, u} R (iteratedTensorProduct R H) A) (K.X n) ∧
          tensorPowRetractHull
            ((FGComoduleCat.baseChange.{u, u, u, u} R (iteratedTensorProduct R H) A).obj
              (⨁ fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i))) (K.X n)) ∧
        ∀ {X : Type*} (f : A ⊗[R] iteratedTensorProduct R H →ₗc[A] MonoidAlgebra A X),
          ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ := by
  obtain ⟨K, ε, hε, hK, hKf⟩ := (ObjectProperty.ContainsEnoughFreeComodules.sumsOfExternalTensors
    fun i ↦ (h i).inf_isProjective).exists_isLeftResolution_baseChange A V hV
  exact ⟨K, ε, hε, fun n ↦ ⟨(hK n).2, (hK n).1, (ObjectProperty.map_le_iff _ _ _).mpr
    (fun _ hX ↦ tensorPowRetractHull_obj _
      (sumsOfExternalTensors_le_tensorPowRetractHull (fun _ ↦ inf_le_left) _ hX)) _ (hK n).1⟩, hKf⟩

/-- **Resolutions by exterior products over a finite product, for thick tensor hulls.** Let `U i` be
a representation of `G i` for each `i` in the finite set `ι`, such that the thick tensor hull of
`U i` contains enough free comodules. Let `A` be an `R`-algebra in the universe of `R`. Then every
representation `V` over `A` of the product of the `G i` on a finite projective module has a left
resolution `K` by representations on finite projective modules, such that:

* Each `K.X n` is `A ⊗[R] X` for a finite sum `X` of exterior products `⊠ i, M i` over `R`, where
  `M i` lies in the thick tensor hull of `U i`, on a finite projective module.
* So each `K.X n` lies in the thick tensor hull of `A ⊗[R] W`, where `W` is the direct sum over `i`
  of the inflations of the `U i`.
* Along every coalgebra map to a monoid algebra only finitely many weights occur in `K`. -/
theorem exists_isLeftResolution_sumsOfExternalTensors_tensorThickHull
    {U : ∀ i, FGComoduleCat.{u, u, u} R (H i)}
    (h : ∀ i, (tensorThickHull (U i)).ContainsEnoughFreeComodules) (A : Type u) [CommRing A]
    [Algebra R A] (V : FGComoduleCat.{u, u, u} A (A ⊗[R] iteratedTensorProduct R H))
    (hV : isProjective A _ V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] iteratedTensorProduct R H)) ℕ)
      (ε : K.X 0 ⟶ V), FGComoduleCat.IsLeftResolution ε ∧
        (∀ n, isProjective A _ (K.X n) ∧
          (sumsOfExternalTensors fun i ↦ tensorThickHull (U i) ⊓ isProjective R (H i)).map
            (FGComoduleCat.baseChange.{u, u, u, u} R (iteratedTensorProduct R H) A) (K.X n) ∧
          tensorThickHull
            ((FGComoduleCat.baseChange.{u, u, u, u} R (iteratedTensorProduct R H) A).obj
              (⨁ fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U i))) (K.X n)) ∧
        ∀ {X : Type*} (f : A ⊗[R] iteratedTensorProduct R H →ₗc[A] MonoidAlgebra A X),
          ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ := by
  obtain ⟨K, ε, hε, hK, hKf⟩ := (ObjectProperty.ContainsEnoughFreeComodules.sumsOfExternalTensors
    fun i ↦ (h i).inf_isProjective).exists_isLeftResolution_baseChange A V hV
  exact ⟨K, ε, hε, fun n ↦ ⟨(hK n).2, (hK n).1, (ObjectProperty.map_le_iff _ _ _).mpr
    (fun _ hX ↦ tensorThickHull_baseChange A
      (sumsOfExternalTensors_le_tensorThickHull (fun _ ↦ inf_le_left) _ hX)) _ (hK n).1⟩, hKf⟩

end ExternalTensor

end TauCeti.FGComoduleCat
