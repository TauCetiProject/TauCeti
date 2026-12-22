/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Fintype.BigOperators

/-!
# Binary biproduct squares

This file records generic categorical properties of binary biproducts. A biproduct map factors
through the maps obtained by changing one summand at a time, and the squares obtained by adjoining
an identity summand are pushouts or pullbacks. The biproduct of two cokernels is the cokernel of
the biproduct of the two morphisms (`CategoryTheory.Limits.CokernelCofork.isColimitBiprod`); this
is the biproduct analogue of Mathlib's `CategoryTheory.Limits.CokernelCofork.isColimitTensor`.
For functors preserving zero morphisms, biproduct preservation is stable under composition
and follows from preservation of products and coproducts of the same shape. The short complex
of a mapped commutative square agrees with the mapped short complex through the canonical
biproduct comparison, which is the identity on the first and last terms.

In a category with zero morphisms, a zero object and binary biproducts give all finite biproducts
(`TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts`), and a biproduct indexed by
`Option J` splits off its `none` summand (`TauCeti.biproductOptionIso`); the latter is the
inductive step for computing additive invariants of finite biproducts, with explicit factorizations
of `biproduct.desc` and `biproduct.lift` through an isomorphism on the `some` summands
(`TauCeti.biproductOptionIso_hom_comp_biprod_desc`,
`TauCeti.biprod_lift_comp_biproductOptionIso_inv`). Similarly, `TauCeti.biproductSumIso` splits a
sum-indexed biproduct into its two indexed parts. A biproduct `⨁ f` is the binary biproduct of
one summand `f j` and the biproduct of the remaining summands (`TauCeti.biproductSubtypeNeIso`),
which is the inductive step of arguments that peel off one summand at a time; in a preadditive
category the underlying decomposition of the identity is
`TauCeti.biproduct_π_ι_add_toSubtype_fromSubtype`. Restricting a biproduct to the summands
satisfying a predicate `p` is an isomorphism whenever all excluded summands are zero objects
(`TauCeti.biproductSubtypeIsoOfIsZero`). Reindexing the family of a biproduct descent or lift along
an equivalence preserves and reflects being an isomorphism
(`TauCeti.isIso_biproductDesc_iff_of_equiv`, `TauCeti.isIso_biproductLift_iff_of_equiv`), and so
does changing the summands and the target along isomorphisms compatible with the family
(`TauCeti.isIso_biproductDesc_iff_of_comp_eq`). A
biproduct over an empty index type is zero (`TauCeti.isZero_biproduct_of_isEmpty`) and exists as
soon as there is a zero object (`TauCeti.hasBiproduct_of_isEmpty`), and a family pointwise
isomorphic to one with a biproduct has a biproduct (`TauCeti.hasBiproduct_of_iso`). A functor
preserving the product and the coproduct of a family preserves its biproduct
(`TauCeti.preservesBiproduct_of_preservesProduct_of_preservesCoproduct`). An isomorphism with a
finite biproduct writes the identity as a sum of composites through the summands
(`TauCeti.sum_comp_eq_id_of_iso_biproduct`). A
function on objects which is invariant under isomorphism, vanishes on zero objects and is additive
on binary biproducts is additive on finite biproducts (`TauCeti.apply_biproduct_eq_sum`).
The comparison isomorphism between the points of two limit bicones of one family carries
inclusions to inclusions (`CategoryTheory.Limits.Bicone.ι_comp_conePointUniqueUpToIso_hom`).
The point of a bilimit bicone is zero exactly when every summand is
(`CategoryTheory.Limits.Bicone.IsBilimit.isZero_pt_iff`). An object `P` is zero if the
endomorphisms of `P ⊞ P` commute
(`CategoryTheory.Limits.isZero_of_hasBinaryBiproduct_of_comp_comm`), since `fst ≫ inr` and
`snd ≫ inl` commute only then.
An additive functor which
kills one summand of a binary biproduct inverts the projection onto the other
(`CategoryTheory.Functor.isIso_map_biprod_fst_of_isZero`), and its comparison
`F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y` with the sign `-1` on the second component turns the image of a
Mayer–Vietoris sequence into a Mayer–Vietoris sequence (`CategoryTheory.Functor.mapBiprodNegIso`).
The biproduct comparison
`F.obj (X ⊞ Y) ⟶ F.obj X ⊞ F.obj Y` is natural (`CategoryTheory.Functor.biprodComparison_natural`)
and compatible with lifts. Unlike the `Functor.mapBiprod` lemmas, these statements need no
preservation hypothesis. For a functor preserving a binary biproduct, the inverse of
`Functor.mapBiprod` followed by the images of the projections is the pair of projections
(`CategoryTheory.Functor.mapBiprod_inv_map_fst`, `CategoryTheory.Functor.mapBiprod_inv_map_snd`),
and morphisms into `F.obj (X ⊞ Y)` are determined by their composites with the images of the
projections (`CategoryTheory.Functor.map_biprod_hom_ext`). Commutative squares into the images
under a functor combine into squares through lifts into and descents out of binary biproducts
(`CategoryTheory.Functor.comp_map_biprod_lift` and `CategoryTheory.Functor.biprod_desc_comp_map`).
For a functor preserving zero morphisms, the comparison maps
`biprod.lift (F.map biprod.fst) (F.map biprod.snd)` and
`biprod.desc (F.map biprod.inl) (F.map biprod.inr)`, the simp normal forms of the two components
of `Functor.mapBiprod`, carry `F` of the inclusions to the inclusions and the projections to `F` of
the projections (`CategoryTheory.Functor.map_biprod_inl_comp_biprod_lift_map`,
`CategoryTheory.Functor.biprod_desc_map_comp_map_biprod_fst` and their siblings); again no
preservation hypothesis is needed. When `F` preserves the biproduct and its target is
preadditive, an automorphism of `F(X ⊞ Y)` which fixes `F` of the first inclusion and induces the
identity along `F` of the second projection becomes, under `F.mapBiprod X Y`, the unipotent
automorphism given by its off-diagonal block
(`CategoryTheory.Functor.mapBiprod_symm_trans_trans_eq_unipotentLower`).
For a functor out of `Cᵒᵖ`, the comparison `F.obj (op (X ⊞ Y)) ≅ F.obj (op X) ⊞ F.obj (op Y)`
through `biprod.opIso` has inverse given by the images of the projections
(`CategoryTheory.Functor.mapIso_biprod_opIso_trans_mapBiprod_inv`), and it identifies the lift of
the images of two maps `f`, `g` with the image of `biprod.desc f g`
(`CategoryTheory.Functor.biprod_lift_map_op_comp_mapIso_biprod_opIso_trans_mapBiprod_inv`).
-/

public section

namespace CategoryTheory.Limits.biproduct

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {L : ι → C} [HasBiproduct L] {X : C}

/-- Descending a family supported at one summand is projection onto that summand followed
by its component map. -/
@[simp]
theorem desc_single [DecidableEq ι] (i : ι) (g : L i ⟶ X) :
    biproduct.desc (Pi.single i g) = biproduct.π L i ≫ g := by
  refine biproduct.hom_ext' _ _ fun j ↦ ?_
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h, biproduct.ι_π_ne_assoc _ h]

/-- A morphism to a biproduct factors through its only possibly nonzero component. -/
theorem comp_π_comp_ι_of_subsingleton (i : ι)
    (horth : ∀ j, j ≠ i → Subsingleton (X ⟶ L j)) (g : X ⟶ ⨁ L) :
    (g ≫ biproduct.π L i) ≫ biproduct.ι L i = g := by
  apply biproduct.hom_ext
  intro j
  by_cases h : j = i
  · subst j
    simp
  · exact (horth j h).elim _ _

end CategoryTheory.Limits.biproduct

namespace CategoryTheory.CommSq

open Limits

universe v w u u'

/-- Mapping the short complex of a commutative square agrees, up to the canonical biproduct
comparison, with the short complex of the mapped square. -/
noncomputable def shortComplexMapIso
    {C₁ : Type u} {D : Type u'} [Category.{v} C₁] [Preadditive C₁]
    [Category.{w} D] [Preadditive D]
    {F : C₁ ⥤ D} [F.Additive]
    {W X Y Z : C₁} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    [HasBinaryBiproduct X Y] [HasBinaryBiproduct (F.obj X) (F.obj Y)]
    (sq : CommSq f g h i) :
    sq.shortComplex.map F ≅ (F.map_commSq sq).shortComplex := by
  letI : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBiproducts F
  exact ShortComplex.isoMk (Iso.refl _) (F.mapBiprod X Y) (Iso.refl _)
    (by
      dsimp only [ShortComplex.map, CommSq.shortComplex, Functor.map_commSq]
      simpa only [Iso.refl_hom, Category.id_comp, Functor.map_neg] using
        (biprod.map_lift_mapBiprod F X Y f (-g)).symm)
    (by
      dsimp only [ShortComplex.map, CommSq.shortComplex, Functor.map_commSq]
      simpa only [Iso.refl_hom, Category.comp_id] using
        (biprod.mapBiprod_hom_desc F X Y h i))

/-! The first and last components of `CommSq.shortComplexMapIso` are identities. -/

section ShortComplexMapIso

variable {C₁ : Type u} {D : Type u'} [Category.{v} C₁] [Preadditive C₁]
  [Category.{w} D] [Preadditive D] {F : C₁ ⥤ D} [F.Additive]
  {W X Y Z : C₁} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
  [HasBinaryBiproduct X Y] [HasBinaryBiproduct (F.obj X) (F.obj Y)] (sq : CommSq f g h i)

@[simp]
lemma shortComplexMapIso_hom_τ₁ : (sq.shortComplexMapIso (F := F)).hom.τ₁ = 𝟙 _ :=
  (rfl)

@[simp]
lemma shortComplexMapIso_hom_τ₃ : (sq.shortComplexMapIso (F := F)).hom.τ₃ = 𝟙 _ :=
  (rfl)

@[simp]
lemma shortComplexMapIso_inv_τ₁ : (sq.shortComplexMapIso (F := F)).inv.τ₁ = 𝟙 _ :=
  (rfl)

@[simp]
lemma shortComplexMapIso_inv_τ₃ : (sq.shortComplexMapIso (F := F)).inv.τ₃ = 𝟙 _ :=
  (rfl)

end ShortComplexMapIso

end CategoryTheory.CommSq

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v w w' u u'

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A binary biproduct map factors by changing its first and second summands in succession. -/
theorem biprod_map_factor {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ X₂]
    [HasBinaryBiproduct Y₁ Y₂] :
    biprod.map f g = biprod.map f (𝟙 X₂) ≫ biprod.map (𝟙 Y₁) g := by
  ext <;> simp

/-- The square formed by a morphism and the corresponding biproduct inclusions is a pushout. -/
theorem isPushout_biprod_inl_map {X Y : C} (f : X ⟶ Y) (Z : C)
    [HasBinaryBiproduct X Z] [HasBinaryBiproduct Y Z] :
    IsPushout (biprod.inl : X ⟶ X ⊞ Z) f (biprod.map f (𝟙 Z))
      (biprod.inl : Y ⟶ Y ⊞ Z) :=
  (IsPushout.of_coprod_inl_with_id f Z).of_iso
    (Iso.refl X) (biprod.isoCoprod X Z).symm
    (Iso.refl Y) (biprod.isoCoprod Y Z).symm
    (by simp) (by simp) (by ext <;> simp) (by simp)

/-- The square formed by a morphism and the corresponding biproduct projections is a pullback. -/
theorem isPullback_biprod_map_fst {X Y : C} (f : X ⟶ Y) (Z : C)
    [HasBinaryBiproduct X Z] [HasBinaryBiproduct Y Z] :
    IsPullback (biprod.fst : X ⊞ Z ⟶ X) (biprod.map f (𝟙 Z)) f
      (biprod.fst : Y ⊞ Z ⟶ Y) :=
  (IsPullback.of_prod_fst_with_id f Z).of_iso
    (biprod.isoProd X Z).symm (Iso.refl X)
    (biprod.isoProd Y Z).symm (Iso.refl Y)
    (by simp) (by ext <;> simp) (by simp) (by simp)

/-- An empty family has a biproduct as soon as there is a zero object `X`, which is then the point
of a bilimit bicone. -/
theorem hasBiproduct_of_isEmpty {J : Type w} [IsEmpty J] {X : C} (hX : IsZero X) (f : J → C) :
    HasBiproduct f :=
  HasBiproduct.mk
    { bicone :=
        { pt := X
          π := isEmptyElim
          ι := isEmptyElim
          ι_π := isEmptyElim }
      isBilimit :=
        { isLimit := Fan.IsLimit.mk _ (fun _ ↦ 0) (fun _ ↦ isEmptyElim)
            fun _ _ _ ↦ hX.eq_of_tgt _ _
          isColimit := Cofan.IsColimit.mk _ (fun _ ↦ 0) (fun _ ↦ isEmptyElim)
            fun _ _ _ ↦ hX.eq_of_src _ _ } }

/-- A category with zero morphisms, a zero object and binary biproducts has finite biproducts.
Like Mathlib's `CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts`, this is a theorem
rather than an instance, so that a concrete category may keep finite biproducts with better
definitional properties. -/
theorem hasFiniteBiproducts_of_hasBinaryBiproducts [HasZeroObject C] [HasBinaryBiproducts C] :
    HasFiniteBiproducts C where
  out n := by
    classical
    refine Fintype.induction_empty_option
      (P := fun J _ => HasBiproductsOfShape J C) ?_ ?_ ?_ (Fin n)
    · intro α β _ e hα
      let : Fintype α := Fintype.ofEquiv β e.symm
      let : HasBiproductsOfShape α C := hα
      exact hasBiproductsOfShape_of_equiv C e.symm
    · exact ⟨hasBiproduct_of_isEmpty (isZero_zero C)⟩
    · intro α _ hα
      let : HasBiproductsOfShape α C := hα
      refine ⟨fun f => HasBiproduct.mk ?_⟩
      let b : Bicone f :=
        { pt := f none ⊞ ⨁ fun j => f (some j)
          π := fun j => match j with
            | none => biprod.fst
            | some j => biprod.snd ≫ biproduct.π _ j
          ι := fun j => match j with
            | none => biprod.inl
            | some j => biproduct.ι (fun j => f (some j)) j ≫ biprod.inr
          ι_π := by
            rintro (_ | j) (_ | k) <;> simp [biproduct.ι_π] }
      refine ⟨b, ⟨Fan.IsLimit.mk _ (fun s =>
        biprod.lift (s.proj none) (biproduct.lift fun j => s.proj (some j))) ?_ ?_,
        Cofan.IsColimit.mk _ (fun s =>
        biprod.desc (s.inj none) (biproduct.desc fun j => s.inj (some j))) ?_ ?_⟩⟩
      · rintro s (_ | j) <;> simp [b]
      · intro s m hm
        apply biprod.hom_ext
        · simpa [b] using hm none
        · apply biproduct.hom_ext
          intro j
          simpa [b] using hm (some j)
      · rintro s (_ | j) <;> simp [b]
      · intro s m hm
        apply biprod.hom_ext'
        · simpa [b] using hm none
        · apply biproduct.hom_ext'
          intro j
          simpa [b] using hm (some j)

/-- If two families have biproducts and the biproduct of these two biproducts exists, then the
family indexed by the sum of the index types has a biproduct. -/
theorem hasBiproduct_sum_elim {J : Type w} {K : Type w'} (f : J → C) (g : K → C)
    [HasBiproduct f] [HasBiproduct g] [HasBinaryBiproduct (⨁ f) (⨁ g)] :
    HasBiproduct (Sum.elim f g) := by
  -- Unfold the partially applied family, so that `Sum.elim f g (.inl i)` reduces to `f i` at
  -- reducible transparency; otherwise `simp` cannot apply the biproduct lemmas for `f` and `g`.
  dsimp +unfoldPartialApp only [Sum.elim]
  classical
  -- The bicone's cone and cocone are Mathlib's combined fan and cofan of the two biproducts
  -- and their binary biproduct, so Mathlib's limit and colimit proofs for these apply directly.
  exact HasBiproduct.mk
    { bicone :=
        { pt := (⨁ f) ⊞ (⨁ g)
          π := Fan.combPairHoms (biproduct.bicone f).toCone (biproduct.bicone g).toCone
            (BinaryBiproduct.bicone (⨁ f) (⨁ g)).toCone
          ι := Cofan.combPairHoms (biproduct.bicone f).toCocone (biproduct.bicone g).toCocone
            (BinaryBiproduct.bicone (⨁ f) (⨁ g)).toCocone
          ι_π := by rintro (i | i) (j | j) <;> simp [biproduct.ι_π] }
      isBilimit :=
        { isLimit := Fan.combPairIsLimit (biproduct.isLimit f) (biproduct.isLimit g)
            (BinaryBiproduct.isLimit (⨁ f) (⨁ g))
          isColimit := Cofan.combPairIsColimit (biproduct.isColimit f) (biproduct.isColimit g)
            (BinaryBiproduct.isColimit (⨁ f) (⨁ g)) } }

/-- A biproduct indexed by a sum type is the binary biproduct of the two indexed parts. -/
noncomputable def biproductSumIso {J : Type w} {K : Type w'} (f : J → C) (g : K → C)
    [HasBiproduct f] [HasBiproduct g] [hs : HasBiproduct (Sum.elim f g)]
    [HasBinaryBiproduct (⨁ f) (⨁ g)] : (⨁ Sum.elim f g) ≅ (⨁ f) ⊞ (⨁ g) where
  hom := biprod.lift (biproduct.lift (f := f) fun j ↦ biproduct.π _ (Sum.inl j))
    (biproduct.lift (f := g) fun k ↦ biproduct.π _ (Sum.inr k))
  inv := biproduct.lift (f := Sum.elim f g) fun i ↦ match i with
    | Sum.inl j => biprod.fst ≫ biproduct.π f j
    | Sum.inr k => biprod.snd ≫ biproduct.π g k
  hom_inv_id := by
    -- Normalize the partially applied family, including its instance, so projection lemmas match.
    dsimp +unfoldPartialApp only [Sum.elim] at hs ⊢
    apply biproduct.hom_ext
    rintro (j | k) <;> simp
  inv_hom_id := by
    dsimp +unfoldPartialApp only [Sum.elim] at hs ⊢
    apply biprod.hom_ext
    · apply biproduct.hom_ext
      intro j
      simp
    · apply biproduct.hom_ext
      intro k
      simp

/-- The forward sum-indexed comparison is assembled from the indexed projections. -/
theorem biproductSumIso_hom {J : Type w} {K : Type w'} (f : J → C) (g : K → C)
    [HasBiproduct f] [HasBiproduct g] [HasBiproduct (Sum.elim f g)]
    [HasBinaryBiproduct (⨁ f) (⨁ g)] :
    (biproductSumIso f g).hom =
      biprod.lift (biproduct.lift (f := f) fun j ↦ biproduct.π _ (Sum.inl j))
        (biproduct.lift (f := g) fun k ↦ biproduct.π _ (Sum.inr k)) := (rfl)

/-- The inverse sum-indexed comparison is assembled from the projections of each indexed part. -/
theorem biproductSumIso_inv {J : Type w} {K : Type w'} (f : J → C) (g : K → C)
    [HasBiproduct f] [HasBiproduct g] [HasBiproduct (Sum.elim f g)]
    [HasBinaryBiproduct (⨁ f) (⨁ g)] :
    (biproductSumIso f g).inv =
      biproduct.lift (f := Sum.elim f g) (fun i ↦ match i with
        | Sum.inl j => biprod.fst ≫ biproduct.π f j
        | Sum.inr k => biprod.snd ≫ biproduct.π g k) := (rfl)

/-- The sum-indexed comparison preserves the projections onto the first indexed part. -/
@[reassoc (attr := simp)]
theorem biproductSumIso_hom_fst_π {J : Type w} {K : Type w'} (f : J → C) (g : K → C)
    [HasBiproduct f] [HasBiproduct g] [hs : HasBiproduct (Sum.elim f g)]
    [HasBinaryBiproduct (⨁ f) (⨁ g)] (j : J) :
    (biproductSumIso f g).hom ≫ biprod.fst ≫ biproduct.π f j =
      biproduct.π (Sum.elim f g) (Sum.inl j) := by
  rw [biproductSumIso_hom]
  dsimp +unfoldPartialApp only [Sum.elim] at hs ⊢
  simp

/-- The sum-indexed comparison preserves the projections onto the second indexed part. -/
@[reassoc (attr := simp)]
theorem biproductSumIso_hom_snd_π {J : Type w} {K : Type w'} (f : J → C) (g : K → C)
    [HasBiproduct f] [HasBiproduct g] [hs : HasBiproduct (Sum.elim f g)]
    [HasBinaryBiproduct (⨁ f) (⨁ g)] (k : K) :
    (biproductSumIso f g).hom ≫ biprod.snd ≫ biproduct.π g k =
      biproduct.π (Sum.elim f g) (Sum.inr k) := by
  rw [biproductSumIso_hom]
  dsimp +unfoldPartialApp only [Sum.elim] at hs ⊢
  simp

/-- The inverse sum-indexed comparison preserves inclusions from the first indexed part. -/
@[reassoc (attr := simp)]
theorem biproduct_ι_biprod_inl_biproductSumIso_inv {J : Type w} {K : Type w'}
    (f : J → C) (g : K → C)
    [HasBiproduct f] [HasBiproduct g] [hs : HasBiproduct (Sum.elim f g)]
    [HasBinaryBiproduct (⨁ f) (⨁ g)] (j : J) :
    biproduct.ι f j ≫ biprod.inl ≫ (biproductSumIso f g).inv =
      biproduct.ι (Sum.elim f g) (Sum.inl j) := by
  classical
  rw [biproductSumIso_inv]
  dsimp +unfoldPartialApp only [Sum.elim] at hs ⊢
  apply biproduct.hom_ext
  rintro (k | k) <;> simp [biproduct.ι_π]

/-- The inverse sum-indexed comparison preserves inclusions from the second indexed part. -/
@[reassoc (attr := simp)]
theorem biproduct_ι_biprod_inr_biproductSumIso_inv {J : Type w} {K : Type w'}
    (f : J → C) (g : K → C)
    [HasBiproduct f] [HasBiproduct g] [hs : HasBiproduct (Sum.elim f g)]
    [HasBinaryBiproduct (⨁ f) (⨁ g)] (k : K) :
    biproduct.ι g k ≫ biprod.inr ≫ (biproductSumIso f g).inv =
      biproduct.ι (Sum.elim f g) (Sum.inr k) := by
  classical
  rw [biproductSumIso_inv]
  dsimp +unfoldPartialApp only [Sum.elim] at hs ⊢
  apply biproduct.hom_ext
  rintro (j | j) <;> simp [biproduct.ι_π]

variable {J : Type w} (f : Option J → C) [HasBiproduct f]
  [HasBiproduct fun j => f (some j)] [HasBinaryBiproduct (f none) (⨁ fun j => f (some j))]

/-- A biproduct indexed by `Option J` is the binary biproduct of its `none` summand and the
biproduct of the remaining summands. -/
noncomputable def biproductOptionIso : ⨁ f ≅ f none ⊞ ⨁ fun j => f (some j) where
  hom := biprod.lift (biproduct.π f none) (biproduct.lift fun j => biproduct.π f (some j))
  inv := biproduct.lift fun j => match j with
    | none => biprod.fst
    | some j => biprod.snd ≫ biproduct.π _ j
  hom_inv_id := by
    apply biproduct.hom_ext
    rintro (_ | j) <;> simp
  inv_hom_id := by
    apply biprod.hom_ext
    · simp
    · apply biproduct.hom_ext
      intro j
      simp

@[simp]
theorem biproductOptionIso_hom_fst :
    (biproductOptionIso f).hom ≫ biprod.fst = biproduct.π f none := by
  simp [biproductOptionIso]

@[simp]
theorem biproductOptionIso_hom_snd_π (j : J) :
    (biproductOptionIso f).hom ≫ biprod.snd ≫ biproduct.π _ j = biproduct.π f (some j) := by
  simp [biproductOptionIso]

@[simp]
theorem biprod_inl_biproductOptionIso_inv :
    biprod.inl ≫ (biproductOptionIso f).inv = biproduct.ι f none := by
  classical
  apply biproduct.hom_ext
  rintro (_ | j) <;> simp [biproductOptionIso]

@[simp]
theorem biproduct_ι_biprod_inr_biproductOptionIso_inv (j : J) :
    biproduct.ι (fun j => f (some j)) j ≫ biprod.inr ≫ (biproductOptionIso f).inv =
      biproduct.ι f (some j) := by
  classical
  apply biproduct.hom_ext
  rintro (_ | k) <;> simp [biproductOptionIso, biproduct.ι_π]

/-- Factoring `biproduct.desc φ` on an `Option`-indexed family through `biproductOptionIso` and an
isomorphism `(⨁ fun j ↦ f (some j)) ≅ W` of the remaining summands. -/
@[reassoc]
theorem biproductOptionIso_hom_comp_biprod_desc {W Y : C} [HasBinaryBiproduct (f none) W]
    (hsomeIso : (⨁ fun j ↦ f (some j)) ≅ W)
    (g₀ : f none ⟶ Y) (g₁ : W ⟶ Y) (φ : ∀ i, f i ⟶ Y) (h0 : g₀ = φ none)
    (hs : ∀ j, biproduct.ι (fun j ↦ f (some j)) j ≫ hsomeIso.hom ≫ g₁ = φ (some j)) :
    (biproductOptionIso f).hom ≫ (biprod.mapIso (Iso.refl (f none)) hsomeIso).hom ≫
      biprod.desc g₀ g₁ = biproduct.desc φ := by
  rw [← Iso.eq_inv_comp]
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.mapIso_hom, Iso.refl_hom, biprod.inl_map_assoc, Category.id_comp,
      biprod.inl_desc, ← Category.assoc, biprod_inl_biproductOptionIso_inv, biproduct.ι_desc, h0]
  · rw [biprod.mapIso_hom, biprod.inr_map_assoc, biprod.inr_desc]
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    rw [hs j, ← biproduct.ι_desc φ (some j), ← biproduct_ι_biprod_inr_biproductOptionIso_inv]
    simp only [Category.assoc]

/-- Factoring `biproduct.lift ψ` on an `Option`-indexed family through `biproductOptionIso.inv` and
an isomorphism `W ≅ ⨁ fun j ↦ f (some j)` of the remaining summands. -/
@[reassoc]
theorem biprod_lift_comp_biproductOptionIso_inv {X W : C} [HasBinaryBiproduct (f none) W]
    (hsomeIso : W ≅ ⨁ fun j ↦ f (some j))
    (p₀ : X ⟶ f none) (p₁ : X ⟶ W) (ψ : ∀ i, X ⟶ f i) (h0 : p₀ = ψ none)
    (hs : ∀ j, p₁ ≫ hsomeIso.hom ≫ biproduct.π (fun j ↦ f (some j)) j = ψ (some j)) :
    biprod.lift p₀ p₁ ≫ (biprod.mapIso (Iso.refl (f none)) hsomeIso).hom ≫
      (biproductOptionIso f).inv = biproduct.lift ψ := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  refine biprod.hom_ext _ _ ?_ (biproduct.hom_ext _ _ fun j ↦ ?_)
  · simp only [Category.assoc, biprod.mapIso_hom, Iso.refl_hom, biprod.map_fst, Category.comp_id,
      biprod.lift_fst, biproductOptionIso_hom_fst, biproduct.lift_π, h0]
  · simp only [Category.assoc, biprod.mapIso_hom, biprod.map_snd_assoc, biprod.lift_snd_assoc, hs j]
    rw [← biproduct.lift_π ψ (some j), biproductOptionIso_hom_snd_π]

end TauCeti

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v w u

section IsEmpty

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A biproduct over an empty index type is zero. -/
theorem isZero_biproduct_of_isEmpty {J : Type w} [IsEmpty J] (f : J → C) [HasBiproduct f] :
    IsZero (⨁ f) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun j ↦ isEmptyElim j)

end IsEmpty

section OfIso

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A family pointwise isomorphic to a family with a biproduct has a biproduct: the bilimit
bicone transports along the isomorphisms of the summands. -/
theorem hasBiproduct_of_iso {J : Type w} {f g : J → C} [HasBiproduct f] (e : ∀ j, f j ≅ g j) :
    HasBiproduct g := by
  classical
  let d : Discrete.functor f ≅ Discrete.functor g := Discrete.natIso fun j ↦ e j.as
  let b : Bicone g :=
    { pt := ⨁ f
      π := fun j ↦ biproduct.π f j ≫ (e j).hom
      ι := fun j ↦ (e j).inv ≫ biproduct.ι f j
      ι_π := fun i j ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, biproduct.ι_π_ne_assoc f hij] }
  exact HasBiproduct.mk ⟨b,
    ⟨IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv d _).symm (biproduct.isLimit f))
        (Cone.ext (Iso.refl _) (fun _ ↦ by simp [b, d])),
      IsColimit.ofIsoColimit ((IsColimit.precomposeInvEquiv d _).symm (biproduct.isColimit f))
        (Cocone.ext (Iso.refl _) (fun _ ↦ by simp [b, d]))⟩⟩

/-- A functor preserving zero morphisms and both the product and the coproduct of a family preserves
its biproduct. In preadditive categories, for a finite family, either half suffices
(`CategoryTheory.Limits.preservesBiproduct_of_preservesProduct`). -/
theorem preservesBiproduct_of_preservesProduct_of_preservesCoproduct {D : Type u'}
    [Category.{v'} D] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {J : Type w}
    {f : J → C} [PreservesLimit (Discrete.functor f) F]
    [PreservesColimit (Discrete.functor f) F] : PreservesBiproduct f F where
  preserves hb :=
    ⟨{ isLimit := isLimitFanMkObjOfIsLimit F f _ hb.isLimit
       isColimit := isColimitCofanMkObjOfIsColimit F f _ hb.isColimit }⟩

end OfIso

section Total

/-- An isomorphism with a finite biproduct decomposes the identity as the sum of the composites
through the summands. -/
theorem sum_comp_eq_id_of_iso_biproduct {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {f : J → C} [HasBiproduct f] {X : C} (e : X ≅ ⨁ f) :
    ∑ j, (e.hom ≫ biproduct.π f j) ≫ biproduct.ι f j ≫ e.inv = 𝟙 X :=
  calc ∑ j, (e.hom ≫ biproduct.π f j) ≫ biproduct.ι f j ≫ e.inv
      = e.hom ≫ (∑ j, biproduct.π f j ≫ biproduct.ι f j) ≫ e.inv := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = 𝟙 X := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]

end Total

section Sum

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteBiproducts C]

/-- A function on objects which is invariant under isomorphism, vanishes on zero objects and is
additive on binary biproducts is additive on finite biproducts. -/
theorem apply_biproduct_eq_sum {M : Type*} [AddCommMonoid M] (φ : C → M)
    (map_iso : ∀ ⦃X Y : C⦄, (X ≅ Y) → φ X = φ Y) (map_zero : ∀ ⦃X : C⦄, IsZero X → φ X = 0)
    (map_biprod : ∀ (X Y : C) [HasBinaryBiproduct X Y], φ (X ⊞ Y) = φ X + φ Y) {J : Type w}
    [Fintype J] (f : J → C) :
    φ (⨁ f) = ∑ j, φ (f j) := by
  classical
  have := hasBinaryBiproducts_of_finite_biproducts C
  refine Fintype.induction_empty_option
    (P := fun J _ ↦ ∀ f : J → C, φ (⨁ f) = ∑ j, φ (f j)) ?_ ?_ ?_ J f
  · intro α β _ e ih f
    let : Fintype α := .ofEquiv β e.symm
    rw [← map_iso (biproduct.whiskerEquiv (f := f ∘ e) (g := f) e fun _ ↦ Iso.refl _), ih]
    exact e.sum_comp fun b ↦ φ (f b)
  · intro f
    simp [map_zero (isZero_biproduct_of_isEmpty f)]
  · intro α _ ih f
    rw [map_iso (biproductOptionIso f), map_biprod, ih, Fintype.sum_option]

end Sum

section SubtypeNe

variable {C : Type u} [Category.{v} C] {J : Type w} (f : J → C) (j : J)

section Additive

variable [Preadditive C] [HasBiproduct f] [HasBiproduct (Subtype.restrict (· ≠ j) f)]

/-- The decomposition `⨁ f = f j ⊕ ⨁_{j' ≠ j} f j'` of the identity: the projection onto the
summand `f j` followed by its inclusion, plus the projection onto the remaining summands followed
by their inclusion. -/
theorem biproduct_π_ι_add_toSubtype_fromSubtype :
    biproduct.π f j ≫ biproduct.ι f j +
      biproduct.toSubtype f (· ≠ j) ≫ biproduct.fromSubtype f (· ≠ j) = 𝟙 (⨁ f) := by
  classical
  rw [biproduct.toSubtype_fromSubtype]
  refine biproduct.hom_ext' _ _ fun a ↦ ?_
  by_cases ha : a = j
  · subst ha
    simp
  · simp [ha, biproduct.ι_π_ne_assoc _ ha]

end Additive

variable [HasZeroMorphisms C] [HasBiproduct f] [HasBiproduct (Subtype.restrict (· ≠ j) f)]
  [HasBinaryBiproduct (f j) (⨁ Subtype.restrict (· ≠ j) f)]

/-- A biproduct is the binary biproduct of one summand `f j` and the biproduct of the remaining
summands. -/
noncomputable def biproductSubtypeNeIso : ⨁ f ≅ f j ⊞ ⨁ Subtype.restrict (· ≠ j) f where
  hom := biprod.lift (biproduct.π f j) (biproduct.toSubtype f (· ≠ j))
  inv := biprod.desc (biproduct.ι f j) (biproduct.fromSubtype f (· ≠ j))
  hom_inv_id := by
    classical
    refine biproduct.hom_ext' _ _ fun a ↦ ?_
    by_cases ha : a = j
    · -- The summand `f j` goes to the first factor.
      subst ha
      have : biproduct.ι f a ≫ biprod.lift (biproduct.π f a) (biproduct.toSubtype f (· ≠ a)) =
          biprod.inl := by
        apply biprod.hom_ext <;> simp [biproduct.ι_toSubtype]
      simp [reassoc_of% this]
    · -- Any other summand goes to the second factor.
      have : biproduct.ι f a ≫ biprod.lift (biproduct.π f j) (biproduct.toSubtype f (· ≠ j)) =
          biproduct.ι (Subtype.restrict (· ≠ j) f) ⟨a, ha⟩ ≫ biprod.inr := by
        apply biprod.hom_ext <;> simp [biproduct.ι_toSubtype, biproduct.ι_π_ne _ ha, ha]
      simp [reassoc_of% this, biproduct.ι_fromSubtype]
  inv_hom_id := by
    classical
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp
    · ext k
      simp
    · ext k
      simp [biproduct.fromSubtype_π]
    · simp

@[simp]
theorem biproductSubtypeNeIso_hom :
    (biproductSubtypeNeIso f j).hom =
      biprod.lift (biproduct.π f j) (biproduct.toSubtype f (· ≠ j)) :=
  (rfl)

@[simp]
theorem biproductSubtypeNeIso_inv :
    (biproductSubtypeNeIso f j).inv =
      biprod.desc (biproduct.ι f j) (biproduct.fromSubtype f (· ≠ j)) :=
  (rfl)

end SubtypeNe

section SubtypeZero

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} (f : J → C) (p : J → Prop)
  [HasBiproduct f] [HasBiproduct (Subtype.restrict p f)]

/-- Restricting a biproduct to the summands satisfying a predicate `p` is an isomorphism whenever
all excluded summands are zero objects. -/
noncomputable def biproductSubtypeIsoOfIsZero (hzero : ∀ i, ¬ p i → IsZero (f i)) :
    (⨁ Subtype.restrict p f) ≅ ⨁ f where
  hom := biproduct.fromSubtype f p
  inv := biproduct.toSubtype f p
  hom_inv_id := biproduct.fromSubtype_toSubtype f p
  inv_hom_id := by
    classical
    rw [biproduct.toSubtype_fromSubtype]
    refine biproduct.hom_ext' _ _ fun i ↦ ?_
    rw [biproduct.ι_map, Category.comp_id]
    split_ifs with hi
    · exact Category.id_comp _
    · exact (hzero i hi).eq_of_src _ _

@[simp]
theorem biproductSubtypeIsoOfIsZero_hom (hzero : ∀ i, ¬ p i → IsZero (f i)) :
    (biproductSubtypeIsoOfIsZero f p hzero).hom = biproduct.fromSubtype f p :=
  (rfl)

@[simp]
theorem biproductSubtypeIsoOfIsZero_inv (hzero : ∀ i, ¬ p i → IsZero (f i)) :
    (biproductSubtypeIsoOfIsZero f p hzero).inv = biproduct.toSubtype f p :=
  (rfl)

end SubtypeZero

section Reindex

universe w'

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {K : Type w'}
  (e : J ≃ K) {M : K → C} [HasBiproduct M] [HasBiproduct fun a ↦ M (e a)]

/-- Reindexing the family of a biproduct descent along an equivalence preserves and reflects
being an isomorphism. -/
theorem isIso_biproductDesc_iff_of_equiv {Y : C} {φ : ∀ b, M b ⟶ Y} :
    IsIso (biproduct.desc fun a ↦ φ (e a)) ↔ IsIso (biproduct.desc φ) := by
  let wIso : (⨁ fun a ↦ M (e a)) ≅ ⨁ M := biproduct.whiskerEquiv e fun _ ↦ Iso.refl _
  have hfac : wIso.hom ≫ biproduct.desc φ = biproduct.desc fun a ↦ φ (e a) :=
    biproduct.hom_ext' _ _ fun a ↦ by simp [wIso]
  rw [← hfac]
  exact ⟨fun h ↦ IsIso.of_isIso_comp_left wIso.hom _, fun _ ↦ inferInstance⟩

/-- Reindexing the family of a biproduct lift along an equivalence preserves and reflects being an
isomorphism. -/
theorem isIso_biproductLift_iff_of_equiv {X : C} {ψ : ∀ b, X ⟶ M b} :
    IsIso (biproduct.lift fun a ↦ ψ (e a)) ↔ IsIso (biproduct.lift ψ) := by
  let wIso : (⨁ fun a ↦ M (e a)) ≅ ⨁ M := biproduct.whiskerEquiv e fun _ ↦ Iso.refl _
  have hfac : biproduct.lift ψ ≫ wIso.inv = biproduct.lift fun a ↦ ψ (e a) :=
    biproduct.hom_ext _ _ fun a ↦ by
      rw [Category.assoc, biproduct.whiskerEquiv_inv_eq_lift]
      simp
  rw [← hfac]
  exact ⟨fun h ↦ IsIso.of_isIso_comp_right _ wIso.inv, fun _ ↦ inferInstance⟩

end Reindex

section Comp

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {X X' : J → C}
  [HasBiproduct X] [HasBiproduct X'] {Y Y' : C}

/-- If `a' j ≫ t = u j ≫ a j` for isomorphisms `t` and `u j`, then the biproduct descent of the
`a' j` is an isomorphism exactly when that of the `a j` is. -/
theorem isIso_biproductDesc_iff_of_comp_eq {a : ∀ j, X j ⟶ Y} {a' : ∀ j, X' j ⟶ Y'}
    (u : ∀ j, X' j ⟶ X j) (t : Y' ⟶ Y) [IsIso t] [∀ j, IsIso (u j)]
    (hau : ∀ j, a' j ≫ t = u j ≫ a j) :
    IsIso (biproduct.desc a') ↔ IsIso (biproduct.desc a) := by
  have : IsIso (biproduct.map u) := (biproduct.mapIso fun j ↦ asIso (u j)).isIso_hom
  have hfac : biproduct.desc a' ≫ t = biproduct.map u ≫ biproduct.desc a :=
    biproduct.hom_ext' _ _ fun j ↦ by simp [hau]
  rw [← isIso_comp_right_iff _ t, hfac, isIso_comp_left_iff]

end Comp

end TauCeti

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{w'} D] [HasZeroMorphisms D]
  {E : Type*} [Category* E] [HasZeroMorphisms E]

/-- The forward map of the singleton biproduct isomorphism is its sole projection. -/
@[simp high]
theorem biproductUniqueIso_hom_eq_π {J : Type*} [Unique J] (A : J → C)
    [HasBiproduct A] : (biproductUniqueIso A).hom = biproduct.π A default := by
  apply biproduct.hom_ext'
  intro i
  obtain rfl : i = default := Subsingleton.elim _ _
  simp [biproductUniqueIso_hom, limitBiconeOfUnique]

/-- The inverse of the singleton biproduct isomorphism is the inclusion of its sole summand. -/
@[simp high]
theorem biproductUniqueIso_inv_eq_ι {J : Type*} [Unique J] (A : J → C)
    [HasBiproduct A] : (biproductUniqueIso A).inv = biproduct.ι A default := by
  apply (cancel_mono (biproductUniqueIso A).hom).1
  rw [Iso.inv_hom_id, biproductUniqueIso_hom_eq_π, biproduct.ι_π_self]

/-- A biproduct descent over an index type with exactly one term is an isomorphism exactly when its
sole component is. -/
theorem isIso_biproductDesc_iff_of_unique {J : Type*} [Unique J] {A : J → C} [HasBiproduct A]
    {Y : C} {φ : ∀ j, A j ⟶ Y} : IsIso (biproduct.desc φ) ↔ IsIso (φ default) := by
  rw [← biproduct.ι_desc φ default, ← biproductUniqueIso_inv_eq_ι]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ IsIso.of_isIso_comp_left (biproductUniqueIso A).inv _⟩

/-- A biproduct lift over an index type with exactly one term is an isomorphism exactly when its
sole component is. -/
theorem isIso_biproductLift_iff_of_unique {J : Type*} [Unique J] {A : J → C} [HasBiproduct A]
    {X : C} {ψ : ∀ j, X ⟶ A j} : IsIso (biproduct.lift ψ) ↔ IsIso (ψ default) := by
  rw [← biproduct.lift_π ψ default, ← biproductUniqueIso_hom_eq_π]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ IsIso.of_isIso_comp_right _ (biproductUniqueIso A).hom⟩

/-- The composite of functors preserving biproducts of shape `J` preserves them. -/
instance (priority := 100) preservesBiproductsOfShape_comp (J : Type w) (F : C ⥤ D)
    (G : D ⥤ E) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesBiproductsOfShape J F] [PreservesBiproductsOfShape J G] :
    PreservesBiproductsOfShape J (F ⋙ G) where
  preserves := { preserves := fun hb =>
    ⟨isBilimitOfPreserves G (isBilimitOfPreserves F hb)⟩ }

/-- A functor preserving zero morphisms, products and coproducts of shape `J` preserves
biproducts of that shape. -/
instance (priority := 100) preservesBiproductsOfShape_of_preservesLimits_and_colimits
    (J : Type w) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimitsOfShape (Discrete J) F] [PreservesColimitsOfShape (Discrete J) F] :
    PreservesBiproductsOfShape J F where
  preserves := fun {f} => { preserves := fun {b} hb => ⟨{
    isLimit := IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (Discrete.compNatIsoDiscrete _ _) _).symm
        (isLimitOfPreserves F hb.isLimit))
      (Cone.ext (Iso.refl (F.obj b.pt)) (by
        rintro ⟨j⟩
        -- Unfold `Cone.postcompose`, `Functor.mapCone`, `Bicone.toCone` and
        -- `Functor.mapBicone`, including their composite discrete endpoints.
        -- `Discrete.compNatIsoDiscrete` contributes identities. Projection rewrites alone
        -- leave these endpoint types opaque, so the identity laws need this conversion.
        change F.map (b.π j) ≫ 𝟙 (F.obj (f j)) = 𝟙 (F.obj b.pt) ≫ F.map (b.π j)
        simp))
    isColimit := IsColimit.ofIsoColimit
      ((IsColimit.precomposeInvEquiv (Discrete.compNatIsoDiscrete _ _) _).symm
        (isColimitOfPreserves F hb.isColimit))
      (Cocone.ext (Iso.refl (F.obj b.pt)) (by
        rintro ⟨j⟩
        -- Unfold `Cocone.precompose`, `Functor.mapCocone`, `Bicone.toCocone` and
        -- `Functor.mapBicone`, including their composite discrete endpoints.
        -- `Discrete.compNatIsoDiscrete` contributes identities. Projection rewrites alone
        -- leave these endpoint types opaque, so the identity laws need this conversion.
        change (𝟙 (F.obj (f j)) ≫ F.map (b.ι j)) ≫ 𝟙 (F.obj b.pt) = F.map (b.ι j)
        simp)) }⟩ }

/-- The point of a bilimit bicone is zero if and only if every summand is zero: each summand is a
retract of the point, and the point is a limit of the summands. -/
theorem Bicone.IsBilimit.isZero_pt_iff {J : Type w} {f : J → C} {b : Bicone f}
    (hb : b.IsBilimit) : IsZero b.pt ↔ ∀ j, IsZero (f j) :=
  ⟨fun h j ↦ (IsZero.iff_id_eq_zero _).2 <| (bicone_ι_π_self b j).symm.trans <| by
      rw [h.eq_of_src (b.π j) 0, comp_zero],
    fun h ↦ (IsZero.iff_id_eq_zero _).2 <| hb.isLimit.hom_ext fun j ↦ (h j.as).eq_of_tgt _ _⟩

/-- If the endomorphisms of `P ⊞ P` commute, then `P` is zero. -/
theorem isZero_of_hasBinaryBiproduct_of_comp_comm {P : C} [HasBinaryBiproduct P P]
    (h : ∀ f g : P ⊞ P ⟶ P ⊞ P, f ≫ g = g ≫ f) : IsZero P := by
  -- Commuting `fst ≫ inr` with `snd ≫ inl` gives `fst ≫ inl = snd ≫ inr`; then compose with
  -- `inl` on the left and `fst` on the right.
  have h₁ := h (biprod.fst ≫ biprod.inr) (biprod.snd ≫ biprod.inl)
  simp only [Category.assoc, biprod.inr_snd_assoc, biprod.inl_fst_assoc] at h₁
  rw [IsZero.iff_id_eq_zero]
  simpa using congr(biprod.inl ≫ $h₁ ≫ biprod.fst)

end CategoryTheory.Limits

namespace CategoryTheory.Functor

open Limits

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [Preadditive C]
  [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- An additive functor which sends the second summand of a binary biproduct to a zero object
sends the first projection to an isomorphism, with inverse the image of the first inclusion. -/
theorem isIso_map_biprod_fst_of_isZero (X Y : C) [HasBinaryBiproduct X Y]
    (hY : IsZero (F.obj Y)) : IsIso (F.map (biprod.fst : X ⊞ Y ⟶ X)) := by
  refine ⟨F.map biprod.inl, ?_, ?_⟩
  · rw [← F.map_comp, eq_sub_of_add_eq biprod.total]
    simp [hY.eq_zero_of_tgt (F.map biprod.snd)]
  · rw [← F.map_comp, biprod.inl_fst, F.map_id]

/-- The comparison `F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y` for an additive functor `F`, with the sign
`-1` on the second component. It carries the image of `biprod.lift f (-g)` to
`biprod.lift (F.map f) (F.map g)`, the first map of a Mayer–Vietoris sequence. -/
noncomputable def mapBiprodNegIso (X Y : C) [HasBinaryBiproduct X Y]
    [HasBinaryBiproduct (F.obj X) (F.obj Y)] : F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (-F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (-F.map biprod.inr)
  hom_inv_id := by simp [← F.map_id, ← biprod.total]
  inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp]

@[simp]
theorem mapBiprodNegIso_hom (X Y : C) [HasBinaryBiproduct X Y]
    [HasBinaryBiproduct (F.obj X) (F.obj Y)] :
    (F.mapBiprodNegIso X Y).hom = biprod.lift (F.map biprod.fst) (-F.map biprod.snd) :=
  (rfl)

@[simp]
theorem mapBiprodNegIso_inv (X Y : C) [HasBinaryBiproduct X Y]
    [HasBinaryBiproduct (F.obj X) (F.obj Y)] :
    (F.mapBiprodNegIso X Y).inv = biprod.desc (F.map biprod.inl) (-F.map biprod.inr) :=
  (rfl)

/-- Commutative squares `a₁ ≫ F.map x = y ≫ a₂` and `a₁ ≫ F.map x' = y' ≫ a₃` combine into a
commutative square through the maps `biprod.lift x x'` and `biprod.lift y y'` into binary
biproducts, where `A₂ ⊞ A₃ ⟶ F.obj (B₂ ⊞ B₃)` is assembled from `a₂`, `a₃` and the images of the
inclusions. -/
theorem comp_map_biprod_lift {A₁ A₂ A₃ : D} {B₁ B₂ B₃ : C} [HasBinaryBiproduct A₂ A₃]
    [HasBinaryBiproduct B₂ B₃] {a₁ : A₁ ⟶ F.obj B₁} {a₂ : A₂ ⟶ F.obj B₂} {a₃ : A₃ ⟶ F.obj B₃}
    {x : B₁ ⟶ B₂} {x' : B₁ ⟶ B₃} {y : A₁ ⟶ A₂} {y' : A₁ ⟶ A₃}
    (h : a₁ ≫ F.map x = y ≫ a₂) (h' : a₁ ≫ F.map x' = y' ≫ a₃) :
    a₁ ≫ F.map (biprod.lift x x') =
      biprod.lift y y' ≫ biprod.desc (a₂ ≫ F.map biprod.inl) (a₃ ≫ F.map biprod.inr) := by
  rw [biprod.lift_desc, biprod.lift_eq]
  simp only [Functor.map_add, Functor.map_comp, Preadditive.comp_add, reassoc_of% h,
    reassoc_of% h']

section Comparison

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : C ⥤ D)

/-- The image of a map into a binary biproduct, followed by the biproduct comparison, is the map
into the biproduct of the images. -/
@[reassoc (attr := simp)]
theorem map_biprod_lift_comp_biprodComparison {W X Y : C} [HasBinaryBiproduct X Y]
    [HasBinaryBiproduct (F.obj X) (F.obj Y)] (f : W ⟶ X) (g : W ⟶ Y) :
    F.map (biprod.lift f g) ≫ biprodComparison F X Y = biprod.lift (F.map f) (F.map g) := by
  ext <;> simp [← F.map_comp]

/-- The biproduct comparison `F.obj (X ⊞ Y) ⟶ F.obj X ⊞ F.obj Y` is natural in `X` and `Y`. -/
@[reassoc]
theorem biprodComparison_natural {X Y X' Y' : C} [HasBinaryBiproduct X Y]
    [HasBinaryBiproduct X' Y'] [HasBinaryBiproduct (F.obj X) (F.obj Y)]
    [HasBinaryBiproduct (F.obj X') (F.obj Y')] (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (biprod.map f g) ≫ biprodComparison F X' Y' =
      biprodComparison F X Y ≫ biprod.map (F.map f) (F.map g) := by
  ext <;> simp only [Category.assoc, biprodComparison_fst, biprodComparison_snd, biprod.map_fst,
    biprod.map_snd, biprodComparison_fst_assoc, biprodComparison_snd_assoc, ← F.map_comp]

/-- Commutative squares `a₂ ≫ F.map z = w ≫ a₄` and `a₃ ≫ F.map z' = w' ≫ a₄` combine into a
commutative square through the maps `biprod.desc z z'` and `biprod.desc w w'` out of binary
biproducts, where `A₂ ⊞ A₃ ⟶ F.obj (B₂ ⊞ B₃)` is assembled from `a₂`, `a₃` and the images of the
inclusions. -/
theorem biprod_desc_comp_map {A₂ A₃ A₄ : D} {B₂ B₃ B₄ : C} [HasBinaryBiproduct A₂ A₃]
    [HasBinaryBiproduct B₂ B₃] {a₂ : A₂ ⟶ F.obj B₂} {a₃ : A₃ ⟶ F.obj B₃} {a₄ : A₄ ⟶ F.obj B₄}
    {z : B₂ ⟶ B₄} {z' : B₃ ⟶ B₄} {w : A₂ ⟶ A₄} {w' : A₃ ⟶ A₄}
    (h : a₂ ≫ F.map z = w ≫ a₄) (h' : a₃ ≫ F.map z' = w' ≫ a₄) :
    biprod.desc (a₂ ≫ F.map biprod.inl) (a₃ ≫ F.map biprod.inr) ≫ F.map (biprod.desc z z') =
      biprod.desc w w' ≫ a₄ := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, Category.assoc, ← F.map_comp,
      biprod.inl_desc, h]
  · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, Category.assoc, ← F.map_comp,
      biprod.inr_desc, h']

section PreservesZeroMorphisms

variable [F.PreservesZeroMorphisms] (X Y : C) [HasBinaryBiproduct X Y]
  [HasBinaryBiproduct (F.obj X) (F.obj Y)]

/-- `F` of the first inclusion, followed by the comparison `F(X ⊞ Y) ⟶ F(X) ⊞ F(Y)`, is the first
inclusion. -/
@[reassoc (attr := simp)]
theorem map_biprod_inl_comp_biprod_lift_map :
    F.map (biprod.inl : X ⟶ X ⊞ Y) ≫ biprod.lift (F.map biprod.fst) (F.map biprod.snd) =
      biprod.inl := by
  ext <;> simp [← F.map_comp]

/-- `F` of the second inclusion, followed by the comparison `F(X ⊞ Y) ⟶ F(X) ⊞ F(Y)`, is the second
inclusion. -/
@[reassoc (attr := simp)]
theorem map_biprod_inr_comp_biprod_lift_map :
    F.map (biprod.inr : Y ⟶ X ⊞ Y) ≫ biprod.lift (F.map biprod.fst) (F.map biprod.snd) =
      biprod.inr := by
  ext <;> simp [← F.map_comp]

/-- The comparison `F(X) ⊞ F(Y) ⟶ F(X ⊞ Y)`, followed by `F` of the first projection, is the first
projection. -/
@[reassoc (attr := simp)]
theorem biprod_desc_map_comp_map_biprod_fst :
    biprod.desc (F.map (biprod.inl : X ⟶ X ⊞ Y)) (F.map biprod.inr) ≫ F.map biprod.fst =
      biprod.fst := by
  ext <;> simp [← F.map_comp]

/-- The comparison `F(X) ⊞ F(Y) ⟶ F(X ⊞ Y)`, followed by `F` of the second projection, is the
second projection. -/
@[reassoc (attr := simp)]
theorem biprod_desc_map_comp_map_biprod_snd :
    biprod.desc (F.map (biprod.inl : X ⟶ X ⊞ Y)) (F.map biprod.inr) ≫ F.map biprod.snd =
      biprod.snd := by
  ext <;> simp [← F.map_comp]

end PreservesZeroMorphisms

end Comparison

section MapBiprod

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (X Y : C) [HasBinaryBiproduct X Y]
  [PreservesBinaryBiproduct X Y F]

/-- The inverse of the comparison `F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y`, followed by the image of the
first projection, is the first projection. -/
@[reassoc]
theorem mapBiprod_inv_map_fst : (F.mapBiprod X Y).inv ≫ F.map biprod.fst = biprod.fst := by
  rw [Iso.inv_comp_eq, mapBiprod_hom, biprod.lift_fst]

/-- The inverse of the comparison `F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y`, followed by the image of the
second projection, is the second projection. -/
@[reassoc]
theorem mapBiprod_inv_map_snd : (F.mapBiprod X Y).inv ≫ F.map biprod.snd = biprod.snd := by
  rw [Iso.inv_comp_eq, mapBiprod_hom, biprod.lift_snd]

variable {F X Y} in
/-- For a functor preserving the biproduct `X ⊞ Y`, two morphisms into `F.obj (X ⊞ Y)` agree if
their composites with the images of both projections agree. -/
theorem map_biprod_hom_ext {Z : D} {f g : Z ⟶ F.obj (X ⊞ Y)}
    (h₁ : f ≫ F.map biprod.fst = g ≫ F.map biprod.fst)
    (h₂ : f ≫ F.map biprod.snd = g ≫ F.map biprod.snd) : f = g := by
  rw [← cancel_mono (F.mapBiprod X Y).hom]
  ext
  · simpa only [Category.assoc, mapBiprod_hom, biprod.lift_fst] using h₁
  · simpa only [Category.assoc, mapBiprod_hom, biprod.lift_snd] using h₂

end MapBiprod

section Unipotent

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [Preadditive D] [HasBinaryBiproducts D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {X Y : C}
  [HasBinaryBiproduct X Y] [PreservesBinaryBiproduct X Y F]

/-- Under `F(X ⊞ Y) ≅ F(X) ⊞ F(Y)`, an automorphism of `F(X ⊞ Y)` fixing `F` of the first
inclusion and inducing the identity along `F` of the second projection is the unipotent
automorphism given by its off-diagonal block `F(Y) ⟶ F(X)`. -/
theorem mapBiprod_symm_trans_trans_eq_unipotentLower (u : F.obj (X ⊞ Y) ≅ F.obj (X ⊞ Y))
    (h₁ : F.map biprod.inl ≫ u.hom = F.map biprod.inl)
    (h₂ : u.hom ≫ F.map biprod.snd = F.map biprod.snd) :
    (F.mapBiprod X Y).symm ≪≫ u ≪≫ F.mapBiprod X Y =
      Biprod.unipotentLower (F.map biprod.inr ≫ u.hom ≫ F.map biprod.fst) := by
  ext
  · simp [Biprod.ofComponents, reassoc_of% h₁]
  · simp [Biprod.ofComponents, reassoc_of% h₁]
  · simp [Biprod.ofComponents]
  · simp [Biprod.ofComponents, h₂, ← F.map_comp]

end Unipotent

section Op

open Opposite

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : Cᵒᵖ ⥤ D) (X Y : C) [HasBinaryBiproduct X Y]
  [F.PreservesZeroMorphisms] [PreservesBinaryBiproduct (op X) (op Y) F]

/-- For a functor `F` out of `Cᵒᵖ`, the inverse of the comparison
`F.obj (op (X ⊞ Y)) ≅ F.obj (op X) ⊞ F.obj (op Y)` through `biprod.opIso` is given by the images
of the opposites of the projections. -/
theorem mapIso_biprod_opIso_trans_mapBiprod_inv :
    (F.mapIso (biprod.opIso X Y) ≪≫ F.mapBiprod (op X) (op Y)).inv =
      biprod.desc (F.map (biprod.fst : X ⊞ Y ⟶ X).op) (F.map (biprod.snd : X ⊞ Y ⟶ Y).op) := by
  rw [Iso.trans_inv, Functor.mapIso_inv, Functor.mapBiprod_inv]
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_opIso_inv, biprod.inl_desc]
  · rw [biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_opIso_inv, biprod.inr_desc]

variable {X Y} in
/-- For a functor `F` out of `Cᵒᵖ` and maps `f : X ⟶ Z`, `g : Y ⟶ Z`, the lift of `F.map f.op`
and `F.map g.op` followed by the inverse of the comparison
`F.obj (op (X ⊞ Y)) ≅ F.obj (op X) ⊞ F.obj (op Y)` is the image of the opposite of
`biprod.desc f g`. -/
theorem biprod_lift_map_op_comp_mapIso_biprod_opIso_trans_mapBiprod_inv {Z : C} (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    biprod.lift (F.map f.op) (F.map g.op) ≫
        (F.mapIso (biprod.opIso X Y) ≪≫ F.mapBiprod (op X) (op Y)).inv =
      F.map (biprod.desc f g).op := by
  rw [Iso.comp_inv_eq]
  apply biprod.hom_ext <;>
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.mapBiprod_hom, Category.assoc,
      biprod.lift_fst, biprod.lift_snd, ← F.map_comp, biprod.opIso_hom_fst, biprod.opIso_hom_snd,
      ← op_comp, biprod.inl_desc, biprod.inr_desc]

end Op

end CategoryTheory.Functor

namespace CategoryTheory.Limits.CokernelCofork

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {c₁ : CokernelCofork f₁}
  {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {c₂ : CokernelCofork f₂}
  [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] [HasBinaryBiproduct c₁.pt c₂.pt]

variable (c₁ c₂) in
/-- Given cokernel coforks `c₁` and `c₂` for `f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂`, this is the
cokernel cofork for `biprod.map f₁ f₂ : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂` with point `c₁.pt ⊞ c₂.pt`. -/
noncomputable abbrev biprod : CokernelCofork (biprod.map f₁ f₂) :=
  CokernelCofork.ofπ (biprod.map c₁.π c₂.π) (by ext <;> simp)

/-- The biproduct of two colimit cokernel coforks is a colimit: `c₁.pt ⊞ c₂.pt` is the cokernel
of `biprod.map f₁ f₂`. -/
noncomputable def isColimitBiprod (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) :
    IsColimit (c₁.biprod c₂) :=
  IsColimit.ofπ _ _
    (fun k hk ↦ biprod.desc
      (Cofork.IsColimit.desc hc₁ (biprod.inl ≫ k) (by simpa using biprod.inl ≫= hk))
      (Cofork.IsColimit.desc hc₂ (biprod.inr ≫ k) (by simpa using biprod.inr ≫= hk)))
    (fun k hk ↦ by ext <;> simp)
    (fun k hk m hm ↦ by
      subst hm
      ext
      · exact Cofork.IsColimit.hom_ext hc₁ (by simp)
      · exact Cofork.IsColimit.hom_ext hc₂ (by simp))

end CategoryTheory.Limits.CokernelCofork

namespace CategoryTheory.Limits.Bicone

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {F : J → C}

/-- The comparison isomorphism between the points of two limit bicones of the same family
carries the inclusions of the first bicone to those of the second. -/
@[reassoc (attr := simp)]
theorem ι_comp_conePointUniqueUpToIso_hom {c d : Bicone F} (hc : IsLimit c.toCone)
    (hd : IsLimit d.toCone) (j : J) : c.ι j ≫ (hc.conePointUniqueUpToIso hd).hom = d.ι j :=
  hd.hom_ext fun ⟨k⟩ => by
    simpa [Bicone.ι_π] using c.ι j ≫= hc.conePointUniqueUpToIso_hom_comp hd ⟨k⟩

end CategoryTheory.Limits.Bicone
