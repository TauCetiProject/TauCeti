/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.CategoryOfOperators.SymmetricMonoidal
public import TauCeti.CategoryTheory.Monoidal.ListTensor.MorphismProperty

/-!
# Families of maps of a class in the category of operators

Let `C` be a symmetric monoidal category and `W` a class of its maps. The families
`(Y_i ⟶ Y'_i)` of maps of `W`, indexed by the elements of `⟨n⟩` other than the basepoint, are maps
over the identity of `⟨n⟩` in the category of operators `C^⊗`. They form the class
`W.categoryOfOperators` of maps of `C^⊗`, which is defined for every `W`.

The transport of a family of maps along a map `f : ⟨n⟩ ⟶ ⟨m⟩` of `Fin_*` is the family of its
ordered tensor products over the fibers of `f`. So the class is stable under transport when `W` is
monoidal, in the sense of Mathlib's `CategoryTheory.MorphismProperty.IsMonoidal`: `W` is then closed
under composition and tensor products, and contains the identities. For such `W`, inverting the
class in the nerve of `C^⊗`, fiber by fiber over the nerve of `Fin_*`, gives again a coCartesian
fibration over the nerve of `Fin_*`, and this is the localization of `C` at `W` as a symmetric
monoidal quasicategory. For an arbitrary `W` the tensor product need not descend to the
localization of `C` at `W`.

The class is not defined by the condition that the components `TauCeti.CategoryOfOperators.Hom.app`
are in `W`: the source of the component at `i` of a family is `Y_i ⊗ 𝟙_ C` and not `Y_i`, and `W`
need not respect isomorphisms.

## Main definitions

* `CategoryTheory.MorphismProperty.categoryOfOperators`: the class of the families of maps of `W`.

## Main results

* `CategoryTheory.MorphismProperty.categoryOfOperators_ι_map_iff`: a map of families is in the class
  exactly when all its members are in `W`.
* `CategoryTheory.MorphismProperty.exists_isStronglyCocartesian_categoryOfOperators`: for `W`
  monoidal, the class is stable under transport along the maps of `Fin_*`.

## References

* J. Lurie, *Higher Algebra*, Construction 2.0.0.1 and Proposition 4.1.7.4.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory TauCeti TauCeti.CategoryOfOperators

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (W : MorphismProperty C)

/-- The class of maps of the category of operators `C^⊗` given by the families of maps of `W`: the
maps `(ι C n).map φ`, for an object `n` of `Fin_*` and a family `φ` of maps of `W` indexed by the
elements of `n` other than the basepoint. -/
def categoryOfOperators : MorphismProperty (CategoryOfOperators.{w} C) :=
  ⨆ n : FinPointed.{w}, (MorphismProperty.pi fun _ : Fin n.len ↦ W).strictMap (ι C n)

/-- The class `W.categoryOfOperators` is the smallest one containing the families of maps
of `W`. -/
lemma categoryOfOperators_le_iff {P : MorphismProperty (CategoryOfOperators.{w} C)} :
    W.categoryOfOperators ≤ P ↔
      ∀ ⦃n : FinPointed.{w}⦄ ⦃Y Y' : Fin n.len → C⦄ (φ : Y ⟶ Y'), (∀ i, W (φ i)) →
        P ((ι C n).map φ) := by
  simp only [categoryOfOperators, iSup_le_iff, strictMap_le_iff_le_inverseImage]
  exact Iff.rfl

variable {W}

/-- A map of `C^⊗` is in `W.categoryOfOperators` exactly when it is a family of maps of `W`. -/
lemma categoryOfOperators_iff {X Y : CategoryOfOperators.{w} C} {g : X ⟶ Y} :
    W.categoryOfOperators g ↔ ∃ (n : FinPointed.{w}) (Z Z' : Fin n.len → C) (φ : Z ⟶ Z'),
      (∀ i, W (φ i)) ∧ Arrow.mk g = Arrow.mk ((ι C n).map φ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨n, ⟨hφ⟩⟩ := (iSup_iff _ _).1 h
    exact ⟨n, _, _, _, hφ, rfl⟩
  · rintro ⟨n, Z, Z', φ, hφ, h⟩
    exact (arrow_mk_mem_toSet_iff _ g).1
      (h ▸ (iSup_iff _ _).2 ⟨n, map_mem_strictMap _ _ _ hφ⟩)

/-- The maps of `W.categoryOfOperators` lie over identities of `Fin_*`. -/
lemma exists_isHomLift_of_categoryOfOperators {X Y : CategoryOfOperators.{w} C} {g : X ⟶ Y}
    (hg : W.categoryOfOperators g) :
    ∃ n : FinPointed.{w}, (toFinPointed C).IsHomLift (𝟙 n) g := by
  obtain ⟨n, ⟨hφ⟩⟩ := (iSup_iff _ _).1 hg
  exact ⟨n, isHomLift_iff.2 (ι_map_base _)⟩

/-- Between families over `n`, the maps of `W.categoryOfOperators` are the families of maps
of `W`. -/
@[simp]
lemma categoryOfOperators_ι_map_iff {n : FinPointed.{w}} {Y Y' : Fin n.len → C} {φ : Y ⟶ Y'} :
    W.categoryOfOperators ((ι C n).map φ) ↔ ∀ i, W (φ i) := by
  refine ⟨fun h ↦ ?_, fun h ↦ categoryOfOperators_iff.2 ⟨n, Y, Y', φ, h, rfl⟩⟩
  obtain ⟨m, Z, Z', ψ, hψ, h⟩ := categoryOfOperators_iff.1 h
  obtain ⟨rfl, hZ⟩ := CategoryOfOperators.mk.inj (congrArg Comma.left h)
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq (CategoryOfOperators.mk.inj (congrArg Comma.right h)).2
  obtain rfl := (ι C n).map_injective ((Arrow.mk_inj _ _).1 h)
  exact hψ

/-- The class `W.categoryOfOperators` is monotone in `W`. -/
@[gcongr]
lemma categoryOfOperators_mono {W W' : MorphismProperty C} (h : W ≤ W') :
    categoryOfOperators.{w} W ≤ categoryOfOperators.{w} W' :=
  W.categoryOfOperators_le_iff.2 fun _ _ _ _ hφ ↦
    categoryOfOperators_ι_map_iff.2 fun i ↦ h _ (hφ i)

/-- The identity of a family is the family of the identities of its members. -/
instance [W.ContainsIdentities] : (categoryOfOperators.{w} W).ContainsIdentities where
  id_mem X := by
    have h : W.categoryOfOperators ((ι C X.base).map (𝟙 X.obj)) :=
      categoryOfOperators_ι_map_iff.2 fun i ↦ W.id_mem (X.obj i)
    rwa [Functor.map_id] at h

/-- Composable maps of `W.categoryOfOperators` are families over the same object of `Fin_*`, and
they are composed member by member. -/
instance [W.IsStableUnderComposition] :
    (categoryOfOperators.{w} W).IsStableUnderComposition where
  comp_mem {X Y Z} f g hf hg := by
    obtain ⟨n, hn⟩ := exists_isHomLift_of_categoryOfOperators hf
    obtain ⟨m, hm⟩ := exists_isHomLift_of_categoryOfOperators hg
    obtain rfl : n = m := (IsHomLift.codomain_eq (toFinPointed C) (𝟙 n) f).symm.trans
      (IsHomLift.domain_eq (toFinPointed C) (𝟙 m) g)
    induction hn using isHomLift_id_induction with
    | ι_map φ =>
      obtain ⟨b, Z⟩ := Z
      obtain rfl : b = n := IsHomLift.codomain_eq (toFinPointed C) (𝟙 n) g
      obtain ⟨ψ, rfl⟩ := exists_ι_map_eq g (isHomLift_iff.1 hm)
      rw [← Functor.map_comp, categoryOfOperators_ι_map_iff]
      rw [categoryOfOperators_ι_map_iff] at hf hg
      exact fun i ↦ W.comp_mem _ _ (hf i) (hg i)

instance [W.IsMultiplicative] : (categoryOfOperators.{w} W).IsMultiplicative where

/-- For `W` the class of all maps, `W.categoryOfOperators` is the class of the maps of `C^⊗` over
identities of `Fin_*`. -/
lemma categoryOfOperators_top_iff {X Y : CategoryOfOperators.{w} C} {g : X ⟶ Y} :
    (⊤ : MorphismProperty C).categoryOfOperators g ↔
      ∃ n : FinPointed.{w}, (toFinPointed C).IsHomLift (𝟙 n) g := by
  refine ⟨exists_isHomLift_of_categoryOfOperators, ?_⟩
  rintro ⟨n, hg⟩
  induction hg using isHomLift_id_induction with
  | ι_map φ => exact categoryOfOperators_ι_map_iff.2 fun _ ↦ trivial

/-- For `W` the class of isomorphisms, `W.categoryOfOperators` is the class of the isomorphisms of
`C^⊗` over identities of `Fin_*`. -/
lemma categoryOfOperators_isomorphisms_iff {X Y : CategoryOfOperators.{w} C} {g : X ⟶ Y} :
    (isomorphisms C).categoryOfOperators g ↔
      IsIso g ∧ ∃ n : FinPointed.{w}, (toFinPointed C).IsHomLift (𝟙 n) g := by
  have key {n : FinPointed.{w}} (hg : (toFinPointed C).IsHomLift (𝟙 n) g) :
      (isomorphisms C).categoryOfOperators g ↔ IsIso g := by
    induction hg using isHomLift_id_induction with
    | ι_map φ =>
      rw [categoryOfOperators_ι_map_iff, isIso_iff_of_reflects_iso φ (ι C n), isIso_pi_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h, _, hn⟩ ↦ (key hn).2 h⟩
  obtain ⟨n, hn⟩ := exists_isHomLift_of_categoryOfOperators h
  exact ⟨(key hn).1 h, n, hn⟩

/-- **Families of maps of a monoidal class are stable under transport.** Let `W` be a monoidal class
of maps and `w : x ⟶ x'` a map of `W.categoryOfOperators` over the identity of `R`. Every map
`f : R ⟶ S` of `Fin_*` has strongly coCartesian lifts `φ : x ⟶ y` and `φ' : x' ⟶ y'` for which the
map `ψ : y ⟶ y'` over the identity of `S` with `φ ≫ ψ = w ≫ φ'` is again in
`W.categoryOfOperators`. -/
theorem exists_isStronglyCocartesian_categoryOfOperators [W.IsMonoidal] ⦃R S : FinPointed.{w}⦄
    ⦃x x' : CategoryOfOperators.{w} C⦄ (w : x ⟶ x') (hw : W.categoryOfOperators w)
    (hR : (toFinPointed C).IsHomLift (𝟙 R) w) (f : R ⟶ S) :
    ∃ (y y' : CategoryOfOperators.{w} C) (φ : x ⟶ y) (φ' : x' ⟶ y') (ψ : y ⟶ y'),
      (toFinPointed C).IsStronglyCocartesian f φ ∧ (toFinPointed C).IsStronglyCocartesian f φ' ∧
        (toFinPointed C).IsHomLift (𝟙 S) ψ ∧ φ ≫ ψ = w ≫ φ' ∧ W.categoryOfOperators ψ := by
  induction hR using isHomLift_id_induction with
  | @ι_map X X' φ =>
    rw [categoryOfOperators_ι_map_iff] at hw
    exact ⟨_, _, _, _, _, isStronglyCocartesian_toPushforward ((ι C _).obj X) f,
      isStronglyCocartesian_toPushforward ((ι C _).obj X') f, isHomLift_iff.2 (ι_map_base _),
      (toPushforward_naturality φ f).symm,
      categoryOfOperators_ι_map_iff.2 fun j ↦ W.listTensorMap_mem φ (f.fiber j) fun i _ ↦ hw i⟩

end CategoryTheory.MorphismProperty
