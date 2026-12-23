/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import TauCeti.CategoryTheory.CategoryOfOperators.SymmetricMonoidal

/-!
# Families of maps of a class in the category of operators

Let `C` be a symmetric monoidal category and `W` a class of its maps. The families
`(Y_i ⟶ Y'_i)` of maps of `W`, indexed by the elements of `⟨n⟩` other than the basepoint, are maps
over the identity of `⟨n⟩` in the category of operators `C^⊗`. They form the class
`W.categoryOfOperators` of maps of `C^⊗`. The localization of a symmetric monoidal category at `W`,
as a symmetric monoidal quasicategory, is obtained by inverting this class in the nerve of `C^⊗`,
fiber by fiber over the nerve of `Fin_*`.

This fiberwise localization is again coCartesian over the nerve of `Fin_*` when the class is stable
under the transport along each map `f : ⟨n⟩ ⟶ ⟨m⟩`. The transport of a family of maps along `f` is
the family of its ordered tensor products over the fibers of `f`, so the class is stable when `W`
is closed under tensor products, in the sense of Mathlib's
`CategoryTheory.MorphismProperty.IsMonoidal`.

The class is not defined by the condition that the components `TauCeti.CategoryOfOperators.Hom.app`
are in `W`: the source of the component at `i` of a family is `Y_i ⊗ 𝟙_ C` and not `Y_i`, and `W`
need not respect isomorphisms.

## Main definitions

* `CategoryTheory.MorphismProperty.categoryOfOperators`: the class of the families of maps of `W`.

## Main results

* `CategoryTheory.MorphismProperty.categoryOfOperators_ι_map_iff`: a map of families is in the class
  exactly when all its members are in `W`.
* `CategoryTheory.MorphismProperty.listTensorMap_mem`: an ordered tensor product of maps of `W` is
  in `W`, for `W` monoidal.
* `TauCeti.CategoryOfOperators.toPushforward_naturality`: the transport of a map of families along
  a map of `Fin_*` is given by the ordered tensor products over its fibers.
* `CategoryTheory.MorphismProperty.exists_isStronglyCocartesian_categoryOfOperators`: for `W`
  monoidal, the class is stable under transport along the maps of `Fin_*`.

## References

* J. Lurie, *Higher Algebra*, Construction 2.0.0.1 and Proposition 4.1.7.4.
-/

public section

universe w v u w'

open CategoryTheory MonoidalCategory TauCeti TauCeti.CategoryOfOperators

namespace TauCeti.CategoryOfOperators

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The coCartesian lifts of a map `f` of `Fin_*` are natural in the family: the transport of a map
of families `φ` along `f` has as member at `j` the ordered tensor product of the members of `φ` over
the fiber of `f` over `j`. -/
@[reassoc]
lemma toPushforward_naturality {n m : FinPointed.{w}} {Y Y' : Fin n.len → C} (φ : Y ⟶ Y')
    (f : n ⟶ m) :
    (ι C n).map φ ≫ ((ι C n).obj Y').toPushforward f =
      ((ι C n).obj Y).toPushforward f ≫
        (ι C m).map (X := fun j ↦ listTensor Y (f.fiber j))
          (Y := fun j ↦ listTensor Y' (f.fiber j)) fun j ↦ listTensorMap φ (f.fiber j) := by
  refine hom_ext (by simp) fun j ↦ ?_
  have h := comp_ofFamily_app (((ι C n).obj Y).toPushforward f)
    (Z' := fun j : Fin m.len ↦ listTensor Y' (f.fiber j))
    (fun j : Fin m.len ↦ listTensorMap φ (f.fiber j)) j
  dsimp only [ι, pushforward] at h ⊢
  rw [ofFamily_comp_app, h]
  simp

end TauCeti.CategoryOfOperators

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : MorphismProperty C)

/-- An ordered tensor product of maps of a monoidal class `W` is in `W`. -/
lemma listTensorMap_mem [W.IsMonoidal] {ι : Type w'} {X Y : ι → C} (f : ∀ i, X i ⟶ Y i)
    (l : List ι) (hf : ∀ i ∈ l, W (f i)) : W (listTensorMap f l) := by
  induction l with
  | nil => simpa using W.id_mem (𝟙_ C)
  | cons a l ih =>
    rw [listTensorMap_cons]
    exact W.tensorHom_mem _ _ (hf a (by simp)) (ih fun i hi ↦ hf i (by simp [hi]))

variable [SymmetricCategory C]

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
  refine ⟨fun h n _ _ φ hφ ↦ h _ ((iSup_iff _ _).2 ⟨n, map_mem_strictMap _ _ φ hφ⟩),
    fun h _ _ g hg ↦ ?_⟩
  obtain ⟨n, ⟨hφ⟩⟩ := (iSup_iff _ _).1 hg
  exact h _ hφ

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

/-- For `W` the class of all maps, `W.categoryOfOperators` is the class of the maps of `C^⊗` over
identities of `Fin_*`. -/
lemma categoryOfOperators_top_iff {X Y : CategoryOfOperators.{w} C} {g : X ⟶ Y} :
    (⊤ : MorphismProperty C).categoryOfOperators g ↔
      ∃ n : FinPointed.{w}, (toFinPointed C).IsHomLift (𝟙 n) g := by
  refine ⟨exists_isHomLift_of_categoryOfOperators, ?_⟩
  rintro ⟨n, hg⟩
  obtain ⟨b, X⟩ := X
  obtain ⟨b', Y⟩ := Y
  obtain rfl : b = n := IsHomLift.domain_eq (toFinPointed C) (𝟙 n) g
  obtain rfl : b' = b := IsHomLift.codomain_eq (toFinPointed C) (𝟙 b) g
  obtain ⟨φ, rfl⟩ := exists_ι_map_eq g (isHomLift_iff.1 hg)
  exact categoryOfOperators_ι_map_iff.2 fun _ ↦ trivial

/-- For `W` the class of isomorphisms, `W.categoryOfOperators` is the class of the isomorphisms of
`C^⊗` over identities of `Fin_*`. -/
lemma categoryOfOperators_isomorphisms_iff {X Y : CategoryOfOperators.{w} C} {g : X ⟶ Y} :
    (isomorphisms C).categoryOfOperators g ↔
      IsIso g ∧ ∃ n : FinPointed.{w}, (toFinPointed C).IsHomLift (𝟙 n) g := by
  refine ⟨fun hg ↦ ⟨?_, exists_isHomLift_of_categoryOfOperators hg⟩, ?_⟩
  · refine (isomorphisms C).categoryOfOperators_le_iff (P := isomorphisms _).2
      (fun n Y Y' φ hφ ↦ ?_) g hg
    have : IsIso φ := (isIso_pi_iff φ).2 hφ
    exact inferInstanceAs (IsIso ((ι C n).map φ))
  · rintro ⟨_, n, hg⟩
    obtain ⟨m, Z, Z', φ, -, h⟩ := categoryOfOperators_iff.1 (categoryOfOperators_top_iff.2 ⟨n, hg⟩)
    refine categoryOfOperators_iff.2 ⟨m, Z, Z', φ, ?_, h⟩
    have : IsIso ((ι C m).map φ) :=
      ((isomorphisms (CategoryOfOperators.{w} C)).arrow_mk_iso_iff (eqToIso h)).1 ‹IsIso g›
    have : (toFinPointed C).IsHomLift (𝟙 m) ((ι C m).map φ) := isHomLift_iff.2 (ι_map_base φ)
    obtain ⟨ψ, hψ⟩ := exists_ι_map_eq (inv ((ι C m).map φ))
      (isHomLift_iff.1 (inferInstanceAs ((toFinPointed C).IsHomLift (𝟙 m) (inv ((ι C m).map φ)))))
    exact (isIso_pi_iff φ).1 ⟨ψ, (ι C m).map_injective (by simp [hψ]),
      (ι C m).map_injective (by simp [hψ])⟩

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
  obtain ⟨b, X⟩ := x
  obtain ⟨b', X'⟩ := x'
  obtain rfl : b = R := IsHomLift.domain_eq (toFinPointed C) (𝟙 R) w
  obtain rfl : b' = b := IsHomLift.codomain_eq (toFinPointed C) (𝟙 b) w
  obtain ⟨φ, rfl⟩ := exists_ι_map_eq w (isHomLift_iff.1 hR)
  rw [categoryOfOperators_ι_map_iff] at hw
  exact ⟨_, _, _, _, _, isStronglyCocartesian_toPushforward ((ι C _).obj X) f,
    isStronglyCocartesian_toPushforward ((ι C _).obj X') f, isHomLift_iff.2 (ι_map_base _),
    (toPushforward_naturality φ f).symm,
    categoryOfOperators_ι_map_iff.2 fun j ↦ W.listTensorMap_mem φ (f.fiber j) fun i _ ↦ hw i⟩

end CategoryTheory.MorphismProperty
