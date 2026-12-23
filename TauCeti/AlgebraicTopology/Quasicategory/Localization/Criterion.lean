/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# A criterion for localizations on equivalence classes of maps

Let `f : X ⟶ Y` be a map of simplicial sets sending a set `W` of edges of `X` to isomorphisms of
`ho Y`. By definition `f` is a localization at `W` when precomposition with `f` is a categorical
equivalence from `Fun(Y, E)` to the full subquasicategory of `Fun(X, E)` on the maps inverting `W`,
for every quasicategory `E`. This file shows that it suffices to look at vertices: `f` is a
localization as soon as, for every quasicategory `E`, precomposition with `f` is a bijection from
the maps `Y ⟶ E` up to equivalence to the maps `X ⟶ E` inverting `W` up to equivalence
(`SSet.isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso`).

Two maps are equivalent when they are joined by an equivalence of the functor quasicategory, that is
when they are isomorphic in its homotopy category
(`SSet.HomotopyCategory.nonempty_iso_mk_iff`). The condition for all `E` includes the condition for
the functor quasicategories `Fun(B, E)`, whose maps from `Y` are the maps `B ⟶ Fun(Y, E)`: this is
how a statement on equivalence classes determines a functor quasicategory.

## Main results

* `SSet.HomotopyCategory.nonempty_iso_mk_ihomSwapEquiv_iff`: maps `B ⟶ Fun(A, E)` are equivalent
  exactly when the corresponding maps `A ⟶ Fun(B, E)` are.
* `SSet.isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso`: the criterion.

## References

* J. Lurie, *Kerodon*, Proposition 6.3.1.13 (tag 01MS).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

namespace HomotopyCategory

/-- Exchanging the exponent and the source preserves and reflects equivalence of maps: two maps
`B ⟶ Fun(A, E)` are equivalent exactly when the corresponding maps `A ⟶ Fun(B, E)` are. -/
lemma nonempty_iso_mk_ihomSwapEquiv_iff {A B E : SSet.{u}} (g g' : B ⟶ (ihom A).obj E) :
    Nonempty (mk ((ihomObj₀Equiv _ _).symm (ihomSwapEquiv A B E g)) ≅
      mk ((ihomObj₀Equiv _ _).symm (ihomSwapEquiv A B E g'))) ↔
    Nonempty (mk ((ihomObj₀Equiv _ _).symm g) ≅
      mk ((ihomObj₀Equiv _ _).symm g')) := by
  have key {A B : SSet.{u}} (g g' : B ⟶ (ihom A).obj E)
      (h : Nonempty (mk ((ihomObj₀Equiv _ _).symm g) ≅
        mk ((ihomObj₀Equiv _ _).symm g'))) :
      Nonempty (mk ((ihomObj₀Equiv _ _).symm (ihomSwapEquiv A B E g)) ≅
        mk ((ihomObj₀Equiv _ _).symm (ihomSwapEquiv A B E g'))) := by
    rw [← ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm, ← ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm]
    exact h.map (mapHomotopyCategory ((ihomCompIhomIso A B).hom.app E)).mapIso
  refine ⟨fun h ↦ ?_, key g g'⟩
  have := key _ _ h
  rwa [← ihomSwapEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

end HomotopyCategory

variable {X Y : SSet.{u}} {W : Set (X _⦋1⦌)} {f : X ⟶ Y}

/-- The maps inverting `W` form a full subquasicategory of `Fun(X, E)`. -/
private lemma functorsInverting_eq_fullEnhancedSubcategory (E : SSet.{u}) :
    functorsInverting W E = ((ihom X).obj E).fullEnhancedSubcategory fun v ↦
      ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence := by
  ext n x
  rw [mem_functorsInverting_obj_iff, mem_fullEnhancedSubcategory_obj_iff]

/-- The inclusion of a subcomplex that is a full subcategory reflects invertible `2`-morphisms. -/
private lemma nonempty_iso_of_comp_ι {C : SSet.{u}} [Quasicategory C] {I : C.Subcomplex}
    [Quasicategory (I : SSet)] {P : C _⦋0⦌ → Prop} (hI : I = C.fullEnhancedSubcategory P)
    {K : QCat.{u}} {u v : K ⟶ ⟨I, inferInstance⟩}
    (e : u ≫ ObjectProperty.homMk (Y := (⟨C, inferInstance⟩ : QCat.{u})) I.ι ≅
      v ≫ ObjectProperty.homMk I.ι) : Nonempty (u ≅ v) := by
  subst hI
  exact QCat.nonempty_iso_of_comp_fullEnhancedSubcategory_ι e

/-- For a quasicategory `E`, the inclusion of the maps inverting `W` into `Fun(X, E)` corresponds to
a map `X ⟶ Fun(I, E)`, where `I` is its source, that inverts `W`. -/
private lemma isEquivalence_map_ihomSwapEquiv_functorsInverting_ι (E : SSet.{u}) [Quasicategory E]
    (w : X _⦋1⦌) (hw : w ∈ W) :
    ((Edge.mk' w).map (ihomSwapEquiv X (functorsInverting W E : SSet) E
      (functorsInverting W E).ι)).IsEquivalence := by
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro b
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    ((mem_functorsInverting_obj_zero_iff W b.val).1 b.property w hw)
  have := congr($(ihomSwapEquiv_evalAt (functorsInverting W E).ι b).app _ w)
  simp only [NatTrans.comp_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply] at this
  exact this.symm

/-- A map `ψ` back from the maps inverting `W` to `Fun(Y, E)` is a quasi-inverse of precomposition
with `f` as soon as both composites are equivalent to the identities, where the composite on the
maps inverting `W` may be compared in `Fun(X, E)`. -/
private lemma isCategoricalEquivalence_precomp
    (hW : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f)))
    {E : SSet.{u}} [Quasicategory E] (ψ : (functorsInverting W E : SSet) ⟶ (ihom Y).obj E)
    (hu : Nonempty (HomotopyCategory.mk
        ((ihomObj₀Equiv _ _).symm (functorsInverting.precomp f hW E ≫ ψ)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (𝟙 ((ihom Y).obj E)))))
    (hc : Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (ψ ≫ (pre f).app E)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (functorsInverting W E).ι))) :
    QCat.IsCategoricalEquivalence (X := ⟨(ihom Y).obj E, inferInstance⟩)
      (Y := ⟨functorsInverting W E, inferInstance⟩)
      (ObjectProperty.homMk (functorsInverting.precomp f hW E)) := by
  obtain ⟨α, hα⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 hu
  obtain ⟨β, hβ⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 hc
  let A : QCat.{u} := ⟨(ihom Y).obj E, inferInstance⟩
  let B : QCat.{u} := ⟨functorsInverting W E, inferInstance⟩
  let Φ : A ⟶ B := ObjectProperty.homMk (functorsInverting.precomp f hW E)
  let Ψ : B ⟶ A := ObjectProperty.homMk ψ
  let ι : B ⟶ ⟨(ihom X).obj E, inferInstance⟩ := ObjectProperty.homMk (functorsInverting W E).ι
  -- The `1`-morphisms of the bicategory of quasicategories compose as maps of simplicial sets.
  have h₁ : ((Ψ ≫ Φ) ≫ ι).hom = ψ ≫ (pre f).app E :=
    (Category.assoc ψ _ (functorsInverting W E).ι).trans
      (congrArg (ψ ≫ ·) (functorsInverting.precomp_ι f hW E))
  have h₂ : (𝟙 B ≫ ι).hom = (functorsInverting W E).ι := Category.id_comp _
  obtain ⟨i⟩ := nonempty_iso_of_comp_ι
    (functorsInverting_eq_fullEnhancedSubcategory E) (u := Ψ ≫ Φ) (v := 𝟙 B)
    (QCat.nonempty_iso_of_isEquivalence (f := (Ψ ≫ Φ) ≫ ι) (g := 𝟙 B ≫ ι)
      (α := β.ofEq (by rw [h₁]) (by rw [h₂])) ((Edge.isEquivalence_ofEq_iff _ _).2 hβ)).some
  obtain ⟨γ, hγ⟩ := QCat.exists_isEquivalence_of_iso i
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp (f := Φ) Ψ (α := α) hα (β := γ) hγ

/-- **Localizations are detected on equivalence classes of maps** (Kerodon Proposition 6.3.1.13).
A map `f : X ⟶ Y` is a localization of `X` at `W` exactly when it sends `W` to isomorphisms of
`ho Y` and, for every quasicategory `E`,

* every map `X ⟶ E` sending `W` to equivalences is equivalent to `f ≫ h` for some `h : Y ⟶ E`;
* maps `h` and `h'` from `Y` to `E` are equivalent as soon as `f ≫ h` and `f ≫ h'` are.

Here maps to `E` are equivalent when they are isomorphic in the homotopy category of the functor
quasicategory. -/
theorem isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso :
    IsLocalization f W ↔
      (∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) ∧
      ∀ (E : SSet.{u}) [Quasicategory E],
        (∀ g : X ⟶ E, (∀ w ∈ W, ((Edge.mk' w).map g).IsEquivalence) → ∃ h : Y ⟶ E,
          Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (f ≫ h)) ≅
            HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))) ∧
        ∀ h h' : Y ⟶ E, Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (f ≫ h)) ≅
            HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (f ≫ h'))) →
          Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm h) ≅
            HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm h')) := by
  refine ⟨fun hf ↦ ⟨hf.isIso_homotopyCategoryHomMk_map, fun E _ ↦ ⟨fun g hg ↦ ?_, fun h h' ↦
    (hf.nonempty_iso_comp_iff h h').1⟩⟩, fun ⟨hW, H⟩ ↦ ⟨hW, fun E _ ↦ ?_⟩⟩
  · obtain ⟨h, e, he⟩ := hf.exists_factorization_up_to_equivalence g hg
    exact ⟨h, HomotopyCategory.nonempty_iso_mk_iff.2 ⟨e, he⟩⟩
  -- Factoring the inclusion `I ⟶ Fun(X, E)`, seen as a map `X ⟶ Fun(I, E)`, through `f` gives a
  -- map `ψ : I ⟶ Fun(Y, E)` whose composite with precomposition is equivalent to the inclusion.
  obtain ⟨k, hk⟩ := (H _).1 _ (isEquivalence_map_ihomSwapEquiv_functorsInverting_ι E)
  let ψ := (ihomSwapEquiv Y _ E).symm k
  have hψ : ihomSwapEquiv X _ E (ψ ≫ (pre f).app E) = f ≫ k := by
    rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply]
  rw [← hψ, HomotopyCategory.nonempty_iso_mk_ihomSwapEquiv_iff] at hk
  refine isCategoricalEquivalence_precomp hW ψ ?_ hk
  -- The other composite is compared with the identity after exchange, as maps `Y ⟶ Fun(A, E)`
  -- with `A` the functor quasicategory `Fun(Y, E)`; these are detected after composing with `f`.
  have hφ := functorsInverting.precomp_ι f hW E
  rw [← HomotopyCategory.nonempty_iso_mk_ihomSwapEquiv_iff]
  apply (H _).2
  rw [← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp_pre_app,
    HomotopyCategory.nonempty_iso_mk_ihomSwapEquiv_iff, Category.id_comp, Category.assoc]
  have := hk.map (mapHomotopyCategory ((pre (functorsInverting.precomp f hW E)).app _)).mapIso
  rwa [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
    pre_app_app_ihomObj₀Equiv_symm, hφ] at this

end SSet
