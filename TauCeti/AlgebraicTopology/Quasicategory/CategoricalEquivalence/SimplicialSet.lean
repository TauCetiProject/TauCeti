/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.JFibration
public import TauCeti.AlgebraicTopology.Quasicategory.JHomotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Categorical equivalences of simplicial sets

We test arbitrary simplicial sets against quasicategories by taking components of
the cores of their function complexes (Kerodon, Definition 4.5.4.1).
Currying gives stability under products. Categorical anodyne extensions pass the test
because restriction is a trivial Kan fibration, even after taking cores.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed MorphismProperty Simplicial

namespace SSet

variable {X Y Z : SSet.{u}}

/-- Taking cores preserves trivial Kan fibrations with quasicategory source. -/
lemma rlp_monomorphisms_core_map [Quasicategory X] {p : X ⟶ Y}
    (hp : (monomorphisms SSet).rlp p) : (monomorphisms SSet).rlp (core.map p) := by
  have := (rlp_monomorphisms_iff.mp hp).1
  intro A B i hi
  have := hp i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have s : CommSq (a ≫ X.core.ι) i p (b ≫ Y.core.ι) :=
    ⟨by rw [Category.assoc, ← core.map_ι, sq.w_assoc]⟩
  have hr : Subcomplex.range s.lift ≤ X.core := by
    refine (range_le_core_iff _).mpr fun e ↦ ?_
    rw [← Edge.isEquivalence_map_iff_of_rightFibration p]
    apply (Edge.isEquivalence_iff_of_edge_eq _).mpr (core.isEquivalence
      (Edge.mk' (b.app _ e)) |>.map Y.core.ι)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_right _) e
  refine ⟨⟨{ l := Subcomplex.lift _ hr, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← cancel_mono X.core.ι, Category.assoc, Subcomplex.lift_ι, s.fac_left]
  · rw [← cancel_mono Y.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc, s.fac_right]

/-- A categorical equivalence induces bijections on J-homotopy classes into
every quasicategory. Neither its source nor its target needs to be fibrant. -/
@[expose] def categoricalEquivalences : MorphismProperty SSet.{u} := fun _ _ f ↦
  ∀ (C : SSet.{u}) [Quasicategory C],
    Function.Bijective (mapπ₀ (core.map ((pre f).app C)))

lemma categoricalAnodyneExtensions_le_categoricalEquivalences :
    categoricalAnodyneExtensions.{u} ≤ categoricalEquivalences :=
  fun _ _ _ hi C _ ↦ bijective_mapπ₀_of_rlp_monomorphisms
    (rlp_monomorphisms_core_map (hi.rlp_monomorphisms_pre_app C))

lemma innerAnodyneExtensions_le_categoricalEquivalences :
    innerAnodyneExtensions.{u} ≤ categoricalEquivalences :=
  innerAnodyneExtensions_le_categoricalAnodyneExtensions.trans
    categoricalAnodyneExtensions_le_categoricalEquivalences

lemma mapπ₀_core_map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapπ₀ (core.map (f ≫ g)) = mapπ₀ (core.map g) ∘ mapπ₀ (core.map f) := by
  funext x
  rw [core.map_comp, mapπ₀_comp_apply, Function.comp_apply]

lemma bijective_core_map_of_isIso (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (mapπ₀ (core.map f)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨mapπ₀ (core.map (inv f)), ?_, ?_⟩
  · intro x
    rw [← Function.comp_apply (f := mapπ₀ _), ← mapπ₀_core_map_comp, IsIso.hom_inv_id,
      core.map_id, mapπ₀_id_apply]
  · intro x
    rw [← Function.comp_apply (f := mapπ₀ _), ← mapπ₀_core_map_comp, IsIso.inv_hom_id,
      core.map_id, mapπ₀_id_apply]

namespace categoricalEquivalences

lemma comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : categoricalEquivalences f)
    (hg : categoricalEquivalences g) : categoricalEquivalences (f ≫ g) := by
  intro C hC
  rw [pre_map, NatTrans.comp_app, mapπ₀_core_map_comp]
  exact (hf C).comp (hg C)

lemma of_isIso (f : X ⟶ Y) [IsIso f] : categoricalEquivalences f := by
  intro C _
  have : IsIso (pre f) := ⟨pre (inv f), by rw [← pre_map, IsIso.inv_hom_id, pre_id],
    by rw [← pre_map, IsIso.hom_inv_id, pre_id]⟩
  exact bijective_core_map_of_isIso _

lemma whiskerLeft (A : SSet.{u}) {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    categoricalEquivalences (A ◁ f) := by
  intro C hC
  rw [← Function.Bijective.of_comp_iff' (bijective_core_map_of_isIso (ihomCurryIso A X C).hom),
    ← mapπ₀_core_map_comp, pre_whiskerLeft_app_comp_ihomCurryIso_hom, mapπ₀_core_map_comp]
  exact (hf _).comp (bijective_core_map_of_isIso _)

lemma whiskerRight {f : X ⟶ Y} (hf : categoricalEquivalences f) (A : SSet.{u}) :
    categoricalEquivalences (f ▷ A) := by
  have h := comp (comp (of_isIso (β_ X A).hom) (whiskerLeft A hf)) (of_isIso (β_ Y A).inv)
  rwa [← BraidedCategory.braiding_naturality_left, Category.assoc,
    Iso.hom_inv_id, Category.comp_id] at h

/-- Binary products preserve categorical equivalences of arbitrary simplicial sets. -/
theorem tensorHom {A B : SSet.{u}} {f : X ⟶ Y} {g : A ⟶ B}
    (hf : categoricalEquivalences f) (hg : categoricalEquivalences g) :
    categoricalEquivalences (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact comp (whiskerRight hf A) (whiskerLeft Y hg)

instance : categoricalEquivalences.{u}.IsMultiplicative where
  id_mem _ := of_isIso _
  comp_mem _ _ := comp

instance : categoricalEquivalences.{u}.HasTwoOutOfThreeProperty where
  of_precomp f g hf hfg C _ := by
    have h := hfg C
    rwa [pre_map, NatTrans.comp_app, mapπ₀_core_map_comp,
      Function.Bijective.of_comp_iff' (hf C)] at h
  of_postcomp f g hg hfg C _ := by
    have h := hfg C
    rwa [pre_map, NatTrans.comp_app, mapπ₀_core_map_comp,
      Function.Bijective.of_comp_iff _ (hg C)] at h

/-- A diagram in a quasicategory extends strictly along a monic categorical equivalence. -/
theorem exists_extension {i : X ⟶ Y} [Mono i] (hi : categoricalEquivalences i)
    [Quasicategory Z] (f : X ⟶ Z) : ∃ g : Y ⟶ Z, i ≫ g = f := by
  obtain ⟨c, hc⟩ := (hi Z).surjective (coreComponent ((ihomObj₀Equiv X Z).symm f))
  obtain ⟨v, rfl⟩ := coreComponent_surjective _ c
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv Y Z).symm.surjective v
  rw [mapπ₀_core_map_coreComponent, pre_app_app_ihomObj₀Equiv_symm,
    coreComponent_eq_iff] at hc
  obtain ⟨e, he⟩ := hc
  obtain ⟨g', _, _, hg'⟩ := exists_comp_eq_of_isEquivalence i g e he
  exact ⟨g', hg'⟩

end categoricalEquivalences

/-- Isofibrations of arbitrary simplicial sets lift against all monic categorical
equivalences (Kerodon, Definition 4.5.6.5). -/
@[expose] def isofibrations : MorphismProperty SSet.{u} :=
  (monomorphisms SSet ⊓ categoricalEquivalences).rlp

lemma isofibrations_le_rlp_categoricalAnodyneExtensions :
    isofibrations.{u} ≤ categoricalAnodyneExtensions.rlp :=
  antitone_rlp (le_inf (categoricalAnodyneExtensions_le_anodyneExtensions.trans
    anodyneExtensions_le_monomorphisms) categoricalAnodyneExtensions_le_categoricalEquivalences)

lemma isofibrations_le_innerFibrations : isofibrations.{u} ≤ innerFibrations :=
  fun _ _ p hp ↦ ((rlp_categoricalAnodyneExtensions_iff p).mp
    (isofibrations_le_rlp_categoricalAnodyneExtensions p hp)).1.mem

lemma categoricalFibration_of_isofibrations [Quasicategory Y] {p : X ⟶ Y}
    (hp : isofibrations p) : CategoricalFibration p :=
  categoricalFibration_of_rlp_categoricalAnodyneExtensions
    (isofibrations_le_rlp_categoricalAnodyneExtensions p hp)

/-- The objects fibrant for simplicial isofibrations are exactly the quasicategories. -/
theorem isofibrations_iff_of_isTerminal (p : X ⟶ Y) (hY : Limits.IsTerminal Y) :
    isofibrations p ↔ Quasicategory X := by
  refine ⟨fun hp ↦ (quasicategory_iff_of_isTerminal p hY).mpr
    ⟨isofibrations_le_innerFibrations p hp⟩, fun hX ↦ ?_⟩
  rintro A B i ⟨hi, he⟩
  have : Mono i := hi
  refine ⟨fun {a b} _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := categoricalEquivalences.exists_extension he a
  exact ⟨⟨{ l := g, fac_left := hg, fac_right := hY.hom_ext _ _ }⟩⟩

end SSet
