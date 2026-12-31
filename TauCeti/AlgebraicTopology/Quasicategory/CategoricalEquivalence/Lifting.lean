/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Pushout
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import Mathlib.CategoryTheory.Adhesive.PushoutProduct

/-!
# Lifting monic categorical equivalences

Over a quasicategory a J-fibration lifts against every monic categorical equivalence.
We first extend the top map. The two resulting maps downstairs agree on the subcomplex,
so a coherent isomorphism relative to it corrects the extension. See Cisinski,
*Higher Categories and Homotopical Algebra*, §3.6.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial
open MorphismProperty (monomorphisms)

namespace SSet

variable {X Y Z A B : SSet.{u}}

private lemma exists_coherentIso_of_comp_eq {p : Y ⟶ Z} (hp : (monomorphisms SSet).rlp p)
    (x y : Y _⦋0⦌) (h : p.app _ x = p.app _ y) :
    ∃ b : coherentIso ⟶ Y, b.app _ coherentIso.x₀ = x ∧ b.app _ coherentIso.x₁ = y := by
  have := hp (∂Δ[1].ι ≫ coherentIso.edgeInclusion) inferInstance
  have sq : CommSq (boundary.descOne x y) (∂Δ[1].ι ≫ coherentIso.edgeInclusion) p
      (const (p.app _ y)) := by
    constructor
    rw [boundary.descOne_comp, h, comp_const]
    apply boundary.hom_ext
    intro j
    rw [boundary.ι_descOne, comp_const]
    fin_cases j <;> rfl
  have he := (boundary.eq_ι_comp_iff _ _).mp
    (show boundary.descOne x y = ∂Δ[1].ι ≫ coherentIso.edgeInclusion ≫ sq.lift by
      rw [← Category.assoc, sq.fac_left])
  refine ⟨sq.lift, ?_, ?_⟩
  · have hs := (he 1).symm
    simpa [yonedaEquiv_const, yonedaEquiv_comp, ← δ_naturality_apply,
      coherentIso.hom.src_eq] using hs
  · have ht := (he 0).symm
    simpa [yonedaEquiv_const, yonedaEquiv_comp, ← δ_naturality_apply,
      coherentIso.hom.tgt_eq] using ht

private lemma surjective_of_rlp_categoricalAnodyneExtensions {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : categoricalAnodyneExtensions.rlp p) (hq : (monomorphisms SSet).rlp q)
    (hpq : (monomorphisms SSet).rlp (p ≫ q)) :
    Function.Surjective (p.app (Opposite.op ⦋0⦌)) := by
  intro y
  obtain ⟨x, hx⟩ := exists_app_eq_of_rlp hpq (q.app _ y)
  obtain ⟨b, hb, hb'⟩ := exists_coherentIso_of_comp_eq hq (p.app _ x) y hx
  have := hp _ (coherentIso.categoricalAnodyneExtensions_endpoint coherentIso.x₀)
  have sq : CommSq (yonedaEquiv.symm x) (yonedaEquiv.symm coherentIso.x₀) p b :=
    ⟨by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hb]⟩
  refine ⟨sq.lift.app _ coherentIso.x₁, ?_⟩
  rw [← types_comp_apply, ← NatTrans.comp_app, sq.fac_right, hb']

private lemma lift_of_surjective_relative_restriction {i : A ⟶ B} {p : X ⟶ Y}
    (sq : internalHom.PullbackObjObj i p)
    (hs : Function.Surjective (sq.π.app (Opposite.op ⦋0⦌))) : HasLiftingProperty i p := by
  let j := initial.to (Δ[0] : SSet.{u})
  rw [← HasLiftingProperty.iff_of_arrow_iso_left
    (MonoidalCategory.Arrow.PushoutProduct.isInitialIsTerminalIso (Arrow.mk i)
      initialIsInitial stdSimplex.isTerminalObj₀)]
  apply (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j) sq).mpr
  refine ⟨fun {a b} _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hs (yonedaEquiv b)
  refine ⟨⟨{ l := yonedaEquiv.symm x, fac_left := initial.hom_ext _ _, fac_right := ?_ }⟩⟩
  rw [yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]

/-- Over quasicategories, the J-fibrations are exactly simplicial isofibrations. -/
theorem isofibrations_iff_rlp_categoricalAnodyneExtensions [Quasicategory Y] (p : X ⟶ Y) :
    isofibrations p ↔ categoricalAnodyneExtensions.rlp p := by
  refine ⟨isofibrations_le_rlp_categoricalAnodyneExtensions p, fun hp ↦ ?_⟩
  have := ((rlp_categoricalAnodyneExtensions_iff p).mp hp).1
  have := quasicategory_of_innerFibration p
  rintro A B i ⟨hi, he⟩
  have : Mono i := hi
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  refine lift_of_surjective_relative_restriction sq
    (surjective_of_rlp_categoricalAnodyneExtensions (q := sq.fst)
      (rlp_categoricalAnodyneExtensions_pullbackObjObjπ sq hp) ?_ ?_)
  · exact (monomorphisms SSet).rlp.of_isPullback sq.isPullback.flip
      (categoricalEquivalences.rlp_monomorphisms_pre_app he Y)
  · rw [sq.π_fst]
    exact categoricalEquivalences.rlp_monomorphisms_pre_app he X

/-- A monomorphism into a quasicategory is categorical anodyne if and only if it is
a categorical equivalence. -/
theorem categoricalAnodyneExtensions_iff_of_quasicategory [Quasicategory B]
    (i : A ⟶ B) [Mono i] : categoricalAnodyneExtensions i ↔ categoricalEquivalences i := by
  refine ⟨categoricalAnodyneExtensions_le_categoricalEquivalences i, fun hi X Y p hp ↦ ?_⟩
  rw [← categoricalAnodyneExtensions_rlp] at hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hb : categoricalAnodyneExtensions.rlp (pullback.snd p b) :=
    categoricalAnodyneExtensions.rlp.of_isPullback (IsPullback.of_hasPullback p b) hp
  have := (isofibrations_iff_rlp_categoricalAnodyneExtensions _).mpr hb i ⟨inferInstance, hi⟩
  have s : CommSq (pullback.lift a i sq.w) i (pullback.snd p b) (𝟙 B) := ⟨by simp⟩
  refine ⟨⟨{ l := s.lift ≫ pullback.fst p b, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, s.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, s.fac_right, Category.id_comp]

/-- Postcomposition by a trivial Kan fibration is a trivial Kan fibration. -/
lemma rlp_monomorphisms_ihom_map {p : X ⟶ Y} (hp : (monomorphisms SSet).rlp p) (K : SSet.{u}) :
    (monomorphisms SSet).rlp ((ihom K).map p) := by
  intro A B i (_ : Mono i)
  rw [← Adjunction.hasLiftingProperty_iff (ihom.adjunction K)]
  exact hp _ ((tensorLeft K).map_mono i)

private lemma exists_section_homotopy {p : X ⟶ Y} (hp : (monomorphisms SSet).rlp p)
    (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y) : JHomotopic (p ≫ s) (𝟙 X) := by
  apply exists_coherentIso_of_comp_eq (rlp_monomorphisms_ihom_map hp X)
  apply (ihomObj₀Equiv X Y).injective
  simp only [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Category.assoc, hs,
    Category.comp_id, Category.id_comp]

/-- Every trivial Kan fibration is a categorical equivalence, even over a nonfibrant base. -/
theorem categoricalEquivalences_of_rlp_monomorphisms {p : X ⟶ Y}
    (hp : (monomorphisms SSet).rlp p) : categoricalEquivalences p := by
  have := isSplitEpi_of_rlp_monomorphisms hp
  let s := section_ p
  have hs : s ≫ p = 𝟙 Y := IsSplitEpi.id p
  obtain ⟨b, hb, hb'⟩ := exists_section_homotopy hp s hs
  intro C hC
  refine Function.bijective_iff_has_inverse.mpr ⟨mapπ₀ (core.map ((pre s).app C)), ?_, ?_⟩
  · intro c
    rw [← Function.comp_apply (f := mapπ₀ _), ← mapπ₀_core_map_comp, ← NatTrans.comp_app,
      ← pre_map, hs, pre_id, NatTrans.id_app, core.map_id, mapπ₀_id_apply]
  · intro c
    obtain ⟨v, rfl⟩ := coreComponent_surjective _ c
    obtain ⟨f, rfl⟩ := (ihomObj₀Equiv X C).symm.surjective v
    rw [mapπ₀_core_map_coreComponent, pre_app_app_ihomObj₀Equiv_symm,
      mapπ₀_core_map_coreComponent, pre_app_app_ihomObj₀Equiv_symm, ← Category.assoc,
      ← jHomotopic_iff]
    refine ⟨b ≫ (ihom X).map f, ?_, ?_⟩ <;> apply (ihomObj₀Equiv X C).injective <;>
      simp [ihomObj₀Equiv_ihom_map_app, hb, hb']

/-- A trivial Kan fibration is precisely an isofibration that is a categorical equivalence. -/
theorem rlp_monomorphisms_iff_isofibrations_and_categoricalEquivalences (p : X ⟶ Y) :
    (monomorphisms SSet).rlp p ↔ isofibrations p ∧ categoricalEquivalences p := by
  refine ⟨fun hp ↦ ⟨fun _ _ i hi ↦ hp i hi.1, categoricalEquivalences_of_rlp_monomorphisms hp⟩,
    fun ⟨hp, he⟩ ↦ ?_⟩
  let d := MorphismProperty.factorizationData (monomorphisms SSet) modelCategoryQuillen.I.rlp p
  have hd : (monomorphisms SSet).rlp d.p := by rw [rlp_monomorphisms]; exact d.hp
  have hi := categoricalEquivalences.of_postcomp d.i d.p
    (categoricalEquivalences_of_rlp_monomorphisms hd) (by rwa [d.fac])
  have := hp d.i ⟨d.hi, hi⟩
  exact MorphismProperty.of_retract (RetractArrow.ofRightLiftingProperty d.fac) hd

/-- For a monomorphism and an isofibration, the relative restriction map is a
trivial Kan fibration when either input is a categorical equivalence. -/
theorem rlp_monomorphisms_pullbackObjObjπ_of_categoricalEquivalences
    {i : A ⟶ B} [Mono i] {p : X ⟶ Y} (hp : isofibrations p)
    (h : categoricalEquivalences i ∨ categoricalEquivalences p)
    (sq : internalHom.PullbackObjObj i p) : (monomorphisms SSet).rlp sq.π := by
  rcases h with hi | he
  · exact rlp_monomorphisms_pullbackObjObjπ_of_isofibrations hi hp sq
  have ht := (rlp_monomorphisms_iff_isofibrations_and_categoricalEquivalences p).mpr ⟨hp, he⟩
  intro K L j (_ : Mono j)
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff t sq).mp
  have : Mono (Arrow.mk i).hom := ‹Mono i›
  have : Mono (Arrow.mk j).hom := ‹Mono j›
  exact ht _ (inferInstanceAs (Mono (Arrow.mk i □ Arrow.mk j).hom))

/-- The internal hom out of any simplicial set preserves simplicial isofibrations. -/
lemma isofibrations.ihom_map (K : SSet.{u}) {p : X ⟶ Y} (hp : isofibrations p) :
    isofibrations ((ihom K).map p) := by
  rintro A B i ⟨hi, he⟩
  rw [← Adjunction.hasLiftingProperty_iff (ihom.adjunction K)]
  have : Mono i := hi
  exact hp _ ⟨(tensorLeft K).map_mono i, he.whiskerLeft K⟩

end SSet
