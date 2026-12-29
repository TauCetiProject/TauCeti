/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude. -/

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right
public import TauCeti.CategoryTheory.Monoidal.Mod.Cofree
public import TauCeti.CategoryTheory.Monoidal.Mod.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import TauCeti.CategoryTheory.Monoidal.Action.FullSubcategory
public import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid
public import TauCeti.CategoryTheory.Linear.Finite.Basic
public import TauCeti.CategoryTheory.Preadditive.Radical.Nilpotent
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Karoubi
public import TauCeti.CategoryTheory.Monad.KleisliComparison
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.RingTheory.Artinian.Module

/-!
# The projective-action radical of free right modules

This module targets the projective-action radical of Coulembier, Stroiński and Zorman,
Simple algebras and exact module categories, Definition 6.9, Lemmas 6.10–6.11 and
Proposition 6.12 (arXiv:2501.06629, pp.17–18). The acting tensor unit need not be projective.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalOpposite MonObj
open scoped MonoidalLeftAction
open MonoidalCategory.MonoidalLeftAction

universe u v s

namespace TauCeti

section ActionSnake
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type s} [Category D] [MonoidalLeftAction C D]

private theorem evaluation_naturality (P P' R : C) [ExactPairing R P] (M : D)
    (f : P ⊙ₗ M ⟶ P' ⊙ₗ M) :
    (P ⊗ R) ⊴ₗ f ≫ ε_ R P ⊵ₗ (P' ⊙ₗ M) ≫ (λₗ (P' ⊙ₗ M)).hom =
      ε_ R P ⊵ₗ (P ⊙ₗ M) ≫ (λₗ (P ⊙ₗ M)).hom ≫ f := by
  rw [action_exchange_assoc]
  rw [← actionUnitIso_hom_naturality]

@[reassoc]
private theorem evaluation_comparison (P R : C) [ExactPairing R P] (X : C) (M : D) :
    (αₗ (P ⊗ R) X M).inv ≫
      (ε_ R P ▷ X ≫ (λ_ X).hom) ⊵ₗ M =
      ε_ R P ⊵ₗ (X ⊙ₗ M) ≫ (λₗ (X ⊙ₗ M)).hom := by
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, leftUnitor_actionHom,
    Category.assoc, Iso.inv_hom_id_assoc]

private theorem snake_factorization (P P' R : C) [ExactPairing R P] (M : D)
    (f : P ⊙ₗ M ⟶ P' ⊙ₗ M) :
    ((ρ_ P).inv ≫ P ◁ η_ R P ≫ (α_ P R P).inv) ⊵ₗ M ≫
      (αₗ (P ⊗ R) P M).hom ≫ (P ⊗ R) ⊴ₗ f ≫
      (αₗ (P ⊗ R) P' M).inv ≫ (ε_ R P ▷ P' ≫ (λ_ P').hom) ⊵ₗ M = f := by
  rw [evaluation_comparison]
  rw [evaluation_naturality]
  rw [← evaluation_comparison_assoc P R P M f]
  simp only [Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc]
  simp [Category.assoc]

end ActionSnake

section FiniteRetracts
variable {C : Type u} [Category.{v} C] [Abelian C]
  (k : Type*) [Field k] [Linear k C]

/-- Every projective object is a retract of a finite sum of a Hom-finite separator. -/
theorem finite_projective_separator_decomposition (G : C) (hG : IsSeparator G)
    [∀ X : C, Module.Finite k (G ⟶ X)]
    (P : C) [Projective P] :
    ∃ (n : ℕ) (a : Fin n → (P ⟶ G)) (b : Fin n → (G ⟶ P)),
      ∑ j, a j ≫ b j = 𝟙 P := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have := hG.isDetector.isNoetherianObject k P
  obtain ⟨n, p, hp⟩ := hG.exists_epi_biproduct P
  let s := Projective.factorThru (𝟙 P) p
  refine ⟨n, fun j ↦ s ≫ biproduct.π (fun _ : Fin n ↦ G) j,
    fun j ↦ biproduct.ι (fun _ : Fin n ↦ G) j ≫ p, ?_⟩
  calc
    ∑ j, (s ≫ biproduct.π (fun _ : Fin n ↦ G) j) ≫
        biproduct.ι (fun _ : Fin n ↦ G) j ≫ p =
        s ≫ (∑ j, biproduct.π (fun _ : Fin n ↦ G) j ≫
          biproduct.ι (fun _ : Fin n ↦ G) j) ≫ p := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 P := by
      rw [biproduct.total, Category.id_comp]
      exact Projective.factorThru_comp (𝟙 P) p

end FiniteRetracts

variable {D : Type u} [Category.{v} D] [Preadditive D]

private theorem nilpotentIdeal_le_radical (I : MorphismIdeal D)
    (hI : ∃ n : ℕ, I ^ n = ⊥) : I ≤ jacobsonRadicalIdeal D := by
  apply MorphismIdeal.le_def.mpr
  intro X Y f hf
  rw [jacobsonRadicalIdeal_hom, mem_jacobsonRadical_iff_isIso_id_sub_comp_right]
  intro g
  obtain ⟨n, hn⟩ := hI
  have hu : f ≫ g ∈ I.hom X X := I.comp_mem_right g hf
  have hpow : ∀ m : ℕ, (End.of (f ≫ g) ^ m).asHom ∈ (I ^ m).hom X X := by
    intro m
    induction m with
    | zero => simp [MorphismIdeal.one_eq_top]
    | succ m ih =>
      have hmul : (End.of (f ≫ g) ^ (m + 1)).asHom =
          (f ≫ g) ≫ (End.of (f ≫ g) ^ m).asHom := by
        rw [pow_succ, End.mul_asHom]
      rw [hmul, pow_succ]
      exact MorphismIdeal.comp_mem_mul hu ih
  have hz : (End.of (f ≫ g) ^ n).asHom = 0 := by
    have h := hpow n
    rw [hn, MorphismIdeal.mem_bot] at h
    exact h
  have hnil : IsNilpotent (End.of (f ≫ g)) := ⟨n, by ext; exact hz⟩
  have hunit := hnil.isUnit_one_sub
  have hi := (isUnit_iff_isIso (1 - End.of (f ≫ g))).mp hunit
  simpa using hi

section RetractIdeals
universe w z
variable {K : Type u} [Category.{v} K] [Preadditive K]
 {D : Type w} [Category.{z} D] [Preadditive D]
 (F : K ⥤ D) [F.Full] [F.Faithful] [F.Additive]
 (P : D → K) (i : ∀ X, X ⟶ F.obj (P X))
 (r : ∀ X, F.obj (P X) ⟶ X) (h : ∀ X, i X ≫ r X = 𝟙 X)
private def retractTransfer (X Y : D) : (X ⟶ Y) →+ (P X ⟶ P Y) :=
  AddMonoidHom.mk' (fun f ↦ F.preimage (r X ≫ f ≫ i Y)) (by
    intro f g
    apply F.map_injective
    simp only [F.map_add, F.map_preimage, Preadditive.comp_add, Preadditive.add_comp])
include h in
private theorem retractTransfer_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    retractTransfer F P i r X Z (f ≫ g) =
      retractTransfer F P i r X Y f ≫ retractTransfer F P i r Y Z g := by
  apply F.map_injective
  simp only [retractTransfer, AddMonoidHom.mk'_apply, F.map_comp, F.map_preimage]
  simp only [Category.assoc, ← Category.assoc (i Y) (r Y), h, Category.id_comp]
include h in
private def retractExtension (I : MorphismIdeal K) : MorphismIdeal D where
  hom X Y := (I.hom (P X) (P Y)).comap (retractTransfer F P i r X Y)
  comp_mem_left {X Y Z} f {g} hg := by
    change retractTransfer F P i r X Z (f ≫ g) ∈ I.hom _ _
    rw [retractTransfer_comp F P i r h]
    exact I.comp_mem_left _ hg
  comp_mem_right {X Y Z} {f} g hf := by
    change retractTransfer F P i r X Z (f ≫ g) ∈ I.hom _ _
    rw [retractTransfer_comp F P i r h]
    exact I.comp_mem_right _ hf
include h in
omit [Preadditive K] [F.Full] [F.Faithful] [F.Additive] in
private theorem retract_membership (J : MorphismIdeal D) {X Y : D} (f : X ⟶ Y) :
    f ∈ J.hom X Y ↔ r X ≫ f ≫ i Y ∈ J.hom (F.obj (P X)) (F.obj (P Y)) := by
  constructor
  · intro hf; exact J.comp_mem_left _ (J.comp_mem_right _ hf)
  · intro hf
    have hh := J.comp_mem_left (i X) (J.comp_mem_right (r Y) hf)
    simpa only [Category.assoc, ← Category.assoc (i Y) (r Y), h, Category.id_comp,
      Category.comp_id, ← Category.assoc (i X) (r X)] using hh
include h in
private theorem retractExtension_restrict (J : MorphismIdeal D) :
    retractExtension F P i r h (J.comap F) = J := by
  ext X Y f
  change retractTransfer F P i r X Y f ∈ (J.comap F).hom _ _ ↔ f ∈ J.hom X Y
  rw [MorphismIdeal.mem_comap_hom]
  change F.map (F.preimage (r X ≫ f ≫ i Y)) ∈ J.hom _ _ ↔ f ∈ J.hom X Y
  rw [F.map_preimage]
  exact (retract_membership F P i r h J f).symm
include h in
private theorem restrict_retractExtension (I : MorphismIdeal K) :
    (retractExtension F P i r h I).comap F = I := by
  ext X Y f
  rw [MorphismIdeal.mem_comap_hom]
  change F.preimage (r (F.obj X) ≫ F.map f ≫ i (F.obj Y)) ∈
    I.hom (P (F.obj X)) (P (F.obj Y)) ↔ f ∈ I.hom X Y
  constructor
  · intro hf
    let a := F.preimage (i (F.obj X))
    let b := F.preimage (r (F.obj Y))
    have hh := I.comp_mem_left a (I.comp_mem_right b hf)
    have he : a ≫ F.preimage (r (F.obj X) ≫ F.map f ≫ i (F.obj Y)) ≫ b = f := by
      apply F.map_injective
      simp only [F.map_comp, F.map_preimage, a, b, Category.assoc,
        ← Category.assoc (i (F.obj X)) (r (F.obj X)),
        h, Category.id_comp, Category.comp_id]
    rwa [he] at hh
  · intro hf
    have hh := I.comp_mem_left (F.preimage (r (F.obj X)))
      (I.comp_mem_right (F.preimage (i (F.obj Y))) hf)
    have he : F.preimage (r (F.obj X)) ≫ f ≫ F.preimage (i (F.obj Y)) =
        F.preimage (r (F.obj X) ≫ F.map f ≫ i (F.obj Y)) := by
      apply F.map_injective
      simp only [F.map_comp, F.map_preimage]
    rwa [he] at hh

include h in
private theorem retractExtension_unique (I : MorphismIdeal K) (J : MorphismIdeal D)
    (hJ : J.comap F = I) : J = retractExtension F P i r h I := by
  rw [← hJ, retractExtension_restrict F P i r h]
include h in
private theorem retractExtension_mono {I J : MorphismIdeal K} (hIJ : I ≤ J) :
    retractExtension F P i r h I ≤ retractExtension F P i r h J := by
  intro X Y f hf
  exact (MorphismIdeal.le_def.mp hIJ) _ hf
include h in
private theorem comap_mul_retract (I J : MorphismIdeal D) :
    (I * J).comap F = I.comap F * J.comap F := by
  refine le_antisymm ?_ (I.mul_comap_le_comap_mul J F)
  have hl : I * J ≤ retractExtension F P i r h (I.comap F * J.comap F) := by
    apply MorphismIdeal.mul_le_iff.mpr
    intro X Z Y g f hg hf
    change retractTransfer F P i r X Y (g ≫ f) ∈
      (I.comap F * J.comap F).hom (P X) (P Y)
    rw [retractTransfer_comp F P i r h]
    apply MorphismIdeal.comp_mem_mul
    · rw [MorphismIdeal.mem_comap_hom]
      change F.map (F.preimage (r X ≫ g ≫ i Z)) ∈ J.hom _ _
      rw [F.map_preimage]
      exact J.comp_mem_left _ (J.comp_mem_right _ hg)
    · rw [MorphismIdeal.mem_comap_hom]
      change F.map (F.preimage (r Z ≫ f ≫ i Y)) ∈ I.hom _ _
      rw [F.map_preimage]
      exact I.comp_mem_left _ (I.comp_mem_right _ hf)
  have hh := MorphismIdeal.comap_mono F hl
  rwa [restrict_retractExtension F P i r h] at hh
include h in
private theorem comap_pow_retract (I : MorphismIdeal D) (n : ℕ) :
    (I ^ n).comap F = I.comap F ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, MorphismIdeal.one_eq_top]
    ext X Y f
    simp only [MorphismIdeal.mem_comap_hom, MorphismIdeal.mem_top]
  | succ n ih =>
    rw [pow_succ, comap_mul_retract F P i r h, ih, pow_succ]
include h in
private theorem retractExtension_pow (I : MorphismIdeal K) (n : ℕ) :
    retractExtension F P i r h (I ^ n) = retractExtension F P i r h I ^ n := by
  symm
  apply retractExtension_unique F P i r h
  rw [comap_pow_retract F P i r h, restrict_retractExtension F P i r h]
include h in
private theorem retractExtension_bot : retractExtension F P i r h (⊥ : MorphismIdeal K) = ⊥ := by
  have hb : (⊥ : MorphismIdeal D).comap F = ⊥ := by
    ext X Y f
    simp only [MorphismIdeal.mem_comap_hom, MorphismIdeal.mem_bot]
    exact ⟨fun hf ↦ F.map_injective (by simpa only [F.map_zero] using hf),
      fun hf ↦ by rw [hf, F.map_zero]⟩
  rw [← hb, retractExtension_restrict F P i r h]
include h in
private theorem retractExtension_comap (I : MorphismIdeal K) (T : K ⥤ K) [T.Additive]
    (U : D ⥤ D) [U.Additive] (α : F ⋙ U ≅ T ⋙ F) :
    (retractExtension F P i r h I).comap U =
      retractExtension F P i r h (I.comap T) := by
  apply retractExtension_unique F P i r h
  rw [← MorphismIdeal.comap_comp, MorphismIdeal.comap_eq_of_iso _ α,
    MorphismIdeal.comap_comp, restrict_retractExtension F P i r h]


end RetractIdeals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] (A : C) [MonObj A]

attribute [local instance] Mod.rightModLeftAction

/-- The free right-module category indexed by projective actors, with actual module maps. -/
abbrev ProjectiveKleisli :=
  InducedCategory (Mod Cᴹᵒᵖ (mop A))
    (fun P : {P : C // Projective P} ↦ P.val ⊙ₗ Mod.regular (mop A))

namespace ProjectiveKleisli

attribute [local instance] Mod.rightModLeftAction Mod.additive_actionLeft_rightModLeftAction

variable [RigidCategory C]
omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] in
/-- The native free right module agrees with the free module defined by the left action. -/
def freeModuleIso (P : ProjectiveKleisli A) :
    (mopFunctor C ⋙ freeMod (mop A)).obj P.val ≅ P.val ⊙ₗ Mod.regular (mop A) := by
  let eX : ((mopFunctor C ⋙ freeMod (mop A)).obj P.val).X.unmop ≅
      (P.val ⊙ₗ Mod.regular (mop A)).X.unmop := Iso.refl (P.val ⊗ A)
  let eCarrier := (mopFunctor C).mapIso eX
  exact Mod.mkIso eCarrier (by
    change ((mopFunctor C ⋙ freeMod (mop A)).obj P.val).mod.smul ≫ eCarrier.hom =
      mop A ◁ eCarrier.hom ≫ (P.val ⊙ₗ Mod.regular (mop A)).mod.smul
    apply Quiver.Hom.unmop_inj
    change ((mopFunctor C ⋙ freeMod (mop A)).obj P.val).mod.smul.unmop ≫ eX.hom =
      eX.hom ▷ A ≫ (P.val ⊙ₗ Mod.regular (mop A)).mod.smul.unmop
    rw [freeMod_mop_smul_unmop, Mod.rightModLeftAction_actionObj_smul]
    have hreg : (Mod.regular (mop A)).mod.smul.unmop = μ[A] :=
      congrArg Quiver.Hom.unmop (Mod.regular_mod_smul (mop A))
    rw [hreg]
    dsimp +instances only [eX, Iso.refl, mopFunctor, Mod.regular, freeMod]
    simp)


omit [Preadditive C] [MonoidalPreadditive C] in
/-- Free modules on projective actors are projective, using the genuine cofree adjunction. -/
theorem free_projective (P : ProjectiveKleisli A) :
    Projective (P.val ⊙ₗ Mod.regular (mop A)) := by
  let : Closed (mop A) := closedOfHasLeftDual (mop A)
  have : (Mod.forget (mop A) ⋙ unmopFunctor C).IsLeftAdjoint :=
    ((cofreeModAdjunction (mop A)).comp (unmopEquiv C).toAdjunction).isLeftAdjoint
  have : Projective ((mopFunctor C ⋙ freeMod (mop A)).obj P.val) :=
    (freeRightModAdjunction A).map_projective P.val P.property
  exact Retract.projective ⟨(freeModuleIso A P).inv, (freeModuleIso A P).hom,
    (freeModuleIso A P).inv_hom_id⟩

/-- A projective actor acts on free projective modules through the actual module associator. -/
def action (Q : {Q : C // Projective Q}) : ProjectiveKleisli A ⥤ ProjectiveKleisli A where
  obj P := ⟨Q.val ⊗ P.val, by
    have := Q.property
    exact projective_tensorObj_left Q.val P.val⟩
  map {P P'} f := InducedCategory.homMk
    ((αₗ Q.val P.val (Mod.regular (mop A))).hom ≫ Q.val ⊴ₗ f.hom ≫
      (αₗ Q.val P'.val (Mod.regular (mop A))).inv)
  map_id P := by
    apply InducedCategory.hom_ext
    simp
  map_comp f g := by
    apply InducedCategory.hom_ext
    simp [Category.assoc]

instance action_additive (Q : {Q : C // Projective Q}) : (action A Q).Additive where
  map_add := by
    intro P P' f g
    apply InducedCategory.hom_ext
    rw [show ((action A Q).map f + (action A Q).map g).hom =
      ((action A Q).map f).hom + ((action A Q).map g).hom from
      InducedCategory.homAddEquiv.map_add ((action A Q).map f) ((action A Q).map g)]
    change (αₗ Q.val P.val (Mod.regular (mop A))).hom ≫ Q.val ⊴ₗ (f + g).hom ≫
        (αₗ Q.val P'.val (Mod.regular (mop A))).inv = _
    rw [show (f + g).hom = f.hom + g.hom from
      InducedCategory.homAddEquiv.map_add f g]
    simp [action, actionHomRight_add, Preadditive.comp_add, Preadditive.add_comp]
    rfl

omit [RigidCategory C] in
private theorem moduleActor_additive (M : Mod Cᴹᵒᵖ (mop A)) : (actionRight C M).Additive where
  map_add := by
    intro P P' f g
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    change ((f + g) ⊵ₗ M).hom.unmop =
      (f ⊵ₗ M + g ⊵ₗ M).hom.unmop
    rw [Mod.add_hom, unmop_add, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionHomLeft_hom, Mod.rightModLeftAction_actionHomLeft_hom]
    exact MonoidalPreadditive.add_whiskerRight f g

/-- The product actor is projective without any projectivity hypothesis on the unit. -/
def actorProduct (W Q : {Q : C // Projective Q}) : {Q : C // Projective Q} :=
  ⟨W.val ⊗ Q.val, by
    have := W.property
    exact projective_tensorObj_left W.val Q.val⟩

/-- Composite action is compared with the product actor using the native action associators. -/
def actionCompIso (Q W : {Q : C // Projective Q}) :
    action A Q ⋙ action A W ≅ action A (actorProduct W Q) :=
  NatIso.ofComponents (fun P ↦ InducedCategory.isoMk
    ((αₗ W.val (Q.val ⊗ P.val) (Mod.regular (mop A))) ≪≫
      (show W.val ⊙ₗ ((Q.val ⊗ P.val) ⊙ₗ Mod.regular (mop A)) ≅
        W.val ⊙ₗ (Q.val ⊙ₗ (P.val ⊙ₗ Mod.regular (mop A))) from
        { hom := W.val ⊴ₗ (αₗ Q.val P.val (Mod.regular (mop A))).hom
          inv := W.val ⊴ₗ (αₗ Q.val P.val (Mod.regular (mop A))).inv
          hom_inv_id := actionHomRight_hom_inv _ _
          inv_hom_id := actionHomRight_inv_hom _ _ }) ≪≫
      (αₗ W.val Q.val (P.val ⊙ₗ Mod.regular (mop A))).symm ≪≫
      (αₗ (W.val ⊗ Q.val) P.val (Mod.regular (mop A))).symm)) (by
    intro P P' f
    apply InducedCategory.hom_ext
    simp [action, actorProduct, InducedCategory.isoMk, Iso.trans,
      Category.assoc, actionHomRight_inv_hom_assoc, Iso.inv_hom_id_assoc])

/-- Projective-action stability in the category of free projective right modules. -/
@[expose] def IsProjectiveStable (I : MorphismIdeal (ProjectiveKleisli A)) : Prop :=
  ∀ Q : {Q : C // Projective Q}, I ≤ I.comap (action A Q)

/-- The intersection of radical tests after every projective actor, as in CSZ Definition 6.9. -/
def projectiveActionRadical : MorphismIdeal (ProjectiveKleisli A) where
  hom P P' := ⨅ Q : {Q : C // Projective Q},
    ((jacobsonRadicalIdeal (ProjectiveKleisli A)).comap (action A Q)).hom P P'
  comp_mem_left := by
    intro P P' P'' f g hg
    rw [AddSubgroup.mem_iInf] at hg ⊢
    intro Q
    exact ((jacobsonRadicalIdeal (ProjectiveKleisli A)).comap (action A Q)).comp_mem_left f (hg Q)
  comp_mem_right := by
    intro P P' P'' f g hf
    rw [AddSubgroup.mem_iInf] at hf ⊢
    intro Q
    exact ((jacobsonRadicalIdeal (ProjectiveKleisli A)).comap (action A Q)).comp_mem_right g (hf Q)

/-- Membership is the ordinary categorical radical test after each projective actor. -/
theorem mem_projectiveActionRadical {P P' : ProjectiveKleisli A} (f : P ⟶ P') :
    f ∈ (projectiveActionRadical A).hom P P' ↔
      ∀ Q : {Q : C // Projective Q},
        (action A Q).map f ∈ (jacobsonRadicalIdeal (ProjectiveKleisli A)).hom
          ((action A Q).obj P) ((action A Q).obj P') := by
  simp [projectiveActionRadical]

/-- The projective-action radical is stable under every projective left actor. -/
theorem projectiveActionRadical_stable : IsProjectiveStable A (projectiveActionRadical A) := by
  intro Q P P' f hf
  rw [MorphismIdeal.mem_comap_hom, mem_projectiveActionRadical]
  intro W
  have h := (mem_projectiveActionRadical A f).mp hf (actorProduct W Q)
  have he := MorphismIdeal.comap_eq_of_iso
    (jacobsonRadicalIdeal (ProjectiveKleisli A)) (actionCompIso A Q W)
  have hp := (MorphismIdeal.mem_comap_hom
    (jacobsonRadicalIdeal (ProjectiveKleisli A)) (action A (actorProduct W Q))).mpr h
  rw [← he] at hp
  exact (MorphismIdeal.mem_comap_hom
    (jacobsonRadicalIdeal (ProjectiveKleisli A)) (action A Q ⋙ action A W)).mp hp

/-- The unit may be nonprojective: a dual snake retracts each map from a projective actor test. -/
theorem projectiveActionRadical_le :
    projectiveActionRadical A ≤ jacobsonRadicalIdeal (ProjectiveKleisli A) := by
  apply MorphismIdeal.le_def.mpr
  intro P P' f hf
  let R := ᘁP.val
  let Q : {Q : C // Projective Q} := ⟨P.val ⊗ R, by
    have := P.property
    exact projective_tensorObj_left P.val R⟩
  let i : P ⟶ (action A Q).obj P := InducedCategory.homMk
    (((ρ_ P.val).inv ≫ P.val ◁ η_ R P.val ≫ (α_ P.val R P.val).inv) ⊵ₗ
      Mod.regular (mop A))
  let r : (action A Q).obj P' ⟶ P' := InducedCategory.homMk
    ((ε_ R P.val ▷ P'.val ≫ (λ_ P'.val).hom) ⊵ₗ Mod.regular (mop A))
  have h := (mem_projectiveActionRadical A f).mp hf Q
  have hc := (jacobsonRadicalIdeal (ProjectiveKleisli A)).comp_mem_left i
    ((jacobsonRadicalIdeal (ProjectiveKleisli A)).comp_mem_right r h)
  have he : i ≫ (action A Q).map f ≫ r = f := by
    apply InducedCategory.hom_ext
    simpa only [i, r, action, Q, InducedCategory.comp_hom, InducedCategory.homMk_hom,
      Category.assoc] using snake_factorization P.val P'.val R (Mod.regular (mop A)) f.hom
  rw [he] at hc
  exact hc

/-- Every stable ideal contained in the ordinary radical passes all projective tests. -/
theorem le_projectiveActionRadical (I : MorphismIdeal (ProjectiveKleisli A))
    (hs : IsProjectiveStable A I)
    (hr : I ≤ jacobsonRadicalIdeal (ProjectiveKleisli A)) :
    I ≤ projectiveActionRadical A := by
  intro P P' f hf
  apply (mem_projectiveActionRadical A f).mpr
  intro Q
  exact (MorphismIdeal.le_def.mp hr) _
    ((MorphismIdeal.mem_comap_hom I (action A Q)).mp
      ((MorphismIdeal.le_def.mp (hs Q)) f hf))

/-- The module radical is the greatest projective-stable ideal below the ordinary radical. -/
theorem isGreatest_stable_le_radical :
    IsGreatest {I : MorphismIdeal (ProjectiveKleisli A) |
      IsProjectiveStable A I ∧ I ≤ jacobsonRadicalIdeal (ProjectiveKleisli A)}
      (projectiveActionRadical A) := by
  refine ⟨⟨projectiveActionRadical_stable A, projectiveActionRadical_le A⟩, ?_⟩
  intro I hI
  exact le_projectiveActionRadical A I hI.1 hI.2

/-- Every nilpotent projective-action-stable ideal is contained in the module radical. -/
theorem nilpotent_stable_le_projectiveActionRadical
    (I : MorphismIdeal (ProjectiveKleisli A)) (hs : IsProjectiveStable A I)
    (hn : ∃ n : ℕ, I ^ n = ⊥) : I ≤ projectiveActionRadical A :=
  le_projectiveActionRadical A I hs (nilpotentIdeal_le_radical I hn)

section Finite
variable {C₀ : Type u} [Category.{v} C₀] [Abelian C₀] [MonoidalCategory C₀]
  [MonoidalPreadditive C₀] [RigidCategory C₀]
  (k : Type*) [Field k] [Linear k C₀] [MonoidalLinear k C₀]
  (A₀ : C₀) [MonObj A₀] [∀ X Y : C₀, Module.Finite k (X ⟶ Y)]

omit [RigidCategory C₀] in
private theorem end_finite (P : ProjectiveKleisli A₀) : Module.Finite k (End P) := by
  let U := Mod.forget (mop A₀) ⋙ unmopFunctor C₀
  let M := P.val ⊙ₗ Mod.regular (mop A₀)
  have : Module.Finite k (M ⟶ M) :=
    Module.Finite.of_injective (U.mapLinearMap k)
      (by intro f g h; exact U.map_injective h)
  have : Module.Finite k (P ⟶ P) := Module.Finite.equiv InducedCategory.homLinearEquiv.symm
  exact Module.Finite.equiv End.linearEquiv.symm

include k in
omit [RigidCategory C₀] [MonoidalLinear k C₀] in
/-- Every free projective right module is a finite-sum retract of the free module of a
projective separator, using the actual additive free functor. -/
theorem finite_generator_decomposition (P₀ : C₀) [Projective P₀] (hP₀ : IsSeparator P₀) :
    let G : ProjectiveKleisli A₀ := ⟨P₀, inferInstance⟩
    ∀ P : ProjectiveKleisli A₀,
      ∃ (n : ℕ) (a : Fin n → (P ⟶ G)) (b : Fin n → (G ⟶ P)),
        ∑ j, a j ≫ b j = 𝟙 P := by
  dsimp only
  let F := actionRight C₀ (Mod.regular (mop A₀))
  have : F.Additive := moduleActor_additive A₀ (Mod.regular (mop A₀))
  intro P
  have := P.property
  obtain ⟨n, a, b, hab⟩ := finite_projective_separator_decomposition k P₀ hP₀ P.val
  refine ⟨n, fun j ↦ InducedCategory.homMk (F.map (a j)),
    fun j ↦ InducedCategory.homMk (F.map (b j)), ?_⟩
  apply InducedCategory.hom_ext
  rw [show (∑ j, (InducedCategory.homMk (F.map (a j)) : P ⟶ ⟨P₀, inferInstance⟩) ≫
      InducedCategory.homMk (F.map (b j))).hom =
      ∑ j, ((InducedCategory.homMk (F.map (a j)) : P ⟶ ⟨P₀, inferInstance⟩) ≫
        InducedCategory.homMk (F.map (b j))).hom from
      map_sum InducedCategory.homAddEquiv _ _]
  change (∑ j, F.map (a j) ≫ F.map (b j)) = 𝟙 (F.obj P.val)
  have h := congrArg F.map hab
  rw [F.map_sum, F.map_id] at h
  simpa only [F.map_comp] using h

include k in
theorem exists_projectiveActionRadical_pow_eq_bot (P₀ : C₀) [Projective P₀] (hP₀ : IsSeparator P₀) :
    ∃ n : ℕ, projectiveActionRadical A₀ ^ n = ⊥ := by
  let G : ProjectiveKleisli A₀ := ⟨P₀, inferInstance⟩
  have hG := finite_generator_decomposition k A₀ P₀ hP₀
  have : Module.Finite k (End G) := end_finite k A₀ G
  have : IsArtinianRing (End G) := IsArtinianRing.of_finite k (End G)
  obtain ⟨n, hn⟩ := exists_jacobsonRadicalIdeal_pow_eq_bot G hG
  refine ⟨n, le_antisymm ?_ bot_le⟩
  calc
    projectiveActionRadical A₀ ^ n ≤ jacobsonRadicalIdeal (ProjectiveKleisli A₀) ^ n :=
      pow_le_pow_left (projectiveActionRadical_le A₀) n
    _ = ⊥ := hn


include k in
/-- CSZ Proposition 6.12: the radical is the greatest nilpotent projective-stable ideal. -/
theorem isGreatest_nilpotent_stable (P₀ : C₀) [Projective P₀] (hP₀ : IsSeparator P₀) :
    IsGreatest {I : MorphismIdeal (ProjectiveKleisli A₀) |
      (∃ n : ℕ, I ^ n = ⊥) ∧ IsProjectiveStable A₀ I} (projectiveActionRadical A₀) := by
  refine ⟨⟨exists_projectiveActionRadical_pow_eq_bot k A₀ P₀ hP₀,
    projectiveActionRadical_stable A₀⟩, ?_⟩
  intro I hI
  exact nilpotent_stable_le_projectiveActionRadical A₀ I hI.2 hI.1

omit [∀ X Y : C₀, Module.Finite k (X ⟶ Y)] in
/-- The finite-linear hypothesis supplies the projective separator and Hom finiteness. -/
theorem isGreatest_nilpotent_stable_of_finite (hC : IsFiniteLinear k C₀) :
    IsGreatest {I : MorphismIdeal (ProjectiveKleisli A₀) |
      (∃ n : ℕ, I ^ n = ⊥) ∧ IsProjectiveStable A₀ I} (projectiveActionRadical A₀) := by
  have := hC.finite_hom
  obtain ⟨P₀, hP, hP₀, _⟩ := isFiniteLinear_iff_exists_projective_separator.mp hC
  exact isGreatest_nilpotent_stable k A₀ P₀ hP₀

end Finite


omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] in
/-- A projective right module retracts onto the actual free module of any projective
presentation of its carrier; in particular this applies to a projective cover. -/
theorem exists_free_retract (P : ProjectiveKleisli A) (M : Mod Cᴹᵒᵖ (mop A))
    [Projective M] (p : P.val ⟶ (Mod.forget (mop A) ⋙ unmopFunctor C).obj M) [Epi p] :
    ∃ (i : M ⟶ P.val ⊙ₗ Mod.regular (mop A))
      (r : P.val ⊙ₗ Mod.regular (mop A) ⟶ M), i ≫ r = 𝟙 M := by
  let adj := TauCeti.freeRightModAdjunction A
  let U := Mod.forget (mop A) ⋙ unmopFunctor C
  let e := (adj.homEquiv P.val M).symm p
  have he : adj.unit.app P.val ≫ U.map e = p := by
    simpa only [e, U, adj.homEquiv_unit] using (adj.homEquiv P.val M).apply_symm_apply p
  have : (unmopFunctor C).IsEquivalence := (MonoidalOpposite.mopEquiv C).isEquivalence_inverse
  have : U.Faithful := by dsimp [U]; infer_instance
  have : Epi (U.map e) := epi_of_epi_fac he
  have : Epi e := by
    constructor
    intro Z f g hfg
    apply U.map_injective
    apply (cancel_epi (U.map e)).mp
    simpa only [← U.map_comp] using congrArg U.map hfg
  let j := Projective.factorThru (𝟙 M) e
  refine ⟨j ≫ (freeModuleIso A P).hom, (freeModuleIso A P).inv ≫ e, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, j, Projective.factorThru_comp]

end ProjectiveKleisli


/-- All projective native right modules, as a full subcategory. -/
abbrev ProjectiveRightModules (A : C) [MonObj A] :=
  (isProjective (Mod Cᴹᵒᵖ (mop A))).FullSubcategory

namespace ProjectiveRightModules
variable [RigidCategory C]
attribute [local instance] Mod.rightModLeftAction Mod.additive_actionLeft_rightModLeftAction

instance stableProperty : (isProjective (Mod Cᴹᵒᵖ (mop A))).IsStableUnderLeftAction C where
  prop_actionObj Q M hM :=
    (actionLeftAdjunction (M := Mod Cᴹᵒᵖ (mop A)) (ᘁQ) Q).map_projective M hM

/-- The fully faithful comparison sends a projective actor to its actual free right module. -/
def freeComparison : ProjectiveKleisli A ⥤ ProjectiveRightModules A where
  obj P := ⟨P.val ⊙ₗ Mod.regular (mop A), ProjectiveKleisli.free_projective A P⟩
  map f := ObjectProperty.homMk f.hom

private def fullyFaithfulFreeComparison : (freeComparison A).FullyFaithful where
  preimage f := InducedCategory.homMk f.hom

instance freeComparison_full : (freeComparison A).Full := (fullyFaithfulFreeComparison A).full
instance freeComparison_faithful : (freeComparison A).Faithful :=
  (fullyFaithfulFreeComparison A).faithful

instance freeComparison_additive : (freeComparison A).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    exact InducedCategory.homAddEquiv.map_add f g

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Enough projectives in the tensor category supplies a concrete free retract for every
projective right module. No projectivity of the tensor unit is required. -/
theorem exists_free_retract [EnoughProjectives C] (M : ProjectiveRightModules A) :
    ∃ (P : ProjectiveKleisli A) (i : M ⟶ (freeComparison A).obj P)
      (r : (freeComparison A).obj P ⟶ M), i ≫ r = 𝟙 M := by
  have : Projective M.obj := M.property
  let U := Mod.forget (mop A) ⋙ unmopFunctor C
  let P : ProjectiveKleisli A := ⟨Projective.over (U.obj M.obj), inferInstance⟩
  obtain ⟨i, r, hir⟩ := ProjectiveKleisli.exists_free_retract A P M.obj
    (Projective.π (U.obj M.obj))
  refine ⟨P, ObjectProperty.homMk i, ObjectProperty.homMk r, ?_⟩
  apply ObjectProperty.hom_ext
  exact hir


private structure FreeRetract (M : ProjectiveRightModules A) where
  actor : ProjectiveKleisli A
  inclusion : M ⟶ (freeComparison A).obj actor
  retraction : (freeComparison A).obj actor ⟶ M
  inclusion_retraction : inclusion ≫ retraction = 𝟙 M

variable [EnoughProjectives C]

private def freeRetract (M : ProjectiveRightModules A) : FreeRetract A M := by
  let hM := exists_free_retract A M
  let P := Classical.choose hM
  let i := Classical.choose (Classical.choose_spec hM)
  let r := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
  exact ⟨P, i, r, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))⟩

private def retractActor (M : ProjectiveRightModules A) := (freeRetract A M).actor
private def retractInclusion (M : ProjectiveRightModules A) :
    M ⟶ (freeComparison A).obj (retractActor A M) := (freeRetract A M).inclusion
private def retractRetraction (M : ProjectiveRightModules A) :
    (freeComparison A).obj (retractActor A M) ⟶ M := (freeRetract A M).retraction
omit [Preadditive C] [MonoidalPreadditive C] in
private theorem retractIdentity (M : ProjectiveRightModules A) :
    retractInclusion A M ≫ retractRetraction A M = 𝟙 M :=
  (freeRetract A M).inclusion_retraction

/-- Extend an ideal on free projective right modules to every projective right module by
its concrete free retract. The uniqueness theorem makes the extension independent of choices. -/
def extendIdeal (I : MorphismIdeal (ProjectiveKleisli A)) :
    MorphismIdeal (ProjectiveRightModules A) :=
  retractExtension (freeComparison A) (retractActor A) (retractInclusion A)
    (retractRetraction A) (retractIdentity A) I

/-- Restriction of the concrete extension recovers the original ideal. -/
@[simp] theorem extendIdeal_restriction (I : MorphismIdeal (ProjectiveKleisli A)) :
    (extendIdeal A I).comap (freeComparison A) = I :=
  restrict_retractExtension _ _ _ _ _ I

/-- Extending the restriction of an ideal recovers that ideal. -/
@[simp] theorem restriction_extendIdeal (J : MorphismIdeal (ProjectiveRightModules A)) :
    extendIdeal A (J.comap (freeComparison A)) = J :=
  retractExtension_restrict _ _ _ _ _ J

/-- An ideal on all projective modules is uniquely determined by its restriction to free ones. -/
theorem extendIdeal_unique (I : MorphismIdeal (ProjectiveKleisli A))
    (J : MorphismIdeal (ProjectiveRightModules A)) (hJ : J.comap (freeComparison A) = I) :
    J = extendIdeal A I :=
  retractExtension_unique _ _ _ _ _ I J hJ

/-- Extension preserves inclusions. -/
theorem extendIdeal_mono {I J : MorphismIdeal (ProjectiveKleisli A)} (hIJ : I ≤ J) :
    extendIdeal A I ≤ extendIdeal A J :=
  retractExtension_mono _ _ _ _ _ hIJ

/-- The concrete extension preserves the native ideal powers. -/
@[simp] theorem extendIdeal_pow (I : MorphismIdeal (ProjectiveKleisli A)) (n : ℕ) :
    extendIdeal A (I ^ n) = extendIdeal A I ^ n :=
  retractExtension_pow _ _ _ _ _ I n

@[simp] theorem extendIdeal_bot : extendIdeal A (⊥ : MorphismIdeal (ProjectiveKleisli A)) = ⊥ :=
  retractExtension_bot _ _ _ _ _


/-- Membership is tested by any actual free retracts of the source and target, not just the
choices used to define extension. -/
theorem mem_extendIdeal_iff (I : MorphismIdeal (ProjectiveKleisli A))
    {X Y : ProjectiveRightModules A} (f : X ⟶ Y) (P P' : ProjectiveKleisli A)
    (iX : X ⟶ (freeComparison A).obj P) (rX : (freeComparison A).obj P ⟶ X)
    (hX : iX ≫ rX = 𝟙 X)
    (iY : Y ⟶ (freeComparison A).obj P') (rY : (freeComparison A).obj P' ⟶ Y)
    (hY : iY ≫ rY = 𝟙 Y) :
    f ∈ (extendIdeal A I).hom X Y ↔
      (freeComparison A).preimage (rX ≫ f ≫ iY) ∈ I.hom P P' := by
  have he := MorphismIdeal.mem_comap_hom (extendIdeal A I) (freeComparison A)
    (f := (freeComparison A).preimage (rX ≫ f ≫ iY))
  rw [extendIdeal_restriction, Functor.map_preimage] at he
  rw [he]
  constructor
  · intro hf
    exact (extendIdeal A I).comp_mem_left _ ((extendIdeal A I).comp_mem_right _ hf)
  · intro hf
    have hh := (extendIdeal A I).comp_mem_left iX ((extendIdeal A I).comp_mem_right rY hf)
    simpa only [Category.assoc, ← Category.assoc iX rX, ← Category.assoc iY rY,
      hX, hY, Category.id_comp, Category.comp_id] using hh

/-- Left action on the full category of projective right modules is the native restricted action. -/
def action (Q : C) : ProjectiveRightModules A ⥤ ProjectiveRightModules A :=
  actionLeft (ProjectiveRightModules A) Q

instance action_additive (Q : C) : (action A Q).Additive := by
  dsimp [action]
  infer_instance

/-- The free comparison intertwines projective actors by the actual module associator. -/
def freeComparisonActionIso (Q : {Q : C // Projective Q}) :
    freeComparison A ⋙ action A Q.val ≅ ProjectiveKleisli.action A Q ⋙ freeComparison A :=
  NatIso.ofComponents
    (fun P ↦ (isProjective (Mod Cᴹᵒᵖ (mop A))).isoMk
      (αₗ Q.val P.val (Mod.regular (mop A))).symm)
    (by
      intro P P' f
      apply ObjectProperty.hom_ext
      change Q.val ⊴ₗ f.hom ≫ (αₗ Q.val P'.val (Mod.regular (mop A))).inv =
        (αₗ Q.val P.val (Mod.regular (mop A))).inv ≫
          ((αₗ Q.val P.val (Mod.regular (mop A))).hom ≫ Q.val ⊴ₗ f.hom ≫
            (αₗ Q.val P'.val (Mod.regular (mop A))).inv)
      simp only [Iso.inv_hom_id_assoc])

/-- Projective-actor restriction commutes with ideal extension. -/
theorem extendIdeal_comap_action (I : MorphismIdeal (ProjectiveKleisli A))
    (Q : {Q : C // Projective Q}) :
    (extendIdeal A I).comap (action A Q.val) =
      extendIdeal A (I.comap (ProjectiveKleisli.action A Q)) :=
  retractExtension_comap _ _ _ _ _ I _ _ (freeComparisonActionIso A Q)

/-- Stability is tested against all projective objects of the acting category. -/
@[expose] def IsProjectiveStable (I : MorphismIdeal (ProjectiveRightModules A)) : Prop :=
  ∀ Q : {Q : C // Projective Q}, I ≤ I.comap (action A Q.val)

omit [EnoughProjectives C] in
/-- Stable ideals restrict to stable ideals along the actual free comparison. -/
theorem restriction_stable (J : MorphismIdeal (ProjectiveRightModules A))
    (hJ : IsProjectiveStable A J) :
    ProjectiveKleisli.IsProjectiveStable A (J.comap (freeComparison A)) := by
  intro Q
  have h := MorphismIdeal.comap_mono (freeComparison A) (hJ Q)
  rw [← MorphismIdeal.comap_comp, J.comap_eq_of_iso (freeComparisonActionIso A Q),
    MorphismIdeal.comap_comp] at h
  exact h

/-- Stable ideals on free modules extend to stable ideals on all projective modules. -/
theorem extendIdeal_stable (I : MorphismIdeal (ProjectiveKleisli A))
    (hI : ProjectiveKleisli.IsProjectiveStable A I) : IsProjectiveStable A (extendIdeal A I) := by
  intro Q
  rw [extendIdeal_comap_action]
  exact extendIdeal_mono A (hI Q)

/-- CSZ's module radical on all projective right modules: the unique free-retract extension. -/
def projectiveActionRadical : MorphismIdeal (ProjectiveRightModules A) :=
  extendIdeal A (ProjectiveKleisli.projectiveActionRadical A)

@[simp] theorem projectiveActionRadical_restriction :
    (projectiveActionRadical A).comap (freeComparison A) =
      ProjectiveKleisli.projectiveActionRadical A :=
  extendIdeal_restriction _ _

theorem projectiveActionRadical_stable : IsProjectiveStable A (projectiveActionRadical A) :=
  extendIdeal_stable A _ (ProjectiveKleisli.projectiveActionRadical_stable A)

/-- Every nilpotent projective-stable ideal on all projective modules lies in the module radical. -/
theorem nilpotent_stable_le_projectiveActionRadical
    (J : MorphismIdeal (ProjectiveRightModules A)) (hJ : IsProjectiveStable A J)
    (hn : ∃ n : ℕ, J ^ n = ⊥) : J ≤ projectiveActionRadical A := by
  obtain ⟨n, hn⟩ := hn
  have hnil : ∃ n : ℕ, (J.comap (freeComparison A)) ^ n = ⊥ := by
    refine ⟨n, ?_⟩
    rw [← comap_pow_retract (freeComparison A) (retractActor A) (retractInclusion A)
      (retractRetraction A) (retractIdentity A), hn]
    ext X Y f
    simp only [MorphismIdeal.mem_comap_hom, MorphismIdeal.mem_bot]
    exact ⟨fun hf ↦ (freeComparison A).map_injective
      (by simpa only [Functor.map_zero] using hf), fun hf ↦ by rw [hf, Functor.map_zero]⟩
  calc
    J = extendIdeal A (J.comap (freeComparison A)) := (restriction_extendIdeal A J).symm
    _ ≤ projectiveActionRadical A := extendIdeal_mono A
      (ProjectiveKleisli.nilpotent_stable_le_projectiveActionRadical A _
        (restriction_stable A J hJ) hnil)

section FiniteAll
variable {C₁ : Type u} [Category.{v} C₁] [Abelian C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [RigidCategory C₁] [EnoughProjectives C₁]
  (k : Type*) [Field k] [Linear k C₁] [MonoidalLinear k C₁]
  (A₁ : C₁) [MonObj A₁] [∀ X Y : C₁, Module.Finite k (X ⟶ Y)]

include k in
/-- The free-category uniform bound is also a uniform bound on all projective modules. -/
theorem exists_projectiveActionRadical_pow_eq_bot (P₀ : C₁) [Projective P₀]
    (hP₀ : IsSeparator P₀) : ∃ n : ℕ, projectiveActionRadical A₁ ^ n = ⊥ := by
  obtain ⟨n, hn⟩ := ProjectiveKleisli.exists_projectiveActionRadical_pow_eq_bot k A₁ P₀ hP₀
  refine ⟨n, ?_⟩
  change extendIdeal A₁ (ProjectiveKleisli.projectiveActionRadical A₁) ^ n = ⊥
  rw [← extendIdeal_pow, hn, extendIdeal_bot]

include k in
/-- Proposition 6.12 on all projective right modules, with the actual nilpotence witness. -/
theorem isGreatest_nilpotent_stable (P₀ : C₁) [Projective P₀] (hP₀ : IsSeparator P₀) :
    IsGreatest {I : MorphismIdeal (ProjectiveRightModules A₁) |
      (∃ n : ℕ, I ^ n = ⊥) ∧ IsProjectiveStable A₁ I} (projectiveActionRadical A₁) := by
  refine ⟨⟨exists_projectiveActionRadical_pow_eq_bot k A₁ P₀ hP₀,
    projectiveActionRadical_stable A₁⟩, ?_⟩
  intro I hI
  exact nilpotent_stable_le_projectiveActionRadical A₁ I hI.2 hI.1


omit [EnoughProjectives C₁] [∀ X Y : C₁, Module.Finite k (X ⟶ Y)] in
/-- The finite-linear hypothesis supplies all projective presentations and the uniform bound. -/
theorem isGreatest_nilpotent_stable_of_finite (hC : IsFiniteLinear k C₁) :
    letI := hC.enoughProjectives
    IsGreatest {I : MorphismIdeal (ProjectiveRightModules A₁) |
      (∃ n : ℕ, I ^ n = ⊥) ∧ IsProjectiveStable A₁ I} (projectiveActionRadical A₁) := by
  have := hC.enoughProjectives
  have := hC.finite_hom
  obtain ⟨P₀, hP, hP₀, _⟩ := isFiniteLinear_iff_exists_projective_separator.mp hC
  exact isGreatest_nilpotent_stable k A₁ P₀ hP₀

end FiniteAll

end ProjectiveRightModules


namespace ProjectiveKleisli
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] (A : C) [MonObj A]
attribute [local instance] Mod.rightModLeftAction

/-- A subobject is two-sided if multiplication restricts from either side. -/
def IsTwoSidedSubobject (J : Subobject A) : Prop :=
  (∃ l : A ⊗ (J : C) ⟶ (J : C), l ≫ J.arrow = A ◁ J.arrow ≫ μ[A]) ∧
  (∃ r : (J : C) ⊗ A ⟶ (J : C), r ≫ J.arrow = J.arrow ▷ A ≫ μ[A])

/-- Subobjects stable under multiplication on both sides of the native monoid. -/
abbrev TwoSidedSubobject := {J : Subobject A // IsTwoSidedSubobject A J}
/-- Morphism ideals preserved by every projective actor. -/
abbrev StableIdeals := {I : MorphismIdeal (ProjectiveKleisli A) // IsProjectiveStable A I}

/-- The actual underlying free-module generator is the tensor product with the algebra. -/
def generatorCarrierIso (P : C) : (P ⊙ₗ Mod.regular (mop A)).X.unmop ≅ P ⊗ A :=
  eqToIso (by rw [Mod.rightModLeftAction_actionObj_X]; rfl)

/-- The representing subobject selected by a supplied order comparison. -/
def representedRadical (φ : TwoSidedSubobject A ≃o StableIdeals A) : TwoSidedSubobject A :=
  φ.symm ⟨projectiveActionRadical A, projectiveActionRadical_stable A⟩

@[simp] theorem representedRadical_image (φ : TwoSidedSubobject A ≃o StableIdeals A) :
    (φ (representedRadical A φ)).val = projectiveActionRadical A := by
  exact congrArg Subtype.val (φ.apply_symm_apply
    ⟨projectiveActionRadical A, projectiveActionRadical_stable A⟩)

section FiniteComparison
variable {C₀ : Type u} [Category.{v} C₀] [Abelian C₀] [MonoidalCategory C₀]
  [MonoidalPreadditive C₀] [RigidCategory C₀]
  (k : Type*) [Field k] [Linear k C₀] [MonoidalLinear k C₀]
  (A₀ : C₀) [MonObj A₀] [∀ X Y : C₀, Module.Finite k (X ⟶ Y)]
  [Monoid (TwoSidedSubobject A₀)] [OrderBot (TwoSidedSubobject A₀)]

include k in
/-- The supplied order/power comparison transfers greatestness and uniform nilpotence to the
actual two-sided subobject of the algebra. Its generator membership is a concrete factorization. -/
theorem representedRadical_of_order_power_comparison (G : ProjectiveKleisli A₀)
    (hG : IsSeparator G.val) (φ : TwoSidedSubobject A₀ ≃o StableIdeals A₀)
    (hpow : ∀ I n, (φ (I ^ n)).val = (φ I).val ^ n)
    (hmem : ∀ I (f : End G), f.asHom ∈ (φ I).val.hom G G ↔
      ∃ g : (G.val ⊙ₗ Mod.regular (mop A₀)).X.unmop ⟶ G.val ⊗ (I.val : C₀),
        g ≫ G.val ◁ I.val.arrow =
          f.asHom.hom.hom.unmop ≫ (generatorCarrierIso A₀ G.val).hom) :
    IsGreatest {I : TwoSidedSubobject A₀ | ∃ n : ℕ, I ^ n = ⊥}
      (representedRadical A₀ φ) ∧
    ∀ f : End G, f.asHom ∈ (projectiveActionRadical A₀).hom G G ↔
      ∃ g : (G.val ⊙ₗ Mod.regular (mop A₀)).X.unmop ⟶
          G.val ⊗ ((representedRadical A₀ φ).val : C₀),
        g ≫ G.val ◁ (representedRadical A₀ φ).val.arrow =
          f.asHom.hom.hom.unmop ≫ (generatorCarrierIso A₀ G.val).hom := by
  have := G.property
  have hmax := isGreatest_nilpotent_stable k A₀ G.val hG
  let J : StableIdeals A₀ := ⟨⊥, by intro Q; exact bot_le⟩
  have hbot : (φ ⊥).val = ⊥ := by
    apply le_antisymm _ bot_le
    have h : φ ⊥ ≤ J := by
      simpa using φ.monotone (bot_le : (⊥ : TwoSidedSubobject A₀) ≤ φ.symm J)
    exact h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := hmax.1.1
    refine ⟨n, φ.injective (Subtype.ext ?_)⟩
    rw [hpow, representedRadical_image, hn, hbot]
  · intro I hI
    apply φ.le_iff_le.mp
    change (φ I).val ≤ (φ (representedRadical A₀ φ)).val
    rw [representedRadical_image]
    apply hmax.2
    obtain ⟨n, hn⟩ := hI
    exact ⟨⟨n, by rw [← hpow, hn, hbot]⟩, (φ I).property⟩
  · intro f
    have h := hmem (representedRadical A₀ φ) f
    rwa [representedRadical_image] at h

end FiniteComparison
end ProjectiveKleisli


namespace ProjectiveKleisli
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] (A : C) [MonObj A]
attribute [local instance] Mod.rightModLeftAction

/-- Finite sums of the unit act through finite sums of composites in any morphism ideal. -/
theorem action_stable_of_unit_decomposition (I : MorphismIdeal (ProjectiveKleisli A))
    (Q : {Q : C // Projective Q})
    (n : ℕ) (a : Fin n → (Q.val ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ Q.val))
    (hab : ∑ j, a j ≫ b j = 𝟙 Q.val) : I ≤ I.comap (action A Q) := by
  apply MorphismIdeal.le_def.mpr
  intro X Y f hf
  rw [MorphismIdeal.mem_comap_hom]
  let M := Mod.regular (mop A)
  let i : Fin n → ((action A Q).obj X ⟶ X) := fun j ↦
    InducedCategory.homMk ((αₗ Q.val X.val M).hom ≫
      a j ⊵ₗ (X.val ⊙ₗ M) ≫ (λₗ (X.val ⊙ₗ M)).hom)
  let r : Fin n → (Y ⟶ (action A Q).obj Y) := fun j ↦
    InducedCategory.homMk ((λₗ (Y.val ⊙ₗ M)).inv ≫
      b j ⊵ₗ (Y.val ⊙ₗ M) ≫ (αₗ Q.val Y.val M).inv)
  have hterm (j : Fin n) : (i j ≫ f ≫ r j).hom =
      (αₗ Q.val X.val M).hom ≫ Q.val ⊴ₗ f.hom ≫
        (a j ≫ b j) ⊵ₗ (Y.val ⊙ₗ M) ≫ (αₗ Q.val Y.val M).inv := by
    change ((αₗ Q.val X.val M).hom ≫ a j ⊵ₗ (X.val ⊙ₗ M) ≫
      (λₗ (X.val ⊙ₗ M)).hom) ≫ f.hom ≫ ((λₗ (Y.val ⊙ₗ M)).inv ≫
      b j ⊵ₗ (Y.val ⊙ₗ M) ≫ (αₗ Q.val Y.val M).inv) = _
    simp only [Category.assoc]
    rw [actionUnitIso_hom_naturality_assoc, Iso.hom_inv_id_assoc,
      ← action_exchange_assoc, ← comp_actionHomLeft_assoc]
  have hsum : (action A Q).map f = ∑ j, i j ≫ f ≫ r j := by
    have := moduleActor_additive A (Y.val ⊙ₗ M)
    have hs : (∑ j, (a j ≫ b j) ⊵ₗ (Y.val ⊙ₗ M)) =
        (∑ j, a j ≫ b j) ⊵ₗ (Y.val ⊙ₗ M) :=
      ((actionRight C (Y.val ⊙ₗ M)).map_sum (fun j ↦ a j ≫ b j) _).symm
    have hn : (αₗ Q.val X.val M).hom ≫ Q.val ⊴ₗ f.hom ≫
        (αₗ Q.val Y.val M).inv =
        ∑ j, (αₗ Q.val X.val M).hom ≫ Q.val ⊴ₗ f.hom ≫
          (a j ≫ b j) ⊵ₗ (Y.val ⊙ₗ M) ≫ (αₗ Q.val Y.val M).inv := by
      rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        hs, hab]
      simp [M]
    have ht : (∑ j, i j ≫ f ≫ r j).hom =
        ∑ j, (αₗ Q.val X.val M).hom ≫ Q.val ⊴ₗ f.hom ≫
          (a j ≫ b j) ⊵ₗ (Y.val ⊙ₗ M) ≫ (αₗ Q.val Y.val M).inv :=
      (map_sum InducedCategory.homAddEquiv _ _).trans
        (Finset.sum_congr rfl (fun j _ ↦ hterm j))
    apply InducedCategory.hom_ext
    exact hn.trans ht.symm
  rw [hsum]
  exact (I.hom _ _).sum_mem fun j _ ↦ I.comp_mem_left (i j) (I.comp_mem_right (r j) hf)
end ProjectiveKleisli

end TauCeti
