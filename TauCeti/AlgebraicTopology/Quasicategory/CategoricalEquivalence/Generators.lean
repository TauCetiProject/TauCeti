/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Factorization
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.CategoricalFibration
public import TauCeti.CategoryTheory.MorphismProperty.LiftingSolutionSet
import TauCeti.CategoryTheory.MorphismProperty.SmithGenerators
import TauCeti.CategoryTheory.Comma.Arrow.Accessible
import TauCeti.CategoryTheory.SmallObject.LocallyPresentable
import TauCeti.AlgebraicTopology.ModelCategory.Recognition
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Generating the trivial cofibrations of the Joyal model structure

Replace the target of an arrow by a quasicategory and factor the composite
as a categorical anodyne extension followed by a J-fibration. The original
arrow is a categorical equivalence exactly when this last map is a trivial
Kan fibration. This reduces the solution-set condition to accessible lifting tests.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

namespace SSet

/-- A monomorphism is a categorical equivalence exactly when it lifts against
categorical fibrations with quasicategory target. -/
theorem categoricalEquivalences_iff_lifting {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    categoricalEquivalences i ↔ ∀ ⦃A B : SSet.{u}⦄ [Quasicategory B] (p : A ⟶ B),
      CategoricalFibration p → HasLiftingProperty i p := by
  refine ⟨fun hi A B _ p hp ↦ (isofibrations_iff_categoricalFibration p).mpr hp i
    ⟨inferInstanceAs (Mono i), hi⟩, ?_⟩
  intro hi C hC
  refine bijective_mapπ₀_of_rlp_monomorphisms (rlp_monomorphisms_core_map ?_)
  intro A B j (_ : Mono j)
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  let p := terminal.from C
  let si := Functor.PullbackObjObj.ofIsTerminal internalHom i p terminalIsTerminal
  let sj := Functor.PullbackObjObj.ofIsTerminal internalHom j p terminalIsTerminal
  apply (internalHomAdjunction₂.hasLiftingProperty_iff t si).mp
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show CategoryTheory.Arrow.mk t.ι ≅ CategoryTheory.Arrow.mk t.flipTensor.ι from
      CategoryTheory.Arrow.isoMk (Iso.refl _) (β_ _ _))]
  exact (internalHomAdjunction₂.hasLiftingProperty_iff t.flipTensor sj).mpr
    (hi ((pre j).app C) inferInstance)

/-- Monic categorical equivalences are exactly the left lifting class of
simplicial isofibrations, without restrictions on the base. -/
theorem llp_isofibrations :
    isofibrations.{u}.llp = monomorphisms SSet ⊓ categoricalEquivalences := by
  refine le_antisymm ?_ (le_llp_rlp _)
  intro X Y i hi
  have : Mono i := by
    change monomorphisms SSet i
    rw [← modelCategoryQuillen.llp_rlp_I]
    intro A B p hp
    rw [← rlp_monomorphisms] at hp
    exact hi p ((rlp_monomorphisms_iff_isofibrations_and_categoricalEquivalences p).mp hp).1
  exact ⟨this, (categoricalEquivalences_iff_lifting i).mpr fun _ _ _ p hp ↦
    hi p ((isofibrations_iff_categoricalFibration p).mpr hp)⟩

namespace Joyal

private noncomputable def toPoint : SSet.{u} ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminalIsTerminal.hom_ext _ _)

private instance : toPoint.{u}.IsAccessible.{u} := by
  have : (toPoint.{u} ⋙ Arrow.leftFunc).IsAccessible.{u} :=
    inferInstanceAs (Functor.IsAccessible.{u} (𝟭 SSet.{u}))
  have : (toPoint.{u} ⋙ Arrow.rightFunc).IsAccessible.{u} :=
    inferInstanceAs (Functor.IsAccessible.{u} ((Functor.const SSet.{u}).obj (⊤_ SSet)))
  exact Functor.isAccessible_of_comp_leftFunc_of_comp_rightFunc _

variable (R : FunctorialFactorizationData categoricalAnodyneGenerators.{u}.rlp.llp
  categoricalAnodyneGenerators.rlp)

private noncomputable def replaceTarget : Arrow SSet.{u} ⥤ Arrow SSet.{u} where
  obj p := Arrow.mk (p.hom ≫ R.i.app (toPoint.obj p.right))
  map {p q} f := Arrow.homMk f.left (R.Z.map (toPoint.map f.right)) (by
    dsimp only [CategoryTheory.Arrow.mk_hom]
    erw [← Category.assoc, f.w, Category.assoc, Category.assoc, ← R.i.naturality]
    rfl)
  map_id p := by ext <;> simp
  map_comp f g := by ext <;> simp

private instance [R.Z.IsAccessible.{u}] : (replaceTarget R).IsAccessible.{u} := by
  have : (replaceTarget R ⋙ Arrow.leftFunc).IsAccessible.{u} :=
    inferInstanceAs (Functor.IsAccessible.{u} (Arrow.leftFunc : Arrow SSet.{u} ⥤ _))
  have : (replaceTarget R ⋙ Arrow.rightFunc).IsAccessible.{u} :=
    inferInstanceAs (Functor.IsAccessible.{u} (Arrow.rightFunc ⋙ toPoint ⋙ R.Z))
  exact Functor.isAccessible_of_comp_leftFunc_of_comp_rightFunc _

private theorem detection (p : Arrow SSet.{u}) :
    categoricalEquivalences p.hom ↔
      modelCategoryQuillen.I.rlp (((replaceTarget R ⋙ R.rFun).obj p).hom) := by
  let t := toPoint.obj p.right
  let q := (replaceTarget R).obj p
  have ht := categoricalAnodyneExtensions_le_categoricalEquivalences _ (R.hi t)
  have hq := categoricalAnodyneExtensions_le_categoricalEquivalences _ (R.hi q)
  have : Quasicategory (R.Z.obj t) :=
    (rlp_categoricalAnodyneExtensions_iff_of_isTerminal (R.p.app t) terminalIsTerminal).mp
      (by rw [categoricalAnodyneExtensions_rlp]; exact R.hp t)
  have : Quasicategory (Arrow.rightFunc.obj q) := this
  have hp : isofibrations (R.p.app q) :=
    (isofibrations_iff_rlp_categoricalAnodyneExtensions _).mpr
      (by rw [categoricalAnodyneExtensions_rlp]; exact R.hp q)
  change _ ↔ modelCategoryQuillen.I.rlp (R.p.app q)
  rw [← rlp_monomorphisms, rlp_monomorphisms_iff_isofibrations_and_categoricalEquivalences,
    and_iff_right hp]
  exact ⟨fun h ↦ categoricalEquivalences.of_precomp _ _ hq
    (by rw [R.fac_app]; exact h.comp ht), fun h ↦ categoricalEquivalences.of_postcomp _ _ ht
      (by have he := hq.comp h; rw [R.fac_app] at he; exact he)⟩

open modelCategoryQuillen (I)

/-- The Joyal trivial cofibrations have a small generating family as soon as the
two auxiliary factorizations have accessible middle-object functors. -/
theorem exists_generators [R.Z.IsAccessible.{u}]
    (B : FunctorialFactorizationData I.{u}.rlp.llp I.rlp) [B.Z.IsAccessible.{u}] :
    ∃ J : MorphismProperty SSet.{u}, IsSmall.{u} J ∧
      J.rlp.llp = monomorphisms SSet ⊓ categoricalEquivalences := by
  have := FunctorialFactorizationData.isAccessible_rFun.{u} R
  have h := solutionSetConditionAt_of_liftingTests B (replaceTarget R ⋙ R.rFun)
    categoricalEquivalences I (detection R)
  have ht : I.{u}.rlp ≤ categoricalEquivalences := by
    rw [← rlp_monomorphisms]
    exact fun _ _ _ hp ↦ categoricalEquivalences_of_rlp_monomorphisms hp
  obtain ⟨J, hJ, hj, hl⟩ := exists_generators_of_solutionSetConditionAt I
    categoricalEquivalences ht h
  rw [modelCategoryQuillen.llp_rlp_I, inf_comm] at hj
  have hj' : J.rlp.llp ≤ monomorphisms SSet ⊓ categoricalEquivalences := by
    rw [← llp_isofibrations] at hj ⊢
    exact llp_rlp_le_llp_iff.mpr hj
  have hb := inf_llp_rlp_le_llp_rlp_of_inf_rlp_le_rlp categoricalEquivalences I J
    (hj'.trans inf_le_right) hl
  rw [modelCategoryQuillen.llp_rlp_I, inf_comm] at hb
  exact ⟨J, hJ, le_antisymm hj' hb⟩

end Joyal

end SSet
