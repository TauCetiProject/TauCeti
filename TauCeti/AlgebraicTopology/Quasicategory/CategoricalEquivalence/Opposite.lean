/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Factorization
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# Opposite categorical equivalences

The minimality theorem of Cisinski, Prop. 3.6.2 reduces passage to opposites to the
lifting properties of inner anodyne maps and trivial Kan fibrations.
-/

public section

universe u

open CategoryTheory MorphismProperty

namespace SSet

variable {X Y : SSet.{u}} (f : X ⟶ Y)

lemma innerAnodyneExtensions.op {i : X ⟶ Y} (hi : innerAnodyneExtensions i) :
    innerAnodyneExtensions (opFunctor.map i) := by
  intro A B p hp
  apply (opEquivalence.toAdjunction.hasLiftingProperty_iff i p).mpr
  exact hi _ ((innerFibration_opFunctor_map_iff p).mpr ⟨hp⟩).mem

lemma categoricalEquivalences.op {i : X ⟶ Y} (hi : categoricalEquivalences i) :
    categoricalEquivalences (opFunctor.map i) := by
  refine categoricalEquivalences_le (categoricalEquivalences.inverseImage opFunctor)
    (fun _ _ _ h ↦ innerAnodyneExtensions_le_categoricalEquivalences _ h.op)
    ?_ i hi
  intro A B _ _ p hp
  apply categoricalEquivalences_of_rlp_monomorphisms
  intro K L j hj
  apply (opEquivalence.toAdjunction.hasLiftingProperty_iff j p).mp
  have : Mono j := hj
  exact hp (opFunctor.map j) inferInstance

instance : categoricalEquivalences.{u}.RespectsIso where
  precomp _ _ _ h := (categoricalEquivalences.of_isIso _).comp h
  postcomp _ _ _ h := h.comp (categoricalEquivalences.of_isIso _)

instance : isofibrations.{u}.RespectsIso := by unfold isofibrations; infer_instance

private lemma of_op_map (W : MorphismProperty SSet.{u}) [W.RespectsIso]
    (h : W (opFunctor.map (opFunctor.map f))) : W f :=
  (W.arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk (opFunctorCompOpFunctorIso.app X)
    (opFunctorCompOpFunctorIso.app Y) (opFunctorCompOpFunctorIso.hom.naturality f).symm)).mp h

theorem categoricalEquivalences_opFunctor_map_iff :
    categoricalEquivalences (opFunctor.map f) ↔ categoricalEquivalences f :=
  ⟨fun h ↦ of_op_map f categoricalEquivalences h.op, fun h ↦ h.op⟩

lemma isofibrations.op {p : X ⟶ Y} (hp : isofibrations p) :
    isofibrations (opFunctor.map p) := by
  intro K L j hj
  apply (opEquivalence.toAdjunction.hasLiftingProperty_iff j p).mp
  have : Mono j := hj.1
  exact hp (opFunctor.map j) ⟨inferInstance, hj.2.op⟩

theorem isofibrations_opFunctor_map_iff :
    isofibrations (opFunctor.map f) ↔ isofibrations f :=
  ⟨fun h ↦ of_op_map f isofibrations h.op, fun h ↦ h.op⟩

/-- A functor of quasicategories is an equivalence precisely when its opposite is. -/
theorem QCat.isCategoricalEquivalence_op_iff {A B : QCat.{u}} (p : A ⟶ B) :
    QCat.IsCategoricalEquivalence (ObjectProperty.homMk (opFunctor.map p.hom) :
      (⟨A.obj.op, inferInstance⟩ : QCat) ⟶ ⟨B.obj.op, inferInstance⟩) ↔
      QCat.IsCategoricalEquivalence p := by
  rw [← categoricalEquivalences_iff_of_quasicategory,
    ← categoricalEquivalences_iff_of_quasicategory]
  exact categoricalEquivalences_opFunctor_map_iff p.hom

open Simplicial MonoidalCategory

/-- All generating categorical anodyne extensions have quasicategory targets. -/
lemma categoricalAnodyneGenerators.quasicategory {i : X ⟶ Y} (hi : categoricalAnodyneGenerators i) :
    Quasicategory Y := by
  rcases hi with h | h
  · cases h
    infer_instance
  · obtain ⟨x⟩ := h
    change Quasicategory (coherentIso ⊗ Δ[x.1])
    infer_instance

/-- It suffices to test J-fibrations against monic categorical equivalences with
quasicategory target. -/
theorem rlp_categoricalAnodyneExtensions_iff_of_targets :
    categoricalAnodyneExtensions.rlp f ↔
      ∀ ⦃A B : SSet.{u}⦄ [Quasicategory B] (i : A ⟶ B) [Mono i],
        categoricalEquivalences i → HasLiftingProperty i f := by
  refine ⟨fun h A B _ i _ hi ↦ h i
    ((categoricalAnodyneExtensions_iff_of_quasicategory i).mpr hi), fun h ↦ ?_⟩
  rw [categoricalAnodyneExtensions_rlp]
  intro A B i hi
  have ha := categoricalAnodyneGenerators.le_llp_rlp i hi
  have : Mono i := anodyneExtensions_le_monomorphisms _
    (categoricalAnodyneExtensions_le_anodyneExtensions _ ha)
  have := hi.quasicategory
  exact h i (categoricalAnodyneExtensions_le_categoricalEquivalences _ ha)

lemma categoricalAnodyneExtensions.op {i : X ⟶ Y} (hi : categoricalAnodyneExtensions i) :
    categoricalAnodyneExtensions (opFunctor.map i) := by
  intro A B p hp
  apply (opEquivalence.toAdjunction.hasLiftingProperty_iff i p).mpr
  apply hi
  rw [← categoricalAnodyneExtensions_rlp, rlp_categoricalAnodyneExtensions_iff_of_targets]
  intro K L _ j _ hj
  apply (opEquivalence.toAdjunction.hasLiftingProperty_iff j p).mp
  rw [← categoricalAnodyneExtensions_rlp, rlp_categoricalAnodyneExtensions_iff_of_targets] at hp
  exact hp (opFunctor.map j) hj.op

theorem categoricalAnodyneExtensions_opFunctor_map_iff :
    categoricalAnodyneExtensions (opFunctor.map f) ↔ categoricalAnodyneExtensions f := by
  have : categoricalAnodyneExtensions.{u}.RespectsIso := by
    unfold categoricalAnodyneExtensions
    infer_instance
  exact ⟨fun h ↦ of_op_map f categoricalAnodyneExtensions h.op, fun h ↦ h.op⟩

end SSet
