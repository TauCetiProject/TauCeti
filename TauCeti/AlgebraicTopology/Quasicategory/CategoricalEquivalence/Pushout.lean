/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctionComplex
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pullback
import TauCeti.CategoryTheory.Monoidal.Closed.Pushout
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Gluing categorical equivalences

The core of the functor quasicategory out of a pushout is a pullback. Restriction
along a monomorphism is a Kan fibration on these cores, so right properness for Kan
complexes proves left properness for categorical equivalences. The pushout-product
property follows by cancellation. See Cisinski, *Higher Categories and Homotopical
Algebra*, Corollary 3.6.4.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial
open MorphismProperty (monomorphisms)

namespace SSet

open modelCategoryQuillen

variable {A B D P : SSet.{u}} {i : A ⟶ B} {g : A ⟶ D} {l : B ⟶ P} {r : D ⟶ P}

private lemma isEquivalence_of_core_factorization {X Y T : SSet.{u}} {f : T ⟶ X}
    {p : X ⟶ Y} {a : T ⟶ Y.core} (h : f ≫ p = a ≫ Y.core.ι) (e : T _⦋1⦌) :
    ((Edge.mk' (f.app _ e)).map p).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) e)).mpr
      ((core.isEquivalence (Edge.mk' (a.app _ e))).map Y.core.ι)

/-- The cores of the four function complexes into a quasicategory form a pullback. -/
theorem isPullback_core_map_pre_app (sq : IsPushout i g l r) (C : SSet.{u}) [Quasicategory C] :
    IsPullback (core.map ((pre l).app C)) (core.map ((pre r).app C))
      (core.map ((pre i).app C)) (core.map ((pre g).app C)) := by
  have pb := sq.isPullback_pre_app C
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [← core.map_comp, ← core.map_comp, pb.w]
  · intro T a b h k
    apply (cancel_mono ((ihom P).obj C).core.ι).mp
    apply pb.hom_ext
    · rw [Category.assoc, ← core.map_ι, ← Category.assoc, h, Category.assoc, core.map_ι,
        ← Category.assoc]
    · rw [Category.assoc, ← core.map_ι, ← Category.assoc, k, Category.assoc, core.map_ι,
        ← Category.assoc]
  · intro T a b h
    have hc : (a ≫ ((ihom B).obj C).core.ι) ≫ (pre i).app C =
          (b ≫ ((ihom D).obj C).core.ι) ≫ (pre g).app C := by
        rw [Category.assoc, ← core.map_ι, ← Category.assoc, h, Category.assoc,
          core.map_ι, ← Category.assoc]
    let m := pb.lift _ _ hc
    have hl : m ≫ (pre l).app C = a ≫ ((ihom B).obj C).core.ι := pb.lift_fst _ _ hc
    have hr : m ≫ (pre r).app C = b ≫ ((ihom D).obj C).core.ι := pb.lift_snd _ _ hc
    have hm : Subcomplex.range m ≤ ((ihom P).obj C).core := by
      refine (range_le_core_iff _).mpr fun e ↦ Edge.isEquivalence_of_isPushout sq _
        (isEquivalence_of_core_factorization hl e) (isEquivalence_of_core_factorization hr e)
    refine ⟨Subcomplex.lift m hm, ?_, ?_⟩
    · rw [← cancel_mono ((ihom B).obj C).core.ι, Category.assoc, core.map_ι,
        Subcomplex.lift_ι_assoc, hl]
    · rw [← cancel_mono ((ihom D).obj C).core.ι, Category.assoc, core.map_ι,
        Subcomplex.lift_ι_assoc, hr]

/-- Cobase change along a monomorphism preserves categorical equivalences. -/
theorem categoricalEquivalences_of_isPushout (sq : IsPushout i g l r) [Mono i]
    (hg : categoricalEquivalences g) : categoricalEquivalences l := by
  intro C hC
  have := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).mpr
    ((categoricalEquivalences_iff_core_pre_app g).mp hg C)
  have := isWeakHomotopyEquivalence_fst_of_isPullback (isPullback_core_map_pre_app sq C)
  exact IsWeakHomotopyEquivalence.bijective_mapπ₀ _

/-- The pushout-product of monomorphisms is a categorical equivalence if either factor is. -/
theorem categoricalEquivalences_pushoutObjObjι {j : D ⟶ P}
    (sq : (curriedTensor SSet).PushoutObjObj i j) [Mono i] [Mono j]
    (h : categoricalEquivalences i ∨ categoricalEquivalences j) :
    categoricalEquivalences sq.ι := by
  have : Mono (i ▷ D) := (tensorRight D).map_mono i
  have : Mono (A ◁ j) := (tensorLeft A).map_mono j
  have po : IsPushout (i ▷ D) (A ◁ j) sq.inl sq.inr := sq.isPushout
  rcases h with hi | hj
  · apply categoricalEquivalences.of_precomp sq.inr _
      (categoricalEquivalences_of_isPushout po.flip (categoricalEquivalences.whiskerRight hi D))
    rw [sq.inr_ι]
    exact categoricalEquivalences.whiskerRight hi P
  · apply categoricalEquivalences.of_precomp sq.inl _
      (categoricalEquivalences_of_isPushout po (categoricalEquivalences.whiskerLeft A hj))
    rw [sq.inl_ι]
    exact categoricalEquivalences.whiskerLeft B hj

private lemma lift_relative_restriction {p : D ⟶ P} [Mono i] (hp : isofibrations p)
    (sq : internalHom.PullbackObjObj i p) {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j]
    (h : categoricalEquivalences i ∨ categoricalEquivalences j) :
    HasLiftingProperty j sq.π := by
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff t sq]
  have : Mono (Arrow.mk i).hom := ‹Mono i›
  have : Mono (Arrow.mk j).hom := ‹Mono j›
  exact hp _ ⟨inferInstanceAs (Mono (Arrow.mk i □ Arrow.mk j).hom),
    categoricalEquivalences_pushoutObjObjι t h⟩

/-- For an isofibration, the relative restriction to a subcomplex is an isofibration. -/
theorem isofibrations_pullbackObjObjπ {p : D ⟶ P} [Mono i] (hp : isofibrations p)
    (sq : internalHom.PullbackObjObj i p) : isofibrations sq.π := by
  rintro X Y j ⟨hj, he⟩
  have : Mono j := hj
  exact lift_relative_restriction hp sq j (.inr he)

/-- Along a monic categorical equivalence, relative restriction for an isofibration
is a trivial Kan fibration. -/
theorem rlp_monomorphisms_pullbackObjObjπ_of_isofibrations {p : D ⟶ P} [Mono i]
    (hi : categoricalEquivalences i) (hp : isofibrations p)
    (sq : internalHom.PullbackObjObj i p) : (monomorphisms SSet).rlp sq.π := by
  intro X Y j (_ : Mono j)
  exact lift_relative_restriction hp sq j (.inl hi)

/-- Restricting diagrams in a quasicategory along a monic categorical equivalence
is a trivial Kan fibration. -/
theorem categoricalEquivalences.rlp_monomorphisms_pre_app [Mono i]
    (hi : categoricalEquivalences i) (C : SSet.{u}) [Quasicategory C] :
    (monomorphisms SSet).rlp ((pre i).app C) :=
  rlp_monomorphisms_pullbackObjObjπ_of_isofibrations hi
    ((isofibrations_iff_of_isTerminal _ Limits.terminalIsTerminal).mpr ‹Quasicategory C›)
    (Functor.PullbackObjObj.ofIsTerminal internalHom i (Limits.terminal.from C)
      Limits.terminalIsTerminal)

end SSet
