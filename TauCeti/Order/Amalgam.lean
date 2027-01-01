/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Amalgams of linear orders

Given two linear orders that extend a common linear order, the amalgam is their disjoint union
with the common base identified. A point is compared first by the set of base elements weakly below
it. In a common cut, new points of the first factor precede new points of the second; this choice is
construction data.

## Main definitions

* `TauCeti.linearOrderAmalgamCarrier`: the carrier of the amalgam.
* `TauCeti.linearOrderAmalgamGlue`: the map of the second factor into the amalgam.
* `TauCeti.linearOrderAmalgamLE` and `TauCeti.linearOrderAmalgam`: the linear order on the amalgam.

## Main results

* `TauCeti.linearOrderAmalgamLE_inl_inl` and `TauCeti.linearOrderAmalgamLE_glue_glue`: the amalgam
  restricts to the given orders.
* `TauCeti.range_inl_inter_range_linearOrderAmalgamGlue`: the factors meet exactly in the base.
-/

public section

universe w

open Set

namespace TauCeti

variable {A B C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C]

/-- The carrier of the strong amalgam of two linear orders over a common base: the first factor
together with the points of the second factor outside the base. -/
abbrev linearOrderAmalgamCarrier (_f : A ↪o B) (g : A ↪o C) : Type w :=
  B ⊕ {c : C // c ∉ range g}

/-- The carrier of the strong amalgam is the sum of the first factor and the new points of the
second. -/
theorem linearOrderAmalgamCarrier_def (f : A ↪o B) (g : A ↪o C) :
    linearOrderAmalgamCarrier f g = (B ⊕ {c : C // c ∉ range g}) :=
  (rfl)

variable (f : A ↪o B) (g : A ↪o C)

open Classical in
/-- The image of a point of the second factor in the amalgam carrier: base points are sent to the
corresponding points of the first factor, and all other points are kept. -/
noncomputable def linearOrderAmalgamGlue (c : C) : linearOrderAmalgamCarrier f g :=
  (Sum.map (fun x : range g => f ((Equiv.ofInjective g g.injective).symm x))
    (id : ↥(range g)ᶜ → ↥(range g)ᶜ) ∘ (Equiv.Set.sumCompl (range g)).symm) c

/-- The base elements weakly below a point of the amalgam, read in the factor that contains it. -/
def linearOrderAmalgamCut (q : linearOrderAmalgamCarrier f g) : Set A :=
  match q with
  | .inl b => {a | f a ≤ b}
  | .inr c => {a | g a ≤ (c : C)}

/-- Comparison of two amalgam points by cuts of the base. Within one factor the original order is
used when the cuts agree; between different factors the first factor precedes the second. -/
def linearOrderAmalgamLE (q r : linearOrderAmalgamCarrier f g) : Prop :=
  linearOrderAmalgamCut f g q ⊂ linearOrderAmalgamCut f g r ∨
    linearOrderAmalgamCut f g q = linearOrderAmalgamCut f g r ∧ toLex q ≤ toLex r

/-- The amalgam comparison: strictly nested cuts, or equal cuts compared within the factor. -/
theorem linearOrderAmalgamLE_def (q r : linearOrderAmalgamCarrier f g) :
    linearOrderAmalgamLE f g q r ↔
      linearOrderAmalgamCut f g q ⊂ linearOrderAmalgamCut f g r ∨
        linearOrderAmalgamCut f g q = linearOrderAmalgamCut f g r ∧ toLex q ≤ toLex r :=
  Iff.rfl

@[simp]
theorem linearOrderAmalgamCut_inl (b : B) :
    linearOrderAmalgamCut f g (.inl b) = {a | f a ≤ b} := by
  rw [linearOrderAmalgamCut]

@[simp]
theorem linearOrderAmalgamCut_inr (c : {c : C // c ∉ range g}) :
    linearOrderAmalgamCut f g (.inr c) = {a | g a ≤ (c : C)} := by
  rw [linearOrderAmalgamCut]

@[simp]
theorem linearOrderAmalgamGlue_apply_self (a : A) :
    linearOrderAmalgamGlue f g (g a) = .inl (f a) := by
  classical
  rw [linearOrderAmalgamGlue, Function.comp_apply,
    Equiv.Set.sumCompl_symm_apply_of_mem (mem_range_self a), Sum.map_inl]
  exact congrArg Sum.inl (congrArg f (Equiv.ofInjective_symm_apply g.injective a))

@[simp]
theorem linearOrderAmalgamGlue_of_notMem {c : C} (hc : c ∉ range g) :
    linearOrderAmalgamGlue f g c = .inr ⟨c, hc⟩ := by
  classical
  rw [linearOrderAmalgamGlue, Function.comp_apply,
    Equiv.Set.sumCompl_symm_apply_of_notMem hc, Sum.map_inr]
  rfl

theorem linearOrderAmalgamGlue_injective :
    Function.Injective (linearOrderAmalgamGlue f g) := by
  classical
  exact (Sum.map_injective.2
    ⟨f.injective.comp (Equiv.ofInjective g g.injective).symm.injective,
      Function.injective_id (α := ↥(range g)ᶜ)⟩).comp
        (Equiv.Set.sumCompl (range g)).symm.injective

/-- The first factor and the image of the second factor meet exactly in the image of the base. -/
theorem range_inl_inter_range_linearOrderAmalgamGlue :
    range (Sum.inl : B → linearOrderAmalgamCarrier f g) ∩
        range (linearOrderAmalgamGlue f g) =
      range (fun a => (Sum.inl (f a) : linearOrderAmalgamCarrier f g)) := by
  classical
  have hr : range (linearOrderAmalgamGlue f g) =
      range (Sum.map (fun x : range g => f ((Equiv.ofInjective g g.injective).symm x))
        (id : ↥(range g)ᶜ → ↥(range g)ᶜ)) :=
    EquivLike.range_comp _ _
  have hi : range (Sum.inl : B → linearOrderAmalgamCarrier f g) ∩
      range (linearOrderAmalgamGlue f g) =
      range (fun x : range g =>
        (Sum.inl (f ((Equiv.ofInjective g g.injective).symm x)) :
          linearOrderAmalgamCarrier f g)) := by
    rw [hr]
    ext z
    constructor
    · rintro ⟨⟨b, rfl⟩, ⟨x | x, hx⟩⟩
      · exact ⟨x, hx⟩
      · cases hx
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨.inl x, rfl⟩⟩
  rw [hi, ← (rangeFactorization_surjective (f := ⇑g)).range_comp]
  congr 1
  funext a
  exact congrArg Sum.inl (congrArg f (Equiv.ofInjective_symm_apply g.injective a))

/-- The cut of the image of a point of the second factor is its cut in that factor. -/
@[simp]
theorem linearOrderAmalgamCut_linearOrderAmalgamGlue (c : C) :
    linearOrderAmalgamCut f g (linearOrderAmalgamGlue f g c) = {a | g a ≤ c} := by
  by_cases hc : c ∈ range g
  · obtain ⟨a, rfl⟩ := hc
    rw [linearOrderAmalgamGlue_apply_self, linearOrderAmalgamCut_inl]
    ext a'
    exact f.le_iff_le.trans g.le_iff_le.symm
  · rw [linearOrderAmalgamGlue_of_notMem f g hc, linearOrderAmalgamCut_inr]

/-- Comparing values of a monotone map first, and then using a tie-breaking relation that agrees
with the original order on equal values, recovers the original linear order. -/
theorem _root_.Monotone.lt_or_eq_and_iff {X T : Type*} [LinearOrder X] [PartialOrder T]
    {p : X → T} (hp : Monotone p) {x y : X} {R : Prop}
    (hR : p x = p y → (R ↔ x ≤ y)) :
    (p x < p y ∨ p x = p y ∧ R) ↔ x ≤ y := by
  constructor
  · rintro (h | ⟨he, hr⟩)
    · by_contra hxy
      exact h.not_ge (hp (le_of_not_ge hxy))
    · exact (hR he).1 hr
  · intro h
    rcases (hp h).eq_or_lt with he | hl
    · exact .inr ⟨he, (hR he).2 h⟩
    · exact .inl hl

/-- The order of the amalgam restricts to the order of the first factor. -/
@[simp]
theorem linearOrderAmalgamLE_inl_inl (b b' : B) :
    linearOrderAmalgamLE f g (.inl b) (.inl b') ↔ b ≤ b' := by
  rw [linearOrderAmalgamLE_def, Sum.Lex.inl_le_inl_iff]
  refine Monotone.lt_or_eq_and_iff (p := fun b : B => linearOrderAmalgamCut f g (.inl b))
    ?_ (fun _ => Iff.rfl)
  intro x y h a ha
  simp only [linearOrderAmalgamCut_inl, mem_ofPred_eq] at ha ⊢
  exact le_trans ha h

/-- The order of the amalgam restricts to the order of the second factor. -/
@[simp]
theorem linearOrderAmalgamLE_glue_glue (c c' : C) :
    linearOrderAmalgamLE f g (linearOrderAmalgamGlue f g c) (linearOrderAmalgamGlue f g c') ↔
      c ≤ c' := by
  rw [linearOrderAmalgamLE_def, linearOrderAmalgamCut_linearOrderAmalgamGlue,
    linearOrderAmalgamCut_linearOrderAmalgamGlue]
  refine Monotone.lt_or_eq_and_iff (p := fun c : C => {a | g a ≤ c})
    (fun _ _ h _ ha => le_trans ha h) ?_
  intro he
  by_cases hc : c ∈ range g <;> by_cases hc' : c' ∈ range g
  · obtain ⟨a, rfl⟩ := hc
    obtain ⟨a', rfl⟩ := hc'
    simp only [linearOrderAmalgamGlue_apply_self, Sum.Lex.inl_le_inl_iff]
    exact f.le_iff_le.trans g.le_iff_le.symm
  · obtain ⟨a, rfl⟩ := hc
    rw [linearOrderAmalgamGlue_apply_self, linearOrderAmalgamGlue_of_notMem f g hc']
    have ha : a ∈ {z | g z ≤ c'} := by
      rw [← he]
      exact le_refl (g a)
    exact iff_of_true (Sum.Lex.inl_le_inr _ _) ha
  · obtain ⟨a', rfl⟩ := hc'
    rw [linearOrderAmalgamGlue_apply_self, linearOrderAmalgamGlue_of_notMem f g hc]
    refine iff_of_false (fun h => Sum.Lex.not_inr_le_inl h) ?_
    intro h
    have ha : a' ∈ {z | g z ≤ c} := by
      rw [he]
      exact le_refl (g a')
    exact hc ⟨a', le_antisymm ha h⟩
  · rw [linearOrderAmalgamGlue_of_notMem f g hc, linearOrderAmalgamGlue_of_notMem f g hc',
      Sum.Lex.inr_le_inr_iff]
    exact Iff.rfl

/-- When two points from different factors outside the base determine the same cut, the point of
the first factor precedes the point of the second. -/
theorem linearOrderAmalgamLE_inl_inr_of_cut_eq {b : B} {c : {c : C // c ∉ range g}}
    (h : linearOrderAmalgamCut f g (.inl b) = linearOrderAmalgamCut f g (.inr c)) :
    linearOrderAmalgamLE f g (.inl b) (.inr c) ∧
      ¬ linearOrderAmalgamLE f g (.inr c) (.inl b) := by
  rw [linearOrderAmalgamLE_def, linearOrderAmalgamLE_def, h]
  exact ⟨.inr ⟨rfl, Sum.Lex.inl_le_inr _ _⟩, fun h => h.elim (lt_irrefl _)
    (fun h' => Sum.Lex.not_inr_le_inl h'.2)⟩

/-- The cut determined by an amalgam point, bundled as a lower set. -/
private def cut (q : linearOrderAmalgamCarrier f g) : LowerSet A where
  carrier := linearOrderAmalgamCut f g q
  lower' := by
    intro a b hab hb
    rcases q with q | q
    · exact le_trans (f.monotone hab) hb
    · exact le_trans (g.monotone hab) hb

/-- The linear order on the amalgam of the linear orders `B` and `C` along embeddings of the
linear order `A` into both. The relation is `linearOrderAmalgamLE`. -/
@[instance_reducible]
noncomputable def linearOrderAmalgam :
    LinearOrder (linearOrderAmalgamCarrier f g) :=
  LinearOrder.lift'
    (fun q : linearOrderAmalgamCarrier f g => toLex (cut f g q, toLex q))
    (fun q r h => by
      have h' := toLex.injective h
      exact toLex.injective (congrArg Prod.snd h'))

@[simp]
theorem linearOrderAmalgam_le (q r : linearOrderAmalgamCarrier f g) :
    @LE.le _ (linearOrderAmalgam f g).toLE q r ↔ linearOrderAmalgamLE f g q r := by
  -- The lifted order compares the lexicographic pairs consisting of the cut and the point.
  change toLex (cut f g q, toLex q) ≤ toLex (cut f g r, toLex r) ↔ _
  rw [Prod.Lex.toLex_le_toLex, linearOrderAmalgamLE_def]
  exact or_congr Iff.rfl (and_congr_left' ⟨fun h => congrArg (fun t : LowerSet A => (t : Set A)) h,
    fun h => LowerSet.ext h⟩)


end TauCeti
