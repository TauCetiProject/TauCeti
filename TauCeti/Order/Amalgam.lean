/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Sum.Order
import TauCeti.Data.Set.Image
import TauCeti.Order.Monotone.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Basic.Finite.Sum

/-!
# Amalgams of linear orders

Given two linear orders that extend a common linear order, the amalgam is their disjoint union
with the common base identified. A point is compared first by the set of base elements weakly below
it. In a common cut, new points of the first factor precede new points of the second; this choice is
construction data.

## Main definitions

* `TauCeti.linearOrderAmalgamCarrier`: the carrier of the amalgam.
* `TauCeti.linearOrderAmalgamInl` and `TauCeti.linearOrderAmalgamGlue`: the maps of the two factors
  into the amalgam.
* `TauCeti.linearOrderAmalgam`: the linear order on the amalgam.

## Main results

* `TauCeti.linearOrderAmalgamInl_le_linearOrderAmalgamInl_iff` and
  `TauCeti.linearOrderAmalgamGlue_le_linearOrderAmalgamGlue_iff`: the amalgam restricts to the given
  orders.
* `TauCeti.range_linearOrderAmalgamInl_inter_range_linearOrderAmalgamGlue`:
  the factors meet exactly in the base.
-/

public section

universe w

open Set

namespace TauCeti

variable {A B C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C]

/-- The carrier of the strong amalgam of two linear orders over a common base: the first factor
together with the points of the second factor outside the base. It is a distinct type, carrying
the amalgam order rather than the disjoint-sum order. -/
-- Expose the type synonym for compilation; it remains a non-reducible definition.
@[expose]
def linearOrderAmalgamCarrier (_f : A ↪o B) (g : A ↪o C) : Type w :=
  B ⊕ {c : C // c ∉ range g}

variable (f : A ↪o B) (g : A ↪o C)

/-- The equivalence between the amalgam carrier and the sum of the first factor and the new points
of the second factor. -/
def linearOrderAmalgamEquiv :
    linearOrderAmalgamCarrier f g ≃ (B ⊕ {c : C // c ∉ range g}) :=
  Equiv.refl _

/-- The inclusion of the first factor into the amalgam carrier. -/
def linearOrderAmalgamInl (b : B) : linearOrderAmalgamCarrier f g :=
  (linearOrderAmalgamEquiv f g).symm (.inl b)

/-- The inclusion into the amalgam carrier of the points of the second factor outside the base. -/
def linearOrderAmalgamInr (c : {c : C // c ∉ range g}) : linearOrderAmalgamCarrier f g :=
  (linearOrderAmalgamEquiv f g).symm (.inr c)

@[simp]
theorem linearOrderAmalgamEquiv_linearOrderAmalgamInl (b : B) :
    linearOrderAmalgamEquiv f g (linearOrderAmalgamInl f g b) = .inl b :=
  (rfl)

@[simp]
theorem linearOrderAmalgamEquiv_linearOrderAmalgamInr (c : {c : C // c ∉ range g}) :
    linearOrderAmalgamEquiv f g (linearOrderAmalgamInr f g c) = .inr c :=
  (rfl)

/-- The inclusion of the first factor into the amalgam is injective. -/
theorem linearOrderAmalgamInl_injective : Function.Injective (linearOrderAmalgamInl f g) := by
  intro b b' h
  simpa using congrArg (linearOrderAmalgamEquiv f g) h

@[simp]
theorem linearOrderAmalgamInl_ne_linearOrderAmalgamInr (b : B)
    (c : {c : C // c ∉ range g}) :
    linearOrderAmalgamInl f g b ≠ linearOrderAmalgamInr f g c := by
  intro h
  simpa using congrArg (linearOrderAmalgamEquiv f g) h

/-- The amalgam of finite linear orders is finite. -/
instance instFiniteLinearOrderAmalgamCarrier {α β γ : Type w}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] {f : α ↪o β} {g : α ↪o γ}
    [Finite β] [Finite γ] : Finite (linearOrderAmalgamCarrier f g) :=
  Finite.of_equiv _ (linearOrderAmalgamEquiv f g).symm

open Classical in
/-- The image of a point of the second factor in the amalgam carrier: base points are sent to the
corresponding points of the first factor, and all other points are kept. -/
noncomputable def linearOrderAmalgamGlue (c : C) : linearOrderAmalgamCarrier f g :=
  (linearOrderAmalgamEquiv f g).symm
    ((Sum.map (fun x : range g => f ((Equiv.ofInjective g g.injective).symm x))
      (id : ↥(range g)ᶜ → ↥(range g)ᶜ) ∘ (Equiv.Set.sumCompl (range g)).symm) c)

/-- The base elements weakly below a point of the amalgam, read in the factor that contains it. -/
def linearOrderAmalgamCut (q : linearOrderAmalgamCarrier f g) : Set A :=
  match linearOrderAmalgamEquiv f g q with
  | .inl b => {a | f a ≤ b}
  | .inr c => {a | g a ≤ (c : C)}

@[simp]
theorem linearOrderAmalgamCut_inl (b : B) :
    linearOrderAmalgamCut f g (linearOrderAmalgamInl f g b) = {a | f a ≤ b} := by
  rw [linearOrderAmalgamCut, linearOrderAmalgamEquiv_linearOrderAmalgamInl]

@[simp]
theorem linearOrderAmalgamCut_inr (c : {c : C // c ∉ range g}) :
    linearOrderAmalgamCut f g (linearOrderAmalgamInr f g c) = {a | g a ≤ (c : C)} := by
  rw [linearOrderAmalgamCut, linearOrderAmalgamEquiv_linearOrderAmalgamInr]

@[simp]
theorem linearOrderAmalgamGlue_apply_self (a : A) :
    linearOrderAmalgamGlue f g (g a) = linearOrderAmalgamInl f g (f a) := by
  classical
  rw [linearOrderAmalgamGlue, Function.comp_apply,
    Equiv.Set.sumCompl_symm_apply_of_mem (mem_range_self a), Sum.map_inl]
  exact congrArg (linearOrderAmalgamInl f g)
    (congrArg f (Equiv.ofInjective_symm_apply g.injective a))

@[simp]
theorem linearOrderAmalgamGlue_of_notMem {c : C} (hc : c ∉ range g) :
    linearOrderAmalgamGlue f g c = linearOrderAmalgamInr f g ⟨c, hc⟩ := by
  classical
  rw [linearOrderAmalgamGlue, Function.comp_apply,
    Equiv.Set.sumCompl_symm_apply_of_notMem hc, Sum.map_inr]
  rfl

theorem linearOrderAmalgamGlue_injective :
    Function.Injective (linearOrderAmalgamGlue f g) := by
  classical
  exact (linearOrderAmalgamEquiv f g).symm.injective.comp
    ((Sum.map_injective.2
      ⟨f.injective.comp (Equiv.ofInjective g g.injective).symm.injective,
        Function.injective_id (α := ↥(range g)ᶜ)⟩).comp
          (Equiv.Set.sumCompl (range g)).symm.injective)

/-- The first factor and the image of the second factor meet exactly in the image of the base. -/
theorem range_linearOrderAmalgamInl_inter_range_linearOrderAmalgamGlue :
    range (linearOrderAmalgamInl f g) ∩ range (linearOrderAmalgamGlue f g) =
      range (fun a => linearOrderAmalgamInl f g (f a)) := by
  classical
  let φ : range g → B := fun x => f ((Equiv.ofInjective g g.injective).symm x)
  let e := linearOrderAmalgamEquiv f g
  have hglue : e ∘ linearOrderAmalgamGlue f g =
      Sum.map φ (id : ↥(range g)ᶜ → ↥(range g)ᶜ) ∘ (Equiv.Set.sumCompl (range g)).symm := rfl
  apply e.injective.image_injective
  rw [image_inter e.injective, ← range_comp, ← range_comp, ← range_comp, hglue,
    EquivLike.range_comp]
  change range (Sum.inl : B → B ⊕ {c : C // c ∉ range g}) ∩
      range (Sum.map φ (id : ↥(range g)ᶜ → ↥(range g)ᶜ)) =
      range (fun a => (Sum.inl (f a) : B ⊕ {c : C // c ∉ range g}))
  rw [Set.range_inl_inter_range_map,
    ← (rangeFactorization_surjective (f := ⇑g)).range_comp]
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

/-- The cut determined by an amalgam point, bundled as a lower set. -/
def linearOrderAmalgamCutLowerSet (q : linearOrderAmalgamCarrier f g) : LowerSet A where
  carrier := linearOrderAmalgamCut f g q
  lower' := by
    intro a b hab hb
    rcases h : linearOrderAmalgamEquiv f g q with q' | q'
    · simp only [linearOrderAmalgamCut, h, mem_ofPred_eq] at hb ⊢
      exact le_trans (f.monotone hab) hb
    · simp only [linearOrderAmalgamCut, h, mem_ofPred_eq] at hb ⊢
      exact le_trans (g.monotone hab) hb

/-- The linear order on the amalgam of the linear orders `B` and `C` along embeddings of the
linear order `A` into both. -/
noncomputable instance linearOrderAmalgam :
    LinearOrder (linearOrderAmalgamCarrier f g) :=
  LinearOrder.lift'
    (fun q : linearOrderAmalgamCarrier f g =>
      toLex (linearOrderAmalgamCutLowerSet f g q, toLex (linearOrderAmalgamEquiv f g q)))
    (fun q r h => by
      have h' := toLex.injective h
      exact (linearOrderAmalgamEquiv f g).injective
        (toLex.injective (congrArg Prod.snd h')))

/-- Amalgam points are compared first by the cuts they determine and then lexicographically. -/
theorem linearOrderAmalgam_le_iff (q r : linearOrderAmalgamCarrier f g) :
    q ≤ r ↔
      linearOrderAmalgamCut f g q ⊂ linearOrderAmalgamCut f g r ∨
        linearOrderAmalgamCut f g q = linearOrderAmalgamCut f g r ∧
          toLex (linearOrderAmalgamEquiv f g q) ≤ toLex (linearOrderAmalgamEquiv f g r) := by
  -- The lifted order compares the lexicographic pairs consisting of the cut and the point.
  change toLex (linearOrderAmalgamCutLowerSet f g q, toLex (linearOrderAmalgamEquiv f g q)) ≤
    toLex (linearOrderAmalgamCutLowerSet f g r, toLex (linearOrderAmalgamEquiv f g r)) ↔ _
  rw [Prod.Lex.toLex_le_toLex]
  exact or_congr Iff.rfl (and_congr_left' ⟨fun h => congrArg (fun t : LowerSet A => (t : Set A)) h,
    fun h => LowerSet.ext h⟩)

/-- The order of the amalgam restricts to the order of the first factor. -/
@[simp]
theorem linearOrderAmalgamInl_le_linearOrderAmalgamInl_iff (b b' : B) :
    linearOrderAmalgamInl f g b ≤ linearOrderAmalgamInl f g b' ↔ b ≤ b' := by
  rw [linearOrderAmalgam_le_iff, linearOrderAmalgamEquiv_linearOrderAmalgamInl,
    linearOrderAmalgamEquiv_linearOrderAmalgamInl, Sum.Lex.inl_le_inl_iff]
  refine Monotone.lt_or_eq_and_iff
    (p := fun b : B => linearOrderAmalgamCut f g (linearOrderAmalgamInl f g b))
    ?_ (fun _ => Iff.rfl)
  intro x y h a ha
  simp only [linearOrderAmalgamCut_inl, mem_ofPred_eq] at ha ⊢
  exact le_trans ha h

/-- The order of the amalgam restricts to the order of the second factor. -/
@[simp]
theorem linearOrderAmalgamGlue_le_linearOrderAmalgamGlue_iff (c c' : C) :
    linearOrderAmalgamGlue f g c ≤ linearOrderAmalgamGlue f g c' ↔ c ≤ c' := by
  rw [linearOrderAmalgam_le_iff, linearOrderAmalgamCut_linearOrderAmalgamGlue,
    linearOrderAmalgamCut_linearOrderAmalgamGlue]
  refine Monotone.lt_or_eq_and_iff (p := fun c : C => {a | g a ≤ c})
    (fun _ _ h _ ha => le_trans ha h) ?_
  intro he
  by_cases hc : c ∈ range g <;> by_cases hc' : c' ∈ range g
  · obtain ⟨a, rfl⟩ := hc
    obtain ⟨a', rfl⟩ := hc'
    simp only [linearOrderAmalgamGlue_apply_self,
      linearOrderAmalgamEquiv_linearOrderAmalgamInl, Sum.Lex.inl_le_inl_iff]
    exact f.le_iff_le.trans g.le_iff_le.symm
  · obtain ⟨a, rfl⟩ := hc
    rw [linearOrderAmalgamGlue_apply_self, linearOrderAmalgamGlue_of_notMem f g hc',
      linearOrderAmalgamEquiv_linearOrderAmalgamInl,
      linearOrderAmalgamEquiv_linearOrderAmalgamInr]
    have ha : a ∈ {z | g z ≤ c'} := by
      rw [← he]
      exact le_refl (g a)
    exact iff_of_true (Sum.Lex.inl_le_inr _ _) ha
  · obtain ⟨a', rfl⟩ := hc'
    rw [linearOrderAmalgamGlue_apply_self, linearOrderAmalgamGlue_of_notMem f g hc,
      linearOrderAmalgamEquiv_linearOrderAmalgamInl,
      linearOrderAmalgamEquiv_linearOrderAmalgamInr]
    refine iff_of_false (fun h => Sum.Lex.not_inr_le_inl h) ?_
    intro h
    have ha : a' ∈ {z | g z ≤ c} := by
      rw [he]
      exact le_refl (g a')
    exact hc ⟨a', le_antisymm ha h⟩
  · rw [linearOrderAmalgamGlue_of_notMem f g hc, linearOrderAmalgamGlue_of_notMem f g hc',
      linearOrderAmalgamEquiv_linearOrderAmalgamInr,
      linearOrderAmalgamEquiv_linearOrderAmalgamInr, Sum.Lex.inr_le_inr_iff]
    exact Iff.rfl

/-- When two points from different factors outside the base determine the same cut, the point of
the first factor precedes the point of the second. -/
theorem linearOrderAmalgamInl_le_linearOrderAmalgamInr_of_cut_eq {b : B}
    {c : {c : C // c ∉ range g}}
    (h : linearOrderAmalgamCut f g (linearOrderAmalgamInl f g b) =
      linearOrderAmalgamCut f g (linearOrderAmalgamInr f g c)) :
    linearOrderAmalgamInl f g b ≤ linearOrderAmalgamInr f g c := by
  rw [linearOrderAmalgam_le_iff, h]
  exact .inr ⟨rfl, Sum.Lex.inl_le_inr _ _⟩

/-- When two points from different factors outside the base determine the same cut, the point of
the second factor does not precede the point of the first. -/
theorem not_linearOrderAmalgamInr_le_linearOrderAmalgamInl_of_cut_eq {b : B}
    {c : {c : C // c ∉ range g}}
    (h : linearOrderAmalgamCut f g (linearOrderAmalgamInl f g b) =
      linearOrderAmalgamCut f g (linearOrderAmalgamInr f g c)) :
    ¬ linearOrderAmalgamInr f g c ≤ linearOrderAmalgamInl f g b := by
  rw [linearOrderAmalgam_le_iff, h]
  exact fun h => h.elim (lt_irrefl _) (fun h' => Sum.Lex.not_inr_le_inl h'.2)

end TauCeti
