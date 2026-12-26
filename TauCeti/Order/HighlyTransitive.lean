/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Algebra.Order.Field.Cardinality
import TauCeti.Order.Hom.Set

/-!
# Highly order-transitive linear orders

A linear order `J` is *highly order-transitive* if any two increasing tuples in `J` of the same
finite length are conjugate under an order automorphism of `J`. Such orders index sequences of
indiscernibles: in a structure built functorially from `J`, an automorphism of `J` carries the
elements named by one increasing tuple of indices to those named by any other.

It is enough to move points, and pairs with a common first point
(`TauCeti.highlyOrderTransitive_iff`): a tuple is moved one point at a time from left to right, and
the automorphism that moves the next point is glued to the identity at the last point already
placed. In an ordered division ring affine maps move points and pairs, so every ordered division
ring is highly order-transitive. As there are ordered fields of every infinite cardinality, there
are highly order-transitive orders of every infinite cardinality.

## Main definitions

* `TauCeti.HighlyOrderTransitive J`: any two increasing tuples in `J` of the same finite length are
  conjugate under an order automorphism of `J`.

## Main results

* `TauCeti.highlyOrderTransitive_iff`: the criterion in terms of points and pairs.
* `TauCeti.HighlyOrderTransitive.noMinOrder`, `TauCeti.HighlyOrderTransitive.noMaxOrder` and
  `TauCeti.HighlyOrderTransitive.denselyOrdered`: a highly order-transitive order with at least two
  points is dense without endpoints.
* `TauCeti.HighlyOrderTransitive.of_divisionRing`: ordered division rings, and in particular
  ordered fields, are highly order-transitive.
* `TauCeti.exists_highlyOrderTransitive`: every infinite cardinal is the cardinality of a highly
  order-transitive order.
* `TauCeti.exists_highlyOrderTransitive_iff`: the cardinalities of highly order-transitive orders
  are `0`, `1` and the infinite cardinals.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, lecture notes, University of Illinois at
  Chicago, Fall 2013, Exercise 5.12, p. 59; published as Lecture Notes in Logic 46, Cambridge
  University Press, 2016, Chapter 5. The exercise asks for a highly order-transitive order of every
  cardinality `κ`, with the hint that ordered fields are highly order-transitive. It fails for
  finite `κ ≥ 2`, and `TauCeti.exists_highlyOrderTransitive_iff` gives the exact range. The proofs
  here, by the reduction to points and pairs and by Hahn series, are not taken from the notes.
* C. Freer, `cameronfreer/infinitary-logic` (Apache-2.0) at commit
  `518a366cba97b1ae8c4dc64a297a396939bc3e0b`, `InfinitaryLogic/Methods/HighlyOrderTransitive.lean`,
  `HighlyTransitiveField.lean` and `HighlyTransitiveExistence.lean`: an earlier formalization of
  the definition, of the case of ordered fields and of existence in every infinite cardinality. It
  also places one point at a time, by an affine map above the last point placed. Here that step is
  the criterion by points and pairs for any linear order, the algebraic case is stated for division
  rings, and the exact range of cardinalities is determined.
-/

public section

open Cardinal

universe u

namespace TauCeti

variable {J K : Type*} [LinearOrder J] [LinearOrder K]

/-- A linear order `J` is *highly order-transitive* if for every `n` and all increasing `n`-tuples
`s` and `t` in `J`, some order automorphism of `J` carries `s` to `t`. -/
def HighlyOrderTransitive (J : Type*) [LinearOrder J] : Prop :=
  ∀ (n : ℕ) (s t : Fin n ↪o J), ∃ e : J ≃o J, ∀ i, e (s i) = t i

/-- A linear order `J` is highly order-transitive if and only if for every `n` and all increasing
`n`-tuples `s` and `t` in `J`, some order automorphism of `J` carries `s` to `t`. -/
theorem highlyOrderTransitive_def :
    HighlyOrderTransitive J ↔ ∀ (n : ℕ) (s t : Fin n ↪o J), ∃ e : J ≃o J, ∀ i, e (s i) = t i :=
  Iff.rfl

namespace HighlyOrderTransitive

/-- In a highly order-transitive order any point is carried to any other by an automorphism. -/
theorem exists_apply_eq (h : HighlyOrderTransitive J) (a b : J) : ∃ e : J ≃o J, e a = b := by
  obtain ⟨e, he⟩ := h 1 (.ofStrictMono (fun _ ↦ a) (Subsingleton.strictMono _))
    (.ofStrictMono (fun _ ↦ b) (Subsingleton.strictMono _))
  exact ⟨e, by simpa using he 0⟩

/-- In a highly order-transitive order any increasing pair is carried to any other by an
automorphism. -/
theorem exists_apply_eq_apply_eq (h : HighlyOrderTransitive J) {a b c d : J} (hab : a < b)
    (hcd : c < d) : ∃ e : J ≃o J, e a = c ∧ e b = d := by
  obtain ⟨e, he⟩ := h 2 (.ofStrictMono ![a, b] (by simpa using hab))
    (.ofStrictMono ![c, d] (by simpa using hcd))
  exact ⟨e, by simpa using he 0, by simpa using he 1⟩

/-- An order with at most one point is highly order-transitive. -/
theorem of_subsingleton [Subsingleton J] : HighlyOrderTransitive J :=
  fun _ _ _ ↦ ⟨.refl J, fun _ ↦ Subsingleton.elim _ _⟩

/-- An order isomorphic to a highly order-transitive order is highly order-transitive. -/
theorem of_orderIso (h : HighlyOrderTransitive J) (f : J ≃o K) : HighlyOrderTransitive K := by
  intro n s t
  obtain ⟨e, he⟩ := h n (s.trans f.symm.toOrderEmbedding) (t.trans f.symm.toOrderEmbedding)
  exact ⟨f.symm.trans (e.trans f), fun i ↦ by simpa [← f.eq_symm_apply] using he i⟩

/-- A highly order-transitive order with at least two points has no greatest element. -/
theorem noMaxOrder [Nontrivial J] (h : HighlyOrderTransitive J) : NoMaxOrder J := by
  obtain ⟨u, v, huv⟩ := exists_pair_lt J
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨e, rfl⟩ := h.exists_apply_eq u x
  exact ⟨e v, e.strictMono huv⟩

/-- A highly order-transitive order with at least two points has no least element. -/
theorem noMinOrder [Nontrivial J] (h : HighlyOrderTransitive J) : NoMinOrder J := by
  obtain ⟨u, v, huv⟩ := exists_pair_lt J
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨e, rfl⟩ := h.exists_apply_eq v x
  exact ⟨e u, e.strictMono huv⟩

/-- A highly order-transitive order is dense. -/
theorem denselyOrdered (h : HighlyOrderTransitive J) : DenselyOrdered J := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have : Nontrivial J := ⟨x, y, hxy.ne⟩
  have := h.noMaxOrder
  obtain ⟨z, hyz⟩ := exists_gt y
  -- Carry the pair `x < z`, which has `y` between its points, to the pair `x < y`.
  obtain ⟨e, hx, hz⟩ := h.exists_apply_eq_apply_eq (hxy.trans hyz) hxy
  exact ⟨e y, hx.symm.trans_lt (e.strictMono hxy), (e.strictMono hyz).trans_eq hz⟩

end HighlyOrderTransitive

/-- High order-transitivity is invariant under order isomorphism. -/
theorem _root_.OrderIso.highlyOrderTransitive_iff (f : J ≃o K) :
    HighlyOrderTransitive J ↔ HighlyOrderTransitive K :=
  ⟨fun h ↦ h.of_orderIso f, fun h ↦ h.of_orderIso f.symm⟩

/-- **Points and pairs suffice.** A linear order is highly order-transitive if and only if any
point is carried to any other by an automorphism, and for `a < b` and `a < c` some automorphism
fixes `a` and carries `b` to `c`. Neither condition implies the other: `ℤ` satisfies only the first
and a two-element order only the second. -/
theorem highlyOrderTransitive_iff :
    HighlyOrderTransitive J ↔ (∀ a b : J, ∃ e : J ≃o J, e a = b) ∧
      ∀ a b c : J, a < b → a < c → ∃ e : J ≃o J, e a = a ∧ e b = c := by
  refine ⟨fun h ↦ ⟨h.exists_apply_eq, fun _ _ _ ↦ h.exists_apply_eq_apply_eq⟩, fun ⟨h₁, h₂⟩ n ↦ ?_⟩
  induction n with
  | zero => exact fun _ _ ↦ ⟨.refl J, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro s t
    obtain ⟨e, he⟩ := ih (Fin.castSuccOrderEmb.trans s) (Fin.castSuccOrderEmb.trans t)
    simp only [RelEmbedding.trans_apply, Fin.castSuccOrderEmb_apply] at he
    rcases n with _ | n
    · obtain ⟨g, hg⟩ := h₁ (s 0) (t 0)
      exact ⟨g, Fin.forall_fin_one.2 hg⟩
    -- `e` moves all points but the last. Follow it by an automorphism that is the identity up to
    -- the last point already in place, and moves the image of the last point into place.
    have hlt := Fin.castSucc_lt_last (Fin.last n)
    obtain ⟨g, hga, hg⟩ := h₂ (t (Fin.last n).castSucc) (e (s (Fin.last _))) (t (Fin.last _))
      ((he _).symm.trans_lt (e.strictMono (s.strictMono hlt))) (t.strictMono hlt)
    obtain ⟨k, hk₁, hk₂⟩ := (OrderIso.refl J).exists_eqOn_Iic_eqOn_Ici g hga.symm
    refine ⟨e.trans k, Fin.lastCases ?_ fun i ↦ ?_⟩
    · rw [OrderIso.trans_apply, hk₂, hg]
      exact Set.mem_Ici.2 ((he _).symm.trans_le (e.monotone (s.monotone hlt.le)))
    · rw [OrderIso.trans_apply, he, hk₁, OrderIso.refl_apply]
      exact Set.mem_Iic.2 (t.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)))

/-- Every ordered division ring, and in particular every ordered field, is highly
order-transitive. -/
theorem HighlyOrderTransitive.of_divisionRing (F : Type*) [DivisionRing F] [LinearOrder F]
    [IsStrictOrderedRing F] : HighlyOrderTransitive F := by
  refine highlyOrderTransitive_iff.2 ⟨fun a b ↦ ⟨.addRight (-a + b), by simp⟩, fun a b c hb hc ↦ ?_⟩
  have hb' := sub_pos.2 hb
  -- The affine map `x ↦ (x - a) * ((b - a)⁻¹ * (c - a)) + a`.
  refine ⟨((OrderIso.subRight a).trans
    (.mulRight₀ _ (mul_pos (inv_pos.2 hb') (sub_pos.2 hc)))).trans (.addRight a), by simp, ?_⟩
  simp [mul_inv_cancel_left₀ hb'.ne']

/-- **Highly order-transitive orders of every infinite cardinality.** Every infinite cardinal is
the cardinality of a highly order-transitive linear order. -/
theorem exists_highlyOrderTransitive {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (J : Type u) (_ : LinearOrder J), HighlyOrderTransitive J ∧ #J = κ := by
  obtain ⟨F, _, _, _, hF⟩ := exists_isStrictOrderedRing_cardinalMk_eq hκ
  exact ⟨F, inferInstance, .of_divisionRing F, hF⟩

/-- A cardinal is the cardinality of a highly order-transitive linear order if and only if it is at
most `1` or infinite. -/
theorem exists_highlyOrderTransitive_iff {κ : Cardinal.{u}} :
    (∃ (J : Type u) (_ : LinearOrder J), HighlyOrderTransitive J ∧ #J = κ) ↔ κ ≤ 1 ∨ ℵ₀ ≤ κ := by
  classical
  constructor
  · rintro ⟨J, _, hJ, rfl⟩
    rw [le_one_iff_subsingleton, or_iff_not_imp_left, not_subsingleton_iff_nontrivial]
    intro _
    have := hJ.noMaxOrder
    exact aleph0_le_mk J
  · rintro (hκ | hκ)
    · have : Subsingleton κ.out := le_one_iff_subsingleton.1 (κ.mk_out.trans_le hκ)
      let _ : LinearOrder κ.out := linearOrderOfSTO WellOrderingRel
      exact ⟨κ.out, inferInstance, .of_subsingleton, κ.mk_out⟩
    · exact exists_highlyOrderTransitive hκ

/-! ### Examples -/

/-- The rational numbers are highly order-transitive. -/
example : HighlyOrderTransitive ℚ := .of_divisionRing ℚ

/-- Translations carry any integer to any other. -/
example (a b : ℤ) : ∃ e : ℤ ≃o ℤ, e a = b := ⟨.addRight (b - a), by simp⟩

/-- The integers are not highly order-transitive: no automorphism carries `(0, 1)` to `(0, 2)`,
since there is an integer between `0` and `2` and none between `0` and `1`. -/
example : ¬HighlyOrderTransitive ℤ := fun h ↦ by
  obtain ⟨e, h₀, h₁⟩ := h.exists_apply_eq_apply_eq (zero_lt_one' ℤ) (zero_lt_two' ℤ)
  have : 0 < e.symm 1 := by simp [e.lt_symm_apply, h₀]
  have : e.symm 1 < 1 := by simp [e.symm_apply_lt, h₁]
  omega

/-- The two-element order is not highly order-transitive, since it has a greatest element. -/
example : ¬HighlyOrderTransitive (Fin 2) := fun h ↦
  have := h.noMaxOrder
  not_finite (Fin 2)

end TauCeti
