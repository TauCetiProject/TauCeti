/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Eulerian.Bijection
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.WeightedDigraph.MatrixTree
import TauCeti.Data.Finset.ListOrders
import Mathlib.Data.Fintype.BigOperators

/-!
# The BEST theorem

For a finite balanced arrow family with positive out-degrees, the number of Eulerian circuits
starting with a specified arrow is the arborescence sum at its source times the product of
`(outDegree Q v - 1)!` over all vertices. Parallel arrows keep their identities and loops are
allowed. No connectivity assumption is needed: in the disconnected case both counts vanish.

The proof counts the departure orders in the last-exit bijection. At the root the first arrow
is fixed; elsewhere one chooses an arrow to the parent as the final departure. All remaining
arrows may be ordered freely.

Reference: R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February
2013, Theorem 10.2 and its proof, pp. 191–192.
-/

public section

namespace TauCeti

open Finset

variable {V : Type*} {Q : V → V → Type*}

open scoped Classical in
/-- Local departure orders for a fixed parent function, with the first departure at the
root fixed and the last departure elsewhere directed to the parent. -/
private noncomputable def LocalOrders (Q : V → V → Type*) (s : V) (first : Σ u v, Q u v)
    (p : V → V) (x : V) :=
  {l : List (Σ u v, Q u v) // l.Nodup ∧ (∀ a, a ∈ l ↔ a.1 = x) ∧
    if x = s then l.head? = some first else
      ∃ e : Q x (p x), l.getLast? = some ⟨x, p x, e⟩}

private instance [Finite V] [∀ u v, Finite (Q u v)] (s : V)
    (first : Σ u v, Q u v) (p : V → V) (x : V) :
    Finite (LocalOrders Q s first p x) := by
  classical
  let := Fintype.ofFinite V
  let (u v : V) : Fintype (Q u v) := Fintype.ofFinite _
  exact Finite.of_injective (fun l ↦ (⟨l.val, l.property.1⟩ :
    {l : List (Σ u v, Q u v) // l.Nodup}))
    (fun _ _ h ↦ Subtype.ext
      (congrArg (fun z : {l : List (Σ u v, Q u v) // l.Nodup} ↦ z.val) h))

variable [Fintype V] [∀ u v, Fintype (Q u v)]

private theorem card_outgoing [DecidableEq V] (x : V) :
    (univ.filter (fun a : Σ u v, Q u v ↦ a.1 = x)).card = outDegree Q x := by
  rw [← Fintype.card_subtype]
  rw [outDegree_def]
  exact Fintype.card_congr (Equiv.sigmaSubtype (β := fun u ↦ Σ v, Q u v) x)

private theorem card_orders_head {s t : V} (e : Q s t) :
    Nat.card {l : List (Σ u v, Q u v) // l.Nodup ∧ (∀ a, a ∈ l ↔ a.1 = s) ∧
      l.head? = some ⟨s, t, e⟩} = (outDegree Q s - 1).factorial := by
  classical
  have h := (univ.filter (fun a : Σ u v, Q u v ↦ a.1 = s)).natCard_nodup_lists_head?
    (a := ⟨s, t, e⟩) (by simp)
  rw [card_outgoing (Q := Q)] at h
  simpa only [mem_filter, mem_univ, true_and] using h

private theorem card_orders_last {x y : V} :
    Nat.card {l : List (Σ u v, Q u v) // l.Nodup ∧ (∀ a, a ∈ l ↔ a.1 = x) ∧
      ∃ e : Q x y, l.getLast? = some ⟨x, y, e⟩} =
        Fintype.card (Q x y) * (outDegree Q x - 1).factorial := by
  classical
  let L (e : Q x y) := {l : List (Σ u v, Q u v) // l.Nodup ∧
    (∀ a, a ∈ l ↔ a.1 = x) ∧ l.getLast? = some ⟨x, y, e⟩}
  let (e : Q x y) : Finite (L e) := Finite.of_injective
    (fun l : L e ↦ (⟨l.val, l.property.1⟩ : {l : List (Σ u v, Q u v) // l.Nodup}))
    (fun _ _ h ↦ Subtype.ext
      (congrArg (fun z : {l : List (Σ u v, Q u v) // l.Nodup} ↦ z.val) h))
  let f : (Σ e, L e) → {l : List (Σ u v, Q u v) // l.Nodup ∧
      (∀ a, a ∈ l ↔ a.1 = x) ∧ ∃ e : Q x y, l.getLast? = some ⟨x, y, e⟩} :=
    fun a ↦ ⟨a.2.val, a.2.property.1, a.2.property.2.1, a.1, a.2.property.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨e, l⟩ ⟨e', l'⟩ h
      have hl := congrArg Subtype.val h
      have he : e = e' := by
        have := l.property.2.2.symm.trans (hl ▸ l'.property.2.2)
        simpa only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using this
      subst e'
      have hll : l = l' := Subtype.ext hl
      subst l'
      rfl
    · rintro ⟨l, hn, hm, e, he⟩
      exact ⟨⟨e, l, hn, hm, he⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  have hcard (e : Q x y) : Nat.card (L e) = (outDegree Q x - 1).factorial := by
    have h := (univ.filter (fun a : Σ u v, Q u v ↦ a.1 = x)).natCard_nodup_lists_getLast?
      (a := ⟨x, y, e⟩) (by simp)
    rw [card_outgoing (Q := Q)] at h
    simpa only [mem_filter, mem_univ, true_and] using h
  simp only [hcard, sum_const, card_univ, smul_eq_mul]

private theorem card_localOrders [DecidableEq V] {s t : V} (e : Q s t) (p : V → V) (x : V) :
    Nat.card (LocalOrders Q s ⟨s, t, e⟩ p x) =
      (if x = s then 1 else Fintype.card (Q x (p x))) *
        (outDegree Q x - 1).factorial := by
  classical
  by_cases hx : x = s
  · subst x
    simpa only [LocalOrders, ite_true, one_mul] using card_orders_head e
  · simpa only [LocalOrders, ite_eq_right hx] using (card_orders_last (x := x) (y := p x))

variable [DecidableEq V]

namespace LastExitOrders

/-- Separating the parent function makes the local departure orders independent. -/
private noncomputable def headEquivSigma {s t : V} (e : Q s t) :
    {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩} ≃
      Σ p : {p : V → V // IsArborescence s p}, ∀ x, LocalOrders Q s ⟨s, t, e⟩ p.val x where
  toFun a := ⟨⟨a.val.parent, a.val.isArborescence⟩, fun x ↦
    ⟨a.val.orders x, a.val.nodup_orders x, a.val.mem_orders x, by
      by_cases hx : x = s
      · simpa [hx] using a.property
      · simpa only [ite_eq_right hx] using a.val.last x hx⟩⟩
  invFun a := ⟨{
    parent := a.1.val
    isArborescence := a.1.property
    orders := fun x ↦ (a.2 x).val
    nodup_orders := fun x ↦ (a.2 x).property.1
    mem_orders := fun x ↦ (a.2 x).property.2.1
    last := fun x hx ↦ by simpa only [ite_eq_right hx] using (a.2 x).property.2.2 }, by
      simpa only [ite_true] using (a.2 s).property.2.2⟩
  left_inv a := Subtype.ext (LastExitOrders.ext rfl)
  right_inv a := by
    rcases a with ⟨⟨p, hp⟩, orders⟩
    rfl

/-- Counting last-exit orders with a fixed first arrow gives the arborescence sum times
one factorial for every vertex. Balance is needed only to turn these orders into circuits. -/
theorem card_head_eq {s t : V} (e : Q s t) :
    Nat.card {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩} =
      arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s *
        ∏ v, (outDegree Q v - 1).factorial := by
  classical
  rw [Nat.card_congr (headEquivSigma e), Nat.card_sigma]
  simp_rw [Nat.card_pi, card_localOrders e, prod_mul_distrib]
  rw [← sum_mul, arborescenceSum_def,
    sum_subtype (p := IsArborescence s) (F := inferInstance)
      (univ.filter (IsArborescence s))
    (by simp)]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [prod_ite (s := univ) (p := fun x : V ↦ x = s) (fun _ ↦ 1)
    (fun x ↦ Fintype.card (Q x (p.val x)))]
  simp only [prod_const_one, one_mul]
  apply prod_congr
  · ext x
    simp
  · intro x _
    rfl

/-- With positive out-degree at the root, summing over its possible first departures
counts all last-exit orders. -/
theorem card_eq {s : V} (hs : 0 < outDegree Q s) :
    Nat.card (LastExitOrders Q s) = outDegree Q s *
      (arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s *
        ∏ v, (outDegree Q v - 1).factorial) := by
  classical
  let f : (Σ a : Σ t, Q s t,
      {o : LastExitOrders Q s // (o.orders s).head? = some ⟨s, a.1, a.2⟩}) →
        LastExitOrders Q s := fun a ↦ a.2.val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, o⟩ ⟨b, o'⟩ h
      have ho : o.val = o'.val := h
      have hab : a = b := by
        have he := o.property.symm.trans (ho ▸ o'.property)
        exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj he)).2
      subst b
      have hoo : o = o' := Subtype.ext h
      subst o'
      rfl
    · intro o
      obtain ⟨t, ⟨e⟩⟩ := (outDegree_pos_iff Q s).mp hs
      have hm : (⟨s, t, e⟩ : Σ u v, Q u v) ∈ o.orders s := by simp
      cases hl : o.orders s with
      | nil => simp [hl] at hm
      | cons a l =>
        have ha : a.1 = s := (o.mem_orders s a).mp (by simp [hl])
        rcases a with ⟨x, t, e⟩
        dsimp only at ha
        subst x
        exact ⟨⟨⟨t, e⟩, o, by simp [hl]⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp only [card_head_eq, sum_const, card_univ, smul_eq_mul, outDegree_def]

end LastExitOrders

namespace ArrowWalk

/-- **The BEST theorem.** In a finite balanced arrow family with positive out-degrees,
the number of Eulerian circuits beginning with a specified arrow equals the number of
spanning arborescences toward its source times the product of the departure factorials. -/
theorem card_isEulerianCircuit_head_eq (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hpos : ∀ x, 0 < outDegree Q x) {s t : V} (e : Q s t) :
    Nat.card {c : ArrowWalk Q s s //
      c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} =
        arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s *
          ∏ v, (outDegree Q v - 1).factorial := by
  exact (Nat.card_congr (eulerianCircuitHeadEquivLastExitOrders hbal
    (fun x _ ↦ (outDegree_pos_iff Q x).mp (hpos x)) e)).trans (LastExitOrders.card_head_eq e)

/-- The total number of Eulerian circuits at a root is its out-degree times the
fixed-first-arrow count in the BEST theorem. -/
theorem card_isEulerianCircuit_eq (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hpos : ∀ x, 0 < outDegree Q x) (s : V) :
    Nat.card {c : ArrowWalk Q s s // c.IsEulerianCircuit} = outDegree Q s *
      (arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s *
        ∏ v, (outDegree Q v - 1).factorial) := by
  exact (Nat.card_congr (eulerianCircuitEquivLastExitOrders hbal
    (fun x _ ↦ (outDegree_pos_iff Q x).mp (hpos x)))).trans
      (LastExitOrders.card_eq (hpos s))

/-- The determinant form of the BEST theorem, with the reduced out-degree Laplacian
computed over the integers. -/
theorem card_isEulerianCircuit_head_eq_det_mul
    (hbal : ∀ x, inDegree Q x = outDegree Q x) (hpos : ∀ x, 0 < outDegree Q x)
    {s t : V} (e : Q s t) :
    (Nat.card {c : ArrowWalk Q s s //
      c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} : ℤ) =
        ((outLaplacian (fun u v ↦ (Fintype.card (Q u v) : ℤ))).submatrix
          ((↑) : {v // v ≠ s} → V) (↑)).det *
            ∏ v, ((outDegree Q v - 1).factorial : ℤ) := by
  have hcast : ((arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s : ℕ) : ℤ) =
      arborescenceSum (fun u v ↦ (Fintype.card (Q u v) : ℤ)) s := by
    simpa using map_arborescenceSum (Nat.castRingHom ℤ) (fun u v ↦ Fintype.card (Q u v)) s
  rw [det_submatrix_outLaplacian, ← hcast]
  exact_mod_cast card_isEulerianCircuit_head_eq hbal hpos e

end ArrowWalk

end TauCeti
