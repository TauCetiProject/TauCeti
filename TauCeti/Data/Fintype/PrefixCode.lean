/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Binary codes for towers of uniform fibrations

A finite set of size `2 ^ K` can be labelled bijectively by binary words of length `K`. This
file labels a whole tower of finite sets compatibly. Let `A 0, A 1, …, A n` be finite types,
where `A 0` has `2 ^ k 0` elements, and let `anc i j : A j → A i` send an element of a finer level
to its ancestor in a coarser level, compatibly along the tower. Suppose that every element of
`A j` has exactly `2 ^ (k (j + 1) - k j)` children in `A (j + 1)`. Then the finest level `A n`
admits a bijection with the binary words of length `k n` such that two elements have the same
ancestor at level `i` exactly when their words agree in the first `k i` letters
(`TauCeti.exists_binaryCode_of_card_fiber`).

This is the combinatorial step in sampling a martingale on a dyadic filtration as a binary
(Paley–Walsh) martingale: the atoms of the finest level are coded by sign strings whose prefixes
determine the atoms of the coarser levels.

Each step of the tower appends the position of an element among its siblings to the code of its
parent (`TauCeti.exists_equiv_castLE_eq_of_card_fiber`). Counting the words with a given prefix
(`TauCeti.card_subtype_castLE_eq_pow`) gives the masses of the prefix cells.
-/

public section

namespace TauCeti

/-- **Words with a given prefix.** The words of length `K` over a finite alphabet `α` that begin
with a given word of length `j ≤ K` number `(card α) ^ (K - j)`. -/
theorem card_subtype_castLE_eq_pow {α : Type*} [Fintype α] [DecidableEq α] {j K : ℕ}
    (h : j ≤ K) (e : Fin j → α) :
    Fintype.card {v : Fin K → α // ∀ t, v (Fin.castLE h t) = e t} =
      Fintype.card α ^ (K - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, show Fintype.card α ^ d = Fintype.card (Fin d → α) by simp]
  -- A word with prefix `e` is `e` followed by an arbitrary word of length `d`.
  refine Fintype.card_congr
    { toFun := fun v s => v.val (Fin.natAdd j s)
      invFun := fun w => ⟨Fin.append e w, fun t => Fin.append_left' e w t⟩
      left_inv := fun v => Subtype.ext ?_
      right_inv := fun w => funext fun s => Fin.append_right e w s }
  dsimp only
  conv_rhs => rw [← Fin.append_castAdd_natAdd (f := v.val)]
  congr 1
  exact funext fun t => (v.prop t).symm

/-- **Extending a binary code along a uniform fibration.** Let `π : B → A` be a map all of whose
fibres have `2 ^ d` elements, and let `c` code `A` by binary words of length `K`. Then `B` can be
coded by binary words of length `K + d` whose first `K` letters are the code of the image under
`π`. -/
theorem exists_equiv_castLE_eq_of_card_fiber {A B : Type*} {π : B → A}
    {K d : ℕ} (hfib : ∀ a, Nat.card {b // π b = a} = 2 ^ d) (c : A ≃ (Fin K → Bool)) :
    ∃ c' : B ≃ (Fin (K + d) → Bool), ∀ b (t : Fin K), c' b (Fin.castLE (Nat.le_add_right K d) t) =
      c (π b) t := by
  classical
  have (a : A) : Finite {b // π b = a} := Nat.finite_of_card_ne_zero (by simp [hfib])
  have (a : A) := Fintype.ofFinite {b // π b = a}
  -- Code an element by the word of its image followed by its position in its fibre.
  have hcard (a : A) : Fintype.card {b // π b = a} = Fintype.card (Fin d → Bool) := by
    rw [← Nat.card_eq_fintype_card, hfib a]
    simp
  let E : B ≃ A × (Fin d → Bool) := (Equiv.sigmaFiberEquiv π).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun a => Fintype.equivOfCardEq (hcard a))
  exact ⟨E.trans ((c.prodCongr (Equiv.refl _)).trans (Fin.appendEquiv _ _)), fun b t =>
    Fin.append_left' _ _ t⟩

/-- **Compatible binary codes for a tower of uniform fibrations.** Let `A 0, …, A n` be types and
`anc i j : A j → A i` ancestor maps, with `anc n n` the identity and
`anc i (j + 1) = anc i j ∘ anc j (j + 1)`. Suppose that `A 0` has `2 ^ k 0` elements and that every
element of `A j`, `j < n`, has `2 ^ (k (j + 1) - k j)` children in `A (j + 1)`, with
`k j ≤ k (j + 1)`. Then there is a bijection `c` from `A n` to the binary words of length `k n`
such that, for `i ≤ n`, two elements of `A n` have the same ancestor in `A i` if and only if their
words agree in the first `k i` letters. -/
theorem exists_binaryCode_of_card_fiber {A : ℕ → Type*} (k : ℕ → ℕ)
    (anc : ∀ i j, A j → A i) (n : ℕ) (h0 : Nat.card (A 0) = 2 ^ k 0)
    (hk : ∀ j < n, k j ≤ k (j + 1)) (hself : ∀ a, anc n n a = a)
    (hcomp : ∀ i j, i ≤ j → j < n → ∀ a, anc i (j + 1) a = anc i j (anc j (j + 1) a))
    (hfib : ∀ j < n, ∀ b, Nat.card {a // anc j (j + 1) a = b} = 2 ^ (k (j + 1) - k j)) :
    ∃ c : A n ≃ (Fin (k n) → Bool), ∀ i ≤ n, ∀ a b,
      anc i n a = anc i n b ↔ ∀ t : Fin (k n), (t : ℕ) < k i → c a t = c b t := by
  classical
  induction n with
  | zero =>
    have : Finite (A 0) := Nat.finite_of_card_ne_zero (by simp [h0])
    have := Fintype.ofFinite (A 0)
    have hcard : Fintype.card (A 0) = Fintype.card (Fin (k 0) → Bool) := by
      rw [← Nat.card_eq_fintype_card, h0]
      simp
    refine ⟨Fintype.equivOfCardEq hcard, fun i hi a b => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    rw [hself, hself]
    exact ⟨fun h _ _ => h ▸ rfl, fun h => (Fintype.equivOfCardEq hcard).injective
      (funext fun t => h t t.isLt)⟩
  | succ n ih =>
    -- `anc n n` is the identity on the image of `anc n (n + 1)`, which is everything.
    have hself' (a : A n) : anc n n a = a := by
      obtain ⟨⟨b, rfl⟩⟩ : Nonempty {b // anc n (n + 1) b = a} :=
        (Nat.card_pos_iff.1 (by simp [hfib n (by omega) a])).1
      exact (hcomp n n le_rfl (by omega) b).symm
    obtain ⟨c, hc⟩ := ih (fun j hj => hk j (by omega)) hself'
      (fun i j hij hj => hcomp i j hij (by omega)) (fun j hj => hfib j (by omega))
    -- Code a child by the word of its parent followed by its position among its siblings.
    have hkn : k n + (k (n + 1) - k n) = k (n + 1) := by have := hk n (by omega); omega
    obtain ⟨c₁, hc₁⟩ := exists_equiv_castLE_eq_of_card_fiber (hfib n (by omega)) c
    let c' : A (n + 1) ≃ (Fin (k (n + 1)) → Bool) :=
      c₁.trans (Equiv.arrowCongr (finCongr hkn) (Equiv.refl Bool))
    have hc' (a : A (n + 1)) (t : Fin (k (n + 1))) (ht : (t : ℕ) < k n) :
        c' a t = c (anc n (n + 1) a) ⟨t, ht⟩ :=
      -- Both `Fin.cast` and `Fin.castLE` keep the value `t`.
      hc₁ a ⟨t, ht⟩
    have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : k i ≤ k j := by
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih' => exact (ih' (by omega)).trans (hk j (by omega))
    refine ⟨c', fun i hi a b => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · have hin : i ≤ n := by omega
      rw [hcomp i n hin (by omega), hcomp i n hin (by omega), hc i hin]
      refine ⟨fun h t ht => ?_, fun h t ht => ?_⟩
      · have htn : (t : ℕ) < k n := ht.trans_le (hmono i n hin le_rfl)
        rw [hc' a t htn, hc' b t htn]
        exact h _ ht
      · have := h (Fin.castLE (hkn ▸ Nat.le_add_right _ _) t) ht
        rwa [hc' a _ t.isLt, hc' b _ t.isLt] at this
    · rw [hself, hself]
      -- At the finest level the condition says that `c'` is injective.
      exact ⟨fun h _ _ => h ▸ rfl, fun h => c'.injective (funext fun t => h t t.isLt)⟩

end TauCeti
