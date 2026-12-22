/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Binary codes for towers of uniform fibrations

A finite set of size `2 ^ K` can be labelled bijectively by binary words of length `K`. This
file labels a whole tower of finite sets compatibly. Let `A 0, A 1, …, A n` be finite types,
where `A 0` has `2 ^ k 0` elements, and let `anc i j : A j → A i`, for `i ≤ j ≤ n`, send an
element of a finer level to its ancestor in a coarser level, compatibly along the tower. Suppose
that every element of `A j` has exactly `2 ^ (k (j + 1) - k j)` children in `A (j + 1)`. Then the
finest level `A n` admits a bijection with the binary words of length `k n` such that two elements
have the same ancestor at level `i` exactly when their words agree in the first `k i` letters
(`TauCeti.exists_binaryCode_of_card_fiber`).

This is the combinatorial step in sampling a martingale on a dyadic filtration as a binary
(Paley–Walsh) martingale: the atoms of the finest level are coded by sign strings whose prefixes
determine the atoms of the coarser levels.

Each step of the tower appends the position of an element among its siblings to the code of its
parent (`TauCeti.exists_equiv_castLE_eq_of_card_fiber`).
-/

public section

namespace TauCeti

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
  have hE (b : B) : (E b).1 = π b := by
    simp [E, Equiv.sigmaEquivProdOfEquiv]
  refine ⟨E.trans ((c.prodCongr (Equiv.refl _)).trans (Fin.appendEquiv _ _)), fun b t => ?_⟩
  -- The first `K` letters of `Fin.append u v` are those of `u`.
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Fin.appendEquiv_apply,
    Prod.map_fst, Fin.append_left', hE]

/-- **Compatible binary codes for a tower of uniform fibrations.** Let `A 0, …, A n` be types and
`anc i j : A j → A i`, for `i ≤ j ≤ n`, ancestor maps with `anc n n` the identity and
`anc i (j + 1) = anc i j ∘ anc j (j + 1)`. Suppose that `A 0` has `2 ^ k 0` elements and that every
element of `A j`, `j < n`, has `2 ^ (k (j + 1) - k j)` children in `A (j + 1)`, with
`k j ≤ k (j + 1)`. Then there is a bijection `c` from `A n` to the binary words of length `k n`
such that, for `i ≤ n`, two elements of `A n` have the same ancestor in `A i` if and only if their
words agree in the first `k i` letters. -/
theorem exists_binaryCode_of_card_fiber {A : ℕ → Type*} (k : ℕ → ℕ) (n : ℕ)
    (anc : ∀ i j, i ≤ j → j ≤ n → A j → A i) (h0 : Nat.card (A 0) = 2 ^ k 0)
    (hk : ∀ j, j + 1 ≤ n → k j ≤ k (j + 1)) (hself : ∀ a, anc n n le_rfl le_rfl a = a)
    (hcomp : ∀ i j (hij : i ≤ j) (hj : j + 1 ≤ n) a, anc i (j + 1) (hij.trans j.le_succ) hj a =
      anc i j hij (j.le_succ.trans hj) (anc j (j + 1) j.le_succ hj a))
    (hfib : ∀ j (hj : j + 1 ≤ n) b,
      Nat.card {a // anc j (j + 1) j.le_succ hj a = b} = 2 ^ (k (j + 1) - k j)) :
    ∃ c : A n ≃ (Fin (k n) → Bool), ∀ i (hi : i ≤ n) a b,
      anc i n hi le_rfl a = anc i n hi le_rfl b ↔
        ∀ t : Fin (k n), (t : ℕ) < k i → c a t = c b t := by
  classical
  induction n with
  | zero =>
    have : Finite (A 0) := Nat.finite_of_card_ne_zero (by simp [h0])
    obtain ⟨c⟩ := Finite.card_eq.1
      (h0.trans (by simp) : Nat.card (A 0) = Nat.card (Fin (k 0) → Bool))
    refine ⟨c, fun i hi a b => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    rw [hself, hself]
    exact ⟨fun h _ _ => h ▸ rfl, fun h => c.injective (funext fun t => h t t.isLt)⟩
  | succ n ih =>
    -- `anc n n` is the identity on the image of `anc n (n + 1)`, which is everything.
    have hself' (a : A n) : anc n n le_rfl n.le_succ a = a := by
      obtain ⟨⟨b, rfl⟩⟩ : Nonempty {b // anc n (n + 1) n.le_succ le_rfl b = a} :=
        (Nat.card_pos_iff.1 (by simp [hfib n le_rfl a])).1
      exact (hcomp n n le_rfl le_rfl b).symm
    obtain ⟨c, hc⟩ := ih (fun i j hij hj => anc i j hij (hj.trans n.le_succ))
      (fun j hj => hk j (hj.trans n.le_succ)) hself'
      (fun i j hij hj => hcomp i j hij (hj.trans n.le_succ))
      (fun j hj => hfib j (hj.trans n.le_succ))
    -- Code a child by the word of its parent followed by its position among its siblings.
    have hkn : k n + (k (n + 1) - k n) = k (n + 1) := Nat.add_sub_cancel' (hk n le_rfl)
    obtain ⟨c₁, hc₁⟩ := exists_equiv_castLE_eq_of_card_fiber (hfib n le_rfl) c
    let c' : A (n + 1) ≃ (Fin (k (n + 1)) → Bool) :=
      c₁.trans (Equiv.arrowCongr (finCongr hkn) (Equiv.refl Bool))
    have hc' (a : A (n + 1)) (t : Fin (k (n + 1))) (ht : (t : ℕ) < k n) :
        c' a t = c (anc n (n + 1) n.le_succ le_rfl a) ⟨t, ht⟩ := by
      have hcast : (finCongr hkn).symm t = Fin.castLE (Nat.le_add_right _ _) ⟨t, ht⟩ :=
        Fin.ext (by simp)
      rw [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply,
        hcast, hc₁, Equiv.refl_apply]
    have hmono : MonotoneOn k (Set.Iic (n + 1)) :=
      monotoneOn_of_le_succ Set.ordConnected_Iic fun j _ _ hj => hk j (by simpa using hj)
    refine ⟨c', fun i hi a b => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · have hin : i ≤ n := Nat.lt_succ_iff.1 hi
      rw [hcomp i n hin le_rfl a, hcomp i n hin le_rfl b, hc i hin]
      refine ⟨fun h t ht => ?_, fun h t ht => ?_⟩
      · have htn : (t : ℕ) < k n :=
          ht.trans_le (hmono (by simp [hin.trans n.le_succ]) (by simp) hin)
        rw [hc' a t htn, hc' b t htn]
        exact h _ ht
      · have := h (Fin.castLE (hkn ▸ Nat.le_add_right _ _) t) ht
        -- The letter at `Fin.castLE _ t` of a child's word is the letter at `t` of its parent's.
        rw [hc' a _ (by simp), hc' b _ (by simp)] at this
        simpa only [Fin.val_castLE, Fin.eta] using this
    · rw [hself, hself]
      -- At the finest level the condition says that `c'` is injective.
      exact ⟨fun h _ _ => h ▸ rfl, fun h => c'.injective (funext fun t => h t t.isLt)⟩

end TauCeti
