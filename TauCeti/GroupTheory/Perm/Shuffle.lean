/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sort
public import TauCeti.GroupTheory.Perm.KoszulSign

/-!
# The shuffle permutation of a set of positions and its Koszul sign

Let `s` be a set of positions in `Fin n`. Its **shuffle permutation** `s.shufflePerm` lists the
positions of `s` in increasing order, followed by the positions of its complement `sᶜ` in
increasing order: `s.shufflePerm k` is the `k`-th element of `s` for `k < #s`, and the
`(k - #s)`-th element of `sᶜ` otherwise (`Finset.shufflePerm_apply_of_lt`,
`Finset.shufflePerm_apply_of_le`). So it sends exactly the first `#s` positions into `s`, and it is
increasing on each of the two blocks (`Finset.shufflePerm_apply_mem_iff`,
`Finset.shufflePerm_lt_shufflePerm_iff`).

Given degrees `d : Fin n → ι` of `n` graded letters, the Koszul sign `s.shufflePerm.koszulSign d`
(`Equiv.Perm.koszulSign`) is the sign of moving the letters at the positions of `s` in front of the
others, each block keeping its relative order. In a supercommutative algebra it is the sign by
which a product `x₀ ⋯ x_(n-1)` of homogeneous elements differs from the product of the factors
at the positions of `s` followed by the factors at the positions of `sᶜ`; see
`TauCeti.list_prod_ofFn_comp_orderEmbOfFin_mul_of_mul_eq_uzpow_smul_mul`. This is the sign `ε(S)`
of a splitting `S₁ ⊔ S₂ = {1, …, n}` of the insertions of a Gromov–Witten class, which enters the
splitting axiom of a cohomological field theory (Kontsevich–Manin, 2.2.6).

* **The product formula.** Only the pairs of a letter `a ∈ s` and a letter `b ∈ sᶜ` with `b < a`
  are exchanged, so `s.shufflePerm.koszulSign d = ∏ a ∈ s, ∏ b ∈ sᶜ with b < a,
  (-1) ^ (d a * d b)` (`Finset.koszulSign_shufflePerm`). This is the case of an arbitrary shuffle
  of two ordered blocks (`Equiv.Perm.koszulSign_shuffle`), the graded counterpart of
  `TauCeti.sign_shuffle`.
* **Exchanging the blocks.** Moving `sᶜ` in front instead differs by the signs of all the pairs
  of a letter of `s` and a letter of `sᶜ`:
  `sᶜ.shufflePerm.koszulSign d * s.shufflePerm.koszulSign d = ∏ a ∈ s, ∏ b ∈ sᶜ,
  (-1) ^ (d a * d b)` (`Finset.koszulSign_compl_shufflePerm_mul_koszulSign_shufflePerm`).

For instance, with three letters of which the first two are odd, moving the second letter in
front of the others costs `-1`, the sign of exchanging the two odd letters
(`Finset.koszulSign_shufflePerm_singleton_one`).

## Main definitions

* `Finset.shufflePerm s`: the permutation listing `s` and then `sᶜ`, both in increasing order.

## Main results

* `Equiv.Perm.koszulSign_shuffle`: the Koszul sign of a shuffle of two ordered blocks.
* `Finset.koszulSign_shufflePerm`: the Koszul sign of the shuffle permutation of `s` as a product
  over the pairs `b < a` with `a ∈ s` and `b ∈ sᶜ`.
* `Finset.koszulSign_compl_shufflePerm_mul_koszulSign_shufflePerm`: the shuffle permutations of
  `s` and of `sᶜ` differ by the sign of exchanging the two blocks.

## References

* M. Kontsevich and Yu. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. **164** (1994), 525–562, 2.2.6, for the sign `ε(S)` in the
  splitting axiom.
-/

public section

open Finset

namespace Equiv.Perm

variable {ι : Type*} [CommSemiring ι] [Module ι (Additive ℤˣ)]

/-- **The Koszul sign of a shuffle.** Let `e : Fin k ⊕ Fin m ≃ Fin n` be increasing on each
summand, and view it as the permutation of `Fin n` listing first the images of `Fin k`, then those
of `Fin m`. Its Koszul sign for the degrees `d` is the product of the signs
`(-1) ^ (d (e (inl a)) * d (e (inr b)))` over the pairs with `e (inr b) < e (inl a)`, the only
pairs of letters it exchanges. -/
theorem koszulSign_shuffle {k m n : ℕ} (h : k + m = n) (e : Fin k ⊕ Fin m ≃ Fin n)
    (hl : StrictMono (e ∘ Sum.inl)) (hr : StrictMono (e ∘ Sum.inr)) (d : Fin n → ι) :
    koszulSign ((finSumFinEquiv.trans (finCongr h)).symm.trans e) d =
      ∏ a, ∏ b,
        if e (.inr b) < e (.inl a) then (-1 : ℤˣ) ^ (d (e (.inl a)) * d (e (.inr b))) else 1 := by
  have hl' (a b) : e (.inl a) < e (.inl b) ↔ a < b := hl.lt_iff_lt
  have hr' (a b) : e (.inr a) < e (.inr b) ↔ a < b := hr.lt_iff_lt
  have h₁ (a b : Fin k) : Fin.castAdd m a < Fin.castAdd m b ↔ a < b := Iff.rfl
  have h₂ (a : Fin k) (b : Fin m) : Fin.castAdd m a < Fin.natAdd k b := by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h₃ {α : Type} [Preorder α] (a b : α) : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
  -- The Koszul sign as a product over all the pairs of positions, weighted on the inversions.
  have hkoszul (τ : Perm (Fin n)) : τ.koszulSign d =
      ∏ x, ∏ y, if x < y ∧ τ y < τ x then (-1) ^ (d (τ x) * d (τ y)) else 1 := by
    rw [koszulSign_eq_prod_prod_Ioi]
    refine prod_congr rfl fun x _ ↦ ?_
    rw [← filter_lt_eq_Ioi, prod_filter]
    refine prod_congr rfl fun y _ ↦ ?_
    have := τ.injective.ne (a₁ := x) (a₂ := y)
    grind
  -- Reindex the double product over all pairs of positions along the block decomposition `E`:
  -- only the pairs `(inl a, inr b)` can be inversions.
  set E := finSumFinEquiv.trans (finCongr h)
  rw [hkoszul, ← E.prod_comp]
  simp_rw [← E.prod_comp (fun _ ↦ ite _ _ _)]
  simp [Fintype.prod_sum_type, E, hl', hr', h₁, h₂, (h₂ _ _).not_gt, h₃]

end Equiv.Perm

namespace Finset

variable {n : ℕ}

/-- The **shuffle permutation** of a set `s` of positions in `Fin n`: listing the positions in the
order `s.shufflePerm 0, s.shufflePerm 1, …` enumerates `s` in increasing order and then its
complement `sᶜ` in increasing order. -/
def shufflePerm (s : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  (finSumFinEquiv.trans (finCongr (s.card_add_card_compl.trans (Fintype.card_fin n)))).symm.trans
    (finSumEquivOfFinset rfl rfl)

variable (s : Finset (Fin n)) {k l : Fin n}

/-- The position `i < #s` of the shuffle permutation of `s` is the `i`-th element of `s`. -/
theorem shufflePerm_cast_castAdd (i : Fin #s) :
    s.shufflePerm (Fin.cast (s.card_add_card_compl.trans (Fintype.card_fin n))
      (Fin.castAdd #sᶜ i)) = s.orderEmbOfFin rfl i := by
  simp [shufflePerm]

/-- The position `#s + i` of the shuffle permutation of `s` is the `i`-th element of `sᶜ`. -/
theorem shufflePerm_cast_natAdd (i : Fin #sᶜ) :
    s.shufflePerm (Fin.cast (s.card_add_card_compl.trans (Fintype.card_fin n))
      (Fin.natAdd #s i)) = sᶜ.orderEmbOfFin rfl i := by
  simp [shufflePerm]

/-- The first `#s` positions of the shuffle permutation enumerate `s` in increasing order. -/
theorem shufflePerm_apply_of_lt (hk : (k : ℕ) < #s) :
    s.shufflePerm k = s.orderEmbOfFin rfl ⟨k, hk⟩ := by
  rw [← s.shufflePerm_cast_castAdd ⟨k, hk⟩]
  congr 1

/-- The last `#sᶜ` positions of the shuffle permutation enumerate `sᶜ` in increasing order. -/
theorem shufflePerm_apply_of_le (hk : #s ≤ (k : ℕ)) :
    s.shufflePerm k =
      sᶜ.orderEmbOfFin rfl ⟨k - #s, by rw [card_compl, Fintype.card_fin]; omega⟩ := by
  rw [← s.shufflePerm_cast_natAdd]
  congr 1
  ext
  simp
  omega

/-- The shuffle permutation of `s` sends exactly the first `#s` positions into `s`. -/
theorem shufflePerm_apply_mem_iff : s.shufflePerm k ∈ s ↔ (k : ℕ) < #s := by
  refine ⟨fun h ↦ not_le.mp fun hk ↦ ?_, fun hk ↦ ?_⟩
  · rw [shufflePerm_apply_of_le s hk] at h
    exact mem_compl.mp (orderEmbOfFin_mem ..) h
  · rw [shufflePerm_apply_of_lt s hk]
    exact orderEmbOfFin_mem ..

/-- The shuffle permutation of `s` is increasing on the first `#s` positions and on the
remaining ones. -/
theorem shufflePerm_lt_shufflePerm_iff (hkl : (k : ℕ) < #s ↔ (l : ℕ) < #s) :
    s.shufflePerm k < s.shufflePerm l ↔ k < l := by
  by_cases hk : (k : ℕ) < #s
  · rw [shufflePerm_apply_of_lt s hk, shufflePerm_apply_of_lt s (hkl.mp hk),
      OrderEmbedding.lt_iff_lt, Fin.lt_def, Fin.lt_def]
  · have hl := mt hkl.mpr hk
    rw [not_lt] at hk hl
    rw [shufflePerm_apply_of_le s hk, shufflePerm_apply_of_le s hl,
      OrderEmbedding.lt_iff_lt, Fin.lt_def, Fin.lt_def]
    simp only
    omega

variable {ι : Type*} [CommSemiring ι] [Module ι (Additive ℤˣ)]

/-- **The Koszul sign of a shuffle permutation.** Moving the letters at the positions of `s` in
front of the others, each block keeping its relative order, exchanges exactly the pairs of a
letter `a ∈ s` and a letter `b ∈ sᶜ` with `b < a`, at the cost `(-1) ^ (d a * d b)` each. -/
theorem koszulSign_shufflePerm (d : Fin n → ι) :
    s.shufflePerm.koszulSign d = ∏ a ∈ s, ∏ b ∈ sᶜ with b < a, (-1 : ℤˣ) ^ (d a * d b) := by
  rw [shufflePerm, Equiv.Perm.koszulSign_shuffle _ _ (by simpa [Function.comp_def] using
      (s.orderEmbOfFin rfl).strictMono) (by simpa [Function.comp_def] using
      (sᶜ.orderEmbOfFin rfl).strictMono)]
  -- Reindex the products over `Fin #s` and `Fin #sᶜ` along the enumerations of `s` and `sᶜ`.
  have key (t : Finset (Fin n)) (f : Fin n → ℤˣ) :
      ∏ x : Fin #t, f (t.orderEmbOfFin rfl x) = ∏ x ∈ t, f x := by
    conv_rhs => rw [← t.map_orderEmbOfFin_univ rfl, prod_map]
    rfl
  simp only [finSumEquivOfFinset_inl, finSumEquivOfFinset_inr]
  rw [← key s]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [prod_filter, ← key sᶜ]
  -- The two sides differ only in the decidability instances of the comparisons.
  rfl

/-- **Exchanging the two blocks.** The Koszul signs of moving `sᶜ` and of moving `s` to the front
differ by the signs `(-1) ^ (d a * d b)` of all the pairs of a letter `a ∈ s` and a letter
`b ∈ sᶜ`. -/
theorem koszulSign_compl_shufflePerm_mul_koszulSign_shufflePerm (d : Fin n → ι) :
    sᶜ.shufflePerm.koszulSign d * s.shufflePerm.koszulSign d =
      ∏ a ∈ s, ∏ b ∈ sᶜ, (-1 : ℤˣ) ^ (d a * d b) := by
  rw [koszulSign_shufflePerm, koszulSign_shufflePerm, compl_compl]
  simp_rw [prod_filter]
  rw [prod_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun a ha ↦ ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun b hb ↦ ?_
  have hab : a ≠ b := fun h ↦ mem_compl.mp hb (h ▸ ha)
  rcases hab.lt_or_gt with h | h
  · simp [h, h.not_gt, mul_comm (d b)]
  · simp [h, h.not_gt]

/-- With three letters of which the first two are odd and the third even, moving the second
letter in front of the others costs `-1`: the only exchange is that of the two odd letters. -/
theorem koszulSign_shufflePerm_singleton_one {d : Fin 3 → ι} (h₀ : (-1 : ℤˣ) ^ d 0 = -1)
    (h₁ : (-1 : ℤˣ) ^ d 1 = -1) : ({1} : Finset (Fin 3)).shufflePerm.koszulSign d = -1 := by
  rw [koszulSign_shufflePerm, prod_singleton,
    show ({1}ᶜ : Finset (Fin 3)).filter (· < 1) = {0} by decide, prod_singleton, uzpow_mul, h₁,
    h₀]

end Finset
