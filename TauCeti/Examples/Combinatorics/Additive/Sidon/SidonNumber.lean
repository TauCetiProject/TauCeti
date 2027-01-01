/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.Sidon.SidonNumber

/-!
# Small values of the Sidon number

The largest Sidon subsets of `{1, …, N}` have `0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5` elements
for `N = 0, …, 12`; that is, `TauCeti.sidonNumber N` takes these values.

The lower bounds come from the Sidon sets `{1}`, `{1, 2}`, `{1, 2, 4}`, `{1, 2, 5, 7}` and
`{1, 2, 5, 10, 12}`. Every upper bound except the one at `N = 11` follows from
`TauCeti.sidonNumber_mul_sidonNumber_sub_one_le_two_mul`, which counts the differences of
distinct elements, or from the trivial bound `sidonNumber N ≤ N`. At `N = 11` a Sidon set of five
elements would have ten distinct positive differences, exactly `1, …, 10`, and an exhaustive
search over the five-element subsets of `{1, …, 11}` shows that there is none.
-/

public section

open Finset

namespace TauCeti

/-- The Sidon numbers `sidonNumber N` for `N = 0, …, 12`. -/
example : (List.range 13).map sidonNumber = [0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5] := by
  -- Upper bounds: a Sidon subset of `{1, …, N}` has at most `N` elements, and its size `k`
  -- satisfies `k * (k - 1) ≤ 2 * (N - 1)`.
  have hle (N : ℕ) : sidonNumber N ≤ N := by
    obtain ⟨A, hAN, -, hcard⟩ := exists_isSidon_card_eq_sidonNumber N
    simpa [hcard] using card_le_card hAN
  have hup {N k : ℕ} (h : 2 * (N - 1) < (k + 1) * k) : sidonNumber N ≤ k := by
    by_contra! hk
    have hk' := Nat.mul_le_mul (Nat.succ_le_of_lt hk)
      (Nat.sub_le_sub_right (Nat.succ_le_of_lt hk) 1)
    rw [Nat.succ_sub_one] at hk'
    exact (h.trans_le (hk'.trans (sidonNumber_mul_sidonNumber_sub_one_le_two_mul N))).false
  -- `{1, …, 11}` contains no Sidon set of five elements (exhaustive search).
  have h11 : sidonNumber 11 ≤ 4 := by
    by_contra! h
    obtain ⟨A, hAN, hA, hcard⟩ := exists_isSidon_card_eq_sidonNumber 11
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (hcard ▸ h : 5 ≤ #A)
    have hsearch : ∀ B ∈ (Icc 1 11 : Finset ℕ).powersetCard 5, ¬ B.IsSidon := by decide +kernel
    exact hsearch B (mem_powersetCard.2 ⟨hBA.trans hAN, hB⟩) (hA.mono hBA)
  -- Lower bounds: explicit Sidon sets, and monotonicity.
  have hlow {N k : ℕ} (A : Finset ℕ) (hAN : A ⊆ Icc 1 N) (hA : A.IsSidon) (hk : k ≤ #A)
      {M : ℕ} (hNM : N ≤ M) : k ≤ sidonNumber M :=
    hk.trans ((hA.card_le_sidonNumber hAN).trans (sidonNumber_mono hNM))
  have h1 {M} := hlow (N := 1) (k := 1) {1} (by decide) (by decide) (by decide) (M := M)
  have h2 {M} := hlow (N := 2) (k := 2) {1, 2} (by decide) (by decide) (by decide) (M := M)
  have h4 {M} := hlow (N := 4) (k := 3) {1, 2, 4} (by decide) (by decide) (by decide) (M := M)
  have h7 {M} := hlow (N := 7) (k := 4) {1, 2, 5, 7} (by decide) (by decide) (by decide) (M := M)
  have h12 {M} := hlow (N := 12) (k := 5) {1, 2, 5, 10, 12} (by decide) (by decide) (by decide)
    (M := M)
  simp only [show List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] from rfl,
    List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨Nat.le_zero.1 (hle 0), (hle 1).antisymm (h1 le_rfl), (hle 2).antisymm (h2 le_rfl),
    (hup (by norm_num)).antisymm (h2 (by norm_num)), (hup (by norm_num)).antisymm (h4 le_rfl),
    (hup (by norm_num)).antisymm (h4 (by norm_num)),
    (hup (by norm_num)).antisymm (h4 (by norm_num)), (hup (by norm_num)).antisymm (h7 le_rfl),
    (hup (by norm_num)).antisymm (h7 (by norm_num)),
    (hup (by norm_num)).antisymm (h7 (by norm_num)),
    (hup (by norm_num)).antisymm (h7 (by norm_num)), h11.antisymm (h7 (by norm_num)),
    (hup (by norm_num)).antisymm (h12 le_rfl)⟩

end TauCeti
