/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Filtration-shift nilpotence bounds for families of endomorphisms

Let `F : ℕ → Submodule R M` be a sequence of submodules (not necessarily decreasing; no
monotonicity is assumed) of an `R`-module `M` with `F N = ⊥`, and let `f : ι → Module.End R M`
be a family of endomorphisms that shifts `F` by one step: `(F k).map (f i) ≤ F (k + 1)` for all
`i` and `k < N`.

Every composite of length `d` in `f` shifts `F k` into `F (k + d)` whenever `k + d ≤ N`, so
`F (N - d) ≤ wordKer f d`
and in particular `F 0 ≤ wordKer f N` (`Module.End.le_wordKer_of_filtration`).

More sharply, repeated steps `F j = F (j + 1)` do not increase the nilpotence exponent: for any
start index `d ≤ N`, `F d ≤ wordKer f #{j ∈ Finset.Ico d N | F j ≠ F (j + 1)}`
(`Module.End.le_wordKer_card_filter_ne_of_filtration`). When `F 0 = ⊤`, this yields
`wordKer f h = ⊤`
where `h = #{k ∈ Finset.range N | F k ≠ F (k + 1)}`, the algebraic engine behind the
Deligne–Katz nilpotence bound for the Gauss–Manin connection (Katz, Corollary 7.5), applied to
the conjugate filtration on `ℋ^m_dR(X/S)` and the `p`-curvature operators `ψ_p(D)` (whose graded
pieces are subquotients of `conjE_2^{a, m - a} ≅ R^a π^{(p)}_* Ω^{m - a}` by Cartier, so each
strict jump `F k ≠ F (k + 1)` forces a nonzero `E_2` term and the jump count is at most `h(m)`).

## Main results

* `Module.End.le_wordKer_card_filter_ne_of_filtration`: for `d ≤ N`,
  `F d ≤ wordKer f #{j ∈ Finset.Ico d N | F j ≠ F (j + 1)}`.
* `Module.End.le_wordKer_of_filtration`: `F (N - d) ≤ wordKer f d` for every `d : ℕ`.
* `Module.End.wordKer_card_filter_ne_eq_top_of_filtration`:
  `wordKer f #{k < N | F k ≠ F (k + 1)} = ⊤` when `F 0 = ⊤` and `F N = ⊥`.
* `Module.End.wordKer_eq_top_of_filtration`: `wordKer f N = ⊤` when `F 0 = ⊤` and `F N = ⊥`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Corollary 5.5 and Corollary 7.5.
-/

public section

namespace Module.End

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Sharp filtration-shift nilpotence bound.** If `d ≤ N`, `F N = ⊥`, and every `f i` shifts
`F k` into `F (k + 1)` for all `d ≤ k < N`, then `F d` is annihilated by all composites of
length equal to the number of strict jumps `j ∈ [d, N)` with `F j ≠ F (j + 1)`. -/
theorem le_wordKer_card_filter_ne_of_filtration {f : ι → Module.End R M} {F : ℕ → Submodule R M}
    {d N : ℕ} [DecidablePred fun j ↦ F j ≠ F (j + 1)]
    (hd : d ≤ N) (hN : F N = ⊥)
    (hshift : ∀ i, ∀ k, d ≤ k → k < N → (F k).map (f i) ≤ F (k + 1)) :
    F d ≤ wordKer f ((Finset.Ico d N).filter fun j ↦ F j ≠ F (j + 1)).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction m generalizing d with
  | zero =>
    rw [Nat.add_zero] at hN
    simp [hN, wordKer_zero]
  | succ m ih =>
    have hlt : d < d + (m + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos m)
    have heq : d + (m + 1) = d + 1 + m := by omega
    have htail : F (d + 1) ≤
        wordKer f ((Finset.Ico (d + 1) (d + (m + 1))).filter fun j ↦ F j ≠ F (j + 1)).card := by
      rw [heq]
      exact ih (heq ▸ hN) fun i k hk1 hk2 ↦ hshift i k (by omega) (by omega)
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hlt, Finset.filter_insert]
    split_ifs with hne
    · rw [Finset.card_insert_of_notMem (by simp)]
      intro x hx
      rw [mem_wordKer_succ]
      intro i
      exact htail (hshift i d le_rfl hlt (Submodule.mem_map_of_mem hx))
    · rw [not_ne_iff] at hne
      rw [hne]
      exact htail

/-- If `F N = ⊥` and every `f i` shifts `F k` into `F (k + 1)` for all `N - d ≤ k < N`, then
`F (N - d) ≤ wordKer f d`. -/
theorem le_wordKer_of_filtration {f : ι → Module.End R M} {F : ℕ → Submodule R M} {N : ℕ} (d : ℕ)
    (hN : F N = ⊥) (hshift : ∀ i, ∀ k, N - d ≤ k → k < N → (F k).map (f i) ≤ F (k + 1)) :
    F (N - d) ≤ wordKer f d := by
  classical
  refine (le_wordKer_card_filter_ne_of_filtration (Nat.sub_le N d) hN hshift).trans <|
    monotone_wordKer f <| (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Ico]
  omega

/-- **Jump-count nilpotence bound.** If `F 0 = ⊤`, `F N = ⊥`, and every `f i` shifts `F k` into
`F (k + 1)` for all `k < N`, then `wordKer f h = ⊤` where
`h = #{k ∈ Finset.range N | F k ≠ F (k + 1)}`. -/
theorem wordKer_card_filter_ne_eq_top_of_filtration {f : ι → Module.End R M}
    {F : ℕ → Submodule R M} {N : ℕ} [DecidablePred fun k ↦ F k ≠ F (k + 1)]
    (h0 : F 0 = ⊤) (hN : F N = ⊥) (hshift : ∀ i, ∀ k < N, (F k).map (f i) ≤ F (k + 1)) :
    wordKer f ((Finset.range N).filter fun k ↦ F k ≠ F (k + 1)).card = ⊤ :=
  top_le_iff.mp <| by
    simpa only [h0, Nat.Ico_zero_eq_range] using
      le_wordKer_card_filter_ne_of_filtration (Nat.zero_le N) hN fun i k _ hk ↦ hshift i k hk

/-- If `F 0 = ⊤`, `F N = ⊥`, and every `f i` shifts `F k` into `F (k + 1)` for all `k < N`, then
`wordKer f N = ⊤`. -/
theorem wordKer_eq_top_of_filtration {f : ι → Module.End R M} {F : ℕ → Submodule R M} {N : ℕ}
    (h0 : F 0 = ⊤) (hN : F N = ⊥) (hshift : ∀ i, ∀ k < N, (F k).map (f i) ≤ F (k + 1)) :
    wordKer f N = ⊤ := by
  classical
  exact top_le_iff.mp <|
    (wordKer_card_filter_ne_eq_top_of_filtration h0 hN hshift).symm.le.trans <|
    monotone_wordKer f <| (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

end Module.End
