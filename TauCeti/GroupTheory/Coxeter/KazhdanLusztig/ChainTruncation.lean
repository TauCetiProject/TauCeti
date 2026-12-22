/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.PPolynomial
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.StrictChain

/-!
# A nonrecursive chain formula for Kazhdan–Lusztig polynomials

For a strict Bruhat chain `C = (u = a₀ < a₁ < ⋯ < a_k = v)` with `k ≥ 1` steps, the truncated
R-polynomial `R_C` (`CoxeterSystem.rChainPolynomial v`) is `R(a₀, a₁)` when `k = 1`, and
`R(a₀, a₁) · L_{<d(a₁, v)/2}(R_{(a₁, …, a_k)})` when `k ≥ 2`. Here `d(a, v) = ℓ(v) - ℓ(a)`, and
`L_{<d/2}` keeps the coefficients of `q ^ i` with `2 i < d`, realized as the remainder modulo
`X ^ ((d + 1) / 2)`. The whole tail polynomial is truncated before the multiplication.

The main result `CoxeterSystem.pPolynomial_sub_reflect_eq_sum_strictChains` expresses the
difference between a Kazhdan–Lusztig polynomial and its bounded reciprocal as a signed sum over
strict chains:
`P(u, v) - q ^ d P(u, v)(1/q) = ∑_C (-1) ^ k R_C`, with `d = ℓ(v) - ℓ(u)` and `k` the number of
steps of `C`. Truncating below `d / 2` gives the nonrecursive formula
`CoxeterSystem.pPolynomial_eq_sum_strictChains_modByMonic`, which expresses `P(u, v)` for
`u ≠ v` through R-polynomials alone. Both formulas hold in arbitrary, possibly infinite,
Coxeter groups, since the strict chains of a Bruhat interval form a finite set.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
equations (5.28)–(5.29), Theorem 5.5.2 and Corollary 5.5.3.
-/

public section

open Polynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The truncated R-polynomial `R_C` of a chain `C = [a₀, a₁, …, a_k]` ending at `v`. It is
`R(a₀, a₁)` for a chain with one step, and `R(a₀, a₁)` times the truncation of the value on the
tail `[a₁, …, a_k]` below half of `ℓ(v) - ℓ(a₁)` for a chain with at least two steps. The upper
endpoint `v` is a parameter, intended to be the last entry of the chain; lists with no step have
value zero, and do not occur in the chain formulas. -/
noncomputable def rChainPolynomial (v : W) : List W → ℤ[X]
  | [a, b] => cs.rPolynomial a b
  | a :: b :: c :: l => cs.rPolynomial a b *
      (rChainPolynomial v (b :: c :: l) %ₘ X ^ ((cs.length v - cs.length b + 1) / 2))
  | _ => 0

/-- The truncated R-polynomial of the empty list is zero. -/
@[simp]
theorem rChainPolynomial_nil (v : W) : cs.rChainPolynomial v [] = 0 := by
  rw [rChainPolynomial] <;> simp

/-- The truncated R-polynomial of a chain with no step is zero. -/
@[simp]
theorem rChainPolynomial_singleton (v a : W) : cs.rChainPolynomial v [a] = 0 := by
  rw [rChainPolynomial] <;> simp

/-- A chain with one step has the R-polynomial of that step. -/
@[simp]
theorem rChainPolynomial_pair (v a b : W) : cs.rChainPolynomial v [a, b] = cs.rPolynomial a b := by
  rw [rChainPolynomial]

/-- A chain with at least two steps multiplies its first R-polynomial by the truncation of the
value on its tail. -/
@[simp]
theorem rChainPolynomial_cons_cons_cons (v a b c : W) (l : List W) :
    cs.rChainPolynomial v (a :: b :: c :: l) = cs.rPolynomial a b *
      (cs.rChainPolynomial v (b :: c :: l) %ₘ X ^ ((cs.length v - cs.length b + 1) / 2)) := by
  rw [rChainPolynomial]

variable [DecidableEq W]

/-- Prepending a first step `a` to a strict Bruhat chain with at least one step from `c`
multiplies `R(a, c)` by the truncation of the value on that chain. -/
theorem rChainPolynomial_cons_of_mem_strictChains (v a : W) {c b : W} {m : ℕ} {l : List W}
    (hl : letI := cs.bruhatPartialOrder
      letI := cs.bruhatLocallyFiniteOrder
      l ∈ TauCeti.strictChains c b (m + 1)) :
    cs.rChainPolynomial v (a :: l) = cs.rPolynomial a c *
      (cs.rChainPolynomial v l %ₘ X ^ ((cs.length v - cs.length c + 1) / 2)) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  obtain ⟨x, -, l', hl', rfl⟩ := TauCeti.mem_strictChains_succ.1 hl
  have h := TauCeti.head?_eq_of_mem_strictChains hl'
  match l', h with
  | y :: t, _ => rw [rChainPolynomial_cons_cons_cons]

/-- A sum over the strict Bruhat chains from `u` to `v` with at least one and at most `N` steps
only depends on `N` up to the length difference `ℓ(v) - ℓ(u)`. -/
private theorem sum_range_strictChains_succ_eq {u v : W} {N : ℕ}
    (hN : cs.length v - cs.length u ≤ N) (f : ℕ → List W → ℤ[X]) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    ∑ m ∈ Finset.range N, ∑ l ∈ TauCeti.strictChains u v (m + 1), f m l =
      ∑ m ∈ Finset.range (cs.length v - cs.length u),
        ∑ l ∈ TauCeti.strictChains u v (m + 1), f m l := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  refine (Finset.sum_subset (Finset.range_subset_range.2 hN) fun m _ hm => ?_).symm
  refine Finset.sum_eq_zero fun l hl => absurd ?_ hm
  have h := TauCeti.add_le_of_mem_strictChains cs.bruhatPartialOrder_length_strictMono hl
  rw [Finset.mem_range]
  omega

/-- There is no strict Bruhat chain between incomparable endpoints. -/
private theorem sum_range_strictChains_succ_eq_zero {u v : W} (huv : ¬cs.BruhatLE u v) (N : ℕ)
    (f : ℕ → List W → ℤ[X]) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    ∑ m ∈ Finset.range N, ∑ l ∈ TauCeti.strictChains u v (m + 1), f m l = 0 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l hl => absurd ?_ huv
  rw [← cs.bruhatPartialOrder_le]
  exact TauCeti.le_of_mem_strictChains hl

/-- Truncation commutes with signed double sums. -/
private theorem sum_sum_neg_one_pow_mul_modByMonic {ι κ : Type*} (s : Finset ι)
    (t : ι → Finset κ) (e : ι → ℕ) (g : ι → κ → ℤ[X]) (q : ℤ[X]) :
    (∑ i ∈ s, ∑ j ∈ t i, (-1) ^ e i * g i j) %ₘ q =
      ∑ i ∈ s, ∑ j ∈ t i, (-1) ^ e i * (g i j %ₘ q) := by
  rw [← modByMonicHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [modByMonicHom_apply]
  rcases neg_one_pow_eq_or ℤ[X] (e i) with h | h <;> simp [h, neg_modByMonic]

/-- Prepending a first step `u` to the strict Bruhat chains from `c` with at least one and at
most `n` steps turns their signed sum into minus `R(u, c)` times its truncation. -/
private theorem sum_range_strictChains_cons (u : W) {c v : W} (n : ℕ) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    ∑ m ∈ Finset.range n, ∑ l ∈ TauCeti.strictChains c v (m + 1),
        (-1) ^ (m + 1 + 1) * cs.rChainPolynomial v (u :: l) =
      -(cs.rPolynomial u c * ((∑ m ∈ Finset.range n, ∑ l ∈ TauCeti.strictChains c v (m + 1),
        (-1) ^ (m + 1) * cs.rChainPolynomial v l) %ₘ
          X ^ ((cs.length v - cs.length c + 1) / 2))) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [sum_sum_neg_one_pow_mul_modByMonic, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [cs.rChainPolynomial_cons_of_mem_strictChains v u hl, pow_succ]
  ring

/-- **Chain formula for the reciprocal difference.** The difference between a Kazhdan–Lusztig
polynomial and its bounded reciprocal is the sum, over the strict Bruhat chains
`u = a₀ < ⋯ < a_k = v` with `k ≥ 1` steps, of `(-1) ^ k R_C`:
`P(u, v) - q ^ d P(u, v)(1/q) = ∑_C (-1) ^ k R_C`, where `d = ℓ(v) - ℓ(u)`. A strict chain has
at most `d` steps, so the range of `k` loses no chain. -/
theorem pPolynomial_sub_reflect_eq_sum_strictChains (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pPolynomial u v - reflect (cs.length v - cs.length u) (cs.pPolynomial u v) =
      ∑ m ∈ Finset.range (cs.length v - cs.length u),
        ∑ l ∈ TauCeti.strictChains u v (m + 1), (-1) ^ (m + 1) * cs.rChainPolynomial v l := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  induction hd : cs.length v - cs.length u using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases huv : cs.BruhatLE u v
    swap
    · rw [cs.pPolynomial_eq_zero_of_not_bruhatLE huv, reflect_zero, sub_zero,
        cs.sum_range_strictChains_succ_eq_zero huv]
    obtain rfl | hne := eq_or_ne u v
    · subst hd
      simp
    have huv' : u < v := cs.bruhatPartialOrder_lt.2 ⟨huv, hne⟩
    have hvmem : v ∈ Finset.Ioc u v := Finset.mem_Ioc.2 ⟨huv', le_rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := huv.length_lt_of_ne hne; omega⟩
    -- The left side is minus the triangular sum over the half-open interval `(u, v]`.
    have hleft : cs.pPolynomial u v - reflect (n + 1) (cs.pPolynomial u v) =
        -∑ c ∈ Finset.Ioc u v, cs.rPolynomial u c * cs.pPolynomial c v := by
      rw [← hd, ← neg_sub, cs.pConditions_pPolynomial.reflect_sub_self_eq_sum huv,
        ← cs.bruhatLocallyFiniteOrder_Icc, Finset.Icc_erase_left]
    -- Each chain with at least two steps is a first step `u < c` followed by a chain from `c`.
    have hterm : ∀ c ∈ Finset.Ioc u v,
        ∑ m ∈ Finset.range n, ∑ l ∈ TauCeti.strictChains c v (m + 1),
            (-1) ^ (m + 1 + 1) * cs.rChainPolynomial v (u :: l) =
          if c = v then 0 else -(cs.rPolynomial u c * cs.pPolynomial c v) := by
      intro c hc
      obtain ⟨huc, hcv⟩ := Finset.mem_Ioc.1 hc
      have hlen := cs.bruhatPartialOrder_length_strictMono huc
      rw [cs.sum_range_strictChains_cons u n]
      split_ifs with hcv'
      · subst hcv'
        simp
      · have hcv'' : cs.BruhatLE c v := by rw [← cs.bruhatPartialOrder_le]; exact hcv
        have hlv := hcv''.length_le
        rw [cs.sum_range_strictChains_succ_eq (by omega),
          ← ih (cs.length v - cs.length c) (by omega) c rfl,
          sub_reflect_modByMonic_X_pow_half (cs.two_mul_natDegree_pPolynomial_lt hcv'' hcv')]
    -- The chain with a single step contributes `-R(u, v)`.
    have h₀ : ∑ l ∈ TauCeti.strictChains u v (0 + 1), (-1) ^ (0 + 1) * cs.rChainPolynomial v l =
        -cs.rPolynomial u v := by
      simp [TauCeti.strictChains_one_of_lt huv']
    have h₁ : ∑ m ∈ Finset.range n, ∑ l ∈ TauCeti.strictChains u v (m + 1 + 1),
          (-1) ^ (m + 1 + 1) * cs.rChainPolynomial v l =
        ∑ c ∈ Finset.Ioc u v, if c = v then 0 else -(cs.rPolynomial u c * cs.pPolynomial c v) := by
      rw [Finset.sum_congr rfl fun m _ => TauCeti.sum_strictChains_succ _ u v (m + 1),
        Finset.sum_comm]
      exact Finset.sum_congr rfl hterm
    rw [hleft, Finset.sum_range_succ', h₀, h₁, ← Finset.sum_erase_add _ _ hvmem,
      ← Finset.sum_erase_add _ _ hvmem, cs.pPolynomial_self, mul_one]
    simp only [↓reduceIte, add_zero, neg_add, add_left_inj, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c hc => (ite_eq_right (Finset.ne_of_mem_erase hc)).symm

variable {cs} in
/-- **Nonrecursive chain formula for Kazhdan–Lusztig polynomials.** For `u ≠ v`, the
Kazhdan–Lusztig polynomial `P(u, v)` is the sum, over the strict Bruhat chains
`u = a₀ < ⋯ < a_k = v` with `k ≥ 1` steps, of `(-1) ^ k L_{<d/2}(R_C)`, where
`d = ℓ(v) - ℓ(u)` and `L_{<d/2}` keeps the coefficients of `q ^ i` with `2 i < d`. -/
theorem pPolynomial_eq_sum_strictChains_modByMonic {u v : W} (hne : u ≠ v) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pPolynomial u v =
      ∑ m ∈ Finset.range (cs.length v - cs.length u), ∑ l ∈ TauCeti.strictChains u v (m + 1),
        (-1) ^ (m + 1) *
          (cs.rChainPolynomial v l %ₘ X ^ ((cs.length v - cs.length u + 1) / 2)) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  by_cases huv : cs.BruhatLE u v
  · rw [← sum_sum_neg_one_pow_mul_modByMonic, ← cs.pPolynomial_sub_reflect_eq_sum_strictChains,
      sub_reflect_modByMonic_X_pow_half (cs.two_mul_natDegree_pPolynomial_lt huv hne)]
  · rw [cs.pPolynomial_eq_zero_of_not_bruhatLE huv, cs.sum_range_strictChains_succ_eq_zero huv]

end CoxeterSystem
