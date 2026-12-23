/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.AdjointWeights
public import TauCeti.Combinatorics.Enumerative.Eulerian.DifferenceLaw
import TauCeti.Algebra.Order.Group.Multiset
import TauCeti.Combinatorics.Enumerative.Eulerian.CentralMass

/-!
# Classical adjoint profiles with Eulerian multiplicities

Let `n ≥ 2` and `d > 0`. The *Eulerian weights* `TauCeti.eulerianWeights n d` are the integers
`0 ≤ q < n`, each with multiplicity `d · A(n, q)`, where `A(n, q)` is the Eulerian number. They
form a multiset of `N = n! · d` integers, symmetric about `(n - 1) / 2` by the row symmetry of the
Eulerian numbers.

In the work of Lawrence and Sawin these are the Hodge numbers, in descending de Rham degree `q`,
of the middle cohomology of a smooth ample hypersurface of normalized degree `d` in an abelian
variety of dimension `n`, twisted by a generic character; the intersection pairing takes values in
weight `n - 1`. For the weight-zero adjoint Hodge numbers `h^0` of the classical groups `H` that
can carry this cohomology, this file proves the inequality `2 h^0 < dim H + rank H`, for
`H = GL_N` and `H = GSp_N` for every `n ≥ 2`, and for `H = GO_N` when `n` is odd. The `GO_N` case
uses the middle weight `(n - 1) / 2`, which exists only for odd `n`: for `n = 2` and `d = 1` the
group `GO_2` gives equality.

The main input from the Eulerian numbers is the central-mass bound
`2 ∑_{q < n} A(n, q)² ≤ (n!)²` of `TauCeti.two_mul_sum_range_eulerianNumber_sq_le_factorial_sq`.
Besides it, the cardinality `N = n! · d` uses the row sum `∑_{q < n} A(n, q) = n!`, and the
`GO_N` case uses the positivity of the middle Eulerian number `A(n, (n - 1) / 2)` for odd `n`.

Since the adjoint weights are symmetric under negation, `dim H = h^0 + 2 A`, where `A` counts the
positive weights, so each inequality can equally be stated as `h^0 < rank H + 2 A`.

## Main definitions

* `TauCeti.eulerianWeights n d`: the multiset of Eulerian weights.

## Main results

* `TauCeti.count_eulerianWeights`, `TauCeti.mem_eulerianWeights`,
  `TauCeti.card_eulerianWeights`, `TauCeti.map_sub_eulerianWeights`: multiplicities, membership,
  cardinality `n! · d` and symmetry.
* `TauCeti.natCast_count_endWeights_eulerianWeights`: the `GL_N` adjoint profile is `N² β`, with
  `β` the Eulerian difference law.
* `TauCeti.two_mul_count_zero_endWeights_eulerianWeights_lt`: the `GL_N` inequality.
* `TauCeti.two_mul_count_zero_gspAdjointWeights_eulerianWeights_lt`: the `GSp_N` inequality.
* `TauCeti.two_mul_count_zero_goAdjointWeights_eulerianWeights_lt`: the `GO_N` inequality for
  odd `n`.
* `TauCeti.count_zero_endWeights_eulerianWeights_lt`,
  `TauCeti.count_zero_gspAdjointWeights_eulerianWeights_lt` and
  `TauCeti.count_zero_goAdjointWeights_eulerianWeights_lt`: the same three inequalities in the
  form `h^0 < rank H + 2 A`.
* `TauCeti.two_mul_count_zero_goAdjointWeights_eulerianWeights_two_one`: for `n = 2`, `d = 1`
  the `GO_2` inequality fails, so the hypothesis `Odd n` cannot simply be omitted.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix A, Lemma A.1. The lemma states the strict
  inequality without a parity restriction; it holds for the geometric parity choices (`GO_N` for
  odd `n`) but fails for the nongeometric `GO_2` at `n = 2`, `d = 1`, see
  `TauCeti.two_mul_count_zero_goAdjointWeights_eulerianWeights_two_one`.
-/

public section

open Finset Multiset

namespace TauCeti

/-- The *Eulerian weights*: the integers `0 ≤ q < n`, each with multiplicity `d · A(n, q)`. -/
def eulerianWeights (n d : ℕ) : Multiset ℤ :=
  ∑ q ∈ range n, (d * eulerianNumber n q) • {(q : ℤ)}

theorem eulerianWeights_def (n d : ℕ) :
    eulerianWeights n d = ∑ q ∈ range n, (d * eulerianNumber n q) • {(q : ℤ)} := (rfl)

/-- Summing a function over the Eulerian weights weighs `f q` by `d · A(n, q)`. -/
theorem sum_map_eulerianWeights {M : Type*} [AddCommMonoid M] (n d : ℕ) (f : ℤ → M) :
    ((eulerianWeights n d).map f).sum = ∑ q ∈ range n, (d * eulerianNumber n q) • f q := by
  rw [eulerianWeights, ← coe_mapAddMonoidHom, map_sum, ← coe_sumAddMonoidHom, map_sum]
  simp [map_nsmul, Multiset.sum_nsmul]

/-- The multiplicity of `q < n` among the Eulerian weights is `d · A(n, q)`. -/
theorem count_natCast_eulerianWeights (n d : ℕ) {q : ℕ} (hq : q < n) :
    count (q : ℤ) (eulerianWeights n d) = d * eulerianNumber n q := by
  simp [eulerianWeights, Multiset.count_sum', count_singleton, hq]

/-- The multiplicity of an integer `t` among the Eulerian weights: `d · A(n, t)` for
`0 ≤ t < n`, and `0` otherwise. -/
theorem count_eulerianWeights (n d : ℕ) (t : ℤ) :
    count t (eulerianWeights n d) =
      if 0 ≤ t ∧ t < n then d * eulerianNumber n t.toNat else 0 := by
  split_ifs with ht
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le ht.1
    simpa using count_natCast_eulerianWeights n d (q := q) (by omega)
  · simp only [eulerianWeights, Multiset.count_sum', count_nsmul, count_singleton]
    refine Finset.sum_eq_zero fun q hq => ?_
    have : t ≠ q := fun h => ht ⟨by omega, by simp at hq; omega⟩
    simp [this]

/-- The Eulerian weights are the integers `0 ≤ t < n`, provided `d > 0`. -/
@[simp]
theorem mem_eulerianWeights {n d : ℕ} {t : ℤ} :
    t ∈ eulerianWeights n d ↔ 0 < d ∧ 0 ≤ t ∧ t < n := by
  rw [← count_pos, count_eulerianWeights]
  split_ifs with h
  · have : 0 < eulerianNumber n t.toNat := eulerianNumber_pos_of_lt (by omega)
    simp [h, Nat.mul_pos_iff_of_pos_right this]
  · exact iff_of_false (lt_irrefl 0) fun h' => h h'.2

/-- There are `N = n! · d` Eulerian weights. -/
theorem card_eulerianWeights {n : ℕ} (hn : 0 < n) (d : ℕ) :
    card (eulerianWeights n d) = n.factorial * d := by
  rw [eulerianWeights, Multiset.card_sum]
  simp only [card_nsmul, Multiset.card_singleton, mul_one]
  rw [← Finset.mul_sum, sum_range_eulerianNumber_of_pos hn, mul_comm]

/-- The Eulerian weights are symmetric about `(n - 1) / 2`: the reflection `q ↦ n - 1 - q`
permutes them. This is the row symmetry `A(n, n - 1 - q) = A(n, q)`. -/
@[simp]
theorem map_sub_eulerianWeights (n d : ℕ) :
    (eulerianWeights n d).map ((n - 1 : ℤ) - ·) = eulerianWeights n d := by
  ext t
  have h := count_map_eq_count' ((n - 1 : ℤ) - ·) (eulerianWeights n d) sub_right_injective
    (n - 1 - t)
  simp only [sub_sub_cancel] at h
  rw [h, count_eulerianWeights, count_eulerianWeights]
  split_ifs with h1 h2 h2
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h2.1
    have hq : q < n := by omega
    have hcast : ((n : ℤ) - 1 - q) = ((n - 1 - q : ℕ) : ℤ) := by omega
    rw [hcast, Int.toNat_natCast, Int.toNat_natCast, eulerianNumber_symm hq]
  · omega
  · omega
  · rfl

/-- The sum of the squared multiplicities of the Eulerian weights is `d² ∑_{q < n} A(n, q)²`. -/
theorem sum_map_count_eulerianWeights (n d : ℕ) :
    ((eulerianWeights n d).map fun a => count a (eulerianWeights n d)).sum =
      d ^ 2 * ∑ q ∈ range n, eulerianNumber n q ^ 2 := by
  rw [sum_map_eulerianWeights, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [count_natCast_eulerianWeights n d (Finset.mem_range.mp hq), smul_eq_mul]
  ring

/-- The `GL_N` adjoint profile of the Eulerian weights is the Eulerian difference law: the
multiplicity of the weight `j` in `End(V)` is `N² β_j`, where `N = n! · d`. -/
theorem natCast_count_endWeights_eulerianWeights (n d : ℕ) (j : ℤ) :
    (count j (eulerianWeights n d).endWeights : ℝ) =
      ((n.factorial * d : ℕ) : ℝ) ^ 2 * eulerianDifferenceLaw n j := by
  rw [factorial_mul_sq_mul_eulerianDifferenceLaw, count_endWeights, sum_map_eulerianWeights]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [eulerianWeights, Multiset.count_sum', count_nsmul, count_singleton, smul_eq_mul,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : (q : ℤ) - r = j
  · simp [h, show (q : ℤ) - j = r by omega]
  · simp [h, show (q : ℤ) - j ≠ r by omega]

/-- The central-mass bound in the form used for adjoint profiles: for `n ≥ 2`, twice the sum of
the squared multiplicities of the Eulerian weights is at most `N²`, with `N = n! · d`. -/
theorem two_mul_sum_map_count_eulerianWeights_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    2 * ((eulerianWeights n d).map fun a => count a (eulerianWeights n d)).sum ≤
      card (eulerianWeights n d) ^ 2 := by
  rw [sum_map_count_eulerianWeights, card_eulerianWeights (by omega), mul_pow, mul_left_comm,
    mul_comm (n.factorial ^ 2)]
  exact Nat.mul_le_mul_left _ (two_mul_sum_range_eulerianNumber_sq_le_factorial_sq hn)

/-- **The `GL_N` adjoint inequality for Eulerian weights.** For `n ≥ 2` and `d > 0`,
`2 h^0 < dim GL_N + rank GL_N`, where `N = n! · d` and `h^0` is the weight-zero multiplicity of
`End(V)`. -/
theorem two_mul_count_zero_endWeights_eulerianWeights_lt {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    2 * count 0 (eulerianWeights n d).endWeights <
      card (eulerianWeights n d).endWeights + n.factorial * d := by
  rw [← card_eulerianWeights (by omega)]
  refine two_mul_count_zero_endWeights_lt _ ?_ (two_mul_sum_map_count_eulerianWeights_le hn d)
  rw [← Multiset.card_pos, card_eulerianWeights (by omega)]
  positivity

/-- **The `GSp_N` adjoint inequality for Eulerian weights.** For `n ≥ 2` and `d > 0`, with the
pairing in weight `n - 1`, `2 h^0 < dim GSp_N + rank GSp_N`, where `N = n! · d`,
`dim GSp_N = N(N + 1)/2 + 1` and `rank GSp_N = N/2 + 1`. The symplectic case arises for even `n`,
but the inequality holds for every `n ≥ 2`. -/
theorem two_mul_count_zero_gspAdjointWeights_eulerianWeights_lt {n d : ℕ} (hn : 2 ≤ n)
    (hd : 0 < d) :
    2 * count 0 ((eulerianWeights n d).gspAdjointWeights (n - 1)) <
      card ((eulerianWeights n d).gspAdjointWeights (n - 1)) + (n.factorial * d / 2 + 1) := by
  rw [← card_eulerianWeights (by omega)]
  refine two_mul_count_zero_gspAdjointWeights_lt _ _ ?_
    (two_mul_sum_map_count_eulerianWeights_le hn d)
  rw [← Multiset.card_pos, card_eulerianWeights (by omega)]
  positivity

/-- **The `GO_N` adjoint inequality for Eulerian weights.** For odd `n ≥ 3` and `d > 0`, with the
pairing in weight `n - 1`, `2 h^0 < dim GO_N + rank GO_N`, where `N = n! · d`,
`dim GO_N = N(N - 1)/2 + 1` and `rank GO_N = N/2 + 1`. -/
theorem two_mul_count_zero_goAdjointWeights_eulerianWeights_lt {n d : ℕ} (hn : 2 ≤ n)
    (hodd : Odd n) (hd : 0 < d) :
    2 * count 0 ((eulerianWeights n d).goAdjointWeights (n - 1)) <
      card ((eulerianWeights n d).goAdjointWeights (n - 1)) + (n.factorial * d / 2 + 1) := by
  rw [← card_eulerianWeights (by omega)]
  refine two_mul_count_zero_goAdjointWeights_lt _ ?_
    (two_mul_sum_map_count_eulerianWeights_le hn d)
  -- The middle weight `(n - 1) / 2` occurs among the Eulerian weights.
  obtain ⟨k, rfl⟩ := hodd
  refine Multiset.mem_map.mpr ⟨(k : ℤ), ?_, by push_cast; ring⟩
  rw [← Multiset.count_pos, count_natCast_eulerianWeights _ _ (by omega)]
  exact Nat.mul_pos hd (eulerianNumber_pos_of_lt (by omega))

/-! ### The form `h^0 < rank H + 2 A` -/

/-- **The `GL_N` adjoint inequality for Eulerian weights**, in the form `h^0 < rank GL_N + 2 A`,
where `A` is the number of positive weights of `End(V)`, counted with multiplicity. -/
theorem count_zero_endWeights_eulerianWeights_lt {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    count 0 (eulerianWeights n d).endWeights <
      n.factorial * d + 2 * countP (0 < ·) (eulerianWeights n d).endWeights := by
  have h := two_mul_count_zero_endWeights_eulerianWeights_lt hn hd
  have h' := card_eq_count_zero_add_two_mul_countP_pos _ (eulerianWeights n d).map_neg_endWeights
  omega

/-- **The `GSp_N` adjoint inequality for Eulerian weights**, in the form
`h^0 < rank GSp_N + 2 A`, where `rank GSp_N = N/2 + 1` and `A` is the number of positive weights
of the Lie algebra, counted with multiplicity. -/
theorem count_zero_gspAdjointWeights_eulerianWeights_lt {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    count 0 ((eulerianWeights n d).gspAdjointWeights (n - 1)) <
      (n.factorial * d / 2 + 1) +
        2 * countP (0 < ·) ((eulerianWeights n d).gspAdjointWeights (n - 1)) := by
  have h := two_mul_count_zero_gspAdjointWeights_eulerianWeights_lt hn hd
  have h' := card_eq_count_zero_add_two_mul_countP_pos _
    ((eulerianWeights n d).map_neg_gspAdjointWeights (map_sub_eulerianWeights n d))
  omega

/-- **The `GO_N` adjoint inequality for Eulerian weights**, for odd `n`, in the form
`h^0 < rank GO_N + 2 A`, where `rank GO_N = N/2 + 1` and `A` is the number of positive weights of
the Lie algebra, counted with multiplicity. -/
theorem count_zero_goAdjointWeights_eulerianWeights_lt {n d : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hd : 0 < d) :
    count 0 ((eulerianWeights n d).goAdjointWeights (n - 1)) <
      (n.factorial * d / 2 + 1) +
        2 * countP (0 < ·) ((eulerianWeights n d).goAdjointWeights (n - 1)) := by
  have h := two_mul_count_zero_goAdjointWeights_eulerianWeights_lt hn hodd hd
  have h' := card_eq_count_zero_add_two_mul_countP_pos _
    ((eulerianWeights n d).map_neg_goAdjointWeights (map_sub_eulerianWeights n d))
  omega

/-! ### The parity restriction for `GO_N` -/

/-- For `n = 2` and `d = 1` the orthogonal similitude group `GO_2`, with weights `0, 1` and
pairing in weight `1`, has `2 h^0 = dim GO_2 + rank GO_2 = 4`: the strict inequality of
`TauCeti.two_mul_count_zero_goAdjointWeights_eulerianWeights_lt` fails for `n = 2`, `d = 1`, so its
hypothesis `Odd n` cannot simply be omitted. -/
theorem two_mul_count_zero_goAdjointWeights_eulerianWeights_two_one :
    2 * count 0 ((eulerianWeights 2 1).goAdjointWeights (2 - 1)) =
      card ((eulerianWeights 2 1).goAdjointWeights (2 - 1)) + (Nat.factorial 2 * 1 / 2 + 1) := by
  have h : eulerianWeights 2 1 = {0, 1} := by
    have h1 : eulerianNumber 2 1 = 1 := by
      simpa using eulerianNumber_symm (n := 2) (q := 0) (by omega)
    simp [eulerianWeights, Finset.sum_range_succ, h1]
  have h2 : exteriorSquareWeights {0, 1} = {1} := by
    simp [← cons_zero, exteriorSquareWeights_cons]
  rw [h, goAdjointWeights_def, h2]
  simp [Nat.factorial]

end TauCeti
