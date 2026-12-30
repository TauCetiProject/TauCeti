/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.SisterCeline
import Mathlib.Algebra.BigOperators.Module

/-!
# Zeilberger's theorem: telescopers of proper hypergeometric terms

Let `F` be a proper hypergeometric term with shift ratios `ρ(j, i) = F(n + j, k + i) / F(n, k)`.
A *telescoper* of `F` consists of polynomials `a₀(n), …, a_J(n)` in `n` alone, not all zero, and a
rational function `R(n, k)` such that `∑ⱼ aⱼ(n) ρ(j, 0) = R(n, k + 1) ρ(0, 1) - R(n, k)`: the
quotient by `F(n, k)` of the telescoped recurrence `∑ⱼ aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)`
with `G = R F`.

A nonzero `k`-free annihilating operator `L = ∑_{i ≤ I, j ≤ J} c_{ij}(n) Nʲ Kⁱ`, as provided by
Sister Celine's theorem, yields a telescoper. Write `L = A(N) + (K - 1) B(N, K)` with
`A(N) = L(N, 1)`. If `A ≠ 0`, the proof takes `aⱼ = ∑ᵢ c_{ij}` and the certificate
`R = -∑_{i, j} c_{ij}(n) ∑_{i' < i} ρ(j, i')`, so `G = -B F`. If `A = 0`,
then `L = (K - 1) L'`, and `h = L' F / F` satisfies `h(n, k + 1) ρ(0, 1) = h`. If `h = 0`, the
operator `L'` is an annihilator of lower degree in `K`. Otherwise the quotient
`h(n + 1, k) ρ(1, 0) / h` is invariant under `k ↦ k + 1`, hence a quotient `p(n) / q(n)` of
polynomials in `n`, and `(q(n) N - p(n)) L'` is a nonzero annihilator of lower degree in `K`.
Induction on the degree in `K` concludes.

## Main results

* `TauCeti.ProperHypergeometricTerm.exists_telescoper_of_sum_ne_zero`: a telescoper of order
  at most `J` exists when `L(N, 1) ≠ 0` in characteristic zero.
* `TauCeti.ProperHypergeometricTerm.exists_telescoper_of_annihilator`: in characteristic zero, a
  nonzero `k`-free annihilating operator with `I` shifts in `k` and `J` shifts in `n` yields a
  telescoper of order at most `I + J`.
* `TauCeti.ProperHypergeometricTerm.exists_telescoper`: *Zeilberger's theorem*, in characteristic
  zero every proper hypergeometric term has a telescoper, with an explicit bound for its order.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Theorem 6.2.1, p. 107, and
  its proof, pp. 107–108.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Texts and Monographs in Symbolic Computation,
  Springer, 2011, Theorem 5.1, p. 107.

The proofs are adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
files `COMB/Hypergeometric/Telescoper.lean` and `COMB/Hypergeometric/Zeilberger.lean`.
-/

public section

open Finset

namespace TauCeti

namespace ProperHypergeometricTerm

variable {K : Type*} [CommRing K] [IsDomain K]

/-- In characteristic zero, if `L` annihilates `F`, has degree at most `J` in `N` and satisfies
`L(N, 1) ≠ 0`, then `F` has a telescoper of order at most `J`. -/
theorem exists_telescoper_of_sum_ne_zero [CharZero K] (F : ProperHypergeometricTerm K)
    (I J : ℕ) (c : ℕ → ℕ → Polynomial K) (hc : ∃ j ≤ J, ∑ i ∈ range (I + 1), c i j ≠ 0)
    (hL : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (c i j) * F.shiftRatio j i = 0) :
    ∃ J' ≤ J, ∃ a : Fin (J' + 1) → Polynomial K, (∃ j, a j ≠ 0) ∧ ∃ R : RatFunc₂ K,
      ∑ j, RatFunc₂.polyN (a j) * F.shiftRatio j 0 =
        RatFunc₂.shift 0 1 R * F.shiftRatio 0 1 - R := by
  refine ⟨J, le_rfl, fun j ↦ ∑ i ∈ range (I + 1), c i j, ?_,
    -∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (c i j) * ∑ i' ∈ range i, F.shiftRatio j i', ?_⟩
  · obtain ⟨j, hj, h⟩ := hc
    exact ⟨⟨j, by omega⟩, h⟩
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ RatFunc₂.polyN (∑ i ∈ range (I + 1), c i j) *
    F.shiftRatio j 0) (J + 1)]
  calc ∑ j ∈ range (J + 1), RatFunc₂.polyN (∑ i ∈ range (I + 1), c i j) * F.shiftRatio j 0
      = ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
          RatFunc₂.polyN (c i j) * (F.shiftRatio j 0 - F.shiftRatio j i) := by
        simp only [mul_sub, sum_sub_distrib, hL, sub_zero, map_sum, sum_mul]
        exact sum_comm
    _ = ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), RatFunc₂.polyN (c i j) *
          ∑ i' ∈ range i, (F.shiftRatio j i' - F.shiftRatio j (i' + 1)) := by
        simp only [sum_range_sub']
    _ = _ := by
        simp only [map_neg, map_sum, map_mul, RatFunc₂.shift_zero_polyN, neg_mul, sum_mul,
          mul_assoc, shift_zero_one_shiftRatio_mul, mul_sub, sum_sub_distrib]
        ring

/-- The coefficients `c'_{ij} = -∑_{i' ≤ i} c_{i'j}` of the quotient `L'` of an operator
`L = ∑ c_{ij}(n) Nʲ Kⁱ` with `L(N, 1) = 0` by `K - 1`. -/
private noncomputable def quotKSubOne (c : ℕ → ℕ → Polynomial K) (i j : ℕ) : Polynomial K :=
  -∑ i' ∈ range (i + 1), c i' j

omit [IsDomain K] in
/-- The quotient of a nonzero operator `L` with `L(N, 1) = 0` by `K - 1` is nonzero. -/
private theorem exists_quotKSubOne_ne_zero {I J : ℕ} {c : ℕ → ℕ → Polynomial K}
    (hc : ∃ i ≤ I + 1, ∃ j ≤ J, c i j ≠ 0) (hA : ∀ j ≤ J, ∑ i ∈ range (I + 1 + 1), c i j = 0) :
    ∃ i ≤ I, ∃ j ≤ J, quotKSubOne c i j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, j, hj, h⟩ := hc
  have hc'i (i : ℕ) (hi : i ≤ I + 1) : quotKSubOne c i j = 0 := by
    rcases hi.lt_or_eq with hi | rfl
    · exact hcon i (by omega) j hj
    · simp [quotKSubOne, hA j hj]
  apply h
  rcases i with _ | i
  · simpa [quotKSubOne] using hc'i 0 (by omega)
  · have h1 := hc'i i (by omega)
    have h2 := hc'i (i + 1) hi
    simp only [quotKSubOne, sum_range_succ _ (i + 1), neg_add, neg_eq_zero] at h1 h2
    rwa [h1, neg_zero, zero_add, neg_eq_zero] at h2

/-- If `L = ∑_{i ≤ I + 1, j ≤ J} c_{ij}(n) Nʲ Kⁱ` annihilates `F` and `L(N, 1) = 0`, then
`h = ∑_{i ≤ I, j ≤ J} c'_{ij}(n) ρ(j, i)`, for the quotient `L'` of `L` by `K - 1`, satisfies
`h(n, k + 1) ρ(0, 1) = h`. -/
private theorem shift_sum_quotKSubOne_mul [CharZero K] (F : ProperHypergeometricTerm K)
    {I J : ℕ} {c : ℕ → ℕ → Polynomial K} (hA : ∀ j ≤ J, ∑ i ∈ range (I + 1 + 1), c i j = 0)
    (hL : ∑ i ∈ range (I + 1 + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (c i j) * F.shiftRatio j i = 0) :
    RatFunc₂.shift 0 1 (∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
        RatFunc₂.polyN (quotKSubOne c i j) * F.shiftRatio j i) * F.shiftRatio 0 1 =
      ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
        RatFunc₂.polyN (quotKSubOne c i j) * F.shiftRatio j i := by
  -- Summation by parts in `i`, for each `j`.
  have key : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (quotKSubOne c i j) * (F.shiftRatio j (i + 1) - F.shiftRatio j i) = 0 := by
    rw [← hL, sum_comm, sum_comm (s := range (I + 1 + 1))]
    refine sum_congr rfl fun j hj ↦ ?_
    have h := sum_range_by_parts' (fun i ↦ RatFunc₂.polyN (c i j)) (fun i ↦ F.shiftRatio j i)
      (I + 1 + 1)
    simp only [smul_eq_mul, ← map_sum, hA j (Nat.lt_succ_iff.1 (mem_range.1 hj)), map_zero,
      zero_mul, zero_sub, Nat.add_sub_cancel] at h
    simp [h, quotKSubOne, map_neg, map_sum]
  rw [← sub_eq_zero, ← key]
  simp only [map_sum, map_mul, RatFunc₂.shift_zero_polyN, sum_mul, mul_assoc,
    shift_zero_one_shiftRatio_mul, mul_sub, sum_sub_distrib]

/-- The shift `N L'` of an operator `L' = ∑_{j ≤ J} c_j(n) Nʲ` in `n`, applied to `F`:
`∑_{1 ≤ j ≤ J + 1} c_{j-1}(n + 1) ρ(j, i) = (∑_{j ≤ J} c_j(n) ρ(j, i))(n + 1, k) ρ(1, 0)`. -/
private theorem sum_ite_eq_zero_comp_mul_shiftRatio [CharZero K]
    (F : ProperHypergeometricTerm K) (J : ℕ) (c : ℕ → Polynomial K) (i : ℕ) :
    ∑ j ∈ range (J + 1 + 1), RatFunc₂.polyN (if j = 0 then 0 else
        (c (j - 1)).comp (Polynomial.X + 1)) * F.shiftRatio j i =
      RatFunc₂.shift 1 0 (∑ j ∈ range (J + 1), RatFunc₂.polyN (c j) * F.shiftRatio j i) *
        F.shiftRatio 1 0 := by
  rw [sum_range_succ']
  simp [map_sum, sum_mul, mul_assoc]

/-- If `h = L'F / F` is nonzero and satisfies `h(n, k + 1) ρ(0, 1) = h`, where `L'` has
degrees at most `I` in `K` and `J` in `N`, then `F` has a nonzero annihilator of degrees at most
`I` in `K` and `J + 1` in `N`. -/
private theorem exists_annihilator_mul [CharZero K] (F : ProperHypergeometricTerm K)
    (I J : ℕ) (c' : ℕ → ℕ → Polynomial K) {h : RatFunc₂ K}
    (hdef : h = ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (c' i j) * F.shiftRatio j i)
    (hh : RatFunc₂.shift 0 1 h * F.shiftRatio 0 1 = h) (h0 : h ≠ 0) :
    ∃ c'' : ℕ → ℕ → Polynomial K, (∃ i ≤ I, ∃ j ≤ J + 1, c'' i j ≠ 0) ∧
      ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1 + 1),
        RatFunc₂.polyN (c'' i j) * F.shiftRatio j i = 0 := by
  -- As `h ≠ 0`, the polynomial factor of `F` and the operator `L'` are nonzero.
  have hF : F.poly ≠ 0 := fun hF ↦ h0 <| by
    simp [hdef, fun s t ↦ shiftRatio_eq_zero_iff (F := F) (s := s) (t := t) |>.2 (Or.inl hF)]
  have hc' : ∃ i ≤ I, ∃ j ≤ J, c' i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h0 (hdef.trans (sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_))
    rw [hcon i (Nat.lt_succ_iff.1 (mem_range.1 hi)) j (Nat.lt_succ_iff.1 (mem_range.1 hj)),
      map_zero, zero_mul]
  have hρ : F.shiftRatio 1 0 ≠ 0 := F.shiftRatio_ne_zero hF (Or.inr rfl)
  obtain ⟨p, q, hq, he⟩ := RatFunc₂.exists_eq_polyN_div_of_shift_eq
    (RatFunc₂.shift_zero_one_shift_one_zero_mul_div F.shiftRatio_compat hh)
  have hq' : RatFunc₂.polyN q ≠ 0 := (map_ne_zero_iff _ RatFunc₂.polyN_injective).2 hq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div, div_eq_zero_iff] at he
    exact he.elim (mul_ne_zero ((map_ne_zero_iff _ (RatFunc₂.shift_bijective 1 0).injective).2 h0)
      hρ) h0
  set c'' : ℕ → ℕ → Polynomial K := fun i j ↦
    q * (if j = 0 then 0 else (c' i (j - 1)).comp (Polynomial.X + 1)) -
      p * (if j ≤ J then c' i j else 0)
  refine ⟨c'', ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨i, hi, j, hj, hne⟩ := hc'
    refine hne ?_
    clear hne
    induction j with
    | zero => simpa [c'', hp] using hcon i hi 0 (Nat.zero_le _)
    | succ j ihj => simpa [c'', hp, ihj (by omega), hj] using hcon i hi (j + 1) (by omega)
  have s2 (i : ℕ) : ∑ j ∈ range (J + 1 + 1), RatFunc₂.polyN (if j ≤ J then c' i j else 0) *
      F.shiftRatio j i = ∑ j ∈ range (J + 1), RatFunc₂.polyN (c' i j) * F.shiftRatio j i := by
    rw [sum_range_succ, ite_eq_right (by omega), map_zero, zero_mul, add_zero]
    exact sum_congr rfl fun j hj ↦ by rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hj)]
  have he' : RatFunc₂.shift 1 0 h * F.shiftRatio 1 0 =
      RatFunc₂.polyN p / RatFunc₂.polyN q * h := by
    rw [← he, div_mul_cancel₀ _ h0]
  calc ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1 + 1), RatFunc₂.polyN (c'' i j) * F.shiftRatio j i
      = RatFunc₂.polyN q * ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1 + 1),
          RatFunc₂.polyN (if j = 0 then 0 else (c' i (j - 1)).comp (Polynomial.X + 1)) *
            F.shiftRatio j i -
        RatFunc₂.polyN p * ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1 + 1),
          RatFunc₂.polyN (if j ≤ J then c' i j else 0) * F.shiftRatio j i := by
        simp only [c'', map_sub, map_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
    _ = RatFunc₂.polyN q * (RatFunc₂.shift 1 0 h * F.shiftRatio 1 0) - RatFunc₂.polyN p * h := by
        simp only [sum_ite_eq_zero_comp_mul_shiftRatio, s2, hdef, map_sum, sum_mul]
    _ = 0 := by rw [he', ← mul_assoc, mul_div_cancel₀ _ hq', sub_self]

/-- **Telescoper from a nonzero annihilating operator.** In characteristic zero, if a proper
hypergeometric term `F` is annihilated by a nonzero operator `∑_{i ≤ I, j ≤ J} c_{ij}(n) Nʲ Kⁱ`
with coefficients polynomials in `n`, that is `∑_{i ≤ I, j ≤ J} c_{ij}(n) ρ(j, i) = 0`, then
there are `J' ≤ I + J`, polynomials `a₀(n), …, a_{J'}(n)`, not all zero, and a rational function
`R` with `∑ⱼ aⱼ(n) ρ(j, 0) = R(n, k + 1) ρ(0, 1) - R(n, k)`. -/
theorem exists_telescoper_of_annihilator [CharZero K] (F : ProperHypergeometricTerm K)
    (I J : ℕ) (c : ℕ → ℕ → Polynomial K) (hc : ∃ i ≤ I, ∃ j ≤ J, c i j ≠ 0)
    (hL : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (c i j) * F.shiftRatio j i = 0) :
    ∃ J' ≤ I + J, ∃ a : Fin (J' + 1) → Polynomial K, (∃ j, a j ≠ 0) ∧ ∃ R : RatFunc₂ K,
      ∑ j, RatFunc₂.polyN (a j) * F.shiftRatio j 0 =
        RatFunc₂.shift 0 1 R * F.shiftRatio 0 1 - R := by
  induction I using Nat.strong_induction_on generalizing J c with
  | _ I ih =>
  by_cases hA : ∃ j ≤ J, ∑ i ∈ range (I + 1), c i j ≠ 0
  · obtain ⟨J', hJ', h⟩ := F.exists_telescoper_of_sum_ne_zero I J c hA hL
    exact ⟨J', by omega, h⟩
  push Not at hA
  obtain _ | I := I
  · obtain ⟨i, hi, j, hj, h⟩ := hc
    obtain rfl : i = 0 := by omega
    exact absurd (by simpa using hA j hj) h
  -- Division by `K - 1`: `L = (K - 1) L'`, and `h = L' F / F`.
  have hh := F.shift_sum_quotKSubOne_mul hA hL
  by_cases h0 : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (quotKSubOne c i j) * F.shiftRatio j i = 0
  · obtain ⟨J', hJ', h⟩ := ih I (by omega) J _ (exists_quotKSubOne_ne_zero hc hA) h0
    exact ⟨J', by omega, h⟩
  · obtain ⟨c'', hc'', hL''⟩ := F.exists_annihilator_mul I J _ rfl hh h0
    obtain ⟨J', hJ', h⟩ := ih I (by omega) (J + 1) c'' hc'' hL''
    exact ⟨J', by omega, h⟩

/-- **Zeilberger's theorem** (Petkovšek–Wilf–Zeilberger, Theorem 6.2.1, p. 107; Kauers–Paule,
Theorem 5.1, p. 107). In characteristic zero, every proper hypergeometric term `F` has a
telescoper: there are polynomials `a₀(n), …, a_J(n)`, not all zero, and a rational function `R`
with `∑ⱼ aⱼ(n) ρ(j, 0) = R(n, k + 1) ρ(0, 1) - R(n, k)`, the quotient by `F(n, k)` of
`∑ⱼ aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)` with `G = R F`. The order `J` is at most `I + J₀`
with `I = 2 α + 1` and `J₀ = deg_k P + 2 β (2 α + 1)`, the bounds of Sister Celine's theorem, where
`α` and `β` are the `n`- and `k`-weights of `F` and `P` is its polynomial factor. -/
theorem exists_telescoper [CharZero K] (F : ProperHypergeometricTerm K) :
    ∃ J ≤ 2 * F.nWeight + 1 + (F.poly.degreeOf 1 + 2 * F.kWeight * (2 * F.nWeight + 1)),
      ∃ a : Fin (J + 1) → Polynomial K, (∃ j, a j ≠ 0) ∧ ∃ R : RatFunc₂ K,
        ∑ j, RatFunc₂.polyN (a j) * F.shiftRatio j 0 =
          RatFunc₂.shift 0 1 R * F.shiftRatio 0 1 - R := by
  obtain ⟨c, hc, hL⟩ := F.exists_annihilator
  exact F.exists_telescoper_of_annihilator _ _ c hc hL

end ProperHypergeometricTerm

end TauCeti
