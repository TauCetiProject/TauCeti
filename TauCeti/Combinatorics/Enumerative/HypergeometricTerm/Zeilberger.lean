/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.SisterCeline

/-!
# Zeilberger's theorem

A *telescoper* of a proper hypergeometric term `F` is a nonzero operator `∑_{j ≤ J} aⱼ(n) Nʲ` in the
shift `N` in `n` alone, with polynomial coefficients, together with a rational function `R(n, k)`
such that `∑ⱼ aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)` for `G = R F`. In terms of the shift
ratios `ρ(s, t) = F(n + s, k + t) / F(n, k)` this is the identity of rational functions
`∑ⱼ aⱼ(n) ρ(j, 0) = R(n, k + 1) ρ(0, 1) - R(n, k)`. Summed over `k`, the value identity behind it
gives a linear recurrence with polynomial coefficients for the definite sum `∑ₖ F(n, k)`.

*Zeilberger's theorem* says that every proper hypergeometric term over a domain of characteristic
zero has a telescoper. It is derived here from Sister Celine's theorem, which gives a nonzero
annihilator `∑_{i ≤ I, j ≤ J} c_{ij}(n) Nʲ Kⁱ` of `F`, where `K` is the shift in `k`; the
telescoper obtained from such an annihilator has order at most `I + J`.

## Main results

* `TauCeti.ProperHypergeometricTerm.exists_telescoper_of_annihilator`: in characteristic zero, a
  nonzero annihilator of degree at most `I` in `K` and at most `J` in `N` gives a telescoper of
  order at most `I + J`.
* `TauCeti.ProperHypergeometricTerm.exists_telescoper`: *Zeilberger's theorem*, every proper
  hypergeometric term over a domain of characteristic zero has a telescoper.

## Implementation notes

The passage from an annihilator `L` to a telescoper is by induction on the degree `I` of `L` in
`K`. Write `L = A(N) + (K - 1) L'` with `A(N) = L(N, 1)`.
* If `A ≠ 0`, then `A F = -(K - 1) L' F`, so `A` is a telescoper with `G = -L' F`.
* If `A = 0`, then `L'` is nonzero, of degree less than `I` in `K`, and `h = L' F / F` satisfies
  `h(n, k + 1) ρ(0, 1) = h`. If `h = 0`, then `L'` annihilates `F`. Otherwise
  `h(n + 1, k) ρ(1, 0) / h` is invariant under `k ↦ k + 1`, hence a quotient `p(n) / q(n)` of
  polynomials in `n` (`TauCeti.RatFunc₂.exists_eq_polyN_div_of_shift_eq`), and
  `(q(n) N - p(n)) L'` is a nonzero annihilator of degree less than `I` in `K` and at most `J + 1`
  in `N`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Theorem 6.2.1 and its
  proof, pp. 107–108.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Texts and Monographs in Symbolic Computation,
  Springer, 2011, Theorem 5.1, p. 107.

A prior formalization is in B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), files
`COMB/Hypergeometric/Telescoper.lean` and `COMB/Hypergeometric/Zeilberger.lean`:
`COMB.ProperHypergeometricTerm.exists_telescoper_of_annihilator` and
`COMB.ProperHypergeometricTerm.exists_telescoper`. The proof here follows that of
Petkovšek–Wilf–Zeilberger.
-/

public section

open Finset

namespace TauCeti

namespace ProperHypergeometricTerm

variable {K : Type*} [CommRing K]

section Coeff

/-- The coefficient `c'_{mj} = ∑_{m < i ≤ I} c_{ij}` of the operator `L'` in the splitting
`L = L(N, 1) + (K - 1) L'` of `L = ∑_{i ≤ I, j} c_{ij} Nʲ Kⁱ`. -/
private noncomputable def quotCoeff (c : ℕ → ℕ → Polynomial K) (I m j : ℕ) : Polynomial K :=
  ∑ i ∈ Ioc m I, c i j

private theorem sum_Icc_eq_add_quotCoeff (c : ℕ → ℕ → Polynomial K) {I m : ℕ} (hm : m ≤ I)
    (j : ℕ) : ∑ i ∈ Icc m I, c i j = c m j + quotCoeff c I m j := by
  rw [Icc_eq_cons_Ioc hm, sum_cons, quotCoeff]

private theorem quotCoeff_eq_add (c : ℕ → ℕ → Polynomial K) {I m : ℕ} (hm : m + 1 ≤ I)
    (j : ℕ) : quotCoeff c I m j = c (m + 1) j + quotCoeff c I (m + 1) j := by
  rw [quotCoeff, ← Icc_add_one_left_eq_Ioc, sum_Icc_eq_add_quotCoeff c hm]

private theorem lt_of_quotCoeff_ne_zero {c : ℕ → ℕ → Polynomial K} {I m j : ℕ}
    (h : quotCoeff c I m j ≠ 0) : m < I := by
  by_contra hmI
  exact h (by rw [quotCoeff, Ioc_eq_empty_of_le (not_lt.1 hmI), sum_empty])

/-- If `L(N, 1) = 0`, the operator `L'` with `L = (K - 1) L'` is nonzero when `L` is. -/
private theorem exists_quotCoeff_ne_zero {c : ℕ → ℕ → Polynomial K} {I J : ℕ}
    (hc : ∃ i ≤ I, ∃ j ≤ J, c i j ≠ 0) (hA : ∀ j ≤ J, ∑ i ∈ range (I + 1), c i j = 0) :
    ∃ m < I, ∃ j ≤ J, quotCoeff c I m j ≠ 0 := by
  obtain ⟨i, hi, j, hj, hcij⟩ := hc
  suffices ∃ m, quotCoeff c I m j ≠ 0 by
    obtain ⟨m, hm⟩ := this
    exact ⟨m, lt_of_quotCoeff_ne_zero hm, j, hj, hm⟩
  by_contra! h
  rcases i with _ | m
  · have hA := hA j hj
    rw [Nat.range_succ_eq_Icc_zero, sum_Icc_eq_add_quotCoeff c (Nat.zero_le I), h, add_zero] at hA
    exact hcij hA
  · have := quotCoeff_eq_add c hi j
    rw [h, h, add_zero] at this
    exact hcij this.symm

/-- The coefficients of the operator `(q(n) N - p(n)) L'`, for `L' = ∑_{m, j ≤ J} b_{mj}(n) Nʲ Kᵐ`:
the coefficient of `Nʲ Kᵐ` is `q(n) b_{m, j - 1}(n + 1) - p(n) b_{mj}(n)`. -/
private noncomputable def stepCoeff (p q : Polynomial K) (b : ℕ → ℕ → Polynomial K) (J m j : ℕ) :
    Polynomial K :=
  q * (if j = 0 then 0 else (b m (j - 1)).comp (Polynomial.X + Polynomial.C 1)) -
    p * (if j ≤ J then b m j else 0)

/-- For `q ≠ 0`, the operator `(q(n) N - p(n)) L'` is nonzero when `L'` is: its coefficient one
step above the top coefficient in `N` of `L'` is `q(n)` times a shift of that coefficient. -/
private theorem exists_stepCoeff_ne_zero [IsDomain K] {p q : Polynomial K} (hq : q ≠ 0)
    {b : ℕ → ℕ → Polynomial K} {I J : ℕ} (hb : ∃ m ≤ I, ∃ j ≤ J, b m j ≠ 0) :
    ∃ m ≤ I, ∃ j ≤ J + 1, stepCoeff p q b J m j ≠ 0 := by
  classical
  obtain ⟨m, hm, j, hj, hbj⟩ := hb
  set j₀ := Nat.findGreatest (fun j ↦ b m j ≠ 0) J
  have h₀ : b m j₀ ≠ 0 := Nat.findGreatest_spec (P := fun j ↦ b m j ≠ 0) hj hbj
  have hle : j₀ ≤ J := Nat.findGreatest_le J
  have h₁ : (if j₀ + 1 ≤ J then b m (j₀ + 1) else 0) = 0 := by
    split_ifs with h
    · exact not_not.1 (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h)
    · rfl
  refine ⟨m, hm, j₀ + 1, by omega, ?_⟩
  rw [stepCoeff, h₁, mul_zero, sub_zero]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  exact mul_ne_zero hq (Polynomial.comp_X_add_C_ne_zero_iff.2 h₀)

end Coeff

section IsDomain

variable [IsDomain K]

/-- The shift quotient `h(n + 1, k) ρ(1, 0) / h(n, k)` of a rational function `h` with
`h(n, k + 1) ρ(0, 1) = h(n, k)` is invariant under `k ↦ k + 1`. -/
private theorem shift_zero_one_shift_one_zero_mul_div (F : ProperHypergeometricTerm K)
    {h : RatFunc₂ K} (h0 : h ≠ 0) (hh : RatFunc₂.shift 0 1 h * F.shiftRatio 0 1 = h) :
    RatFunc₂.shift 0 1 (RatFunc₂.shift 1 0 h * F.shiftRatio 1 0 / h) =
      RatFunc₂.shift 1 0 h * F.shiftRatio 1 0 / h := by
  set g := RatFunc₂.shift 1 0 h * F.shiftRatio 1 0 / h
  have hgh : g * h = RatFunc₂.shift 1 0 h * F.shiftRatio 1 0 := div_mul_cancel₀ _ h0
  have h11 : RatFunc₂.shift 0 1 (RatFunc₂.shift 1 0 h) =
      RatFunc₂.shift 1 0 (RatFunc₂.shift 0 1 h) := by
    simp only [RatFunc₂.shift_shift, zero_add, add_zero]
  refine mul_right_cancel₀ h0 ?_
  calc RatFunc₂.shift 0 1 g * h = RatFunc₂.shift 0 1 (g * h) * F.shiftRatio 0 1 := by
        rw [map_mul, mul_assoc, hh]
    _ = RatFunc₂.shift 1 0 (RatFunc₂.shift 0 1 h * F.shiftRatio 0 1) * F.shiftRatio 1 0 := by
        rw [hgh]
        simp only [map_mul]
        rw [h11]
        linear_combination RatFunc₂.shift 1 0 (RatFunc₂.shift 0 1 h) * F.shiftRatio_compat
    _ = g * h := by rw [hh, hgh]

/-- The rational function `L' F / F = ∑_{m < I, j ≤ J} c'_{mj}(n) ρ(j, m)` for the operator `L'`
with `L = L(N, 1) + (K - 1) L'`. -/
private noncomputable def quotSum (F : ProperHypergeometricTerm K) (c : ℕ → ℕ → Polynomial K)
    (I J : ℕ) : RatFunc₂ K :=
  ∑ m ∈ range I, ∑ j ∈ range (J + 1), RatFunc₂.polyN (quotCoeff c I m j) * F.shiftRatio j m

/-- `L' F / F` is `∑_{i ≤ I, j ≤ J} c_{ij}(n) ∑_{m < i} ρ(j, m)`. -/
private theorem quotSum_eq (F : ProperHypergeometricTerm K) (c : ℕ → ℕ → Polynomial K)
    (I J : ℕ) :
    F.quotSum c I J = ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (c i j) * ∑ m ∈ range i, F.shiftRatio j m := by
  simp only [quotSum, quotCoeff, map_sum, sum_mul, mul_sum]
  calc ∑ m ∈ range I, ∑ j ∈ range (J + 1), ∑ i ∈ Ioc m I,
        RatFunc₂.polyN (c i j) * F.shiftRatio j m
      = ∑ m ∈ range I, ∑ i ∈ Ioc m I, ∑ j ∈ range (J + 1),
          RatFunc₂.polyN (c i j) * F.shiftRatio j m := sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ i ∈ range (I + 1), ∑ m ∈ range i, ∑ j ∈ range (J + 1),
          RatFunc₂.polyN (c i j) * F.shiftRatio j m :=
        sum_comm' fun m i ↦ by simp only [mem_range, mem_Ioc]; omega
    _ = _ := sum_congr rfl fun _ _ ↦ sum_comm

variable [CharZero K]

/-- `ρ(j, m)(n, k + 1) ρ(0, 1) = ρ(j, m + 1)`, a case of the cocycle identity. -/
private theorem shift_zero_one_shiftRatio_mul (F : ProperHypergeometricTerm K) (j m : ℕ) :
    RatFunc₂.shift 0 1 (F.shiftRatio j m) * F.shiftRatio 0 1 = F.shiftRatio j (m + 1) := by
  have h := F.shiftRatio_add 0 1 j m
  rw [zero_add, add_comm 1 m, Nat.cast_zero, Nat.cast_one] at h
  exact h.symm

/-- `ρ(j, m)(n + 1, k) ρ(1, 0) = ρ(j + 1, m)`, a case of the cocycle identity. -/
private theorem shift_one_zero_shiftRatio_mul (F : ProperHypergeometricTerm K) (j m : ℕ) :
    RatFunc₂.shift 1 0 (F.shiftRatio j m) * F.shiftRatio 1 0 = F.shiftRatio (j + 1) m := by
  have h := F.shiftRatio_add 1 0 j m
  rw [zero_add, add_comm 1 j, Nat.cast_zero, Nat.cast_one] at h
  exact h.symm

/-- The splitting `L = L(N, 1) + (K - 1) L'` in terms of shift ratios:
`h(n, k + 1) ρ(0, 1) - h = L F / F - L(N, 1) F / F` for `h = L' F / F`. -/
private theorem shift_quotSum_mul_sub (F : ProperHypergeometricTerm K)
    (c : ℕ → ℕ → Polynomial K) (I J : ℕ) :
    RatFunc₂.shift 0 1 (F.quotSum c I J) * F.shiftRatio 0 1 - F.quotSum c I J =
      ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), RatFunc₂.polyN (c i j) * F.shiftRatio j i -
        ∑ j ∈ range (J + 1), RatFunc₂.polyN (∑ i ∈ range (I + 1), c i j) * F.shiftRatio j 0 := by
  -- Each `c_{ij}(n) ∑_{m < i} ρ(j, m)` telescopes to `c_{ij}(n) (ρ(j, i) - ρ(j, 0))`.
  have hs (p : Polynomial K) (i j : ℕ) :
      RatFunc₂.shift 0 1 (RatFunc₂.polyN p * ∑ m ∈ range i, F.shiftRatio j m) *
          F.shiftRatio 0 1 - RatFunc₂.polyN p * ∑ m ∈ range i, F.shiftRatio j m =
        RatFunc₂.polyN p * F.shiftRatio j i - RatFunc₂.polyN p * F.shiftRatio j 0 := by
    simp only [map_mul, map_sum, RatFunc₂.shift_polyN, Int.cast_zero, map_zero, add_zero,
      Polynomial.comp_X, mul_assoc, sum_mul, shift_zero_one_shiftRatio_mul]
    rw [← mul_sub, ← sum_sub_distrib, sum_range_sub (fun m ↦ F.shiftRatio j m), mul_sub]
  rw [quotSum_eq, map_sum, sum_mul, ← sum_sub_distrib]
  trans ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      (RatFunc₂.polyN (c i j) * F.shiftRatio j i - RatFunc₂.polyN (c i j) * F.shiftRatio j 0)
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ hs (c i j) i j
  · simp only [sum_sub_distrib, map_sum, sum_mul]
    congr 1
    exact sum_comm

/-- If `A = L(N, 1)` is nonzero for an annihilator `L = A(N) + (K - 1) L'` of `F`, then `A` is a
telescoper of `F`, with certificate `R = -L' F / F`. -/
private theorem exists_telescoper_of_exists_sum_ne_zero (F : ProperHypergeometricTerm K)
    {c : ℕ → ℕ → Polynomial K} {I J : ℕ} (hA : ∃ j ≤ J, ∑ i ∈ range (I + 1), c i j ≠ 0)
    (hL : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (c i j) * F.shiftRatio j i = 0) :
    ∃ a : Fin (J + 1) → Polynomial K, (∃ j, a j ≠ 0) ∧ ∃ R : RatFunc₂ K,
      ∑ j, RatFunc₂.polyN (a j) * F.shiftRatio j 0 =
        RatFunc₂.shift 0 1 R * F.shiftRatio 0 1 - R := by
  obtain ⟨j, hj, hA⟩ := hA
  refine ⟨fun j ↦ ∑ i ∈ range (I + 1), c i j, ⟨⟨j, Nat.lt_succ_of_le hj⟩, hA⟩,
    -F.quotSum c I J, ?_⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ RatFunc₂.polyN (∑ i ∈ range (I + 1), c i j) * F.shiftRatio j 0), map_neg]
  linear_combination F.shift_quotSum_mul_sub c I J + hL

/-- The rational function `(q(n) N - p(n)) L' F / F` is `q(n) h(n + 1, k) ρ(1, 0) - p(n) h` for
`h = L' F / F`. -/
private theorem sum_stepCoeff (F : ProperHypergeometricTerm K) (p q : Polynomial K)
    (b : ℕ → ℕ → Polynomial K) (I J : ℕ) :
    ∑ m ∈ range (I + 1), ∑ j ∈ range (J + 1 + 1),
        RatFunc₂.polyN (stepCoeff p q b J m j) * F.shiftRatio j m =
      RatFunc₂.polyN q * (RatFunc₂.shift 1 0 (∑ m ∈ range (I + 1), ∑ j ∈ range (J + 1),
          RatFunc₂.polyN (b m j) * F.shiftRatio j m) * F.shiftRatio 1 0) -
        RatFunc₂.polyN p * ∑ m ∈ range (I + 1), ∑ j ∈ range (J + 1),
          RatFunc₂.polyN (b m j) * F.shiftRatio j m := by
  simp only [map_sum, map_mul, sum_mul, mul_sum, ← sum_sub_distrib, RatFunc₂.shift_polyN,
    Int.cast_one, mul_assoc, shift_one_zero_shiftRatio_mul]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [stepCoeff, map_sub, map_mul, sub_mul, sum_sub_distrib, mul_assoc]
  rw [sum_range_succ' _ (J + 1), sum_range_succ _ (J + 1)]
  simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.not_succ_le_self, ↓reduceIte,
    map_zero, zero_mul, mul_zero, add_zero, ← mul_sum]
  congr 2
  exact sum_congr rfl fun j hj ↦ by simp only [Nat.lt_succ_iff.1 (mem_range.1 hj), ↓reduceIte]

/-- In characteristic zero, a nonzero annihilator `∑_{i ≤ I, j ≤ J} c_{ij}(n) Nʲ Kⁱ` of a proper
hypergeometric term `F`, that is, `∑_{i ≤ I, j ≤ J} c_{ij}(n) ρ(j, i) = 0` for the shift ratios
`ρ(s, t) = F(n + s, k + t) / F(n, k)` with some `c_{ij} ≠ 0`, gives a *telescoper* of `F` of order
at most `I + J`: polynomials `a₀(n), …, a_{J'}(n)`, not all zero, with `J' ≤ I + J`, and a rational
function `R(n, k)` with `∑ⱼ aⱼ(n) ρ(j, 0) = R(n, k + 1) ρ(0, 1) - R(n, k)`
(Petkovšek–Wilf–Zeilberger, proof of Theorem 6.2.1, pp. 107–108). This identity is the quotient
by `F(n, k)` of `∑ⱼ aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)` with `G = R F`. -/
theorem exists_telescoper_of_annihilator (F : ProperHypergeometricTerm K) (I J : ℕ)
    (c : ℕ → ℕ → Polynomial K) (hc : ∃ i ≤ I, ∃ j ≤ J, c i j ≠ 0)
    (hL : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
      RatFunc₂.polyN (c i j) * F.shiftRatio j i = 0) :
    ∃ J' ≤ I + J, ∃ a : Fin (J' + 1) → Polynomial K, (∃ j, a j ≠ 0) ∧ ∃ R : RatFunc₂ K,
      ∑ j, RatFunc₂.polyN (a j) * F.shiftRatio j 0 =
        RatFunc₂.shift 0 1 R * F.shiftRatio 0 1 - R := by
  induction I generalizing J c with
  | zero =>
    obtain ⟨i, hi, j, hj, hcij⟩ := hc
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact ⟨J, by omega, F.exists_telescoper_of_exists_sum_ne_zero ⟨j, hj, by simpa using hcij⟩ hL⟩
  | succ I ih =>
    by_cases hA : ∃ j ≤ J, ∑ i ∈ range (I + 1 + 1), c i j ≠ 0
    · exact ⟨J, by omega, F.exists_telescoper_of_exists_sum_ne_zero hA hL⟩
    push Not at hA
    -- Now `L = (K - 1) L'`, and `h = L' F / F` satisfies `h(n, k + 1) ρ(0, 1) = h`.
    have hh : RatFunc₂.shift 0 1 (F.quotSum c (I + 1) J) * F.shiftRatio 0 1 =
        F.quotSum c (I + 1) J := by
      have h := F.shift_quotSum_mul_sub c (I + 1) J
      rwa [hL, sum_eq_zero fun j hj ↦ by
        rw [hA j (Nat.lt_succ_iff.1 (mem_range.1 hj)), map_zero, zero_mul], sub_zero,
        sub_eq_zero] at h
    obtain ⟨m, hm, j, hj, hmj⟩ := exists_quotCoeff_ne_zero hc hA
    have hc' : ∃ m ≤ I, ∃ j ≤ J, quotCoeff c (I + 1) m j ≠ 0 :=
      ⟨m, Nat.lt_succ_iff.1 hm, j, hj, hmj⟩
    by_cases h0 : F.quotSum c (I + 1) J = 0
    · -- `L'` is a nonzero annihilator of lower degree in `K`.
      obtain ⟨J', hJ', hR⟩ := ih J (quotCoeff c (I + 1)) hc' (by rwa [quotSum] at h0)
      exact ⟨J', by omega, hR⟩
    · -- `h(n + 1, k) ρ(1, 0) / h = p(n) / q(n)`, and `(q(n) N - p(n)) L'` annihilates `F`.
      obtain ⟨p, q, hq, hpq⟩ := RatFunc₂.exists_eq_polyN_div_of_shift_eq
        (F.shift_zero_one_shift_one_zero_mul_div h0 hh)
      rw [div_eq_div_iff h0 ((map_ne_zero_iff _ RatFunc₂.polyN_injective).2 hq)] at hpq
      obtain ⟨J', hJ', hR⟩ := ih (J + 1) (stepCoeff p q (quotCoeff c (I + 1)) J)
        (exists_stepCoeff_ne_zero hq hc') (by
          rw [sum_stepCoeff, ← quotSum]
          linear_combination hpq)
      exact ⟨J', by omega, hR⟩

/-- **Zeilberger's theorem** (Petkovšek–Wilf–Zeilberger, Theorem 6.2.1, p. 107; Kauers–Paule,
Theorem 5.1, p. 107). In characteristic zero, every proper hypergeometric term `F` has a
*telescoper*: polynomials `a₀(n), …, a_J(n)`, not all zero, and a rational function `R(n, k)` with
`∑ⱼ aⱼ(n) ρ(j, 0) = R(n, k + 1) ρ(0, 1) - R(n, k)` for the shift ratios
`ρ(s, t) = F(n + s, k + t) / F(n, k)`. The order `J` is at most `I + J₀` with `I = 2 α + 1` and
`J₀ = deg_k P + 2 β (2 α + 1)`, the bounds of Sister Celine's theorem, where `α` and `β` are the
`n`- and `k`-weights of `F`. -/
theorem exists_telescoper (F : ProperHypergeometricTerm K) :
    ∃ J ≤ 2 * F.nWeight + 1 + (F.poly.degreeOf 1 + 2 * F.kWeight * (2 * F.nWeight + 1)),
      ∃ a : Fin (J + 1) → Polynomial K, (∃ j, a j ≠ 0) ∧ ∃ R : RatFunc₂ K,
        ∑ j, RatFunc₂.polyN (a j) * F.shiftRatio j 0 =
          RatFunc₂.shift 0 1 R * F.shiftRatio 0 1 - R := by
  obtain ⟨c, hc, hL⟩ := F.exists_annihilator
  exact F.exists_telescoper_of_annihilator _ _ c hc hL

end IsDomain

end ProperHypergeometricTerm

end TauCeti
