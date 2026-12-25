/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.LinearAlgebra.CoordTensor.MatMulExponent
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Analysis.SpecificLimits.NatPowLe
import TauCeti.LinearAlgebra.CoordTensor.Bini
import TauCeti.LinearAlgebra.CoordTensor.DisjointCopies
import TauCeti.LinearAlgebra.CoordTensor.Schonhage

/-!
# Schönhage's asymptotic sum inequality and the bound `ω < 2.55`

Let `ω` be the exponent of matrix multiplication over a nontrivial commutative semiring. Bini's
theorem says that `(k m n) ^ (ω / 3)` is at most the border rank of `⟨k, m, n⟩`. Schönhage's
asymptotic sum inequality, also called the `τ`-theorem, extends this to independent products of
different formats computed together: for every finite family, `∑ i, (kᵢ mᵢ nᵢ) ^ (ω / 3)` is at
most the border rank of the direct sum `⟨k₀, m₀, n₀⟩ ⊕ ⋯ ⊕ ⟨k_{p-1}, m_{p-1}, n_{p-1}⟩`.

As border rank is not additive, this may give a better bound on `ω` than each summand does. For
Schönhage's example `⟨4, 1, 4⟩ ⊕ ⟨1, 9, 1⟩`, of border rank at most `17`, it gives
`16 ^ (ω / 3) + 9 ^ (ω / 3) ≤ 17`, whence `ω < 2.55`, while each summand alone gives only `ω ≤ 3`.

The proof first treats `f` disjoint copies of one tensor `⟨k, m, n⟩`, of rank `g`. Reusing the
copies, `f` copies of the `s`-th power of `⟨k, m, n⟩` have rank at most `⌈g / f⌉ ^ s * f`, and
Bini's theorem gives `(k m n) ^ (ω / 3) ≤ ⌈g / f⌉`. In general, the `s`-th power of a direct sum
contains, for each `σ` with `∑ i, σ i = s`, a multinomial number of disjoint copies of
`⟨∏ kᵢ ^ σᵢ, ∏ mᵢ ^ σᵢ, ∏ nᵢ ^ σᵢ⟩`. The first step bounds each term of the multinomial expansion
of `(∑ i, (kᵢ mᵢ nᵢ) ^ (ω / 3)) ^ s` by the rank of the `s`-th power, hence by the `s`-th power of
the border rank up to a factor polynomial in `s`. The number of terms is also polynomial in `s`,
and both factors disappear on taking `s`-th roots.

## Main results

* `TauCeti.CoordTensor.rpow_matMulExponent_div_three_le_ceil_div`: if `f ≥ 1` disjoint copies of
  `⟨k, m, n⟩` have tensor rank `g`, then `(k m n) ^ (ω / 3) ≤ ⌈g / f⌉`.
* `TauCeti.CoordTensor.sum_rpow_matMulExponent_div_three_le_borderRank`: **Schönhage's asymptotic
  sum inequality**.
* `TauCeti.CoordTensor.matMulExponent_le_three_mul_of_borderRank_le`: the `τ`-theorem in its usual
  form, `ω ≤ 3 τ` if `τ > 0`, some `kᵢ mᵢ nᵢ` is at least `2`, and the border rank of the direct
  sum is at most `∑ i, (kᵢ mᵢ nᵢ) ^ τ`.
* `TauCeti.CoordTensor.sixteen_rpow_matMulExponent_div_three_add_nine_rpow_le_seventeen`,
  `TauCeti.CoordTensor.matMulExponent_lt_d2`: over every commutative ring,
  `16 ^ (ω / 3) + 9 ^ (ω / 3) ≤ 17`, so that `ω < 2.55`.

## References

* A. Schönhage, *Partial and total matrix multiplication*, SIAM J. Comput. 10 (1981), 434–455.
* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5 (2013),
  Theorem 7.5, Lemma 7.7 and Corollary 7.8, pp. 31–34.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2025,
  Theorem 4.12, p. 53.
-/

public section

open Filter

namespace TauCeti.CoordTensor

section CommSemiring

variable (F : Type*) [CommSemiring F]

/-- The power with exponent `∑ i, σ i` of the direct sum of the tensors `⟨kᵢ, mᵢ, nᵢ⟩` contains
`Nat.multinomial Finset.univ σ` disjoint copies of `⟨∏ kᵢ ^ σᵢ, ∏ mᵢ ^ σᵢ, ∏ nᵢ ^ σᵢ⟩`. -/
theorem unaryCast_multinomial_mul_mmRect_restrictLE_npowRec_sum {p : ℕ} (k m n σ : Fin p → ℕ) :
    (Nat.unaryCast (Nat.multinomial Finset.univ σ) *
        mmRect F (∏ i, k i ^ σ i) (∏ i, m i ^ σ i) (∏ i, n i ^ σ i)).restrictLE
      (npowRec (∑ i, σ i) (List.ofFn fun i => mmRect F (k i) (m i) (n i)).sum) := by
  refine unaryCast_multinomial_mul_restrictLE_npowRec_sum _
    (g := fun σ => mmRect F (∏ i, k i ^ σ i) (∏ i, m i ^ σ i) (∏ i, n i ^ σ i)) ?_
    (fun i σ => ?_) σ
  · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mmRect_one_one_one]
    exact restrictLE_refl 1
  · have h (l : Fin p → ℕ) : ∏ j, l j ^ (σ + Pi.single i 1 : Fin p → ℕ) j =
        l i * ∏ j, l j ^ σ j := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.single_apply, pow_ite, pow_one,
        pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    simp only [h]
    exact (antisymmRel_restrictLE_mmRect_mul F _ _ _ _ _ _).2

end CommSemiring

section Nontrivial

variable (F : Type*) [CommSemiring F] [Nontrivial F]

/-! ### Disjoint copies of one tensor -/

/-- **Disjoint copies.** Over a nontrivial commutative semiring, if `f ≥ 1` disjoint copies of
`⟨k, m, n⟩` have tensor rank `g`, then `(k * m * n) ^ (ω / 3) ≤ ⌈g / f⌉`, where `ω` is the exponent
of matrix multiplication. -/
theorem rpow_matMulExponent_div_three_le_ceil_div (k m n : ℕ) {f : ℕ} (hf : f ≠ 0) :
    ((k * m * n : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤
      ⌈((List.replicate f (mmRect F k m n)).sum.tensorRank : ℝ) / f⌉₊ := by
  set g := (List.replicate f (mmRect F k m n)).sum.tensorRank
  set q := ⌈(g : ℝ) / f⌉₊
  have hf' : (0 : ℝ) < f := by positivity
  have hgq : g ≤ q * f := by exact_mod_cast (div_le_iff₀ hf').1 (Nat.le_ceil ((g : ℝ) / f))
  have h : (Nat.unaryCast f * mmRect F k m n).restrictLE (Nat.unaryCast (q * f)) := by
    refine restrictLE_unaryCast_iff.2 (tensorRank_le_iff.1 ?_)
    rwa [← tensorRank_eq_of_antisymmRel (antisymmRel_restrictLE_sum_replicate f _)]
  refine Real.le_of_eventually_pow_le_mul_pow_mul_pow (C := f) (k := 0) (Nat.cast_nonneg q)
    (.of_forall fun s => ?_)
  -- `⟨k ^ s, m ^ s, n ^ s⟩` is a restriction of `f` copies of it, hence of `⟨q ^ s * f⟩`.
  have hs : (mmRect F (k ^ s) (m ^ s) (n ^ s)).borderRank ≤ q ^ s * f := by
    rw [← borderRank_unaryCast (F := F) (ι := Fin 3) (q ^ s * f)]
    exact borderRank_le_of_restrictLE <|
      (antisymmRel_restrictLE_npowRec_mmRect F k m n s).2.trans <|
        (restrictLE_unaryCast_mul hf _).trans (unaryCast_mul_npowRec_restrictLE h s)
  calc (((k * m * n : ℕ) : ℝ) ^ (matMulExponent F / 3)) ^ s
      = ((k ^ s * m ^ s * n ^ s : ℕ) : ℝ) ^ (matMulExponent F / 3) := by
        rw [← mul_pow, ← mul_pow, Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _)]
    _ ≤ (mmRect F (k ^ s) (m ^ s) (n ^ s)).borderRank :=
        rpow_matMulExponent_div_three_le_borderRank_mmRect F _ _ _
    _ ≤ (q ^ s * f : ℕ) := Nat.cast_le.2 hs
    _ = f * (s : ℝ) ^ 0 * (q : ℝ) ^ s := by push_cast; ring

/-- Up to a factor `2`, the ceiling in `rpow_matMulExponent_div_three_le_ceil_div` can be
dropped, as `f` copies of a tensor containing `1` have rank at least `f`. -/
private theorem mul_rpow_le_two_mul_tensorRank (f k m n : ℕ) :
    f * ((k * m * n : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤
      2 * (Nat.unaryCast f * mmRect F k m n).tensorRank := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne (k * m * n) 0 with h0 | h0
  · rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith [two_le_matMulExponent F]), mul_zero]
    positivity
  have hle := rpow_matMulExponent_div_three_le_ceil_div F k m n hf
  rw [tensorRank_eq_of_antisymmRel (antisymmRel_restrictLE_sum_replicate f _)] at hle
  set g := (Nat.unaryCast f * mmRect F k m n).tensorRank
  have hfg : f ≤ g := by
    simp only [ne_eq, mul_eq_zero, not_or] at h0
    rw [← tensorRank_unaryCast (F := F) (ι := Fin 3) f]
    exact tensorRank_le_of_restrictLE <| (antisymmRel_restrictLE_one_mul _).2.trans <|
      (antisymmRel_restrictLE_mul_comm _ _).1.trans <|
        (restrictLE_refl _).mul (one_restrictLE_mmRect F h0.1.1 h0.1.2 h0.2)
  have hceil := (Nat.ceil_lt_add_one (a := (g : ℝ) / f) (by positivity)).le
  calc f * ((k * m * n : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤ f * ((g : ℝ) / f + 1) := by
        gcongr
        exact hle.trans hceil
    _ = g + f := by field_simp
    _ ≤ 2 * g := by
        have : (f : ℝ) ≤ g := by exact_mod_cast hfg
        linarith

/-! ### The asymptotic sum inequality -/

/-- Each term of the multinomial expansion of the power `(∑ i, (kᵢ * mᵢ * nᵢ) ^ (ω / 3)) ^ s` is at
most twice the tensor rank of the `s`-th power of the direct sum of the `⟨kᵢ, mᵢ, nᵢ⟩`. -/
private theorem multinomial_mul_prod_le_two_mul_tensorRank {p : ℕ} (k m n σ : Fin p → ℕ) :
    (Nat.multinomial Finset.univ σ : ℝ) *
        ∏ i, (((k i * m i * n i : ℕ) : ℝ) ^ (matMulExponent F / 3)) ^ σ i ≤
      2 * (npowRec (∑ i, σ i) (List.ofFn fun i => mmRect F (k i) (m i) (n i)).sum).tensorRank := by
  have hprod : ∏ i, (((k i * m i * n i : ℕ) : ℝ) ^ (matMulExponent F / 3)) ^ σ i =
      (((∏ i, k i ^ σ i) * (∏ i, m i ^ σ i) * ∏ i, n i ^ σ i : ℕ) : ℝ) ^
        (matMulExponent F / 3) := by
    simp only [← Finset.prod_mul_distrib, ← mul_pow, Nat.cast_prod, Nat.cast_pow]
    rw [← Real.finsetProd_rpow _ _ fun _ _ => by positivity]
    exact Finset.prod_congr rfl fun i _ => Real.rpow_pow_comm (Nat.cast_nonneg _) _ _
  rw [hprod]
  refine (mul_rpow_le_two_mul_tensorRank F _ _ _ _).trans ?_
  gcongr
  exact tensorRank_le_of_restrictLE
    (unaryCast_multinomial_mul_mmRect_restrictLE_npowRec_sum F k m n σ)

/-- **Schönhage's asymptotic sum inequality.** Over a nontrivial commutative semiring, for every
finite family of matrix multiplication tensors `⟨kᵢ, mᵢ, nᵢ⟩`, the sum of the
`(kᵢ * mᵢ * nᵢ) ^ (ω / 3)` is at most the border rank of their direct sum, where `ω` is the
exponent of matrix multiplication. -/
theorem sum_rpow_matMulExponent_div_three_le_borderRank {p : ℕ} (k m n : Fin p → ℕ) :
    ∑ i, ((k i * m i * n i : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤
      (List.ofFn fun i => mmRect F (k i) (m i) (n i)).sum.borderRank := by
  set T := (List.ofFn fun i => mmRect F (k i) (m i) (n i)).sum
  obtain ⟨h, ht⟩ := borderRank_le_iff.1 (le_refl T.borderRank)
  set r := T.borderRank
  refine Real.le_of_eventually_pow_le_mul_pow_mul_pow
    (C := (2 ^ p * (2 * (h + 2) ^ 2) : ℕ)) (k := p + 2) (Nat.cast_nonneg r) ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  -- The rank of the `s`-th power of the direct sum.
  have hrank : (npowRec s T).tensorRank ≤ (h + 2) ^ 2 * s ^ 2 * r ^ s := by
    refine ((ht.npowRec s).tensorRank_le_choose_mul (Fintype.card_fin 3)).trans ?_
    refine Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ 2).trans ?_)
    rw [← mul_pow]
    gcongr
    nlinarith
  -- Every term of the multinomial expansion is at most twice that rank.
  have hterm : ∀ σ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin p)) s,
      (Nat.multinomial Finset.univ σ : ℝ) *
        ∏ i, (((k i * m i * n i : ℕ) : ℝ) ^ (matMulExponent F / 3)) ^ σ i ≤
      2 * ((h + 2) ^ 2 * s ^ 2 * r ^ s : ℕ) := by
    intro σ hσ
    obtain rfl : ∑ i, σ i = s := (Finset.mem_piAntidiag.1 hσ).1
    refine (multinomial_mul_prod_le_two_mul_tensorRank F k m n σ).trans ?_
    gcongr
  -- The number of terms.
  have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin p)) s).card ≤ 2 ^ p * s ^ p := by
    calc _ ≤ (s + 1) ^ Fintype.card (Fin p) :=
          (Finset.card_le_card <|
            Finset.subset_biUnion_of_mem _ (Finset.self_mem_range_succ s)).trans
              (Finset.card_biUnion_range_piAntidiag_le (s + 1))
      _ ≤ (2 * s) ^ p := by
          rw [Fintype.card_fin]
          gcongr
          omega
      _ = 2 ^ p * s ^ p := mul_pow _ _ _
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  calc _ ≤ (Finset.piAntidiag (Finset.univ : Finset (Fin p)) s).card •
        (2 * ((h + 2) ^ 2 * s ^ 2 * r ^ s : ℕ) : ℝ) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ ((2 ^ p * s ^ p : ℕ) : ℝ) * (2 * ((h + 2) ^ 2 * s ^ 2 * r ^ s : ℕ) : ℝ) := by
        rw [nsmul_eq_mul]
        gcongr
    _ = _ := by push_cast; ring

/-- For `f` disjoint copies of `⟨k, m, n⟩`, the asymptotic sum inequality bounds
`f * (k * m * n) ^ (ω / 3)` by their border rank. -/
theorem mul_rpow_matMulExponent_div_three_le_borderRank_sum_replicate (f k m n : ℕ) :
    f * ((k * m * n : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤
      (List.replicate f (mmRect F k m n)).sum.borderRank := by
  simpa using sum_rpow_matMulExponent_div_three_le_borderRank F (p := f) (fun _ => k)
    (fun _ => m) fun _ => n

/-- **Schönhage's `τ`-theorem.** Over a nontrivial commutative semiring, if for some `τ > 0` the
border rank of the direct sum of the tensors `⟨kᵢ, mᵢ, nᵢ⟩` is at most the sum of the
`(kᵢ * mᵢ * nᵢ) ^ τ`, and one of these products is at least `2`, then `ω ≤ 3 * τ`. -/
theorem matMulExponent_le_three_mul_of_borderRank_le {p : ℕ} {k m n : Fin p → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hN : ∃ i, 2 ≤ k i * m i * n i)
    (h : ((List.ofFn fun i => mmRect F (k i) (m i) (n i)).sum.borderRank : ℝ) ≤
      ∑ i, ((k i * m i * n i : ℕ) : ℝ) ^ τ) :
    matMulExponent F ≤ 3 * τ := by
  by_contra! hlt
  have hlt' : τ < matMulExponent F / 3 := by linarith
  refine ((sum_rpow_matMulExponent_div_three_le_borderRank F k m n).trans h).not_gt ?_
  obtain ⟨i₀, hi₀⟩ := hN
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
  · rcases Nat.eq_zero_or_pos (k i * m i * n i) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.zero_rpow hτ.ne', Real.zero_rpow (hτ.trans hlt').ne']
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h0) hlt'.le
  · exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hi₀) hlt'

/-- The asymptotic sum inequality for two matrix multiplication tensors. -/
theorem rpow_matMulExponent_div_three_add_rpow_le_borderRank_mmRect_add_mmRect
    (a b c a' b' c' : ℕ) :
    ((a * b * c : ℕ) : ℝ) ^ (matMulExponent F / 3) +
        ((a' * b' * c' : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤
      (mmRect F a b c + mmRect F a' b' c').borderRank := by
  have h := sum_rpow_matMulExponent_div_three_le_borderRank F ![a, a'] ![b, b'] ![c, c']
  simp only [Fin.sum_univ_two, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil] at h
  refine h.trans (Nat.cast_le.2 (borderRank_le_of_restrictLE ?_))
  exact (restrictLE_refl _).add
    ((antisymmRel_restrictLE_add_comm _ _).trans (antisymmRel_restrictLE_zero_add _)).1

end Nontrivial

/-! ### The bound from Schönhage's example -/

section CommRing

variable (F : Type*) [CommRing F]

/-- **Schönhage.** Over a nontrivial commutative ring,
`(k * n) ^ (ω / 3) + ((k - 1) * (n - 1)) ^ (ω / 3) ≤ k * n + 1`, where `ω` is the exponent of
matrix multiplication and the subtractions are in `ℕ`. This is the asymptotic sum inequality for
the direct sum of a `k × n` outer product and a scalar product of length `(k - 1) * (n - 1)`, whose
border rank is at most `k * n + 1`. -/
theorem rpow_matMulExponent_div_three_add_rpow_le [Nontrivial F] (k n : ℕ) :
    ((k * n : ℕ) : ℝ) ^ (matMulExponent F / 3) +
      (((k - 1) * (n - 1) : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤ k * n + 1 := by
  have h := rpow_matMulExponent_div_three_add_rpow_le_borderRank_mmRect_add_mmRect F
    k 1 n 1 ((k - 1) * (n - 1)) 1
  rw [mul_one, mul_one, one_mul] at h
  exact h.trans (by exact_mod_cast borderRank_mmRect_add_mmRect_le F k n)

/-- **Schönhage.** Over a commutative ring, `16 ^ (ω / 3) + 9 ^ (ω / 3) ≤ 17`, where `ω` is the
exponent of matrix multiplication. -/
theorem sixteen_rpow_matMulExponent_div_three_add_nine_rpow_le_seventeen :
    (16 : ℝ) ^ (matMulExponent F / 3) + 9 ^ (matMulExponent F / 3) ≤ 17 := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- Over a trivial ring `ω = 0`.
    rw [matMulExponent_of_subsingleton]
    norm_num
  · have h := rpow_matMulExponent_div_three_add_rpow_le F 4 4
    norm_num at h
    exact h

/-- **Schönhage.** Over a commutative ring, the exponent of matrix multiplication is less than
`2.55`. -/
theorem matMulExponent_lt_d2 : matMulExponent F < 2.55 := by
  by_contra! hω
  have hle : (17 / 20 : ℝ) ≤ matMulExponent F / 3 := by linarith
  have h16 : (10.55 : ℝ) < 16 ^ (17 / 20 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 20 (by positivity) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have h9 : (6.46 : ℝ) < 9 ^ (17 / 20 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 20 (by positivity) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have h16' := Real.rpow_le_rpow_of_exponent_le (x := 16) (by norm_num) hle
  have h9' := Real.rpow_le_rpow_of_exponent_le (x := 9) (by norm_num) hle
  linarith [sixteen_rpow_matMulExponent_div_three_add_nine_rpow_le_seventeen F]

end CommRing

end TauCeti.CoordTensor
