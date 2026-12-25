/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# The series `∏ᵢ (1 - t ^ dᵢ)⁻¹` near `t = 1`

Let `d i` be finitely many natural numbers and let `f` be the formal inverse of
`∏ i, (1 - X ^ d i)` over the real numbers, so that no `d i` is zero. For `|t| < 1` the series
`f` converges at `t`, to `∏ i, (1 - t ^ d i)⁻¹`
(`PowerSeries.hasSum_coeff_mul_pow_of_mul_prod_one_sub_X_pow_eq_one`), and as `t` increases to `1`
this value has a pole whose order is the number of factors and whose leading coefficient is
`(∏ i, d i)⁻¹` (`Real.tendsto_one_sub_pow_card_mul_prod_inv_one_sub_pow`).

So the number of factors and the product of the exponents can be read off from the growth of the
coefficients of `f`: two functions of `t` that are asymptotically squeezed together at `1` have the
same order and leading coefficient (`TauCeti.eq_and_eq_of_tendsto_one_sub_pow_mul_of_le`), and two
such series whose coefficients bound each other up to finitely many shifts have the same number of
factors and comparable products of exponents
(`PowerSeries.card_eq_and_card_mul_prod_eq_prod_of_mk_mul_prod_eq_one`). This is how the Hilbert
series of a graded algebra determines ranks and degrees.
-/

public section

open Filter Finset Topology

section

variable {R : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]

/-- Shifting a convergent power series by `c` multiplies its value by `t ^ c`. -/
theorem HasSum.mul_pow_shift {a : ℕ → R} {t α : R} (h : HasSum (fun n ↦ a n * t ^ n) α)
    (c : ℕ) :
    HasSum (fun n ↦ (if c ≤ n then a (n - c) else 0) * t ^ n) (t ^ c * α) := by
  refine ((add_left_injective c).hasSum_iff fun n hn ↦ ?_).1 ?_
  · have : ¬c ≤ n := fun h ↦ hn ⟨n - c, Nat.sub_add_cancel h⟩
    simp [this]
  · refine (h.mul_left (t ^ c)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring

/-- If the power series with natural coefficients `a` sums to `α` at `t`, the series obtained
by summing the shifts of `a` by `δ j` sums to `(∑ j, t ^ δ j) * α` at `t`. -/
theorem HasSum.sum_mul_pow_shift {J : Type*} [Fintype J] {a : ℕ → ℕ} {t α : R}
    (h : HasSum (fun n ↦ (a n : R) * t ^ n) α) (δ : J → ℕ) :
    HasSum (fun n ↦ ((∑ j, if δ j ≤ n then a (n - δ j) else 0 : ℕ) : R) * t ^ n)
      ((∑ j, t ^ δ j) * α) := by
  rw [sum_mul]
  refine (hasSum_sum fun j (_ : j ∈ univ) ↦ h.mul_pow_shift (δ j)).congr_fun fun n ↦ ?_
  push_cast
  rw [sum_mul]

end

/-- The series `∑ t ^ (p * k)` as a series over all exponents `n`. -/
theorem PowerSeries.hasSum_coeff_expand_mk_one_mul_pow {𝕜 : Type*} [NormedField 𝕜]
    {p : ℕ} (hp : p ≠ 0) {t : 𝕜} (ht : ‖t‖ < 1) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand p hp (PowerSeries.mk 1)) * t ^ n)
      (1 - t ^ p)⁻¹ := by
  refine ((mul_right_injective₀ hp).hasSum_iff fun n hn ↦ ?_).1 ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd p hp _ fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩, zero_mul]
  · simpa [Function.comp_def, pow_mul] using
      hasSum_geometric_of_norm_lt_one (norm_pow t p ▸ pow_lt_one₀ (norm_nonneg t) ht hp)

/-- The Cauchy product of two power series converging absolutely at a real number `t`. -/
theorem PowerSeries.hasSum_coeff_mul_mul_pow {f g : PowerSeries ℝ} {t a b : ℝ}
    (hf : HasSum (fun n ↦ PowerSeries.coeff n f * t ^ n) a)
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * t ^ n) b) :
    HasSum (fun n ↦ PowerSeries.coeff n (f * g) * t ^ n) (a * b) := by
  have hf' : Summable fun n ↦ ‖PowerSeries.coeff n f • t ^ n‖ := by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hf.summable.abs
  have hg' : Summable fun n ↦ ‖PowerSeries.coeff n g • t ^ n‖ := by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hg.summable.abs
  have h := PowerSeries.hasSum_evalAt_of_summable_norm (f := f * g) (b := t)
    (PowerSeries.summable_norm_coeff_mul_smul_pow (f := f) (g := g) (b := t) hf' hg')
  rw [PowerSeries.evalAt_mul_of_summable_norm (f := f) (g := g) (b := t) hf' hg',
    PowerSeries.evalAt_def, PowerSeries.evalAt_def] at h
  simpa only [smul_eq_mul, hf.tsum_eq, hg.tsum_eq] using h

/-- The formal inverse `f` of `∏ i, (1 - X ^ d i)` converges on `(-1, 1)`, to
`∏ i, (1 - t ^ d i)⁻¹`. The hypothesis on `f` forces every `d i` to be positive. -/
theorem PowerSeries.hasSum_coeff_mul_pow_of_mul_prod_one_sub_X_pow_eq_one {ι : Type*} [Fintype ι]
    {d : ι → ℕ} {f : PowerSeries ℝ} (hf : f * ∏ i, (1 - PowerSeries.X ^ d i) = 1) {t : ℝ}
    (ht : |t| < 1) :
    HasSum (fun n ↦ PowerSeries.coeff n f * t ^ n) (∏ i, (1 - t ^ d i)⁻¹) := by
  classical
  have hd := PowerSeries.ne_zero_of_mul_prod_one_sub_X_pow_eq_one hf
  -- `f` is the product of the expanded geometric series.
  have hf' : f = ∏ i, PowerSeries.expand (d i) (hd i) (PowerSeries.mk 1) := by
    refine left_inv_eq_right_inv hf ?_
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ ↦ by
      rw [mul_comm, PowerSeries.expand_mk_one_mul_one_sub_X_pow]
  rw [hf']
  suffices h : ∀ s : Finset ι, HasSum (fun n ↦ PowerSeries.coeff n
      (∏ i ∈ s, PowerSeries.expand (d i) (hd i) (PowerSeries.mk 1 : PowerSeries ℝ)) * t ^ n)
      (∏ i ∈ s, (1 - t ^ d i)⁻¹) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact PowerSeries.hasSum_coeff_mul_mul_pow
      (PowerSeries.hasSum_coeff_expand_mk_one_mul_pow (hd i) (by rwa [Real.norm_eq_abs])) ih

/-- As `t` increases to `1`, the product `∏ i, (1 - t ^ d i)⁻¹` has a pole of order the number of
factors with leading coefficient `(∏ i, d i)⁻¹`. If some `d i` is zero, then the inverse of zero
being zero, both the product and the limit are `0`. -/
theorem Real.tendsto_one_sub_pow_card_mul_prod_inv_one_sub_pow {ι : Type*} [Fintype ι]
    (d : ι → ℕ) :
    Tendsto (fun t : ℝ ↦ (1 - t) ^ Fintype.card ι * ∏ i, (1 - t ^ d i)⁻¹) (𝓝[<] 1)
      (𝓝 (∏ i, (d i : ℝ))⁻¹) := by
  -- Each factor `(1 - t) / (1 - t ^ d)` is the inverse of the geometric sum `∑ k < d, t ^ k`.
  have h (i : ι) : Tendsto (fun t : ℝ ↦ (∑ k ∈ range (d i), t ^ k)⁻¹) (𝓝[<] 1)
      (𝓝 (d i : ℝ)⁻¹) := by
    obtain hi | hi := eq_or_ne (d i) 0
    · simp [hi]
    · have hc : Continuous fun t : ℝ ↦ ∑ k ∈ range (d i), t ^ k := by fun_prop
      have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
      exact this.inv₀ (Nat.cast_ne_zero.2 hi)
  rw [← prod_inv_distrib]
  refine (tendsto_finsetProd univ fun i _ ↦ h i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 1 - t ≠ 0 := sub_ne_zero.2 (Set.mem_Iio.1 ht).ne'
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← mul_neg_geom_sum, mul_inv, mul_inv_cancel_left₀ ht']

/-- **Comparison of poles at `1`.** Let `γ ≤ β` and `T * β ≤ γ` near `1` from the left, where `T`
tends to `1`. If `(1 - t) ^ p * γ t` and `(1 - t) ^ q * β t` have nonzero limits `C` and `B`, then
`p = q` and `C = B`. -/
theorem TauCeti.eq_and_eq_of_tendsto_one_sub_pow_mul_of_le {γ β T : ℝ → ℝ} {C B : ℝ} {p q : ℕ}
    (hC : C ≠ 0) (hB : B ≠ 0) (hT : Tendsto T (𝓝[<] 1) (𝓝 1))
    (hγ : Tendsto (fun t ↦ (1 - t) ^ p * γ t) (𝓝[<] 1) (𝓝 C))
    (hβ : Tendsto (fun t ↦ (1 - t) ^ q * β t) (𝓝[<] 1) (𝓝 B))
    (h₁ : ∀ᶠ t in 𝓝[<] 1, γ t ≤ β t) (h₂ : ∀ᶠ t in 𝓝[<] 1, T t * β t ≤ γ t) : p = q ∧ C = B := by
  have hpow (k : ℕ) : Tendsto (fun t : ℝ ↦ (1 - t) ^ k) (𝓝[<] 1) (𝓝 (0 ^ k)) := by
    have h : Continuous fun t : ℝ ↦ (1 - t) ^ k := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  have hβ0 : ∀ᶠ t in 𝓝[<] 1, β t ≠ 0 :=
    (hβ.eventually_ne hB).mono fun t ht h ↦ ht (by rw [h, mul_zero])
  -- The quotient `γ / β` lies between `T` and `1`.
  have hquot : Tendsto (fun t ↦ γ t / β t) (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t ↦ min (T t) 1)
      (h := fun t ↦ max (T t) 1) (by simpa using hT.min (tendsto_const_nhds (x := 1)))
      (by simpa using hT.max (tendsto_const_nhds (x := 1))) ?_ ?_
    all_goals
      filter_upwards [hβ0, h₁, h₂] with t h0 h₁ h₂
      rcases h0.lt_or_gt with h0 | h0
    · exact min_le_of_right_le ((one_le_div_of_neg h0).2 h₁)
    · exact min_le_of_left_le ((le_div_iff₀ h0).2 h₂)
    · exact le_max_of_le_left ((div_le_iff_of_neg h0).2 h₂)
    · exact le_max_of_le_right ((div_le_one₀ h0).2 h₁)
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := (le_total q p).imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le
  · have h := tendsto_nhds_unique hγ ((((hpow k).mul hβ).mul hquot).congr' (by
      filter_upwards [hβ0] with t h0
      field_simp
      ring))
    obtain rfl | hk := eq_or_ne k 0
    · exact ⟨rfl, by simpa using h⟩
    · exact absurd (by simpa [hk] using h) hC
  · have h := tendsto_nhds_unique hβ ((((hpow k).mul hγ).mul (hquot.inv₀ one_ne_zero)).congr' (by
      filter_upwards [hβ0, hγ.eventually_ne hC] with t h0 h0'
      have := right_ne_zero_of_mul h0'
      field_simp
      ring))
    obtain rfl | hk := eq_or_ne k 0
    · exact ⟨rfl, by simpa [eq_comm] using h⟩
    · exact absurd (by simpa [hk] using h) hB

/-- **Comparison of two products `∏ (1 - X ^ d)⁻¹`.** Let `a` and `b` be sequences of natural
numbers with the generating functions `∏ᵢ (1 - X ^ d i)⁻¹` and `∏ⱼ (1 - X ^ e j)⁻¹`, over any
commutative ring of characteristic zero. If `b` lies between the sum of the shifts of `a` by the
`δ j`, `j ∈ J`, and the same sum translated by `c`, then the two products have the same number of
factors, and `#J * ∏ⱼ e j = ∏ᵢ d i`. -/
theorem PowerSeries.card_eq_and_card_mul_prod_eq_prod_of_mk_mul_prod_eq_one {ι κ J S : Type*}
    [Fintype ι] [Fintype κ] [Fintype J] [CommRing S] [CharZero S] {a b : ℕ → ℕ} {δ : J → ℕ} {c : ℕ}
    {d : ι → ℕ} {e : κ → ℕ}
    (ha : PowerSeries.mk (fun n ↦ (a n : S)) * ∏ i, (1 - PowerSeries.X ^ d i) = 1)
    (hb : PowerSeries.mk (fun n ↦ (b n : S)) * ∏ j, (1 - PowerSeries.X ^ e j) = 1)
    (h₁ : ∀ n, ∑ j, (if δ j ≤ n then a (n - δ j) else 0) ≤ b n)
    (h₂ : ∀ n, b n ≤ ∑ j, if δ j ≤ n + c then a (n + c - δ j) else 0) :
    Fintype.card ι = Fintype.card κ ∧ Fintype.card J * ∏ j, e j = ∏ i, d i := by
  have hd := PowerSeries.ne_zero_of_mul_prod_one_sub_X_pow_eq_one ha
  have he := PowerSeries.ne_zero_of_mul_prod_one_sub_X_pow_eq_one hb
  replace ha := PowerSeries.mk_natCast_mul_prod_eq_one ℝ ha
  replace hb := PowerSeries.mk_natCast_mul_prod_eq_one ℝ hb
  -- Without shifts `b` would vanish.
  have hJ : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hb0 : PowerSeries.mk (fun n ↦ (b n : ℝ)) = 0 := by
      ext n
      simpa using h₂ n
    simp [hb0] at hb
  have ht' {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
  have hlim {f : ℝ → ℝ} (hf : Continuous f) : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) :=
    (hf.tendsto 1).mono_left nhdsWithin_le_nhds
  have hsum {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :=
    PowerSeries.hasSum_coeff_mul_pow_of_mul_prod_one_sub_X_pow_eq_one ha (ht' ht)
  have hsumb {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :=
    PowerSeries.hasSum_coeff_mul_pow_of_mul_prod_one_sub_X_pow_eq_one hb (ht' ht)
  simp only [PowerSeries.coeff_mk] at hsum hsumb
  have hIoo : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hd' : ∏ i, (d i : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (hd i)
  have he' : ∏ j, (e j : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun j _ ↦ Nat.cast_ne_zero.2 (he j)
  have hα := ((hlim (f := fun t ↦ ∑ j, t ^ δ j) (by fun_prop)).mul
    (Real.tendsto_one_sub_pow_card_mul_prod_inv_one_sub_pow d)).congr fun t ↦ mul_left_comm _ _ _
  obtain ⟨h, h'⟩ := TauCeti.eq_and_eq_of_tendsto_one_sub_pow_mul_of_le (T := fun t ↦ t ^ c)
    (by simp [hd']) (inv_ne_zero he') (by simpa using hlim (continuous_pow c)) hα
    (Real.tendsto_one_sub_pow_card_mul_prod_inv_one_sub_pow e)
    (hIoo.mono fun t ht ↦ hasSum_le (fun n ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (h₁ n)) (pow_nonneg ht.1.le n)) ((hsum ht).sum_mul_pow_shift δ) (hsumb ht))
    (hIoo.mono fun t ht ↦ by
      refine hasSum_le_inj (· + c) (add_left_injective c) (fun n _ ↦ ?_) (fun n ↦ ?_)
        ((hsumb ht).mul_left (t ^ c)) ((hsum ht).sum_mul_pow_shift δ)
      · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le n)
      · rw [pow_add, mul_left_comm, mul_comm (t ^ c)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h₂ n))
          (mul_nonneg (pow_nonneg ht.1.le n) (pow_nonneg ht.1.le c)))
  refine ⟨h, ?_⟩
  simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h'
  field_simp at h'
  exact_mod_cast h'
