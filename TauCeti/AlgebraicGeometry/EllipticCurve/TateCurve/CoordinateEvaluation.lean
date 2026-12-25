/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.AnnulusEvaluation
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Specialization
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Comparing formal and analytic Tate coordinates

On the strict annulus `‖q‖ < ‖u‖ < 1`, the bilateral Tate coordinate series agree with evaluation
of the integral bivariate formal coordinates at `u` and `v = q / u`. Consequently the analytic
coordinates satisfy the specialized Tate equation. The comparison regroups the convergent
geometric expansions along the monomials `u^(d(n+1)) v^(dn)` and their transposes.

On the wider annulus `‖q‖ < ‖u‖ < ‖q‖⁻¹`, for `u ≠ 1`, the series `(1 - u)² X(u)` and
`(1 - u)³ Y(u)` are the cleared formal coordinates `tateClearedX` and `tateClearedY` evaluated at
`u` and `v = q / u` (`hasSum_aeval_coeff_tateClearedX`, `hasSum_aeval_coeff_tateClearedY`). This
holds in every complete normed field, ultrametric or not. The annulus contains the unit circle.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, §V.3.
* J. Tate, *A review of non-Archimedean elliptic functions* (1995).
-/

public section

open PowerSeries ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace TauCeti

variable {K : Type*} [NormedField K]

/-! ### The cleared coordinates on an annulus -/

/-- Evaluated at `u` and multiplied by `(q / u)ᴺ`, the divisor sum
`∑_{d ∣ N} d (uᴺ⁺ᵈ + uᴺ⁻ᵈ - 2uᴺ)`, which `tateClearedX` multiplies by `(1 - u)²` to form its
coefficient of `vᴺ` for `N ≥ 1`, becomes `∑_{d ∣ N} d (uᵈ + u⁻ᵈ - 2) qᴺ`. -/
private theorem aeval_sum_divisors_X_mul_div_pow {q u : K} (hu₀ : u ≠ 0) (N : ℕ) :
    Polynomial.aeval u (∑ d ∈ N.divisors, (d : Polynomial ℤ) * (Polynomial.X ^ (N + d) +
        Polynomial.X ^ (N - d) - 2 * Polynomial.X ^ N)) * (q / u) ^ N =
      (∑ d ∈ N.divisors, (d : K) * u ^ d) * q ^ N +
        (∑ d ∈ N.divisors, (d : K) * u⁻¹ ^ d) * q ^ N - 2 * ((σ 1 N : K) * q ^ N) := by
  rw [sigma_one_apply]
  push_cast
  rw [map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.divisor_le hd)
  simp only [map_mul, map_add, map_sub, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X,
    Nat.add_sub_cancel_left, div_pow, inv_pow]
  field_simp
  ring

/-- Evaluated at `u` and multiplied by `(q / u)ᴺ`, the divisor sum
`∑_{d ∣ N} (d (d - 1) / 2 · uᴺ⁺ᵈ - d (d + 1) / 2 · uᴺ⁻ᵈ + d uᴺ)`, which `tateClearedY`
multiplies by `(1 - u)³` to form its coefficient of `vᴺ` for `N ≥ 1`, becomes
`∑_{d ∣ N} (d (d - 1) / 2 · uᵈ - d (d + 1) / 2 · u⁻ᵈ + d) qᴺ`. -/
private theorem aeval_sum_divisors_Y_mul_div_pow {q u : K} (hu₀ : u ≠ 0) (N : ℕ) :
    Polynomial.aeval u (∑ d ∈ N.divisors, ((d.choose 2 : Polynomial ℤ) * Polynomial.X ^ (N + d) -
        ((d + 1).choose 2 : Polynomial ℤ) * Polynomial.X ^ (N - d) +
          (d : Polynomial ℤ) * Polynomial.X ^ N)) * (q / u) ^ N =
      (∑ d ∈ N.divisors, (d.choose 2 : K) * u ^ d) * q ^ N +
        (∑ d ∈ N.divisors, -((d + 1).choose 2 : K) * u⁻¹ ^ d) * q ^ N + (σ 1 N : K) * q ^ N := by
  rw [sigma_one_apply]
  push_cast
  rw [map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.divisor_le hd)
  simp only [map_mul, map_add, map_sub, map_pow, map_natCast, Polynomial.aeval_X,
    Nat.add_sub_cancel_left, div_pow, inv_pow]
  field_simp
  ring

/-- On the annulus `‖q‖ < ‖u‖ < ‖q‖⁻¹` one has `‖q‖ < 1`. -/
private theorem norm_lt_one_of_annulus {q u : Kˣ} (hqu : ‖(q : K) * u‖ < 1)
    (hqu' : ‖(q : K) / u‖ < 1) : ‖(q : K)‖ < 1 := by
  have e : (q : K) ^ 2 = q * u * (q / u) := by field_simp
  refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [← norm_pow, e, norm_mul]
  nlinarith [norm_nonneg ((q : K) * u), norm_nonneg ((q : K) / u)]

variable [CompleteSpace K]

/-- **The cleared Tate coordinate `x` on an annulus.** For `u ≠ 1` with `‖q u‖ < 1` and
`‖q / u‖ < 1`, the coefficients of `tateClearedX`, evaluated at `u`, against the powers of `q / u`
sum to `(1 - u)² X(u)`. -/
theorem hasSum_aeval_coeff_tateClearedX {q u : Kˣ} (hqu : ‖(q : K) * u‖ < 1)
    (hqu' : ‖(q : K) / u‖ < 1) (hu : u ≠ 1) :
    HasSum (fun N ↦ Polynomial.aeval (u : K) (coeff N tateClearedX) * ((q : K) / u) ^ N)
      ((1 - u) ^ 2 * tateUniformizationX q u) := by
  have hq := norm_lt_one_of_annulus hqu hqu'
  have ha (d : ℕ) : ‖(d : K)‖ ≤ 1 * d ^ 1 := by simpa using Nat.norm_cast_le (α := K) d
  have hA := hasSum_sum_divisors_mul_pow_mul_pow ha tsum_natCast_succ_mul_pow_succ hq hqu
  have hB := hasSum_sum_divisors_mul_pow_mul_pow ha tsum_natCast_succ_mul_pow_succ hq
    (s := (u : K)⁻¹) (by rwa [← div_eq_mul_inv])
  have hS := (summable_divisorSumSeries 1 hq).hasSum
  convert (((hA.add hB).sub (hS.mul_left 2)).mul_left ((1 - (u : K)) ^ 2)).add
    (hasSum_ite_eq 0 (u : K)) using 1
  · funext N
    rcases eq_or_ne N 0 with rfl | hN
    · simp [coeff_zero_eq_constantCoeff_apply]
    · rw [coeff_tateClearedX_of_ne_zero hN, map_mul, mul_assoc,
        aeval_sum_divisors_X_mul_div_pow u.ne_zero N]
      simp [hN]
  · have h₁ : (1 : K) - u ≠ 0 := sub_ne_zero.mpr fun h ↦ hu (Units.val_eq_one.mp h.symm)
    rw [tateUniformizationX_eq_tsum_nat q hq u, divisorSumAt_def]
    field_simp
    ring

/-- **The cleared Tate coordinate `y` on an annulus.** For `u ≠ 1` with `‖q u‖ < 1` and
`‖q / u‖ < 1`, the coefficients of `tateClearedY`, evaluated at `u`, against the powers of `q / u`
sum to `(1 - u)³ Y(u)`. -/
theorem hasSum_aeval_coeff_tateClearedY {q u : Kˣ} (hqu : ‖(q : K) * u‖ < 1)
    (hqu' : ‖(q : K) / u‖ < 1) (hu : u ≠ 1) :
    HasSum (fun N ↦ Polynomial.aeval (u : K) (coeff N tateClearedY) * ((q : K) / u) ^ N)
      ((1 - u) ^ 3 * tateUniformizationY q u) := by
  have hq := norm_lt_one_of_annulus hqu hqu'
  have hnorm {m d : ℕ} (h : m ≤ d ^ 2) : ‖(m : K)‖ ≤ 1 * d ^ 2 := by
    refine (Nat.norm_cast_le (α := K) m).trans ?_
    rw [norm_one, mul_one, one_mul]
    exact_mod_cast h
  have hchoose (d : ℕ) : (d + 1).choose 2 ≤ d ^ 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_le_of_le_mul (by nlinarith [Nat.le_mul_self d])
  have hA := hasSum_sum_divisors_mul_pow_mul_pow (fun d ↦ hnorm (Nat.choose_le_pow d 2))
    tsum_choose_two_mul_pow_succ hq hqu
  have hB := hasSum_sum_divisors_mul_pow_mul_pow
    (a := fun d ↦ -((d + 1).choose 2 : K)) (fun d ↦ (norm_neg _).trans_le (hnorm (hchoose d)))
    tsum_neg_choose_two_mul_pow_succ hq (s := (u : K)⁻¹) (by rwa [← div_eq_mul_inv])
  have hS := (summable_divisorSumSeries 1 hq).hasSum
  convert (((hA.add hB).add hS).mul_left ((1 - (u : K)) ^ 3)).add
    (hasSum_ite_eq 0 ((u : K) ^ 2)) using 1
  · funext N
    rcases eq_or_ne N 0 with rfl | hN
    · simp [coeff_zero_eq_constantCoeff_apply]
    · rw [coeff_tateClearedY_of_ne_zero hN, map_mul, mul_assoc,
        aeval_sum_divisors_Y_mul_div_pow u.ne_zero N]
      simp [hN]
  · have h₁ : (1 : K) - u ≠ 0 := sub_ne_zero.mpr fun h ↦ hu (Units.val_eq_one.mp h.symm)
    rw [tateUniformizationY_eq_tsum_nat q hq u, divisorSumAt_def]
    field_simp
    ring

/-! ### The formal coordinates on the strict annulus -/

variable [IsUltrametricDist K]

private def positiveRay (c : ℕ → ℤ) (p : ℕ × ℕ) : ℤ :=
  if p.2 < p.1 ∧ p.1 - p.2 ∣ p.2 then c (p.1 - p.2) else 0

private def rayIndex (p : ℕ × ℕ) : ℕ × ℕ :=
  ((p.1 + 1) * (p.2 + 1), p.1 * (p.2 + 1))

private theorem rayIndex_injective : Function.Injective rayIndex := by
  intro p r h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [rayIndex] at h₁ h₂
  have hd : p.2 = r.2 := by nlinarith
  have hn : p.1 = r.1 := by rw [← hd] at h₂; nlinarith
  exact Prod.ext hn hd

private theorem mem_range_rayIndex (p : ℕ × ℕ) :
    p ∈ Set.range rayIndex ↔ p.2 < p.1 ∧ p.1 - p.2 ∣ p.2 := by
  constructor
  · rintro ⟨⟨n, d⟩, rfl⟩
    simp only [rayIndex]
    have h : (n + 1) * (d + 1) - n * (d + 1) = d + 1 := by simp [Nat.add_mul]
    exact ⟨by nlinarith, by rw [h]; exact dvd_mul_left _ _⟩
  · rintro ⟨hlt, n, hn⟩
    refine ⟨(n, p.1 - p.2 - 1), ?_⟩
    have hd : p.1 - p.2 - 1 + 1 = p.1 - p.2 := by omega
    apply Prod.ext <;> simp only [rayIndex, hd]
    all_goals nlinarith [Nat.sub_add_cancel hlt.le]

private theorem tsum_positiveRay (c : ℕ → ℤ) (u v : K) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    (∑' p : ℕ × ℕ, (positiveRay c p : K) * u ^ p.1 * v ^ p.2) =
      ∑' n : ℕ, ∑' d : ℕ, (c (d + 1) : K) * (u ^ (n + 1) * v ^ n) ^ (d + 1) := by
  have hs := (summable_norm_intCast_mul_pow_mul_pow (K := K) (positiveRay c) hu hv).of_norm
  have hr := rayIndex_injective.tsum_eq (f := fun p : ℕ × ℕ ↦
    (positiveRay c p : K) * u ^ p.1 * v ^ p.2) (by
      intro p hp
      by_contra h
      have := (mem_range_rayIndex p).not.mp h
      simp [positiveRay, this] at hp)
  rw [← hr]
  have hp := (hs.comp_injective rayIndex_injective).tsum_prod
  simp only [Function.comp_apply] at hp
  rw [hp]
  apply tsum_congr₂
  intro n d
  have hd : (n + 1) * (d + 1) - n * (d + 1) = d + 1 := by simp [Nat.add_mul]
  have hlt : n * (d + 1) < (n + 1) * (d + 1) := by nlinarith
  simp only [rayIndex, positiveRay, hlt, hd, dvd_mul_left, and_self, ite_true]
  rw [mul_pow, ← pow_mul, ← pow_mul]
  ring

private theorem eval_tate_expansion (f : ℤ⟦X⟧⟦X⟧) (c₀ cp cm : ℕ → ℤ)
    (hc : ∀ a b, coeff a (coeff b f) =
      (if a = b then c₀ a else 0) + positiveRay cp (a, b) + positiveRay cm (b, a))
    (u v : K) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    evalIntBivariateSeries u hu v hv f =
      (∑' d : ℕ, (c₀ d : K) * (u * v) ^ d) +
      (∑' n : ℕ, ∑' d : ℕ, (cp (d + 1) : K) * (u ^ (n + 1) * v ^ n) ^ (d + 1)) +
      (∑' n : ℕ, ∑' d : ℕ, (cm (d + 1) : K) * (v ^ (n + 1) * u ^ n) ^ (d + 1)) := by
  let diag : ℕ × ℕ → ℤ := fun p ↦ if p.1 = p.2 then c₀ p.1 else 0
  have hd := (summable_norm_intCast_mul_pow_mul_pow (K := K) diag hu hv).of_norm
  have hp := (summable_norm_intCast_mul_pow_mul_pow (K := K) (positiveRay cp) hu hv).of_norm
  have hm := (summable_norm_intCast_mul_pow_mul_pow (K := K)
    (fun p ↦ positiveRay cm p.swap) hu hv).of_norm
  have he : evalIntBivariateSeries u hu v hv f =
      ∑' p : ℕ × ℕ, (((diag p : K) * u ^ p.1 * v ^ p.2 +
        (positiveRay cp p : K) * u ^ p.1 * v ^ p.2) +
        (positiveRay cm p.swap : K) * u ^ p.1 * v ^ p.2) := by
    rw [evalIntBivariateSeries_eq_tsum]
    apply tsum_congr
    rintro ⟨a, b⟩
    rw [hc]
    simp only [Int.cast_add, diag, Prod.swap_prod_mk]
    ring
  rw [he, (hd.add hp).tsum_add hm, hd.tsum_add hp, tsum_positiveRay cp u v hu hv]
  have hdiag : (∑' p : ℕ × ℕ, (diag p : K) * u ^ p.1 * v ^ p.2) =
      ∑' d : ℕ, (c₀ d : K) * (u * v) ^ d := by
    rw [hd.tsum_prod]
    apply tsum_congr
    intro a
    rw [tsum_eq_single a]
    · simp [diag, mul_pow, mul_assoc]
    · intro b hb
      simp [diag, Ne.symm hb]
  have hminus : (∑' p : ℕ × ℕ, (positiveRay cm p.swap : K) * u ^ p.1 * v ^ p.2) =
      ∑' p : ℕ × ℕ, (positiveRay cm p : K) * v ^ p.1 * u ^ p.2 := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    apply tsum_congr
    intro p
    simp only [Equiv.prodComm_apply, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [hdiag, hminus, tsum_positiveRay cm v u hv hu]

private theorem eval_tateFormalX_expansion (u v : K) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    evalIntBivariateSeries u hu v hv (tateFormalX ℤ) =
      -2 * divisorSumAt 1 (u * v) +
      (∑' n : ℕ, (u ^ (n + 1) * v ^ n) / (1 - u ^ (n + 1) * v ^ n) ^ 2) +
      (∑' n : ℕ, (v ^ (n + 1) * u ^ n) / (1 - v ^ (n + 1) * u ^ n) ^ 2) := by
  have hc (a b : ℕ) : coeff a (coeff b (tateFormalX ℤ)) =
      (if a = b then -2 * (σ 1 a : ℤ) else 0) +
        positiveRay (fun d ↦ (d : ℤ)) (a, b) + positiveRay (fun d ↦ (d : ℤ)) (b, a) := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [positiveRay, coeff_coeff_tateFormalX, h.ne, h,
        not_lt_of_gt h, Nat.dist_eq_sub_of_le h.le, min_eq_left h.le]
    · simp [positiveRay]
    · simp [positiveRay, coeff_coeff_tateFormalX, h.ne', h,
        not_lt_of_gt h, Nat.dist_eq_sub_of_le_right h.le, min_eq_right h.le]
  have he := eval_tate_expansion (tateFormalX ℤ) (fun d ↦ -2 * (σ 1 d : ℤ))
    (fun d ↦ (d : ℤ)) (fun d ↦ (d : ℤ)) hc u v hu hv
  simp only [Int.cast_natCast] at he
  simp_rw [tsum_natCast_succ_mul_pow_succ _
      (norm_pow_mul_pow_lt_one u v hu hv.le (Nat.succ_ne_zero _) _),
    tsum_natCast_succ_mul_pow_succ _
      (norm_pow_mul_pow_lt_one v u hv hu.le (Nat.succ_ne_zero _) _)] at he
  rw [he]
  congr 2
  simp [divisorSumAt_def, ← tsum_mul_left, mul_assoc]

private theorem eval_tateFormalY_expansion (u v : K) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    evalIntBivariateSeries u hu v hv (tateFormalY ℤ) =
      divisorSumAt 1 (u * v) +
      (∑' n : ℕ, (u ^ (n + 1) * v ^ n) ^ 2 / (1 - u ^ (n + 1) * v ^ n) ^ 3) +
      (∑' n : ℕ, -(v ^ (n + 1) * u ^ n) / (1 - v ^ (n + 1) * u ^ n) ^ 3) := by
  have hc (a b : ℕ) : coeff a (coeff b (tateFormalY ℤ)) =
      (if a = b then (σ 1 a : ℤ) else 0) +
        positiveRay (fun d ↦ (d.choose 2 : ℤ)) (a, b) +
        positiveRay (fun d ↦ -((d + 1).choose 2 : ℤ)) (b, a) := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [positiveRay, coeff_coeff_tateFormalY, h.ne, h,
        not_lt_of_gt h, Nat.dist_eq_sub_of_le h.le, min_eq_left h.le]
    · simp [positiveRay]
    · simp [positiveRay, coeff_coeff_tateFormalY, h.ne', h,
        not_lt_of_gt h, Nat.dist_eq_sub_of_le_right h.le, min_eq_right h.le]
  have he := eval_tate_expansion (tateFormalY ℤ) (fun d ↦ (σ 1 d : ℤ))
    (fun d ↦ (d.choose 2 : ℤ)) (fun d ↦ -((d + 1).choose 2 : ℤ)) hc u v hu hv
  simp only [Int.cast_neg, Int.cast_natCast] at he
  simp_rw [tsum_choose_two_mul_pow_succ _
      (norm_pow_mul_pow_lt_one u v hu hv.le (Nat.succ_ne_zero _) _),
    tsum_neg_choose_two_mul_pow_succ _
      (norm_pow_mul_pow_lt_one v u hv hu.le (Nat.succ_ne_zero _) _)] at he
  simpa only [divisorSumAt_def, Int.cast_natCast] using he

/-- Evaluation of the formal first Tate coordinate agrees with the bilateral coordinate when
both `u` and `v` have norm less than one and the Tate parameter is `u v`. -/
@[simp]
theorem evalIntBivariateSeries_tateFormalX (u v : Kˣ)
    (hu : ‖(u : K)‖ < 1) (hv : ‖(v : K)‖ < 1) :
    evalIntBivariateSeries (u : K) hu (v : K) hv (tateFormalX ℤ) =
      tateUniformizationX (u * v) u := by
  have hq : ‖((u * v : Kˣ) : K)‖ < 1 := norm_mul_lt_one _ _ hu hv.le
  have hs := summable_tateUniformizationX (u * v) hq u
  have hp : Summable (fun n : ℕ ↦ (u : K) ^ (n + 1) * (v : K) ^ n /
      (1 - (u : K) ^ (n + 1) * (v : K) ^ n) ^ 2) := by
    simpa only [Function.comp_def, Units.val_mul, zpow_natCast,
      mul_pow_mul_eq_pow_succ_mul_pow] using
      hs.comp_injective Nat.cast_injective
  have hn : Function.Injective (fun n : ℕ ↦ -((n : ℤ) + 1)) := by
    intro a b h
    exact Nat.cast_injective (add_right_cancel (neg_injective h))
  have hm : Summable (fun n : ℕ ↦ (v : K) ^ (n + 1) * (u : K) ^ n /
      (1 - (v : K) ^ (n + 1) * (u : K) ^ n) ^ 2) := by
    simpa only [Function.comp_def, Units.val_mul, u.isUnit.mul_zpow_neg_natCast_succ_mul,
      inv_div_one_sub_inv_sq]
      using hs.comp_injective hn
  rw [eval_tateFormalX_expansion _ _ hu hv, tateUniformizationX_def,
    ← tsum_nat_add_neg_add_one hs]
  simp_rw [Units.val_mul, u.isUnit.mul_zpow_neg_natCast_succ_mul, zpow_natCast,
    mul_pow_mul_eq_pow_succ_mul_pow,
    inv_div_one_sub_inv_sq]
  rw [hp.tsum_add hm]
  ring

/-- Evaluation of the formal second Tate coordinate agrees with the bilateral coordinate when
both `u` and `v` have norm less than one and the Tate parameter is `u v`. -/
@[simp]
theorem evalIntBivariateSeries_tateFormalY (u v : Kˣ)
    (hu : ‖(u : K)‖ < 1) (hv : ‖(v : K)‖ < 1) :
    evalIntBivariateSeries (u : K) hu (v : K) hv (tateFormalY ℤ) =
      tateUniformizationY (u * v) u := by
  have hq : ‖((u * v : Kˣ) : K)‖ < 1 := norm_mul_lt_one _ _ hu hv.le
  have hs := summable_tateUniformizationY (u * v) hq u
  have hp : Summable (fun n : ℕ ↦ ((u : K) ^ (n + 1) * (v : K) ^ n) ^ 2 /
      (1 - (u : K) ^ (n + 1) * (v : K) ^ n) ^ 3) := by
    simpa only [Function.comp_def, Units.val_mul, zpow_natCast,
      mul_pow_mul_eq_pow_succ_mul_pow] using
      hs.comp_injective Nat.cast_injective
  have hn : Function.Injective (fun n : ℕ ↦ -((n : ℤ) + 1)) := by
    intro a b h
    exact Nat.cast_injective (add_right_cancel (neg_injective h))
  have hm : Summable (fun n : ℕ ↦ -((v : K) ^ (n + 1) * (u : K) ^ n) /
      (1 - (v : K) ^ (n + 1) * (u : K) ^ n) ^ 3) := by
    simpa only [Function.comp_def, Units.val_mul, u.isUnit.mul_zpow_neg_natCast_succ_mul,
      inv_sq_div_one_sub_inv_cube]
      using hs.comp_injective hn
  rw [eval_tateFormalY_expansion _ _ hu hv, tateUniformizationY_def,
    ← tsum_nat_add_neg_add_one hs]
  simp_rw [Units.val_mul, u.isUnit.mul_zpow_neg_natCast_succ_mul, zpow_natCast,
    mul_pow_mul_eq_pow_succ_mul_pow,
    inv_sq_div_one_sub_inv_cube]
  rw [hp.tsum_add hm]
  ring

/-- On the strict annulus `‖q‖ < ‖u‖ < 1`, the bilateral Tate coordinates satisfy the equation of
`tateCurveAt q`. No assumption on the characteristic or discreteness of the norm is needed. -/
theorem equation_tateUniformizationX_tateUniformizationY (q u : Kˣ)
    (hqu : ‖(q : K)‖ < ‖(u : K)‖) (hu : ‖(u : K)‖ < 1) :
    (tateCurveAt q (hqu.trans hu)).toAffine.Equation
      (tateUniformizationX q u) (tateUniformizationY q u) := by
  have hv : ‖((q / u : Kˣ) : K)‖ < 1 := by
    rw [Units.val_div_eq_div_val, norm_div, div_lt_one (norm_pos_iff.mpr u.ne_zero)]
    exact hqu
  have huv : u * (q / u) = q := by simp [div_eq_mul_inv, mul_left_comm]
  have h := equation_eval_tateFormalX_tateFormalY (u : K) hu (q / u : Kˣ) hv
  rw [evalIntBivariateSeries_tateFormalX, evalIntBivariateSeries_tateFormalY] at h
  simpa only [← Units.val_mul, huv, tateCurveAt_def] using h

end TauCeti

end
