/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.LogDeriv
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Theta.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Meromorphic.LogDeriv
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Data.Int.MulPred
import TauCeti.Topology.Algebra.InfiniteSum.UniformOn

/-!
# The multiplicative theta function, q-characters, and q-logarithm

For `‖q‖ < 1` in a complete normed field `𝕜`, the **multiplicative theta function** is the
bilateral Laurent series
`Θ_q(z) = ∑_{m ∈ ℤ} q^{m(m - 1)/2} z^m`.
Its relation to the Tate curve theta series `tateTheta` (`Θ_q(z) = tateTheta q (-z)`) and to
the theta product `qTheta` via Jacobi's triple product identity
`Θ_q(z) = qTheta q (-z) ∏_{n ≥ 1} (1 - qⁿ)` yields absolute and locally uniform convergence on
`𝕜ˣ`, holomorphy on `ℂˣ`, the functional equations `Θ_q(q z) = z⁻¹ Θ_q(z)` and
`Θ_q(z⁻¹) = z⁻¹ Θ_q(z)`, and the fact that the zeros of `Θ_q` on `ℂˣ` are precisely the simple
zeros `-q^ℤ`.

From `Θ_q` one forms, for `c ∈ 𝕜ˣ`, the **q-character**
`e_c(z) = Θ_q(z) / Θ_q(c z)` (`qChar`)
and, over `ℂ`, the **q-logarithm**
`ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)` (`qLog`),
which satisfy `e_c(q z) = c e_c(z)`, `e_{q c}(z) = c z e_c(z)`, and `ℓ_q(q z) = ℓ_q(z) + 1`, with
simple poles for `ℓ_q` at `-q^ℤ` and `q`-invariant tensor ratios `e_c e_d / e_{c d}`.

## Main definitions

* `TauCeti.multTheta`: the multiplicative theta series `Θ_q(z)`.
* `TauCeti.qChar`: the `q`-character `e_c(z) = Θ_q(z) / Θ_q(c z)`.
* `TauCeti.qLog`: the `q`-logarithm `ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)`.

## Main results

* `TauCeti.hasSumLocallyUniformlyOn_multTheta`, `TauCeti.analyticOnNhd_multTheta`: locally uniform
  convergence on `𝕜ˣ` and holomorphy of `Θ_q` on `ℂˣ`.
* `TauCeti.multTheta_mul_left`, `TauCeti.multTheta_eq_zero_iff`,
  `TauCeti.meromorphicOrderAt_multTheta`: the `q`-difference equation and simple zeros `-q^ℤ`.
* `TauCeti.qChar_mul_left`, `TauCeti.qChar_mul_param_left`, `TauCeti.qChar_tensorFactor_mul_left`:
  the shift, parameter-shift, and `q`-invariance tensor-factor laws for `e_c`.
* `TauCeti.qLog_mul_left`, `TauCeti.qLog_zpow_mul`, `TauCeti.meromorphicOrderAt_qLog_of_eq_zero`:
  the shift equations and simple poles of `ℓ_q` at `-q^ℤ`.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §1.1.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  §1.2.2.
-/

public noncomputable section

open Filter Set Topology

namespace TauCeti

/-! ### The multiplicative theta series -/

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The **multiplicative theta function** `Θ_q(z) = ∑_{m ∈ ℤ} q^{m(m - 1)/2} z^m`. For `‖q‖ < 1`
in a complete normed field, the series converges on `𝕜ˣ` (`TauCeti.hasSum_multTheta`). -/
def multTheta (q z : 𝕜) : 𝕜 :=
  ∑' m : ℤ, q ^ (m * (m - 1) / 2) * z ^ m

/-- The defining bilateral series for the multiplicative theta function. -/
theorem multTheta_def (q z : 𝕜) :
    multTheta q z = ∑' m : ℤ, q ^ (m * (m - 1) / 2) * z ^ m :=
  (rfl)

/-- At `q = 0`, the multiplicative theta series degenerates to `1 + z`. -/
@[simp]
theorem multTheta_zero (z : 𝕜) : multTheta (0 : 𝕜) z = 1 + z := by
  rw [multTheta_def, tsum_eq_sum (s := {0, 1}) fun m hm ↦ ?_]
  · simp [add_comm]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [zero_zpow _ (Int.mul_sub_one_ediv_two_ne_zero hm.1 hm.2)]

/-- For nonzero `q` and `z`, `multTheta q z` agrees with the Tate theta series at `-z`. -/
theorem multTheta_eq_tateTheta_neg {q z : 𝕜} (hq₀ : q ≠ 0) (hz : z ≠ 0) :
    multTheta q z = tateTheta (Units.mk0 q hq₀) (Units.mk0 (-z) (neg_ne_zero.mpr hz)) := by
  rw [multTheta_def, tateTheta_def]
  refine tsum_congr fun m ↦ ?_
  rw [Units.val_mk0, Units.val_mk0, neg_eq_neg_one_mul z, mul_zpow, ← mul_assoc]
  congr 1
  rw [mul_assoc ((-1 : 𝕜) ^ m), mul_comm (q ^ _), ← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg,
    one_zpow, one_mul]

/-- For `‖q‖ < 1` and `z ≠ 0`, the multiplicative theta series converges absolutely. -/
theorem summable_norm_multTheta {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun m : ℤ ↦ ‖q ^ (m * (m - 1) / 2) * z ^ m‖ := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · refine summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [zero_zpow _ (Int.mul_sub_one_ediv_two_ne_zero hm.1 hm.2)]
  · have hnorm (m : ℤ) :
        ‖q ^ (m * (m - 1) / 2) * z ^ m‖ =
          ‖(-1 : 𝕜) ^ m * (Units.mk0 q hq₀ : 𝕜) ^ (m * (m - 1) / 2) *
            (Units.mk0 (-z) (neg_ne_zero.mpr hz) : 𝕜) ^ m‖ := by
      rw [Units.val_mk0, Units.val_mk0, neg_eq_neg_one_mul z, mul_zpow]
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    simpa only [hnorm] using
      summable_norm_tateTheta (Units.mk0 q hq₀) (Units.mk0 (-z) (neg_ne_zero.mpr hz)) hq

/-- For `‖q‖ < 1` and `z ≠ 0` in a complete normed field, the multiplicative theta series converges
to `multTheta q z`. -/
theorem hasSum_multTheta [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun m : ℤ ↦ q ^ (m * (m - 1) / 2) * z ^ m) (multTheta q z) :=
  (summable_norm_multTheta hq hz).of_norm.hasSum

/-- **Jacobi's triple product identity for `multTheta`**: for `‖q‖ < 1` and `z ≠ 0` in a complete
normed field, `Θ_q(z) = qTheta q (-z) ∏_{n ≥ 1} (1 - qⁿ)`. -/
theorem multTheta_eq_qTheta_mul_tprod [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    multTheta q z = qTheta q (-z) * ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  have h := hasSum_qTheta_mul_tprod_one_sub_pow hq (neg_ne_zero.mpr hz)
  have h' : (fun k : ℤ ↦ (-1) ^ k * q ^ (k * (k - 1) / 2) * (-z) ^ k) =
      fun k : ℤ ↦ q ^ (k * (k - 1) / 2) * z ^ k := by
    funext k
    rw [neg_eq_neg_one_mul z, mul_zpow]
    have h1 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
      rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
    linear_combination (q ^ (k * (k - 1) / 2) * z ^ k) * h1
  rw [h'] at h
  exact (hasSum_multTheta hq hz).unique h

/-- Transformation law under `z ↦ q^k z`:
`Θ_q(q^k z) = q^{-k(k - 1)/2} z^{-k} Θ_q(z)`. -/
theorem multTheta_zpow_mul {q z : 𝕜} (hq₀ : q ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    multTheta q (q ^ k * z) = q ^ (-(k * (k - 1) / 2)) * z ^ (-k) * multTheta q z := by
  have hqk : q ^ k * z ≠ 0 := mul_ne_zero (zpow_ne_zero k hq₀) hz
  rw [multTheta_eq_tateTheta_neg hq₀ hqk, multTheta_eq_tateTheta_neg hq₀ hz]
  have hunit : Units.mk0 (-(q ^ k * z)) (neg_ne_zero.mpr hqk) =
      Units.mk0 q hq₀ ^ k * Units.mk0 (-z) (neg_ne_zero.mpr hz) := by
    ext
    simp
  rw [hunit, tateTheta_zpow_mul, Units.val_mk0, Units.val_mk0]
  have hneg : (-z) ^ (-k) = (-1 : 𝕜) ^ k * z ^ (-k) := by
    rw [neg_eq_neg_one_mul z, mul_zpow, zpow_neg, ← inv_zpow, inv_neg_one]
  rw [hneg]
  have h1 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  linear_combination
    q ^ (-(k * (k - 1) / 2)) * z ^ (-k) *
      tateTheta (Units.mk0 q hq₀) (Units.mk0 (-z) (neg_ne_zero.mpr hz)) * h1

/-- The `q`-difference equation `Θ_q(q z) = z⁻¹ Θ_q(z)` for nonzero `q` and `z`. -/
theorem multTheta_mul_left {q z : 𝕜} (hq₀ : q ≠ 0) (hz : z ≠ 0) :
    multTheta q (q * z) = z⁻¹ * multTheta q z := by
  simpa using multTheta_zpow_mul hq₀ hz 1

/-- Inversion law: `Θ_q(z⁻¹) = z⁻¹ Θ_q(z)` for `z ≠ 0`. -/
theorem multTheta_inv {q z : 𝕜} (hz : z ≠ 0) :
    multTheta q z⁻¹ = z⁻¹ * multTheta q z := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · rw [multTheta_zero, multTheta_zero]
    field_simp
    ring
  · rw [multTheta_eq_tateTheta_neg hq₀ (inv_ne_zero hz), multTheta_eq_tateTheta_neg hq₀ hz]
    have hinv : Units.mk0 (-z⁻¹) (neg_ne_zero.mpr (inv_ne_zero hz)) =
        (Units.mk0 (-z) (neg_ne_zero.mpr hz))⁻¹ := by
      ext
      simp
    rw [hinv, tateTheta_inv, Units.val_mk0, inv_neg, neg_neg]

/-- `Θ_q(-1) = 0`. -/
@[simp]
theorem multTheta_neg_one (q : 𝕜) : multTheta q (-1) = 0 := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp
  · rw [multTheta_eq_tateTheta_neg hq₀ (neg_ne_zero.mpr one_ne_zero)]
    have h1 : Units.mk0 (-(-1 : 𝕜)) (neg_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) = 1 := by
      ext
      simp
    rw [h1, tateTheta_one]

/-- For `0 < ‖q‖ < 1` and `z ≠ 0` in a complete normed field, `Θ_q(z) = 0` if and only if
`z = -q^k` for some integer `k`. -/
theorem multTheta_eq_zero_iff [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hz : z ≠ 0) : multTheta q z = 0 ↔ ∃ k : ℤ, z = -(q ^ k) := by
  rw [multTheta_eq_qTheta_mul_tprod hq hz, mul_eq_zero,
    or_iff_left (tprod_one_sub_pow_ne_zero hq), qTheta_eq_zero_iff hq hq₀]
  exact exists_congr fun k ↦ neg_eq_iff_eq_neg

/-- For `0 < ‖q‖ < 1` and `z ∉ -q^ℤ`, `Θ_q(z) ≠ 0`. -/
theorem multTheta_ne_zero [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : z ≠ 0)
    (h : ∀ k : ℤ, z ≠ -(q ^ k)) : multTheta q z ≠ 0 :=
  fun h0 ↦ absurd ((multTheta_eq_zero_iff hq hq₀ hz).mp h0) (not_exists.mpr h)

private lemma norm_zpow_le_add_of_bounds {z₀ z₁ z : 𝕜} (hz₀ : z₀ ≠ 0)
    (hzr : ‖z₀‖ ≤ ‖z‖) (hzR : ‖z‖ ≤ ‖z₁‖) (m : ℤ) :
    ‖z ^ m‖ ≤ ‖z₁ ^ m‖ + ‖z₀ ^ m‖ := by
  have hr : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  rw [norm_zpow, norm_zpow, norm_zpow]
  rcases le_or_gt 0 m with hm | hm
  · exact le_add_of_le_of_nonneg (zpow_le_zpow_left₀ hm (norm_nonneg z) hzR) (by positivity)
  · have hle : ‖z₀‖ ^ (-m) ≤ ‖z‖ ^ (-m) := zpow_le_zpow_left₀ (by omega) hr.le hzr
    have hle' : ‖z‖ ^ m ≤ ‖z₀‖ ^ m := by
      simpa [zpow_neg] using inv_anti₀ (zpow_pos hr (-m)) hle
    exact le_add_of_nonneg_of_le (by positivity) hle'

/-- The multiplicative theta series converges uniformly on every compact subset of `𝕜ˣ`. -/
theorem hasSumUniformlyOn_multTheta [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {K : Set 𝕜}
    (hK : IsCompact K) (hK0 : K ⊆ {0}ᶜ) :
    HasSumUniformlyOn (fun (m : ℤ) (z : 𝕜) ↦ q ^ (m * (m - 1) / 2) * z ^ m)
      (multTheta q) K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact TauCeti.hasSumUniformlyOn_empty _ _
  obtain ⟨z₀, hz₀K, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨z₁, hz₁K, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  let u : ℤ → ℝ :=
    fun m ↦ ‖q ^ (m * (m - 1) / 2) * z₁ ^ m‖ + ‖q ^ (m * (m - 1) / 2) * z₀ ^ m‖
  have hu : Summable u :=
    (summable_norm_multTheta hq (hK0 hz₁K)).add (summable_norm_multTheta hq (hK0 hz₀K))
  refine HasSumUniformlyOn.of_norm_le_summable hu fun m z hz ↦ ?_
  have hle := norm_zpow_le_add_of_bounds (hK0 hz₀K) (hmin hz) (hmax hz) m
  calc ‖q ^ (m * (m - 1) / 2) * z ^ m‖
      = ‖q ^ (m * (m - 1) / 2)‖ * ‖z ^ m‖ := norm_mul _ _
    _ ≤ ‖q ^ (m * (m - 1) / 2)‖ * (‖z₁ ^ m‖ + ‖z₀ ^ m‖) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = u m := by simp only [u, mul_add, norm_mul]

/-- The multiplicative theta series converges locally uniformly on `𝕜ˣ`. -/
theorem hasSumLocallyUniformlyOn_multTheta [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    HasSumLocallyUniformlyOn (fun (m : ℤ) (z : 𝕜) ↦ q ^ (m * (m - 1) / 2) * z ^ m)
      (multTheta q) {0}ᶜ :=
  hasSumLocallyUniformlyOn_of_forall_compact isOpen_compl_singleton
    fun _ hK0 hK ↦ hasSumUniformlyOn_multTheta hq hK hK0

end NormedField

/-! ### Holomorphy and simple zeros over `ℂ` -/

section ComplexTheta

/-- For `‖q‖ < 1`, `Θ_q` is holomorphic on `ℂˣ`. -/
theorem differentiableOn_multTheta {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (multTheta q) {0}ᶜ := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ qTheta q (-z) * ∏' n : ℕ, (1 - q ^ (n + 1))) {0}ᶜ :=
    ((differentiableOn_qTheta hq).comp differentiable_neg.differentiableOn fun _ hz ↦ by
      simpa using hz).mul_const _
  exact hd.congr fun z hz ↦ multTheta_eq_qTheta_mul_tprod hq hz

/-- For `‖q‖ < 1`, `Θ_q` is complex analytic on `ℂˣ`. -/
theorem analyticOnNhd_multTheta {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (multTheta q) {0}ᶜ :=
  (differentiableOn_multTheta hq).analyticOnNhd isOpen_compl_singleton

/-- The derivative of `Θ_q` at `z = -1` is `(∏_{n ≥ 1} (1 - qⁿ))³`. -/
theorem hasDerivAt_multTheta_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (multTheta q) ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3) (-1) := by
  have h1 := ((hasDerivAt_qTheta_one hq).comp_of_eq (-1 : ℂ) (hasDerivAt_neg (-1 : ℂ))
    (by norm_num)).mul_const (∏' n : ℕ, (1 - q ^ (n + 1)))
  have hneg : (-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * -1) * ∏' n : ℕ, (1 - q ^ (n + 1)) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 := by
    ring
  rw [hneg] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds
    (mem_compl_singleton_iff.mpr (by norm_num : (-1 : ℂ) ≠ 0))] with z hz
  exact multTheta_eq_qTheta_mul_tprod hq hz

/-- For `0 < ‖q‖ < 1`, every zero of `Θ_q` on `ℂˣ` has nonzero derivative. -/
theorem deriv_multTheta_ne_zero_of_eq_zero {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : z ≠ 0)
    (hzero : multTheta q z = 0) : deriv (multTheta q) z ≠ 0 := by
  obtain ⟨k, rfl⟩ := (multTheta_eq_zero_iff hq hq₀ hz).mp hzero
  have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq₀
  have hneg : (-1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := mem_compl_singleton_iff.mpr (by norm_num)
  have hlhs : HasDerivAt (fun w : ℂ ↦ multTheta q (q ^ k * w))
      (q ^ k * deriv (multTheta q) (-(q ^ k))) (-1) := by
    have hd : DifferentiableAt ℂ (multTheta q) (-(q ^ k)) :=
      (analyticOnNhd_multTheta hq _ (neg_ne_zero.mpr hqk)).differentiableAt
    convert hd.hasDerivAt.comp_of_eq (-1 : ℂ) ((hasDerivAt_id (-1 : ℂ)).const_mul (q ^ k))
      (by simp) using 1
    · rfl
    · ring
  let c : ℂ := q ^ (-(k * (k - 1) / 2))
  have hrhs : HasDerivAt (fun w : ℂ ↦ c * w ^ (-k) * multTheta q w)
      (c * (-1 : ℂ) ^ (-k) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3) (-1) := by
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ c * w ^ (-k)) (-1) := by
      fun_prop (disch := norm_num)
    convert hpow.hasDerivAt.mul (hasDerivAt_multTheta_neg_one hq) using 1
    simp [multTheta_neg_one]
  have heq : (fun w : ℂ ↦ multTheta q (q ^ k * w)) =ᶠ[𝓝 (-1)]
      fun w : ℂ ↦ c * w ^ (-k) * multTheta q w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hneg] with w hw
    exact multTheta_zpow_mul hq₀ hw k
  have hderiv : q ^ k * deriv (multTheta q) (-(q ^ k)) =
      c * (-1 : ℂ) ^ (-k) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 :=
    hlhs.unique (hrhs.congr_of_eventuallyEq heq)
  have hprod : q ^ k * deriv (multTheta q) (-(q ^ k)) ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq₀) (zpow_ne_zero _ (by norm_num)))
      (pow_ne_zero 3 (tprod_one_sub_pow_ne_zero hq))
  exact right_ne_zero_of_mul hprod

/-- At every zero `z ∈ ℂˣ` of `Θ_q`, the meromorphic order of `Θ_q` is `1`. -/
theorem meromorphicOrderAt_multTheta_of_eq_zero {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hz : z ≠ 0) (hzero : multTheta q z = 0) :
    meromorphicOrderAt (multTheta q) z = (1 : ℤ) := by
  have ha : AnalyticAt ℂ (multTheta q) z := analyticOnNhd_multTheta hq z hz
  rw [ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero
      (deriv_multTheta_ne_zero_of_eq_zero hq hq₀ hz hzero)]
  rfl

open Classical in
/-- On `ℂˣ`, the meromorphic order of `Θ_q` at `z` is `1` when `z ∈ -q^ℤ` and `0` otherwise. -/
theorem meromorphicOrderAt_multTheta {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : z ≠ 0) :
    meromorphicOrderAt (multTheta q) z = if ∃ k : ℤ, z = -(q ^ k) then (1 : ℤ) else 0 := by
  split_ifs with h
  · exact meromorphicOrderAt_multTheta_of_eq_zero hq hq₀ hz
      ((multTheta_eq_zero_iff hq hq₀ hz).mpr h)
  · have ha : AnalyticAt ℂ (multTheta q) z := analyticOnNhd_multTheta hq z hz
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (multTheta_ne_zero hq hq₀ hz
      (not_exists.mp h))]
    rfl

end ComplexTheta

/-! ### The q-character `e_c(z) = Θ_q(z) / Θ_q(c z)` -/

section QChar

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The **q-character** `e_c(z) = Θ_q(z) / Θ_q(c z)`, solving the rank-one constant system
`e_c(q z) = c e_c(z)`. -/
def qChar (q c z : 𝕜) : 𝕜 :=
  multTheta q z / multTheta q (c * z)

/-- The defining formula `e_c(z) = Θ_q(z) / Θ_q(c z)` for the `q`-character. -/
theorem qChar_def (q c z : 𝕜) :
    qChar q c z = multTheta q z / multTheta q (c * z) :=
  (rfl)

/-- Shift equation: `e_c(q z) = c e_c(z)` for nonzero `q`, `c`, and `z`. -/
theorem qChar_mul_left {q c z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) :
    qChar q c (q * z) = c * qChar q c z := by
  rw [qChar_def, qChar_def, multTheta_mul_left hq₀ hz, mul_left_comm c q z,
    multTheta_mul_left hq₀ (mul_ne_zero hc hz)]
  field_simp

/-- Iterated shift equation: `e_c(q^k z) = c^k e_c(z)` for nonzero `q`, `c`, and `z`. -/
theorem qChar_zpow_mul {q c z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    qChar q c (q ^ k * z) = c ^ k * qChar q c z := by
  rw [qChar_def, qChar_def, multTheta_zpow_mul hq₀ hz k, mul_left_comm c (q ^ k) z,
    multTheta_zpow_mul hq₀ (mul_ne_zero hc hz) k, mul_zpow]
  field_simp
  rw [mul_assoc (multTheta q z), ← zpow_add₀ hc, neg_add_cancel, zpow_zero, mul_one]

/-- Parameter-shift equation: `e_{q c}(z) = c z e_c(z)` for nonzero `q`, `c`, and `z`. -/
theorem qChar_mul_param_left {q c z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) :
    qChar q (q * c) z = c * z * qChar q c z := by
  rw [qChar_def, qChar_def, mul_assoc q c z, multTheta_mul_left hq₀ (mul_ne_zero hc hz)]
  by_cases h : multTheta q (c * z) = 0
  · simp [h]
  · field_simp

/-- At `c = 1`, `e_1(z) = 1` wherever `Θ_q(z) ≠ 0`. -/
theorem qChar_one {q z : 𝕜} (hθ : multTheta q z ≠ 0) :
    qChar q 1 z = 1 := by
  rw [qChar_def, one_mul, div_self hθ]

/-- Away from `-q^ℤ` and `-c⁻¹ q^ℤ`, the `q`-character `e_c(z)` is nonzero. -/
theorem qChar_ne_zero [CompleteSpace 𝕜] {q c z : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hc : c ≠ 0)
    (hz : z ≠ 0) (h₁ : ∀ k : ℤ, z ≠ -(q ^ k)) (h₂ : ∀ k : ℤ, c * z ≠ -(q ^ k)) :
    qChar q c z ≠ 0 :=
  div_ne_zero (multTheta_ne_zero hq hq₀ hz h₁) (multTheta_ne_zero hq hq₀ (mul_ne_zero hc hz) h₂)

/-- The elliptic ratio `e_c(z) e_d(z) / e_{c d}(z)` is invariant under `z ↦ q z`. -/
theorem qChar_tensorFactor_mul_left {q c d z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : z ≠ 0) :
    qChar q c (q * z) * qChar q d (q * z) / qChar q (c * d) (q * z) =
      qChar q c z * qChar q d z / qChar q (c * d) z := by
  rw [qChar_mul_left hq₀ hc hz, qChar_mul_left hq₀ hd hz,
    qChar_mul_left hq₀ (mul_ne_zero hc hd) hz]
  by_cases hcd : qChar q (c * d) z = 0
  · simp [hcd]
  · field_simp

/-- The elliptic ratio `e_c(z) e_d(z) / e_{c d}(z)` is invariant under `z ↦ q^k z`. -/
theorem qChar_tensorFactor_zpow_mul {q c d z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : z ≠ 0) (k : ℤ) :
    qChar q c (q ^ k * z) * qChar q d (q ^ k * z) / qChar q (c * d) (q ^ k * z) =
      qChar q c z * qChar q d z / qChar q (c * d) z := by
  rw [qChar_zpow_mul hq₀ hc hz k, qChar_zpow_mul hq₀ hd hz k,
    qChar_zpow_mul hq₀ (mul_ne_zero hc hd) hz k, mul_zpow]
  by_cases hcd : qChar q (c * d) z = 0
  · simp [hcd]
  · field_simp

end NormedField

section ComplexChar

/-- For `‖q‖ < 1` and `c ≠ 0`, `z ↦ e_c(z)` is meromorphic on `ℂˣ`. -/
theorem meromorphicOn_qChar {q c : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) :
    MeromorphicOn (qChar q c) {0}ᶜ := by
  intro z hz
  have h1 : MeromorphicAt (multTheta q) z := (analyticOnNhd_multTheta hq z hz).meromorphicAt
  have h2 : MeromorphicAt (fun w : ℂ ↦ multTheta q (c * w)) z :=
    ((analyticOnNhd_multTheta hq (c * z) (mul_ne_zero hc hz)).comp
      (analyticAt_const.mul analyticAt_id)).meromorphicAt
  exact h1.div h2

/-- Away from the zeros of `Θ_q(c z)`, `z ↦ e_c(z)` is analytic on `ℂˣ`. -/
theorem analyticAt_qChar {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) (hz : z ≠ 0)
    (hcz : multTheta q (c * z) ≠ 0) : AnalyticAt ℂ (qChar q c) z :=
  (analyticOnNhd_multTheta hq z hz).div
    ((analyticOnNhd_multTheta hq (c * z) (mul_ne_zero hc hz)).comp
      (analyticAt_const.mul analyticAt_id)) hcz

open Classical in
/-- On `ℂˣ`, the meromorphic order of `e_c` at `z` is `1_{z ∈ -q^ℤ} - 1_{c z ∈ -q^ℤ}`. -/
theorem meromorphicOrderAt_qChar {q c z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hc : c ≠ 0)
    (hz : z ≠ 0) :
    meromorphicOrderAt (qChar q c) z =
      (((if ∃ k : ℤ, z = -(q ^ k) then (1 : ℤ) else 0) -
        (if ∃ k : ℤ, c * z = -(q ^ k) then (1 : ℤ) else 0) : ℤ) : WithTop ℤ) := by
  have h1 : MeromorphicAt (multTheta q) z := (analyticOnNhd_multTheta hq z hz).meromorphicAt
  have h2 : MeromorphicAt (fun w : ℂ ↦ multTheta q (c * w)) z :=
    ((analyticOnNhd_multTheta hq (c * z) (mul_ne_zero hc hz)).comp
      (analyticAt_const.mul analyticAt_id)).meromorphicAt
  have hord2 : meromorphicOrderAt (fun w : ℂ ↦ multTheta q (c * w)) z =
      meromorphicOrderAt (multTheta q) (c * z) := by
    have hcomp := (analyticOnNhd_multTheta hq (c * z)
      (mul_ne_zero hc hz)).meromorphicAt.meromorphicOrderAt_comp
      (g := fun w : ℂ ↦ c * w) (analyticAt_const.mul analyticAt_id)
      (fun hconst ↦ by
        obtain ⟨k, hk⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
        have hd : HasDerivAt (fun w : ℂ ↦ c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
        exact hc (hd.unique ((hasDerivAt_const z k).congr_of_eventuallyEq hk)))
    have hloc : analyticOrderAt (fun w : ℂ ↦ c * w - c * z) z = 1 := by
      have hsub : (fun w : ℂ ↦ c * w - c * z) = fun w : ℂ ↦ c * (w - z) := funext fun _ ↦ by ring
      rw [hsub]
      exact (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ c * (w - z))
        z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by simp) (by simpa [deriv_const_mul, deriv_sub_const] using hc)
    simpa [Function.comp_def, hloc] using hcomp
  have hdef : qChar q c = multTheta q / fun w : ℂ ↦ multTheta q (c * w) := rfl
  rw [hdef, meromorphicOrderAt_div h1 h2, hord2, meromorphicOrderAt_multTheta hq hq₀ hz,
    meromorphicOrderAt_multTheta hq hq₀ (mul_ne_zero hc hz)]
  rfl

/-- For `‖q‖ < 1` and nonzero `c, d`, the tensor ratio `e_c e_d / e_{c d}` is meromorphic on
`ℂˣ`. -/
theorem meromorphicOn_qChar_tensorFactor {q c d : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) (hd : d ≠ 0) :
    MeromorphicOn (fun z : ℂ ↦ qChar q c z * qChar q d z / qChar q (c * d) z) {0}ᶜ :=
  ((meromorphicOn_qChar hq hc).mul (meromorphicOn_qChar hq hd)).div
    (meromorphicOn_qChar hq (mul_ne_zero hc hd))

end ComplexChar

end QChar

/-! ### The q-logarithm `ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)` -/

section QLog

/-- The **q-logarithm** `ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)`, solving `ℓ_q(q z) = ℓ_q(z) + 1`. -/
def qLog (q z : ℂ) : ℂ :=
  -z * deriv (multTheta q) z / multTheta q z

/-- The defining logarithmic-derivative formula `ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)`. -/
theorem qLog_def (q z : ℂ) :
    qLog q z = -z * deriv (multTheta q) z / multTheta q z :=
  (rfl)

/-- Expression of `ℓ_q(z)` in terms of `logDeriv (multTheta q)`. -/
theorem qLog_eq_neg_mul_logDeriv (q z : ℂ) :
    qLog q z = -z * logDeriv (multTheta q) z := by
  rw [qLog_def, logDeriv_apply, mul_div_assoc]

/-- For `‖q‖ < 1`, `ℓ_q` is meromorphic on `ℂˣ`. -/
theorem meromorphicOn_qLog {q : ℂ} (hq : ‖q‖ < 1) :
    MeromorphicOn (qLog q) {0}ᶜ := by
  intro z hz
  have h1 : MeromorphicAt (fun w : ℂ ↦ -w * deriv (multTheta q) w) z :=
    (analyticAt_id.neg.mul (analyticOnNhd_multTheta hq z hz).deriv).meromorphicAt
  exact h1.div (analyticOnNhd_multTheta hq z hz).meromorphicAt

/-- Away from the zeros of `Θ_q`, `ℓ_q` is analytic on `ℂˣ`. -/
theorem analyticAt_qLog {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hθ : multTheta q z ≠ 0) :
    AnalyticAt ℂ (qLog q) z :=
  (analyticAt_id.neg.mul (analyticOnNhd_multTheta hq z hz).deriv).div
    (analyticOnNhd_multTheta hq z hz) hθ

/-- The `q`-difference equation `ℓ_q(q z) = ℓ_q(z) + 1` away from the zeros of `Θ_q`. -/
theorem qLog_mul_left {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : z ≠ 0)
    (hθ : multTheta q z ≠ 0) :
    qLog q (q * z) = qLog q z + 1 := by
  have hlhs : HasDerivAt (fun w : ℂ ↦ multTheta q (q * w))
      (q * deriv (multTheta q) (q * z)) z := by
    have hd : DifferentiableAt ℂ (multTheta q) (q * z) :=
      (analyticOnNhd_multTheta hq (q * z) (mul_ne_zero hq₀ hz)).differentiableAt
    convert hd.hasDerivAt.comp_of_eq z ((hasDerivAt_id z).const_mul q) rfl using 1
    · funext w; rfl
    · ring
  have hrhs : HasDerivAt (fun w : ℂ ↦ w⁻¹ * multTheta q w)
      (-(z ^ 2)⁻¹ * multTheta q z + z⁻¹ * deriv (multTheta q) z) z := by
    have hinv : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz
    convert hinv.mul (analyticOnNhd_multTheta hq z hz).differentiableAt.hasDerivAt using 1
  have heq : (fun w : ℂ ↦ multTheta q (q * w)) =ᶠ[𝓝 z] fun w : ℂ ↦ w⁻¹ * multTheta q w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact multTheta_mul_left hq₀ hw
  have hderiv : q * deriv (multTheta q) (q * z) =
      -(z ^ 2)⁻¹ * multTheta q z + z⁻¹ * deriv (multTheta q) z :=
    hlhs.unique (hrhs.congr_of_eventuallyEq heq)
  rw [qLog_def, qLog_def, multTheta_mul_left hq₀ hz]
  have hmul : -(q * z) * deriv (multTheta q) (q * z) =
      -z * (q * deriv (multTheta q) (q * z)) := by ring
  rw [hmul, hderiv]
  field_simp
  ring

private theorem qLog_div_q_left {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : z ≠ 0)
    (hθ : multTheta q (q⁻¹ * z) ≠ 0) :
    qLog q (q⁻¹ * z) = qLog q z - 1 := by
  have h := qLog_mul_left hq hq₀ (mul_ne_zero (inv_ne_zero hq₀) hz) hθ
  rw [← mul_assoc, mul_inv_cancel₀ hq₀, one_mul] at h
  exact eq_sub_of_add_eq h.symm

/-- Iterated `q`-difference equation `ℓ_q(q^k z) = ℓ_q(z) + k` away from the zeros of `Θ_q`. -/
theorem qLog_zpow_mul {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : z ≠ 0)
    (hθ : multTheta q z ≠ 0) (k : ℤ) :
    qLog q (q ^ k * z) = qLog q z + k := by
  have hθ_zpow (n : ℤ) : multTheta q (q ^ n * z) ≠ 0 := by
    rw [multTheta_zpow_mul hq₀ hz n]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq₀) (zpow_ne_zero _ hz)) hθ
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hsucc : q ^ ((k : ℤ) + 1) * z = q * (q ^ (k : ℤ) * z) := by
      rw [zpow_add₀ hq₀, zpow_one, mul_comm (q ^ (k : ℤ)) q, mul_assoc]
    rw [hsucc, qLog_mul_left hq hq₀ (mul_ne_zero (zpow_ne_zero _ hq₀) hz) (hθ_zpow k), ih]
    push_cast
    ring
  | pred k ih =>
    have hpred : q ^ (-(k : ℤ) - 1) * z = q⁻¹ * (q ^ (-(k : ℤ)) * z) := by
      rw [sub_eq_add_neg, zpow_add₀ hq₀, zpow_neg_one, ← mul_assoc, mul_comm (q ^ (-(k : ℤ))) q⁻¹]
    rw [hpred, qLog_div_q_left hq hq₀ (mul_ne_zero (zpow_ne_zero _ hq₀) hz)
      (hpred ▸ hθ_zpow (-(k : ℤ) - 1)), ih]
    push_cast
    ring

/-- Near any zero `z₀ ∈ ℂˣ` of `Θ_q`, `ℓ_q(z) + z₀ / (z - z₀)` extends analytically across `z₀`.
Thus `ℓ_q` has a simple pole at `z₀` with residue `-z₀`. -/
theorem exists_analyticAt_qLog_add_div {q z₀ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (hzero : multTheta q z₀ = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ (fun z ↦ qLog q z + z₀ / (z - z₀)) =ᶠ[𝓝[≠] z₀] g := by
  have hm : MeromorphicAt (multTheta q) z₀ := (analyticOnNhd_multTheta hq z₀ hz₀).meromorphicAt
  obtain ⟨h, hh, heq⟩ := hm.exists_analyticAt_logDeriv_sub_order_div
  have hord : (meromorphicOrderAt (multTheta q) z₀).untop₀ = 1 := by
    rw [meromorphicOrderAt_multTheta_of_eq_zero hq hq₀ hz₀ hzero]
    rfl
  rw [hord, Int.cast_one] at heq
  refine ⟨fun z ↦ -1 - z * h z, analyticAt_const.sub (analyticAt_id.mul hh), ?_⟩
  filter_upwards [heq, self_mem_nhdsWithin] with z hhz hzne
  have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
  rw [qLog_eq_neg_mul_logDeriv]
  have hlog : logDeriv (multTheta q) z = 1 / (z - z₀) + h z := eq_add_of_sub_eq' hhz
  rw [hlog]
  field_simp
  ring

/-- Near any zero `z₀ ∈ ℂˣ` of `Θ_q`, `(z - z₀) * ℓ_q(z) → -z₀` as `z → z₀`. -/
theorem tendsto_sub_mul_qLog {q z₀ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (hzero : multTheta q z₀ = 0) :
    Tendsto (fun z ↦ (z - z₀) * qLog q z) (𝓝[≠] z₀) (𝓝 (-z₀)) := by
  obtain ⟨g, hg, heq⟩ := exists_analyticAt_qLog_add_div hq hq₀ hz₀ hzero
  have hlim : Tendsto (fun z ↦ (z - z₀) * g z - z₀) (𝓝[≠] z₀) (𝓝 (-z₀)) := by
    have hcont : ContinuousAt (fun z ↦ (z - z₀) * g z - z₀) z₀ :=
      ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt).sub continuousAt_const
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [heq, self_mem_nhdsWithin] with z hgz hzne
  have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
  rw [← hgz, mul_add, mul_div_cancel₀ _ hsub]
  ring

/-- At every zero `z₀ ∈ ℂˣ` of `Θ_q`, `ℓ_q` has meromorphic order `-1` (a simple pole). -/
theorem meromorphicOrderAt_qLog_of_eq_zero {q z₀ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (hzero : multTheta q z₀ = 0) :
    meromorphicOrderAt (qLog q) z₀ = (-1 : ℤ) :=
  (meromorphicOn_qLog hq z₀ hz₀).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    (neg_ne_zero.mpr hz₀) (tendsto_sub_mul_qLog hq hq₀ hz₀ hzero)

end QLog

end TauCeti
