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
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Meromorphic.LogDeriv
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Data.Int.MulPred

/-!
# The multiplicative theta function, q-characters, and q-logarithm

For `‖q‖ < 1` in a complete normed field `𝕜`, the **multiplicative theta function** is the
bilateral Laurent series
`Θ_q(z) = ∑_{m ∈ ℤ} q^{m(m - 1)/2} z^m`.
The series converges absolutely and locally uniformly on `𝕜ˣ` and is holomorphic on `ℂˣ`.
For `z ≠ 0`, Jacobi's triple product gives `Θ_q(z) = qTheta q (-z) ∏_{n ≥ 1} (1 - qⁿ)`,
and the inversion law is `Θ_q(z⁻¹) = z⁻¹ Θ_q(z)`. If also `q ≠ 0`, the identification
`Θ_q(z) = tateTheta q (-z)` gives the shift `Θ_q(q z) = z⁻¹ Θ_q(z)`. As `Θ_q(0) = 1`, the zeros
of `Θ_q` lie in `𝕜ˣ`, where they are the points `-q^ℤ`; at `q = 0` that is the zero `-1` of
`Θ_0(z) = 1 + z`. Over `ℂ` they are simple.

From `Θ_q` one forms, for `c ∈ 𝕜ˣ`, the **q-character**
`e_c(z) = Θ_q(z) / Θ_q(c z)` (`qChar`)
and, over `ℂ`, the **q-logarithm**
`ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)` (`qLog`).
For nonzero `q` and `z`, the shifts are `e_c(q z) = c e_c(z)` and `e_{q c}(z) = c z e_c(z)`,
and the tensor ratios `e_c e_d / e_{c d}` are `q`-invariant for `c, d ∈ 𝕜ˣ`. Over `ℂ`, for
`0 < ‖q‖ < 1`, `e_c` is not meromorphic at `0`.
The pointwise logarithm shift `ℓ_q(q z) = ℓ_q(z) + 1` further requires `Θ_q(z) ≠ 0`.
For `‖q‖ < 1`, `ℓ_q` has a simple pole at each zero of `Θ_q`.

## Main definitions

* `TauCeti.multTheta`: the multiplicative theta series `Θ_q(z)`.
* `TauCeti.qChar`: the `q`-character `e_c(z) = Θ_q(z) / Θ_q(c z)`.
* `TauCeti.qCharEllipticFactor`: the elliptic factor `e_c(z) e_d(z) / e_{c d}(z)`.
* `TauCeti.qLog`: the `q`-logarithm `ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)`.

## Main results

* `TauCeti.hasSumLocallyUniformlyOn_multTheta`, `TauCeti.analyticOnNhd_multTheta`: locally uniform
  convergence on `𝕜ˣ` and holomorphy of `Θ_q` on `ℂˣ`.
* `TauCeti.multTheta_mul_left`, `TauCeti.multTheta_eq_zero_iff`,
  `TauCeti.meromorphicOrderAt_multTheta`: the `q`-difference equation and simple zeros `-q^ℤ`.
* `TauCeti.qChar_mul_left`, `TauCeti.qChar_mul_param_left`, `TauCeti.qCharEllipticFactor_mul_left`:
  the shift, parameter-shift, and `q`-invariance tensor-factor laws for `e_c`.
* `TauCeti.qLog_mul_left`, `TauCeti.qLog_zpow_mul`,
  `TauCeti.meromorphicOrderAt_qLog_of_multTheta_eq_zero`:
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
theorem multTheta_zero_left (z : 𝕜) : multTheta (0 : 𝕜) z = 1 + z := by
  rw [multTheta_def, tsum_eq_sum (s := {0, 1}) fun m hm ↦ ?_]
  · simp [add_comm]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [zero_zpow _ (Int.mul_sub_one_ediv_two_ne_zero hm.1 hm.2)]

/-- At `z = 0` only the `m = 0` term of the series survives, so `Θ_q(0) = 1` for every `q`. -/
@[simp]
theorem multTheta_zero_right (q : 𝕜) : multTheta q 0 = 1 := by
  rw [multTheta_def, tsum_eq_single 0 fun m hm ↦ by simp [zero_zpow _ hm]]
  simp

/-- Every zero of `Θ_q` is nonzero, as `Θ_q(0) = 1`. -/
theorem ne_zero_of_multTheta_eq_zero {q z : 𝕜} (h : multTheta q z = 0) : z ≠ 0 := by
  rintro rfl
  simp at h

/-- For `1 ≤ ‖q‖` the series of `Θ_q(z)` diverges at every `z ≠ 0`, as infinitely many of its
terms have norm at least `1`, so `Θ_q(z) = 0`. -/
theorem multTheta_eq_zero_of_one_le_norm {q z : 𝕜} (hq : 1 ≤ ‖q‖) (hz : z ≠ 0) :
    multTheta q z = 0 := by
  rw [multTheta_def]
  refine tsum_eq_zero_of_not_summable fun hs ↦ ?_
  have hfin := Filter.eventually_cofinite.mp
    (NormedAddGroup.tendsto_nhds_zero.mp hs.tendsto_cofinite_zero 1 one_pos)
  have h1 (k : ℤ) (hk : 1 ≤ ‖z‖ ^ k) : ¬‖q ^ (k * (k - 1) / 2) * z ^ k‖ < 1 := by
    rw [not_lt, norm_mul, norm_zpow, norm_zpow]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_zpow₀ hq (Int.ediv_nonneg (by nlinarith [Int.le_self_sq k]) zero_le_two)) hk
  rcases le_or_gt 1 ‖z‖ with hz1 | hz1
  · exact Set.Ici_infinite (0 : ℤ) (hfin.subset fun k hk ↦ h1 k (one_le_zpow₀ hz1 hk))
  · exact Set.Iic_infinite (0 : ℤ) (hfin.subset fun k hk ↦
      h1 k (one_le_zpow_of_nonpos₀ (norm_pos_iff.mpr hz) hz1.le hk))

private lemma multTheta_term_eq (q z : 𝕜) (m : ℤ) :
    (-1 : 𝕜) ^ m * q ^ (m * (m - 1) / 2) * (-z) ^ m = q ^ (m * (m - 1) / 2) * z ^ m := by
  rw [mul_right_comm, ← mul_zpow, neg_one_mul, neg_neg, mul_comm]

/-- For nonzero `q` and `z`, `multTheta q z` agrees with the Tate theta series at `-z`. -/
theorem multTheta_eq_tateTheta_neg {q z : 𝕜} (hq₀ : q ≠ 0) (hz : z ≠ 0) :
    multTheta q z = tateTheta (Units.mk0 q hq₀) (Units.mk0 (-z) (neg_ne_zero.mpr hz)) := by
  rw [multTheta_def, tateTheta_def]
  refine tsum_congr fun m ↦ ?_
  rw [Units.val_mk0, Units.val_mk0, multTheta_term_eq]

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
      rw [Units.val_mk0, Units.val_mk0, multTheta_term_eq]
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
      fun k : ℤ ↦ q ^ (k * (k - 1) / 2) * z ^ k :=
    funext fun k ↦ multTheta_term_eq q z k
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
  have hsign : (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ (-k) := by
    rw [zpow_neg, ← inv_zpow, inv_neg_one]
  rw [hsign, mul_right_comm ((-1 : 𝕜) ^ (-k)), ← mul_zpow, neg_one_mul, neg_neg,
    mul_comm (z ^ (-k))]

/-- The `q`-difference equation `Θ_q(q z) = z⁻¹ Θ_q(z)` for nonzero `q` and `z`. -/
theorem multTheta_mul_left {q z : 𝕜} (hq₀ : q ≠ 0) (hz : z ≠ 0) :
    multTheta q (q * z) = z⁻¹ * multTheta q z := by
  simpa using multTheta_zpow_mul hq₀ hz 1

/-- Transformation law of `z ↦ Θ_q(z / c)` under shifting the parameter `c ↦ q^k c`:
`Θ_q(z / (q^k c)) = q^{-k(k + 1)/2} (z / c)^k Θ_q(z / c)`. -/
theorem multTheta_div_zpow_mul {q c z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    multTheta q (z / (q ^ k * c)) =
      q ^ (-(k * (k + 1) / 2)) * (z / c) ^ k * multTheta q (z / c) := by
  have hdiv : z / (q ^ k * c) = q ^ (-k) * (z / c) := by
    rw [zpow_neg]
    field_simp [hc, zpow_ne_zero k hq₀]
  have hexp : (-k) * (-k - 1) = k * (k + 1) := by ring
  rw [hdiv, multTheta_zpow_mul hq₀ (div_ne_zero hz hc) (-k), neg_neg, hexp]

/-- Inversion law: `Θ_q(z⁻¹) = z⁻¹ Θ_q(z)` for `z ≠ 0`. -/
theorem multTheta_inv {q z : 𝕜} (hz : z ≠ 0) :
    multTheta q z⁻¹ = z⁻¹ * multTheta q z := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · rw [multTheta_zero_left, multTheta_zero_left]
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

/-- For `‖q‖ < 1` and `z ≠ 0` in a complete normed field, `Θ_q(z) = 0` if and only if
`z = -q^k` for some integer `k`. At `q = 0` this is the zero `-1 = -(0 ^ 0)` of
`Θ_0(z) = 1 + z`. -/
theorem multTheta_eq_zero_iff [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    multTheta q z = 0 ↔ ∃ k : ℤ, z = -(q ^ k) := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · rw [multTheta_zero_left]
    refine ⟨fun h ↦ ⟨0, by rw [zpow_zero]; linear_combination h⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk₀
    · simp [hk]
    · simp [hk, zero_zpow _ hk₀] at hz
  rw [multTheta_eq_qTheta_mul_tprod hq hz, mul_eq_zero,
    or_iff_left (tprod_one_sub_pow_ne_zero hq), qTheta_eq_zero_iff hq hq₀]
  exact exists_congr fun k ↦ neg_eq_iff_eq_neg

/-- For `‖q‖ < 1` and `z ∉ -q^ℤ`, `Θ_q(z) ≠ 0`. -/
theorem multTheta_ne_zero [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1)
    (h : ∀ k : ℤ, z ≠ -(q ^ k)) : multTheta q z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact fun h0 ↦ absurd ((multTheta_eq_zero_iff hq hz).mp h0) (not_exists.mpr h)

/-- For `‖q‖ < 1` in a complete normed field of characteristic not `2`, `Θ_q(1) ≠ 0`. -/
theorem multTheta_one_ne_zero [CompleteSpace 𝕜] [NeZero (2 : 𝕜)] {q : 𝕜} (hq : ‖q‖ < 1) :
    multTheta q 1 ≠ 0 := by
  refine multTheta_ne_zero hq fun k hk ↦ ?_
  have hnorm : ‖q‖ ^ k = 1 := by
    rw [← norm_zpow, ← norm_neg, ← hk, norm_one]
  obtain rfl := (zpow_eq_one_iff_right₀ (norm_nonneg q) hq.ne).mp hnorm
  rw [zpow_zero] at hk
  exact NeZero.ne (2 : 𝕜) (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hk])

/-- For `‖q‖ < 1` and `z ≠ 0` in a complete normed field, `Θ_q` is nonzero on a punctured
neighbourhood of `z`. -/
theorem eventually_multTheta_ne_zero [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z, multTheta q w ≠ 0 := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · have hmem : ({(-1 : 𝕜)}ᶜ : Set 𝕜) ∈ 𝓝[≠] z := by
      rcases eq_or_ne z (-1) with rfl | hz1
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz1)
    filter_upwards [hmem] with w hw
    rw [multTheta_zero_left]
    exact fun h ↦ hw (eq_neg_of_add_eq_zero_right h)
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq₀
  let s : ℝ := Real.sqrt ‖q‖
  have hs0 : 0 < s := Real.sqrt_pos.mpr hqpos
  have hsq : s ^ 2 = ‖q‖ := Real.sq_sqrt hqpos.le
  have hs1 : s < 1 := by nlinarith
  let U : Set 𝕜 := norm ⁻¹' Ioo (s * ‖z‖) (s⁻¹ * ‖z‖)
  have hU : U ∈ 𝓝 z := (isOpen_Ioo.preimage continuous_norm).mem_nhds
    ⟨mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) hs1,
      lt_mul_of_one_lt_left (norm_pos_iff.mpr hz) ((one_lt_inv₀ hs0).mpr hs1)⟩
  have hsub : (U ∩ {w | multTheta q w = 0}).Subsingleton := by
    rintro w₁ ⟨hw₁U, hw₁⟩ w₂ ⟨hw₂U, hw₂⟩
    obtain ⟨k₁, rfl⟩ := (multTheta_eq_zero_iff hq (ne_zero_of_multTheta_eq_zero hw₁)).mp hw₁
    obtain ⟨k₂, rfl⟩ := (multTheta_eq_zero_iff hq (ne_zero_of_multTheta_eq_zero hw₂)).mp hw₂
    have hle : ∀ a b : ℤ, s * ‖z‖ < ‖-(q ^ a)‖ → ‖-(q ^ b)‖ < s⁻¹ * ‖z‖ → a ≤ b := by
      intro a b ha hb
      rw [norm_neg, norm_zpow] at ha hb
      have hdiv : ‖q‖ ^ (b - a) < ‖q‖ ^ (-1 : ℤ) := by
        rw [zpow_sub₀ hqpos.ne', zpow_neg_one, div_lt_iff₀ (zpow_pos hqpos a)]
        calc ‖q‖ ^ b < s⁻¹ * ‖z‖ := hb
          _ = ‖q‖⁻¹ * (s * ‖z‖) := by rw [← hsq]; field_simp
          _ < ‖q‖⁻¹ * ‖q‖ ^ a := mul_lt_mul_of_pos_left ha (inv_pos.mpr hqpos)
      have hab : (-1 : ℤ) < b - a := (zpow_right_strictAnti₀ hqpos hq).lt_iff_gt.mp hdiv
      omega
    rw [le_antisymm (hle k₂ k₁ hw₂U.1 hw₁U.2) (hle k₁ k₂ hw₁U.1 hw₂U.2)]
  by_cases hne : ((U ∩ {w | multTheta q w = 0}) \ {z}).Nonempty
  · obtain ⟨w₀, hw₀, hw₀z⟩ := hne
    filter_upwards
      [nhdsWithin_le_nhds (inter_mem hU (isOpen_compl_singleton.mem_nhds (Ne.symm hw₀z)))]
      with w ⟨hwU, hww₀⟩ hw0
    exact hww₀ (hsub ⟨hwU, hw0⟩ hw₀)
  · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with w hwU hwz hw0
    exact hne ⟨w, ⟨hwU, hw0⟩, hwz⟩

/-- The multiplicative theta series converges uniformly on any set on which norms lie between
two positive real radii. -/
theorem hasSumUniformlyOn_multTheta [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {K : Set 𝕜}
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hK : ∀ z ∈ K, r ≤ ‖z‖ ∧ ‖z‖ ≤ R) :
    HasSumUniformlyOn (fun (m : ℤ) (z : 𝕜) ↦ q ^ (m * (m - 1) / 2) * z ^ m)
      (multTheta q) K := by
  -- The real series at the two radii give a majorant even if neither radius is a norm in 𝕜.
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  refine HasSumUniformlyOn.of_norm_le_summable
    ((summable_norm_multTheta hq' hr.ne').add (summable_norm_multTheta hq' hR.ne')) ?_
  intro m z hz
  obtain ⟨hlower, hupper⟩ := hK z hz
  have hpow := norm_zpow_le_max_of_norm_le (z := ‖z‖) (z₁ := R) hr.ne'
    (by simpa only [Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (norm_nonneg z)] using hlower)
    (by simpa only [Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (norm_nonneg z)] using hupper) m
  simp only [norm_mul, norm_zpow, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (norm_nonneg q), Real.norm_of_nonneg (norm_nonneg z)] at hpow ⊢
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (hpow.trans (max_le_add_of_nonneg (zpow_nonneg hr.le _) (zpow_nonneg hR.le _)))
    (zpow_nonneg (norm_nonneg q) _)

/-- The multiplicative theta series converges locally uniformly on `𝕜ˣ`. -/
theorem hasSumLocallyUniformlyOn_multTheta [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    HasSumLocallyUniformlyOn (fun (m : ℤ) (z : 𝕜) ↦ q ^ (m * (m - 1) / 2) * z ^ m)
      (multTheta q) {0}ᶜ := by
  refine hasSumLocallyUniformlyOn_of_of_forall_exists_nhds fun z hz ↦ ?_
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hz)
  refine ⟨norm ⁻¹' Ioo (‖z‖ / 2) (‖z‖ + 1), nhdsWithin_le_nhds ?_,
    hasSumUniformlyOn_multTheta hq (by positivity) (by positivity) (fun w hw ↦ ⟨hw.1.le, hw.2.le⟩)⟩
  exact (isOpen_Ioo.preimage continuous_norm).mem_nhds
    ⟨half_lt_self hz', lt_add_of_pos_right _ zero_lt_one⟩

end NormedField

/-- The derivative of the transformation law for `Θ_q` under `z ↦ q^k z`. -/
theorem deriv_multTheta_zpow_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q z : 𝕜}
    (hq₀ : q ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    q ^ k * deriv (multTheta q) (q ^ k * z) =
      deriv (fun w ↦ q ^ (-(k * (k - 1) / 2)) * w ^ (-k) * multTheta q w) z := by
  have heq : (fun w ↦ multTheta q (q ^ k * w)) =ᶠ[𝓝 z]
      fun w ↦ q ^ (-(k * (k - 1) / 2)) * w ^ (-k) * multTheta q w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hz)] with w hw
    exact multTheta_zpow_mul hq₀ hw k
  simpa only [deriv_comp_mul_left, smul_eq_mul] using heq.deriv_eq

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

/-- For `‖q‖ < 1` and nonzero `c` and `z`, `w ↦ Θ_q(c * w)` is complex analytic at `z`. -/
theorem analyticAt_multTheta_const_mul {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0)
    (hz : z ≠ 0) : AnalyticAt ℂ (fun w : ℂ ↦ multTheta q (c * w)) z :=
  (analyticOnNhd_multTheta hq (c * z) (mul_ne_zero hc hz)).comp
    (analyticAt_const.mul analyticAt_id)

/-- For `‖q‖ < 1` and nonzero `c` and `z`, `w ↦ Θ_q(w / c)` is complex analytic at `z`. -/
theorem analyticAt_multTheta_div {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ multTheta q (w / c)) z := by
  simpa only [div_eq_inv_mul] using analyticAt_multTheta_const_mul hq (inv_ne_zero hc) hz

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

/-- For `‖q‖ < 1`, every zero of `Θ_q` has nonzero derivative. At `q = 0` it is the zero `-1` of
`Θ_0(z) = 1 + z`. -/
theorem deriv_multTheta_ne_zero_of_eq_zero {q z : ℂ} (hq : ‖q‖ < 1)
    (hzero : multTheta q z = 0) : deriv (multTheta q) z ≠ 0 := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp [show multTheta (0 : ℂ) = fun w ↦ 1 + w from funext multTheta_zero_left]
  obtain ⟨k, rfl⟩ := (multTheta_eq_zero_iff hq (ne_zero_of_multTheta_eq_zero hzero)).mp hzero
  let c : ℂ := q ^ (-(k * (k - 1) / 2))
  have hrhs : HasDerivAt (fun w : ℂ ↦ c * w ^ (-k) * multTheta q w)
      (c * (-1 : ℂ) ^ (-k) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3) (-1) := by
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ c * w ^ (-k)) (-1) := by
      fun_prop (disch := norm_num)
    simpa [multTheta_neg_one] using hpow.hasDerivAt.fun_mul (hasDerivAt_multTheta_neg_one hq)
  have hderiv : q ^ k * deriv (multTheta q) (-(q ^ k)) =
      c * (-1 : ℂ) ^ (-k) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 := by
    simpa only [mul_neg_one] using (deriv_multTheta_zpow_mul hq₀ (by norm_num) k).trans hrhs.deriv
  have hprod : q ^ k * deriv (multTheta q) (-(q ^ k)) ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq₀) (zpow_ne_zero _ (by norm_num)))
      (pow_ne_zero 3 (tprod_one_sub_pow_ne_zero hq))
  exact right_ne_zero_of_mul hprod

/-- At every zero `z` of `Θ_q`, the meromorphic order of `Θ_q` is `1`. -/
theorem meromorphicOrderAt_multTheta_of_eq_zero {q z : ℂ} (hq : ‖q‖ < 1)
    (hzero : multTheta q z = 0) : meromorphicOrderAt (multTheta q) z = (1 : ℤ) := by
  have ha : AnalyticAt ℂ (multTheta q) z :=
    analyticOnNhd_multTheta hq z (ne_zero_of_multTheta_eq_zero hzero)
  rw [ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero
      (deriv_multTheta_ne_zero_of_eq_zero hq hzero)]
  simp

open Classical in
/-- On `ℂˣ`, the meromorphic order of `Θ_q` at `z` is `1` when `z ∈ -q^ℤ` and `0` otherwise. At
`q = 0` this is the simple zero `-1 = -(0 ^ 0)` of `Θ_0(z) = 1 + z`. -/
theorem meromorphicOrderAt_multTheta {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    meromorphicOrderAt (multTheta q) z = if ∃ k : ℤ, z = -(q ^ k) then (1 : ℤ) else 0 := by
  split_ifs with h
  · exact meromorphicOrderAt_multTheta_of_eq_zero hq ((multTheta_eq_zero_iff hq hz).mpr h)
  have ha : AnalyticAt ℂ (multTheta q) z := analyticOnNhd_multTheta hq z hz
  rw [ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_zero.mpr (multTheta_ne_zero hq (not_exists.mp h))]
  simp

open Classical in
/-- On `ℂˣ`, for `c ≠ 0`, the meromorphic order of `w ↦ Θ_q(c * w)` at `z` is `1` when
`c * z ∈ -q^ℤ` and `0` otherwise. -/
theorem meromorphicOrderAt_multTheta_const_mul {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0)
    (hz : z ≠ 0) :
    meromorphicOrderAt (fun w : ℂ ↦ multTheta q (c * w)) z =
      if ∃ k : ℤ, c * z = -(q ^ k) then (1 : ℤ) else 0 := by
  have hcomp : meromorphicOrderAt (fun w : ℂ ↦ multTheta q (c * w)) z =
      meromorphicOrderAt (multTheta q) (c * z) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (f := multTheta q) (g := (c * ·))
      (by fun_prop) (by simpa [deriv_comp_mul_left] using hc)
  rw [hcomp, meromorphicOrderAt_multTheta hq (mul_ne_zero hc hz)]

open Classical in
/-- On `ℂˣ`, for `c ≠ 0`, the meromorphic order of `w ↦ Θ_q(w / c)` at `z` is `1` when
`z / c ∈ -q^ℤ` and `0` otherwise. -/
theorem meromorphicOrderAt_multTheta_div {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) (hz : z ≠ 0) :
    meromorphicOrderAt (fun w : ℂ ↦ multTheta q (w / c)) z =
      if ∃ k : ℤ, z / c = -(q ^ k) then (1 : ℤ) else 0 := by
  simpa only [div_eq_inv_mul] using meromorphicOrderAt_multTheta_const_mul hq (inv_ne_zero hc) hz

open Classical in
/-- On `ℂˣ`, for `c ≠ 0` and `n : ℕ`, the meromorphic order of `w ↦ Θ_q(w / c) ^ n` at `z` is
`n` when `z / c ∈ -q^ℤ` and `0` otherwise. -/
theorem meromorphicOrderAt_multTheta_div_pow {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0)
    (hz : z ≠ 0) (n : ℕ) :
    meromorphicOrderAt (fun w : ℂ ↦ multTheta q (w / c) ^ n) z =
      if ∃ k : ℤ, z / c = -(q ^ k) then (n : ℤ) else 0 := by
  have hpow : (fun w : ℂ ↦ multTheta q (w / c) ^ n) = (fun w : ℂ ↦ multTheta q (w / c)) ^ n :=
    funext fun _ ↦ (Pi.pow_apply ..).symm
  rw [hpow, meromorphicOrderAt_pow (analyticAt_multTheta_div hq hc hz).meromorphicAt,
    meromorphicOrderAt_multTheta_div hq hc hz]
  split_ifs <;> simp

end ComplexTheta

/-! ### The q-character `e_c(z) = Θ_q(z) / Θ_q(c z)` -/

section QChar

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The **q-character** `e_c(z) = Θ_q(z) / Θ_q(c z)`, solving the rank-one constant system
`e_c(q z) = c e_c(z)` for nonzero `q`, `c`, and `z`. -/
def qChar (q c z : 𝕜) : 𝕜 :=
  multTheta q z / multTheta q (c * z)

/-- The defining formula `e_c(z) = Θ_q(z) / Θ_q(c z)` for the `q`-character. -/
theorem qChar_def (q c z : 𝕜) :
    qChar q c z = multTheta q z / multTheta q (c * z) :=
  (rfl)

/-- Iterated shift equation: `e_c(q^k z) = c^k e_c(z)` for nonzero `q`, `c`, and `z`. -/
theorem qChar_zpow_mul {q c z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    qChar q c (q ^ k * z) = c ^ k * qChar q c z := by
  rw [qChar_def, qChar_def, multTheta_zpow_mul hq₀ hz k, mul_left_comm c (q ^ k) z,
    multTheta_zpow_mul hq₀ (mul_ne_zero hc hz) k, mul_zpow]
  field_simp
  rw [mul_assoc (multTheta q z), ← zpow_add₀ hc, neg_add_cancel, zpow_zero, mul_one]

/-- Shift equation: `e_c(q z) = c e_c(z)` for nonzero `q`, `c`, and `z`. -/
theorem qChar_mul_left {q c z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) :
    qChar q c (q * z) = c * qChar q c z := by
  simpa using qChar_zpow_mul hq₀ hc hz 1

/-- Parameter-shift equation: `e_{q c}(z) = c z e_c(z)` for nonzero `q`, `c`, and `z`. -/
theorem qChar_mul_param_left {q c z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) :
    qChar q (q * c) z = c * z * qChar q c z := by
  rw [qChar_def, qChar_def, mul_assoc q c z, multTheta_mul_left hq₀ (mul_ne_zero hc hz)]
  by_cases h : multTheta q (c * z) = 0
  · simp [h]
  · field_simp

/-- At `c = 1`, `e_1(z) = 1` wherever `Θ_q(z) ≠ 0`. -/
@[simp]
theorem qChar_one {q z : 𝕜} (hθ : multTheta q z ≠ 0) :
    qChar q 1 z = 1 := by
  rw [qChar_def, one_mul, div_self hθ]

/-- If neither `z` nor `c z` lies in `-q^ℤ`, then the `q`-character `e_c(z)` is nonzero. -/
theorem qChar_ne_zero [CompleteSpace 𝕜] {q c z : 𝕜} (hq : ‖q‖ < 1)
    (h₁ : ∀ k : ℤ, z ≠ -(q ^ k)) (h₂ : ∀ k : ℤ, c * z ≠ -(q ^ k)) : qChar q c z ≠ 0 :=
  div_ne_zero (multTheta_ne_zero hq h₁) (multTheta_ne_zero hq h₂)

/-- The elliptic factor `e_c(z) e_d(z) / e_{c d}(z)` comparing the tensor product of two
`q`-characters with the `q`-character of the product parameter. -/
def qCharEllipticFactor (q c d z : 𝕜) : 𝕜 :=
  qChar q c z * qChar q d z / qChar q (c * d) z

/-- The defining formula for the elliptic factor of two `q`-characters. -/
theorem qCharEllipticFactor_def (q c d z : 𝕜) :
    qCharEllipticFactor q c d z = qChar q c z * qChar q d z / qChar q (c * d) z :=
  (rfl)

/-- The elliptic factor `e_c(z) e_d(z) / e_{c d}(z)` is invariant under `z ↦ q^k z`. -/
theorem qCharEllipticFactor_zpow_mul {q c d z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : z ≠ 0) (k : ℤ) :
    qCharEllipticFactor q c d (q ^ k * z) = qCharEllipticFactor q c d z := by
  rw [qCharEllipticFactor_def, qCharEllipticFactor_def,
    qChar_zpow_mul hq₀ hc hz k, qChar_zpow_mul hq₀ hd hz k,
    qChar_zpow_mul hq₀ (mul_ne_zero hc hd) hz k, mul_zpow]
  by_cases hcd : qChar q (c * d) z = 0
  · simp [hcd]
  · field_simp

/-- The elliptic factor `e_c(z) e_d(z) / e_{c d}(z)` is invariant under `z ↦ q z`. -/
theorem qCharEllipticFactor_mul_left {q c d z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : z ≠ 0) :
    qCharEllipticFactor q c d (q * z) = qCharEllipticFactor q c d z := by
  simpa using qCharEllipticFactor_zpow_mul hq₀ hc hd hz 1

end NormedField

section ComplexChar

/-- For `‖q‖ < 1` and `c ≠ 0`, `z ↦ e_c(z)` is meromorphic on `ℂˣ`. -/
theorem meromorphicOn_qChar {q c : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) :
    MeromorphicOn (qChar q c) {0}ᶜ := by
  intro z hz
  have h1 : MeromorphicAt (multTheta q) z := (analyticOnNhd_multTheta hq z hz).meromorphicAt
  have h2 : MeromorphicAt (fun w : ℂ ↦ multTheta q (c * w)) z :=
    (analyticAt_multTheta_const_mul hq hc hz).meromorphicAt
  exact h1.div h2

/-- Away from the zeros of `Θ_q(c z)`, `z ↦ e_c(z)` is analytic on `ℂˣ`. -/
theorem analyticAt_qChar {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) (hz : z ≠ 0)
    (hcz : multTheta q (c * z) ≠ 0) : AnalyticAt ℂ (qChar q c) z :=
  (analyticOnNhd_multTheta hq z hz).div (analyticAt_multTheta_const_mul hq hc hz) hcz

open Classical in
/-- The case `z ≠ 0` of `TauCeti.meromorphicOrderAt_qChar`: the order of `e_c` at `z` is that of
`Θ_q` at `z` minus that of `Θ_q` at `c z`. -/
private theorem meromorphicOrderAt_qChar_of_ne_zero {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0)
    (hz : z ≠ 0) :
    meromorphicOrderAt (qChar q c) z =
      (((if ∃ k : ℤ, z = -(q ^ k) then (1 : ℤ) else 0) -
        (if ∃ k : ℤ, c * z = -(q ^ k) then (1 : ℤ) else 0) : ℤ) : WithTop ℤ) := by
  rw [show qChar q c = multTheta q / fun w : ℂ ↦ multTheta q (c * w) from
      funext fun w ↦ by rw [qChar_def, Pi.div_apply],
    meromorphicOrderAt_div (analyticOnNhd_multTheta hq z hz).meromorphicAt
      (analyticAt_multTheta_const_mul hq hc hz).meromorphicAt,
    meromorphicOrderAt_multTheta hq hz, meromorphicOrderAt_multTheta_const_mul hq hc hz]
  split_ifs <;> simp

/-- For `0 < ‖q‖ < 1`, `e_c` is not meromorphic at `0`. It vanishes at the points `-q^n → 0`. But
`e_c(q^n w)` vanishes exactly when `e_c(w)` does, and the order of `e_c` at `1` is finite, so it
does not vanish on a punctured neighbourhood of `0`. At `c = 0` this is about `e_0 = Θ_q`. -/
theorem not_meromorphicAt_qChar_zero {q c : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ¬MeromorphicAt (qChar q c) 0 := by
  have hΘ (n : ℕ) (z : ℂ) : multTheta q (q ^ n * z) = 0 ↔ multTheta q z = 0 := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    rw [← zpow_natCast, multTheta_zpow_mul hq₀ hz, mul_eq_zero,
      or_iff_right (mul_ne_zero (zpow_ne_zero _ hq₀) (zpow_ne_zero _ hz))]
  have hshift (n : ℕ) (z : ℂ) : qChar q c (q ^ n * z) = 0 ↔ qChar q c z = 0 := by
    rw [qChar_def, qChar_def, div_eq_zero_iff, div_eq_zero_iff, mul_left_comm, hΘ, hΘ]
  have hlim (w : ℂ) (hw : w ≠ 0) : Tendsto (fun n : ℕ ↦ q ^ n * w) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const w,
      .of_forall fun n ↦ mul_ne_zero (pow_ne_zero n hq₀) hw⟩
  intro hf
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h | h
  · -- `e_c` would vanish on `ℂˣ`, while its order at `1` is finite
    have h1 : meromorphicOrderAt (qChar q c) 1 ≠ ⊤ := by
      rcases eq_or_ne c 0 with rfl | hc
      · rw [show qChar q 0 = multTheta q from funext fun w ↦ by simp [qChar_def],
          meromorphicOrderAt_multTheta hq one_ne_zero]
        split_ifs <;> simp
      rw [meromorphicOrderAt_qChar_of_ne_zero hq hc one_ne_zero]
      exact WithTop.coe_ne_top
    refine h1 (meromorphicOrderAt_eq_top_iff.mpr ?_)
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_compl_singleton.mem_nhds (by norm_num : (1 : ℂ) ≠ 0))] with w (hw : w ≠ 0)
    obtain ⟨n, hn⟩ := ((hlim w hw).eventually h).exists
    exact (hshift n w).mp hn
  obtain ⟨n, hn⟩ := ((hlim (-1) (by norm_num)).eventually h).exists
  exact hn ((hshift n (-1)).mpr (by simp [qChar_def]))

open Classical in
/-- The meromorphic order of `e_c` at `z` is `1_{z ∈ -q^ℤ} - 1_{c z ∈ -q^ℤ}`. At `z = 0` the two
indicators agree and the order is `0`: for `q = 0`, `e_c(w) = (1 + w) / (1 + c w)` is `1` there,
and otherwise `e_c` is not meromorphic at `0` (`TauCeti.not_meromorphicAt_qChar_zero`). -/
theorem meromorphicOrderAt_qChar {q c z : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) :
    meromorphicOrderAt (qChar q c) z =
      (((if ∃ k : ℤ, z = -(q ^ k) then (1 : ℤ) else 0) -
        (if ∃ k : ℤ, c * z = -(q ^ k) then (1 : ℤ) else 0) : ℤ) : WithTop ℤ) := by
  rcases ne_or_eq z 0 with hz | rfl
  · exact meromorphicOrderAt_qChar_of_ne_zero hq hc hz
  rw [mul_zero, sub_self, WithTop.coe_zero]
  rcases ne_or_eq q 0 with hq₀ | rfl
  · exact meromorphicOrderAt_of_not_meromorphicAt (not_meromorphicAt_qChar_zero hq hq₀)
  have ha : AnalyticAt ℂ (qChar 0 c) 0 := by
    rw [show qChar (0 : ℂ) c = fun w ↦ (1 + w) / (1 + c * w) from
      funext fun w ↦ by simp [qChar_def]]
    fun_prop (disch := simp)
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (by simp [qChar_def])]
  simp

/-- For `‖q‖ < 1` and nonzero `c, d`, the elliptic factor `e_c e_d / e_{c d}` is meromorphic on
`ℂˣ`. -/
theorem meromorphicOn_qCharEllipticFactor {q c d : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) (hd : d ≠ 0) :
    MeromorphicOn (qCharEllipticFactor q c d) {0}ᶜ := by
  rw [funext (qCharEllipticFactor_def q c d)]
  exact ((meromorphicOn_qChar hq hc).mul (meromorphicOn_qChar hq hd)).div
    (meromorphicOn_qChar hq (mul_ne_zero hc hd))

end ComplexChar

end QChar

/-! ### The q-logarithm `ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)` -/

section QLog

/-- The **q-logarithm** `ℓ_q(z) = -z Θ'_q(z) / Θ_q(z)`. For `0 < ‖q‖ < 1` and `z ≠ 0`,
the pointwise shift `ℓ_q(q z) = ℓ_q(z) + 1` holds wherever `Θ_q(z) ≠ 0`. -/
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
  have hrhs : HasDerivAt (fun w : ℂ ↦ w⁻¹ * multTheta q w)
      (-(z ^ 2)⁻¹ * multTheta q z + z⁻¹ * deriv (multTheta q) z) z :=
    (hasDerivAt_inv hz).fun_mul (analyticOnNhd_multTheta hq z hz).differentiableAt.hasDerivAt
  have hderiv : q * deriv (multTheta q) (q * z) =
      -(z ^ 2)⁻¹ * multTheta q z + z⁻¹ * deriv (multTheta q) z := by
    have h := deriv_multTheta_zpow_mul hq₀ hz 1
    norm_num at h
    exact h.trans hrhs.deriv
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
      (by rw [← hpred]; exact hθ_zpow (-(k : ℤ) - 1)), ih]
    push_cast
    ring

/-- Near any zero `z₀` of `Θ_q`, `ℓ_q(z) + z₀ / (z - z₀)` extends analytically across `z₀`.
Thus `ℓ_q` has a simple pole at `z₀` with residue `-z₀`. -/
theorem exists_analyticAt_qLog_add_div {q z₀ : ℂ} (hq : ‖q‖ < 1) (hzero : multTheta q z₀ = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ (fun z ↦ qLog q z + z₀ / (z - z₀)) =ᶠ[𝓝[≠] z₀] g := by
  have hm : MeromorphicAt (multTheta q) z₀ :=
    (analyticOnNhd_multTheta hq z₀ (ne_zero_of_multTheta_eq_zero hzero)).meromorphicAt
  obtain ⟨h, hh, heq⟩ := hm.exists_analyticAt_logDeriv_sub_order_div
  have hord : (meromorphicOrderAt (multTheta q) z₀).untop₀ = 1 := by
    rw [meromorphicOrderAt_multTheta_of_eq_zero hq hzero, WithTop.untop₀_coe]
  rw [hord, Int.cast_one] at heq
  refine ⟨fun z ↦ -1 - z * h z, analyticAt_const.sub (analyticAt_id.mul hh), ?_⟩
  filter_upwards [heq, self_mem_nhdsWithin] with z hhz hzne
  have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
  rw [qLog_eq_neg_mul_logDeriv]
  have hlog : logDeriv (multTheta q) z = 1 / (z - z₀) + h z := eq_add_of_sub_eq' hhz
  rw [hlog]
  field_simp
  ring

/-- Near any zero `z₀` of `Θ_q`, `(z - z₀) * ℓ_q(z) → -z₀` as `z → z₀`. -/
theorem tendsto_sub_mul_qLog {q z₀ : ℂ} (hq : ‖q‖ < 1) (hzero : multTheta q z₀ = 0) :
    Tendsto (fun z ↦ (z - z₀) * qLog q z) (𝓝[≠] z₀) (𝓝 (-z₀)) := by
  have hm := (analyticOnNhd_multTheta hq z₀ (ne_zero_of_multTheta_eq_zero hzero)).meromorphicAt
  have h := Contour.tendsto_sub_mul_nhds_residue hm.logDeriv
    (Contour.neg_one_le_meromorphicOrderAt_logDeriv hm)
  rw [Contour.residue_logDeriv_eq_meromorphicOrderAt hm
    (meromorphicOrderAt_multTheta_of_eq_zero hq hzero), Int.cast_one] at h
  have hneg : Tendsto (fun z : ℂ ↦ -z) (𝓝[≠] z₀) (𝓝 (-z₀)) :=
    (continuous_neg.tendsto z₀).mono_left nhdsWithin_le_nhds
  simpa only [qLog_eq_neg_mul_logDeriv, mul_left_comm, mul_one] using hneg.mul h

/-- At every zero `z₀` of `Θ_q`, `ℓ_q` has meromorphic order `-1` (a simple pole). -/
theorem meromorphicOrderAt_qLog_of_multTheta_eq_zero {q z₀ : ℂ} (hq : ‖q‖ < 1)
    (hzero : multTheta q z₀ = 0) : meromorphicOrderAt (qLog q) z₀ = (-1 : ℤ) := by
  have hz₀ := ne_zero_of_multTheta_eq_zero hzero
  exact (meromorphicOn_qLog hq z₀ hz₀).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    (neg_ne_zero.mpr hz₀) (tendsto_sub_mul_qLog hq hzero)

end QLog

end TauCeti
