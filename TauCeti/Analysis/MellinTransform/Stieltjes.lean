/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Continued
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.HalfLineRational
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Expansion of Stieltjes transforms (DLMF 2.6.27–2.6.30)

Let `f` be locally integrable on `[0, ∞)` with an expansion at `+∞`
`f(t) = ∑_{k<n} a_k t^{-k-α} + f_n(t)`, `f_n(t) = O(t^{-n-α})`, where `0 < α < 1`. Its Stieltjes
transform `∫₀^∞ f(t) / (t + z) dt` then has, for every `z` in the slit plane, the exact expansion
(DLMF 2.6.27)

`∫₀^∞ f(t) / (t + z) dt = π / sin (π α) ∑_{k<n} (-1)^k a_k z^{-k-α}
  + ∑_{s<n} (-1)^s 𝓜f(s + 1) z^{-s-1} + R_n(z)`,

`R_n(z) = (-1)ⁿ z⁻ⁿ ∫₀^∞ tⁿ f_n(t) / (t + z) dt` (DLMF 2.6.30), where
`𝓜f = mellinContAtTop f a (k ↦ k + α) n` is the Mellin transform of `f` continued through the
first `n` terms of the expansion (DLMF 2.5.28). In DLMF's notation `(s - 1)! c_s = (-1)^s 𝓜f(s)`,
so the second sum is `-∑_{s=1}^n (s - 1)! c_s z^{-s}`. The remainder is `O(‖z‖^{-n-α})` as
`z → ∞` in every closed sector `|arg z| ≤ π - δ`, `δ > 0`, so the identity is the asymptotic
expansion of the Stieltjes transform. The second sum is the part that termwise integration of the
expansion of `f` misses (DLMF 2.6.6–2.6.7).

For `α = 1`, where the terms of the expansion of `f` are `a_k t^{-k-1}`, the model integral
`∫₀^∞ t^{-1} / (t + z) dt` diverges at `0`, the candidate poles of the continued Mellin transform
are exactly the points `s + 1` where the second sum evaluates it, and `log z` appears
(DLMF 2.6.28):

`∫₀^∞ f(t) / (t + z) dt = ∑_{s<n} (-1)^s z^{-s-1} (a_s log z + d_s) + R_n(z)`,

with the same remainder `R_n` and `R_n(z) = O(‖z‖^{-n-1} log ‖z‖)` in closed sectors. Here
`𝓜f = mellinContAtTop f a (k ↦ k + 1) n` is the Mellin transform of `f` continued through the
first `n` terms of this expansion. The constants appear in the statement as `d_s = 𝓜f(s + 1)`,
whose defining formula drops the singular term at the candidate pole `w = s + 1`. They are the
finite parts `d_s = lim_{w → s+1} (𝓜f(w) + a_s / (w - s - 1))` of DLMF 2.6.29, the limit taken
within the closed half-plane `Re w ≥ 1`
(`TauCeti.tendsto_mellinContAtTop_natCast_add_one_add_inv_smul`). This half-plane is a
neighbourhood of `s + 1` for `s ≥ 1`. At `s = 0` the restriction is needed under
local integrability alone, since `𝓜f(w)` need not be defined for `Re w < 1`. When moreover
`f = O(t^c)` as `t → 0+` for some `c > -1`, the limit at `s = 0` is also a limit over a full
neighbourhood (`TauCeti.tendsto_mellinContAtTop_add_inv_smul`).

## Main results

* `TauCeti.integrableOn_inv_add_smul`: the Stieltjes integral converges absolutely for `z` in the
  slit plane, under the hypotheses of the expansion.
* `TauCeti.integrableOn_pow_mul_inv_add_smul_sub_sum`: the remainder integrals converge
  absolutely for `z` in the slit plane.
* `TauCeti.stieltjes_eq`: the exact identity DLMF 2.6.27, for `z` in the slit plane.
* `TauCeti.isBigO_stieltjes_remainder`: `R_n(z) = O(‖z‖^{-n-α})` in closed sectors.
* `TauCeti.stieltjes_eq_log`: the exact identity DLMF 2.6.28 for `α = 1`.
* `TauCeti.isBigO_stieltjes_log_remainder`: `R_n(z) = O(‖z‖^{-n-1} log ‖z‖)` in closed sectors,
  for `α = 1`.

## Implementation notes

DLMF derives 2.6.27 by distributional methods. Here it is proved by induction on `n`, without
distributions. The case `n = 0` is the definition of `R_0`. Passing from `n` to `n + 1`
uses `tⁿ⁺¹ / (t + z) = tⁿ - z tⁿ / (t + z)`: the first part gives
`∫₀^∞ tⁿ f_{n+1}(t) dt`, which is `𝓜f(n + 1)` because the Mellin integral of `f_{n+1}`
converges absolutely at `n + 1`. The new term `a_n t^{-n-α}` contributes the model integral
`∫₀^∞ t^{-α} / (t + z) dt = π / sin (π α) * z^{-α}` (`Complex.integral_cpow_neg_mul_inv_add`).
The continued Mellin transform at `s + 1 ≤ n` is unchanged by subtracting the term `k = n`.

For `α = 1` the integral `∫₀^∞ tⁿ f_{n+1}(t) dt` can diverge at `0` (it does when `a_n ≠ 0`),
so the induction step splits `(0, ∞)` at `1` instead: on `(0, 1]` it keeps `f_n`, on `(1, ∞)` it
subtracts the new term `a_n t^{-n-1}`. Writing `(t + z)⁻¹ = z⁻¹ - z⁻¹ t (t + z)⁻¹`, the
coefficient `a_n` collects `+∫₁^∞ t^{-1} (t + z)⁻¹ dt = z⁻¹ log (1 + z)` from `(1, ∞)`
(`TauCeti.integral_Ioi_inv_mul_inv_add`) and `-z⁻¹ ∫₀¹ (t + z)⁻¹ dt = -z⁻¹ [log (1 + z) - log z]`
from `(0, 1]`, and these cancel to `z⁻¹ log (1 + z) - z⁻¹ [log (1 + z) - log z] = z⁻¹ log z`.
What remains is `∫₀¹ tⁿ f_n + ∫₁^∞ tⁿ f_{n+1}`, which is the continued Mellin transform at its
candidate pole `n + 1` with the singular term dropped
(`TauCeti.mellinContAtTop_natCast_add_one_eq_integral_add`). The finite-part limits of DLMF 2.6.29
(`TauCeti.tendsto_mellinContAtTop_natCast_add_one_add_inv_smul`) live with the continued Mellin
transform, since they do not involve the Stieltjes transform.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.6(ii), equations (2.6.8)–(2.6.30),
  <https://dlmf.nist.gov/2.6.ii>.
-/

public section

open Filter Set Complex MeasureTheory Asymptotics
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {α : ℝ} {f : ℝ → E} {a : ℕ → E}

/-! ### Integrability of the remainders -/

/-- `t ^ m (t + z)⁻¹` times the remainder after `j` terms, `m < j + α < m + 2`, is integrable on
`(0, ∞)` for `z` in the slit plane, when `f` is locally integrable on `[1, ∞)` and `t ^ m f(t)` is
integrable on `(0, 1]`. With `m = j = n` this is the absolute convergence of the remainder integral
of `TauCeti.stieltjes_eq` (`0 < α < 1`) and of `TauCeti.stieltjes_eq_log` (`α = 1`). -/
theorem integrableOn_pow_mul_inv_add_smul_sub_sum (hf : LocallyIntegrableOn f (Ici 1)) {m : ℕ}
    (h₀ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m • f t) (Ioc 0 1)) {j : ℕ}
    (hj : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range j, (t : ℂ) ^ (-((k : ℂ) + α)) • a k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-((j : ℂ) + α)))
    (hjm : (j : ℝ) + α < m + 2) (hmj : (m : ℝ) < j + α) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ m * ((t : ℂ) + z)⁻¹) •
      (f t - ∑ k ∈ Finset.range j, (t : ℂ) ^ (-((k : ℂ) + α)) • a k)) (Ioi 0) := by
  obtain ⟨C, hC, hinv⟩ := exists_norm_inv_ofReal_add_le hz
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · -- on `(0, 1]` the factor `(t + z)⁻¹` is bounded
    refine IntegrableOn.congr_fun ((h₀.pow_smul_sub_sum_Ioc (a := a) hjm).bdd_smul
      C (by fun_prop : Measurable fun t : ℝ ↦ ((t : ℂ) + z)⁻¹).aestronglyMeasurable ?_)
      (fun t _ ↦ by rw [Pi.smul_apply', smul_smul, mul_comm]) measurableSet_Ioc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine (hinv t ht.1.le).trans (mul_le_of_le_one_right hC.le (inv_le_one_of_one_le₀ ?_))
    linarith [ht.1]
  · -- on `(1, ∞)` it is at most `c⁻¹ t⁻¹`
    refine ((integrableOn_Ioi_cpow_smul_sub_sum (β := fun k ↦ (k : ℂ) + α)
        hf hj (z := m)
      (by simpa using hmj)).norm.const_mul C).mono'
      ((by fun_prop : Measurable fun t : ℝ ↦
        (t : ℂ) ^ m * ((t : ℂ) + z)⁻¹).aestronglyMeasurable.smul
      ((hf.mono_set Ioi_subset_Ici_self).sub ((locallyIntegrableOn_sum_cpow_smul _ a j).mono_set
        (Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := one_pos.trans ht
    simp only [norm_smul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht0.le,
      norm_cpow_eq_rpow_re_of_pos ht0, sub_re, natCast_re, one_re]
    rw [Real.rpow_sub_one ht0.ne', Real.rpow_natCast, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc t ^ m * ‖((t : ℂ) + z)⁻¹‖ ≤ t ^ m * (C * (1 + t)⁻¹) := by gcongr; exact hinv t ht0.le
      _ ≤ t ^ m * (C * t⁻¹) := by gcongr; linarith
      _ = C * (t ^ m / t) := by ring

/-- **Convergence of the Stieltjes integral.** Let `f` be locally integrable on `[1, ∞)` and
integrable on `(0, 1]`, with `f(t) - ∑_{k<n} a_k t^{-k-α} = O(t^{-n-α})` as `t → +∞` for some
`0 < α ≤ 1`, the hypotheses of `TauCeti.stieltjes_eq` and `TauCeti.stieltjes_eq_log`. Then
`∫₀^∞ f(t) / (t + z) dt` converges absolutely for every `z` in the slit plane. -/
theorem integrableOn_inv_add_smul (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hf : LocallyIntegrableOn f (Ici 1))
    (h₀ : IntegrableOn f (Ioc 0 1)) {n : ℕ}
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + α)) • a k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-((n : ℂ) + α)))
    {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ ((t : ℂ) + z)⁻¹ • f t) (Ioi 0) := by
  -- the remainder after `0` terms, with `m = 0`
  simpa using integrableOn_pow_mul_inv_add_smul_sub_sum hf (m := 0) (by simpa using h₀)
    (isBigO_sub_sum_of_le (Nat.zero_le n) hn) (by push_cast; linarith) (by push_cast; linarith) hz

/-! ### The expansion -/

/-- The kernel recurrence `tⁿ (t + z)⁻¹ = z⁻¹ tⁿ - z⁻¹ tⁿ⁺¹ (t + z)⁻¹`, for `t > 0` and `z` in
the slit plane. -/
private theorem pow_mul_inv_add_eq {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ n * ((t : ℂ) + z)⁻¹ =
      z⁻¹ * (t : ℂ) ^ n - z⁻¹ * ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have htz : (t : ℂ) + z ≠ 0 := slitPlane_ne_zero (ofReal_add_mem_slitPlane hz ht.le)
  field_simp
  ring

/-- Splitting `tⁿ⁺¹ / (t + z) = tⁿ - z tⁿ / (t + z)` in the remainder integral: the first part is
a Mellin integral, the second the remainder integral of one order lower. -/
private theorem integral_pow_succ_mul_inv_add_smul {z : ℂ} (hz : z ∈ slitPlane) {n : ℕ}
    {g : ℝ → E} (h₁ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n • g t) (Ioi 0))
    (h₂ : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t) (Ioi 0)) :
    ((-1) ^ (n + 1) * z⁻¹ ^ (n + 1)) • ∫ t in Ioi (0 : ℝ),
        ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) • g t =
      -(((-1) ^ n * z⁻¹ ^ (n + 1)) • ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n • g t) +
        ((-1) ^ n * z⁻¹ ^ n) • ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t := by
  rw [← integral_smul, ← integral_smul, ← integral_smul, ← integral_neg,
    ← integral_add (f := fun t : ℝ ↦ -(((-1) ^ n * z⁻¹ ^ (n + 1)) • (t : ℂ) ^ n • g t))
      (g := fun t : ℝ ↦ ((-1) ^ n * z⁻¹ ^ n) • ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t)
      (h₁.smul _).neg (h₂.smul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [smul_smul, ← neg_smul, ← add_smul]
  congr 1
  linear_combination (-((-1) ^ n * z⁻¹ ^ n)) * pow_mul_inv_add_eq hz n ht

/-- Subtracting `t^{-n-α} c` from `g` subtracts the model integral
`∫₀^∞ t^{-α} / (t + z) dt = π / sin (π α) * z^{-α}` times `c` from the remainder integral. -/
private theorem integral_pow_mul_inv_add_smul_sub_cpow_smul [CompleteSpace E] (hα₀ : 0 < α)
    (hα₁ : α < 1) {z : ℂ} (hz : z ∈ slitPlane) {n : ℕ} {g : ℝ → E}
    (hg : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t) (Ioi 0)) (c : E) :
    ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) •
        (g t - (t : ℂ) ^ (-((n : ℂ) + α)) • c) =
      (∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t) -
        (((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) * z ^ (-(α : ℂ))) • c := by
  have hmodel : EqOn (fun t : ℝ ↦ ((t : ℂ) ^ (-(α : ℂ)) * ((t : ℂ) + z)⁻¹) • c)
      (fun t : ℝ ↦ ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • ((t : ℂ) ^ (-((n : ℂ) + α)) • c))
      (Ioi 0) := fun t (ht : 0 < t) ↦ by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    dsimp only
    rw [smul_smul, neg_add, cpow_add _ _ ht0, cpow_neg _ (n : ℂ), cpow_natCast]
    field_simp
  simp_rw [smul_sub]
  rw [integral_sub hg (IntegrableOn.congr_fun
      ((integrableOn_cpow_neg_mul_inv_add hα₀ hα₁ hz).smul_const c) hmodel measurableSet_Ioi),
    ← integral_cpow_neg_mul_inv_add hα₀ hα₁ hz, ← integral_smul_const,
    setIntegral_congr_fun measurableSet_Ioi hmodel]

/-- The induction step for `TauCeti.stieltjes_eq`: the right side of the expansion through
`n + 1` terms equals the right side through `n` terms. -/
private theorem stieltjes_rhs_succ [CompleteSpace E] (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : LocallyIntegrableOn f (Ici 0)) {n : ℕ}
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ (-((k : ℂ) + α)) • a k)
      =O[atTop] fun t ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + α)))
    {z : ℂ} (hz : z ∈ slitPlane) :
    ∑ k ∈ Finset.range (n + 1),
        ((-1) ^ k * ((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) * z ^ (-((k : ℂ) + α))) • a k +
      ∑ s ∈ Finset.range (n + 1), ((-1) ^ s * z⁻¹ ^ (s + 1)) •
        mellinContAtTop f a (fun k ↦ (k : ℂ) + α) (n + 1) ((s : ℂ) + 1) +
      ((-1) ^ (n + 1) * z⁻¹ ^ (n + 1)) • ∫ t in Ioi (0 : ℝ),
        ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) •
          (f t - ∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ (-((k : ℂ) + α)) • a k) =
    ∑ k ∈ Finset.range n,
        ((-1) ^ k * ((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) * z ^ (-((k : ℂ) + α))) • a k +
      ∑ s ∈ Finset.range n, ((-1) ^ s * z⁻¹ ^ (s + 1)) •
        mellinContAtTop f a (fun k ↦ (k : ℂ) + α) n ((s : ℂ) + 1) +
      ((-1) ^ n * z⁻¹ ^ n) • ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) •
        (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + α)) • a k) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hn' := isBigO_sub_sum_of_succ hn
  have hf' := hf.mono_set (Ici_subset_Ici.mpr zero_le_one)
  have h01 := (hf.integrableOn_Ioc_of_Ici 1).pow_smul_Ioc n
  set R : ℝ → E := fun t ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + α)) • a k with hR
  set R' : ℝ → E := fun t ↦ f t - ∑ k ∈ Finset.range (n + 1),
    (t : ℂ) ^ (-((k : ℂ) + α)) • a k with hR'
  have hRR' (t : ℝ) : R' t = R t - (t : ℂ) ^ (-((n : ℂ) + α)) • a n := by
    simp only [hR, hR', Finset.sum_range_succ]
    abel
  -- integrability of the integrands that appear
  have h₁ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n • R' t) (Ioi 0) :=
    integrableOn_pow_smul_sub_sum_succ hα₀ hα₁ hf' h01 hn
  have h₂ := integrableOn_pow_mul_inv_add_smul_sub_sum hf' h01 hn
    (by push_cast; linarith) (by push_cast; linarith) hz
  have h₃ := integrableOn_pow_mul_inv_add_smul_sub_sum hf' h01 hn' (by linarith) (by linarith) hz
  have hJ : ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • R' t =
      (∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • R t) -
        (((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) * z ^ (-(α : ℂ))) • a n := by
    simp_rw [hRR']
    exact integral_pow_mul_inv_add_smul_sub_cpow_smul hα₀ hα₁ hz h₃ (a n)
  have hK : ((-1) ^ n * z⁻¹ ^ n) * (((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) *
      z ^ (-(α : ℂ))) = (-1) ^ n * ((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) *
        z ^ (-((n : ℂ) + α)) := by
    rw [neg_add, cpow_add _ _ hz0, cpow_neg _ (n : ℂ), cpow_natCast, inv_pow]
    ring
  have hM : ∑ s ∈ Finset.range n, ((-1) ^ s * z⁻¹ ^ (s + 1)) •
      mellinContAtTop f a (fun k ↦ (k : ℂ) + α) (n + 1) ((s : ℂ) + 1) =
      ∑ s ∈ Finset.range n, ((-1) ^ s * z⁻¹ ^ (s + 1)) •
        mellinContAtTop f a (fun k ↦ (k : ℂ) + α) n ((s : ℂ) + 1) :=
    Finset.sum_congr rfl fun s hs ↦ by
      rw [mellinContAtTop_succ_natCast_add_one hα₀ hf' hn' (Finset.mem_range.mp hs)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hM,
    mellinContAtTop_natCast_add_one_eq_integral hα₀ hα₁ hf' h01 hn,
    integral_pow_succ_mul_inv_add_smul hz h₁ h₂, hJ, smul_sub, smul_smul, hK]
  simp only [hR', hR]
  abel

/-- **Expansion of the Stieltjes transform** (DLMF 2.6.27, `0 < α < 1`). Let `f` be locally
integrable on `[0, ∞)` with `f(t) - ∑_{k<n} a_k t^{-k-α} = O(t^{-n-α})` as `t → +∞`. Then for
every `z` in the slit plane

`∫₀^∞ f(t) / (t + z) dt = π / sin (π α) ∑_{k<n} (-1)^k a_k z^{-k-α}
  + ∑_{s<n} (-1)^s z^{-s-1} 𝓜f(s + 1) + (-1)ⁿ z⁻ⁿ ∫₀^∞ tⁿ f_n(t) / (t + z) dt`,

with `f_n(t) = f(t) - ∑_{k<n} a_k t^{-k-α}` and `𝓜f = mellinContAtTop f a (k ↦ k + α) n` the
continued Mellin transform. All powers of `z` are principal. The last term is the remainder
`R_n(z)` of DLMF 2.6.30, which is `O(‖z‖^{-n-α})` in closed sectors
(`TauCeti.isBigO_stieltjes_remainder`). -/
theorem stieltjes_eq [CompleteSpace E] (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : LocallyIntegrableOn f (Ici 0)) {n : ℕ}
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + α)) • a k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-((n : ℂ) + α)))
    {z : ℂ} (hz : z ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), ((t : ℂ) + z)⁻¹ • f t =
      ∑ k ∈ Finset.range n,
          ((-1) ^ k * ((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) * z ^ (-((k : ℂ) + α))) • a k +
        ∑ s ∈ Finset.range n, ((-1) ^ s * z⁻¹ ^ (s + 1)) •
          mellinContAtTop f a (fun k ↦ (k : ℂ) + α) n ((s : ℂ) + 1) +
        ((-1) ^ n * z⁻¹ ^ n) • ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) •
          (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + α)) • a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stieltjes_rhs_succ hα₀ hα₁ hf hn hz]
    exact ih (isBigO_sub_sum_of_succ hn)

/-! ### The expansion for `α = 1` -/

/-- The pointwise identities behind `TauCeti.integral_pow_mul_inv_add_smul_eq_log`: with
`h = g - t^{-n-1} c`, on `(0, 1]` and on `(1, ∞)` respectively,
`tⁿ (t + z)⁻¹ g = z⁻¹ tⁿ g - z⁻¹ tⁿ⁺¹ (t + z)⁻¹ h - z⁻¹ (t + z)⁻¹ c` and
`tⁿ (t + z)⁻¹ g = z⁻¹ tⁿ h - z⁻¹ tⁿ⁺¹ (t + z)⁻¹ h + t⁻¹ (t + z)⁻¹ c`. -/
private theorem pow_mul_inv_add_smul_eq {z : ℂ} (hz : z ∈ slitPlane) {n : ℕ} {t : ℝ}
    (ht : 0 < t) (x c : E) :
    ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • x =
        z⁻¹ • ((t : ℂ) ^ n • x) - z⁻¹ • (((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) •
          (x - (t : ℂ) ^ (-((n : ℂ) + 1)) • c)) - (z⁻¹ * ((t : ℂ) + z)⁻¹) • c ∧
      ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • x =
        z⁻¹ • ((t : ℂ) ^ n • (x - (t : ℂ) ^ (-((n : ℂ) + 1)) • c)) -
          z⁻¹ • (((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) • (x - (t : ℂ) ^ (-((n : ℂ) + 1)) • c)) +
          ((t : ℂ)⁻¹ * ((t : ℂ) + z)⁻¹) • c := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have htz : (t : ℂ) + z ≠ 0 := by
    simpa [add_comm] using slitPlane_ne_zero (add_ofReal_mem_slitPlane hz ht.le)
  have hp : (t : ℂ) ^ (-((n : ℂ) + 1)) = ((t : ℂ) ^ (n + 1))⁻¹ := by
    rw [cpow_neg, ← Nat.cast_add_one, cpow_natCast]
  have hg := pow_mul_inv_add_eq hz n ht
  have hc₁ : z⁻¹ * ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) * (t : ℂ) ^ (-((n : ℂ) + 1)) -
      z⁻¹ * ((t : ℂ) + z)⁻¹ = 0 := by
    rw [hp]
    field_simp
    ring
  have hc₂ : -(z⁻¹ * (t : ℂ) ^ n * (t : ℂ) ^ (-((n : ℂ) + 1))) +
      z⁻¹ * ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) * (t : ℂ) ^ (-((n : ℂ) + 1)) +
      (t : ℂ)⁻¹ * ((t : ℂ) + z)⁻¹ = 0 := by
    rw [hp]
    field_simp
    ring
  constructor
  · linear_combination (norm := module) hg • x - hc₁ • c
  · linear_combination (norm := module) hg • x - hc₂ • c

/-- The induction step of `TauCeti.stieltjes_eq_log` for a remainder `g`, with
`h = g - t^{-n-1} c`. Splitting `(0, ∞)` at `1` and using `(t + z)⁻¹ = z⁻¹ - z⁻¹ t (t + z)⁻¹`,

`∫₀^∞ tⁿ g / (t + z) dt = z⁻¹ (log z • c + ∫₀¹ tⁿ g + ∫₁^∞ tⁿ h) - z⁻¹ ∫₀^∞ tⁿ⁺¹ h / (t + z) dt`.

The term `log z • c` comes from `∫₀¹ (t + z)⁻¹ dt = log (1 + z) - log z` and
`∫₁^∞ t⁻¹ (t + z)⁻¹ dt = z⁻¹ log (1 + z)`. -/
private theorem integral_pow_mul_inv_add_smul_eq_log [CompleteSpace E] {z : ℂ}
    (hz : z ∈ slitPlane) {n : ℕ} {g : ℝ → E} (c : E)
    (h₁ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n • g t) (Ioc 0 1))
    (h₂ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n • (g t - (t : ℂ) ^ (-((n : ℂ) + 1)) • c))
      (Ioi 1))
    (h₃ : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t) (Ioi 0))
    (h₄ : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) •
      (g t - (t : ℂ) ^ (-((n : ℂ) + 1)) • c)) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t =
      z⁻¹ • (log z • c + ((∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ n • g t) +
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ n • (g t - (t : ℂ) ^ (-((n : ℂ) + 1)) • c))) -
      z⁻¹ • ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) •
        (g t - (t : ℂ) ^ (-((n : ℂ) + 1)) • c) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (z⁻¹ * ((t : ℂ) + z)⁻¹) • c) (Icc 0 1) :=
    ((continuousOn_const.mul ((continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun t ht ↦ by simpa [add_comm] using
        slitPlane_ne_zero (add_ofReal_mem_slitPlane hz ht.1))).smul continuousOn_const)
  have h₅ : IntegrableOn (fun t : ℝ ↦ (z⁻¹ * ((t : ℂ) + z)⁻¹) • c) (Ioc 0 1) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h1z : ((1 : ℝ) : ℂ) + z ∈ slitPlane := ofReal_add_mem_slitPlane hz zero_le_one
  have h₆ := (integrableOn_Ioi_inv_mul_inv_add one_pos h1z).smul_const c
  -- `∫₀¹ (t + z)⁻¹ dt = log (1 + z) - log z`
  have hlog : ∫ t in Ioc (0 : ℝ) 1, ((t : ℂ) + z)⁻¹ = log (1 + z) - log z := by
    have h := TauCeti.integral_inv_linear_mul_eq_log_sub (u := 1) (z₀ := z) (d := 1) (a₀ := 0)
      (b₀ := 1) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        simpa only [one_mul, mul_one] using add_ofReal_mem_slitPlane hz ht.1
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    simpa only [mul_one, one_mul, ofReal_zero, ofReal_one, add_zero, zero_add, add_comm z] using h
  have hu := Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)
  have hd := Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := 1)
  -- the integrals over `(0, 1]` and `(1, ∞)`, by the pointwise identities
  have hI₁ : ∫ t in Ioc (0 : ℝ) 1, ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t =
      z⁻¹ • (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ n • g t) -
        z⁻¹ • (∫ t in Ioc (0 : ℝ) 1, ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) •
          (g t - (t : ℂ) ^ (-((n : ℂ) + 1)) • c)) -
        (z⁻¹ * (log (1 + z) - log z)) • c := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        (pow_mul_inv_add_smul_eq hz ht.1 (g t) c).1, integral_sub ?_ h₅, integral_sub ?_ ?_,
      integral_smul, integral_smul, integral_smul_const, integral_const_mul, hlog]
    · exact h₁.smul z⁻¹
    · exact (h₄.mono_set Ioc_subset_Ioi_self).smul z⁻¹
    · exact (h₁.smul z⁻¹).sub ((h₄.mono_set Ioc_subset_Ioi_self).smul z⁻¹)
  have hI₂ : ∫ t in Ioi (1 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t =
      z⁻¹ • (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ n • (g t - (t : ℂ) ^ (-((n : ℂ) + 1)) • c)) -
        z⁻¹ • (∫ t in Ioi (1 : ℝ), ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) •
          (g t - (t : ℂ) ^ (-((n : ℂ) + 1)) • c)) +
        (z⁻¹ * (log (1 + z) - log 1)) • c := by
    have h := integral_Ioi_inv_mul_inv_add one_pos h1z (slitPlane_ne_zero hz)
    rw [ofReal_one] at h
    have h₄' := h₄.mono_set (Ioi_subset_Ioi zero_le_one)
    rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦
        (pow_mul_inv_add_smul_eq hz (one_pos.trans ht) (g t) c).2, integral_add ?_ h₆,
      integral_sub ?_ ?_, integral_smul, integral_smul, integral_smul_const, h]
    · exact h₂.smul z⁻¹
    · exact h₄'.smul z⁻¹
    · exact (h₂.smul z⁻¹).sub (h₄'.smul z⁻¹)
  rw [← hu, setIntegral_union hd measurableSet_Ioi (h₃.mono_set Ioc_subset_Ioi_self)
      (h₃.mono_set (Ioi_subset_Ioi zero_le_one)),
    setIntegral_union hd measurableSet_Ioi (h₄.mono_set Ioc_subset_Ioi_self)
      (h₄.mono_set (Ioi_subset_Ioi zero_le_one)), hI₁, hI₂, log_one]
  module

/-- The induction step for `TauCeti.stieltjes_eq_log`: the right side of the expansion through
`n + 1` terms equals the right side through `n` terms. -/
private theorem stieltjes_log_rhs_succ [CompleteSpace E] (hf : LocallyIntegrableOn f (Ici 0))
    {n : ℕ}
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ (-((k : ℂ) + 1)) • a k)
      =O[atTop] fun t ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1)))
    {z : ℂ} (hz : z ∈ slitPlane) :
    ∑ s ∈ Finset.range (n + 1), ((-1) ^ s * z⁻¹ ^ (s + 1)) •
        (log z • a s + mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) (n + 1) ((s : ℂ) + 1)) +
      ((-1) ^ (n + 1) * z⁻¹ ^ (n + 1)) • ∫ t in Ioi (0 : ℝ),
        ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) •
          (f t - ∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ (-((k : ℂ) + 1)) • a k) =
    ∑ s ∈ Finset.range n, ((-1) ^ s * z⁻¹ ^ (s + 1)) •
        (log z • a s + mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) n ((s : ℂ) + 1)) +
      ((-1) ^ n * z⁻¹ ^ n) • ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) •
        (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k) := by
  -- the hypotheses in the form of the general lemmas, at `α = 1`
  have hn₁ : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range (n + 1),
      (t : ℂ) ^ (-((k : ℂ) + ((1 : ℝ) : ℂ))) • a k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + ((1 : ℝ) : ℂ))) := by
    simpa only [ofReal_one] using hn
  have hn₀ := isBigO_sub_sum_of_succ hn₁
  set R : ℝ → E := fun t ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k with hR
  set R' : ℝ → E := fun t ↦ f t - ∑ k ∈ Finset.range (n + 1),
    (t : ℂ) ^ (-((k : ℂ) + 1)) • a k with hR'
  have hRR' (t : ℝ) : R t - (t : ℂ) ^ (-((n : ℂ) + 1)) • a n = R' t := by
    simp only [hR, hR', Finset.sum_range_succ]
    abel
  have hf' := hf.mono_set (Ici_subset_Ici.mpr zero_le_one)
  have h01 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n • f t) (Ioc 0 1) :=
    (hf.integrableOn_Ioc_of_Ici 1).pow_smul_Ioc n
  have h₁ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n • R t) (Ioc 0 1) := by
    simpa only [ofReal_one] using h01.pow_smul_sub_sum_Ioc (α := 1) (a := a) (j := n) (by linarith)
  have h₂ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n • R' t) (Ioi 1) := by
    simpa only [ofReal_one, add_sub_cancel_right, cpow_natCast] using
      integrableOn_Ioi_cpow_smul_sub_sum (β := fun k ↦ (k : ℂ) + ((1 : ℝ) : ℂ))
        hf' hn₁ (z := (n : ℂ) + 1)
        (by push_cast; simp only [add_re, natCast_re, one_re]; linarith)
  have h₃ : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • R t) (Ioi 0) := by
    simpa only [ofReal_one] using
      integrableOn_pow_mul_inv_add_smul_sub_sum hf' h01 hn₀ (by linarith) (by linarith) hz
  have h₄ : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ (n + 1) * ((t : ℂ) + z)⁻¹) • R' t)
      (Ioi 0) := by
    simpa only [ofReal_one] using
      integrableOn_pow_mul_inv_add_smul_sub_sum hf'
        ((hf.integrableOn_Ioc_of_Ici 1).pow_smul_Ioc (n + 1)) hn₁ (by push_cast; linarith)
        (by push_cast; linarith) hz
  have hM : ∑ s ∈ Finset.range n, ((-1) ^ s * z⁻¹ ^ (s + 1)) •
      (log z • a s + mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) (n + 1) ((s : ℂ) + 1)) =
      ∑ s ∈ Finset.range n, ((-1) ^ s * z⁻¹ ^ (s + 1)) •
        (log z • a s + mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) n ((s : ℂ) + 1)) :=
    Finset.sum_congr rfl fun s hs ↦ by
      simpa only [ofReal_one] using congrArg (fun m ↦ ((-1) ^ s * z⁻¹ ^ (s + 1)) •
        (log z • a s + m)) (mellinContAtTop_succ_natCast_add_one one_pos hf' hn₀
          (Finset.mem_range.mp hs))
  have hstep := integral_pow_mul_inv_add_smul_eq_log hz (a n) h₁
    (by simpa only [hRR'] using h₂) h₃ (by simpa only [hRR'] using h₄)
  simp only [hRR'] at hstep
  rw [Finset.sum_range_succ, hM,
    mellinContAtTop_natCast_add_one_eq_integral_add h01, hstep]
  module

/-- **Expansion of the Stieltjes transform** (DLMF 2.6.28, `α = 1`). Let `f` be locally integrable
on `[0, ∞)` with `f(t) - ∑_{k<n} a_k t^{-k-1} = O(t^{-n-1})` as `t → +∞`. Then for every `z` in
the slit plane

`∫₀^∞ f(t) / (t + z) dt = ∑_{s<n} (-1)^s z^{-s-1} (a_s log z + d_s)
  + (-1)ⁿ z⁻ⁿ ∫₀^∞ tⁿ f_n(t) / (t + z) dt`,

with `f_n(t) = f(t) - ∑_{k<n} a_k t^{-k-1}` and the principal logarithm and powers. The constants
`d_s = mellinContAtTop f a (k ↦ k + 1) n (s + 1)` (DLMF's constants with a tilde, not the `d_s` of
DLMF 2.6.21) are the values of the continued Mellin transform `𝓜f` at its candidate poles
`s + 1` with the singular term dropped. They are the finite parts
`d_s = lim_{w → s+1} (𝓜f(w) + a_s / (w - s - 1))` (DLMF 2.6.29), the limit taken within `Re w ≥ 1`
(`TauCeti.tendsto_mellinContAtTop_natCast_add_one_add_inv_smul`).
Explicitly, `d_s = ∫₀¹ tˢ f_s(t) dt + ∫₁^∞ tˢ f_{s+1}(t) dt`
(`TauCeti.mellinContAtTop_natCast_add_one_eq_integral_add_of_lt`). The last term is the remainder
`R_n(z)` of DLMF 2.6.30, which is `O(‖z‖^{-n-1} log ‖z‖)` in closed sectors
(`TauCeti.isBigO_stieltjes_log_remainder`). -/
theorem stieltjes_eq_log [CompleteSpace E] (hf : LocallyIntegrableOn f (Ici 0)) {n : ℕ}
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-((n : ℂ) + 1)))
    {z : ℂ} (hz : z ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), ((t : ℂ) + z)⁻¹ • f t =
      ∑ s ∈ Finset.range n, ((-1) ^ s * z⁻¹ ^ (s + 1)) •
          (log z • a s + mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) n ((s : ℂ) + 1)) +
        ((-1) ^ n * z⁻¹ ^ n) • ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) •
          (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stieltjes_log_rhs_succ hf hn hz]
    refine ih ?_
    simpa only [ofReal_one] using
      isBigO_sub_sum_of_succ (α := 1) (by simpa only [ofReal_one] using hn)

/-! ### The remainder bound -/

/-- The norm of the remainder with its prefactor: `‖(-1)ⁿ z⁻ⁿ x‖ = ‖z‖⁻ⁿ ‖x‖`. -/
private theorem norm_neg_one_pow_mul_inv_pow_smul (z : ℂ) (n : ℕ) (x : E) :
    ‖((-1) ^ n * z⁻¹ ^ n) • x‖ = ‖z‖⁻¹ ^ n * ‖x‖ := by
  rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_inv]

/-- On the sector `|arg z| ≤ π - δ`, the integrand of the remainder is at most
`sin (δ / 2)⁻¹ tⁿ ‖x‖ / (t + ‖z‖)`. -/
private theorem norm_pow_mul_inv_add_smul_le_div {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : |z.arg| ≤ Real.pi - δ) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • x‖ ≤
      (Real.sin (δ / 2))⁻¹ * (t ^ n * ‖x‖ / (t + ‖z‖)) := by
  -- `‖t + z‖ ≥ sin (δ / 2) (t + ‖z‖)` on the sector
  have hinv : ‖z + t‖⁻¹ ≤ (Real.sin (δ / 2))⁻¹ * (t + ‖z‖)⁻¹ := by
    rw [add_comm t]
    exact inv_norm_add_ofReal_le_of_abs_arg_le hδ hz ht.le
  rw [norm_smul, norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg ht.le,
    add_comm (t : ℂ) z]
  calc t ^ n * ‖z + t‖⁻¹ * ‖x‖ ≤ t ^ n * ((Real.sin (δ / 2))⁻¹ * (t + ‖z‖)⁻¹) * ‖x‖ := by
        gcongr
    _ = _ := by ring

/-- For `0 < t ≤ T` and `z ≠ 0` in the sector `|arg z| ≤ π - δ`, the integrand of the
remainder is at most `sin (δ / 2)⁻¹ (T + 1) / ‖z‖ ψ(t)` with `ψ(t) = ‖tⁿ (t + 1)⁻¹ x‖`. -/
private theorem norm_pow_mul_inv_add_smul_le_of_le {n : ℕ} {T δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : |z.arg| ≤ Real.pi - δ) (hr : 0 < ‖z‖) {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : E) :
    ‖((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • x‖ ≤
      (Real.sin (δ / 2))⁻¹ * ((T + 1) / ‖z‖ * ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) • x‖) := by
  have hψt : ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) • x‖ = t ^ n * ‖x‖ / (t + 1) := by
    rw [← ofReal_one, ← ofReal_add]
    simp only [norm_smul, norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (by linarith : 0 ≤ t + 1)]
    ring
  have hX : 0 ≤ t ^ n * ‖x‖ := by positivity
  refine (norm_pow_mul_inv_add_smul_le_div hδ hz ht x).trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sin_half_pos_of_abs_arg_le hδ hz).le))
  have hineq : ‖z‖ * (t + 1) ≤ (T + 1) * (t + ‖z‖) := by
    nlinarith [mul_le_mul_of_nonneg_right htT hr.le]
  rw [hψt, div_mul_div_comm, div_le_div_iff₀ (by positivity) (mul_pos hr (by positivity))]
  nlinarith [mul_le_mul_of_nonneg_left hineq hX]

/-- If `‖x‖ ≤ C t^{-n-α}`, then on the sector `|arg z| ≤ π - δ` the integrand of the remainder
is at most `sin (δ / 2)⁻¹ C t^{-α} / (t + ‖z‖)`. -/
private theorem norm_pow_mul_inv_add_smul_le_of_norm_le {n : ℕ} {C δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : |z.arg| ≤ Real.pi - δ) {t : ℝ} (ht : 0 < t) {x : E}
    (hx : ‖x‖ ≤ C * ‖(t : ℂ) ^ (-((n : ℂ) + α))‖) :
    ‖((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • x‖ ≤
      (Real.sin (δ / 2))⁻¹ * (C * (t ^ (-α) / (t + ‖z‖))) := by
  refine (norm_pow_mul_inv_add_smul_le_div hδ hz ht x).trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sin_half_pos_of_abs_arg_le hδ hz).le))
  rw [norm_cpow_eq_rpow_re_of_pos ht] at hx
  simp only [neg_re, add_re, natCast_re, ofReal_re] at hx
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc t ^ n * ‖x‖ ≤ t ^ n * (C * t ^ (-((n : ℝ) + α))) := by gcongr
    _ = C * t ^ (-α) := by
      rw [Real.rpow_neg_natCast_add ht, inv_pow]
      field_simp

/-- The pointwise bound behind `TauCeti.isBigO_stieltjes_remainder`. Let `g = f_n` with
`‖g t‖ ≤ C t^{-n-α}` for `t ≥ T`, `T ≥ 1`, and let `z` lie in the sector `|arg z| ≤ π - δ`
with `z ≠ 0`. Then the integrand of the remainder is at most
`sin (δ / 2)⁻¹ ((T + 1) / ‖z‖ ψ(t) + C t^{-α} / (t + ‖z‖))`, where
`ψ(t) = tⁿ ‖g t‖ / (t + 1)`. Its integrability over `(0, ∞)` is not claimed here: for `g = f_n` it
follows from `TauCeti.integrableOn_pow_mul_inv_add_smul_sub_sum` at `z = 1`, as in
`TauCeti.isBigO_stieltjes_remainder`. -/
private theorem norm_pow_mul_inv_add_smul_le {g : ℝ → E} {n : ℕ} {C T δ : ℝ}
    (hT : ∀ t, T ≤ t → ‖g t‖ ≤ C * ‖(t : ℂ) ^ (-((n : ℂ) + α))‖) (hT1 : 1 ≤ T)
    (hC0 : 0 ≤ C) (hδ : 0 < δ) {z : ℂ} (hz : |z.arg| ≤ Real.pi - δ) (hr : 0 < ‖z‖) {t : ℝ}
    (ht : 0 < t) :
    ‖((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t‖ ≤
      (Real.sin (δ / 2))⁻¹ * ((T + 1) / ‖z‖ * ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) • g t‖ +
        C * (t ^ (-α) / (t + ‖z‖))) := by
  have hs : 0 ≤ (Real.sin (δ / 2))⁻¹ := inv_nonneg.mpr (sin_half_pos_of_abs_arg_le hδ hz).le
  rw [mul_add]
  rcases le_total t T with htT | hTt
  · exact le_add_of_le_of_nonneg (norm_pow_mul_inv_add_smul_le_of_le hδ hz hr ht htT (g t))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (norm_pow_mul_inv_add_smul_le_of_norm_le hδ hz ht (hT t hTt))

/-- **The remainder of the Stieltjes expansion** (DLMF 2.6.30, `0 < α < 1`). If `f` is locally
integrable on `[0, ∞)` and `f(t) - ∑_{k<n} a_k t^{-k-α} = O(t^{-n-α})` as `t → +∞`, then the
remainder `R_n(z) = (-1)ⁿ z⁻ⁿ ∫₀^∞ tⁿ f_n(t) / (t + z) dt` of `TauCeti.stieltjes_eq` is
`O(‖z‖^{-n-α})` as `z → ∞` in every closed sector `|arg z| ≤ π - δ`, `δ > 0`. -/
theorem isBigO_stieltjes_remainder (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : LocallyIntegrableOn f (Ici 0)) {n : ℕ}
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + α)) • a k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-((n : ℂ) + α)))
    {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦ ((-1) ^ n * z⁻¹ ^ n) • ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) •
        (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + α)) • a k))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ}]
      fun z ↦ ‖z‖ ^ (-((n : ℝ) + α)) := by
  set R : ℝ → E := fun t ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + α)) • a k
  -- `‖R t‖ ≤ C t^{-n-α}` for `t ≥ T ≥ 1`
  obtain ⟨C, hC0, hC⟩ := hn.exists_pos
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hC.bound.and (eventually_ge_atTop 1))
  set ψ : ℝ → ℝ := fun t ↦ ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) • R t‖
  have hψ : IntegrableOn ψ (Ioi 0) :=
    (integrableOn_pow_mul_inv_add_smul_sub_sum (hf.mono_set (Ici_subset_Ici.mpr zero_le_one))
      ((hf.integrableOn_Ioc_of_Ici 1).pow_smul_Ioc n) hn (by linarith) (by linarith)
      one_mem_slitPlane).norm
  have hΨ : 0 ≤ ∫ t in Ioi (0 : ℝ), ψ t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ norm_nonneg _
  have hlow : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ},
      1 ≤ ‖z‖ ∧ |z.arg| ≤ Real.pi - δ :=
    ((tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left).and
      (eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h))
  refine IsBigO.of_bound ((Real.sin (δ / 2))⁻¹ * ((T + 1) * ∫ t in Ioi (0 : ℝ), ψ t) +
    (Real.sin (δ / 2))⁻¹ * (C * (Real.pi / Real.sin (Real.pi * α)))) ?_
  filter_upwards [hlow] with z ⟨hr, hz⟩
  have hr0 : 0 < ‖z‖ := one_pos.trans_le hr
  have hs0 : 0 < Real.sin (δ / 2) := sin_half_pos_of_abs_arg_le hδ hz
  -- integrate the pointwise bound, with the real model integral `∫₀^∞ t^{-α} / (t + ‖z‖) dt`
  have hmodel := integrableOn_rpow_neg_div_add α ‖z‖ hα₀ hα₁ hr0
  have hI := norm_integral_le_of_norm_le (((hψ.const_mul _).add (hmodel.const_mul C)).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      norm_pow_mul_inv_add_smul_le (fun t ht ↦ (hT t ht).1) (hT T le_rfl).2 hC0.le hδ hz hr0 ht)
  rw [integral_const_mul] at hI
  simp only [Pi.add_apply] at hI
  rw [integral_add (hψ.const_mul _) (hmodel.const_mul C), integral_const_mul,
    integral_const_mul, integral_rpow_neg_div_add α ‖z‖ hα₀ hα₁ hr0] at hI
  -- `‖z‖⁻¹ ≤ ‖z‖^{-α}` for `‖z‖ ≥ 1`
  have hrα : ‖z‖⁻¹ ≤ ‖z‖ ^ (-α) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hkey : (T + 1) / ‖z‖ * (∫ t in Ioi (0 : ℝ), ψ t) ≤
      (T + 1) * (∫ t in Ioi (0 : ℝ), ψ t) * ‖z‖ ^ (-α) := by
    rw [div_mul_eq_mul_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hrα (mul_nonneg (by linarith [(hT T le_rfl).2]) hΨ)
  rw [norm_neg_one_pow_mul_inv_pow_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_neg_natCast_add hr0]
  calc ‖z‖⁻¹ ^ n * ‖∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • R t‖
      ≤ ‖z‖⁻¹ ^ n * ((Real.sin (δ / 2))⁻¹ * ((T + 1) / ‖z‖ * (∫ t in Ioi (0 : ℝ), ψ t) +
          C * (Real.pi / Real.sin (Real.pi * α) * ‖z‖ ^ (-α)))) := by gcongr
    _ ≤ ‖z‖⁻¹ ^ n * ((Real.sin (δ / 2))⁻¹ * ((T + 1) * (∫ t in Ioi (0 : ℝ), ψ t) * ‖z‖ ^ (-α) +
          C * (Real.pi / Real.sin (Real.pi * α) * ‖z‖ ^ (-α)))) := by gcongr
    _ = _ := by ring


/-! ### The remainder bound for `α = 1` -/

/-- The integrated bound behind `TauCeti.isBigO_stieltjes_log_remainder`. Let `g = f_n` with
`‖g t‖ ≤ C t^{-n-1}` for `t ≥ T`, `T ≥ 1`, and let `z` lie in the sector `|arg z| ≤ π - δ` with
`log ‖z‖ ≥ 1`. Then the remainder integral is at most `K log ‖z‖ / ‖z‖`, where
`K = sin (δ / 2)⁻¹ ((T + 1) ∫₀^∞ ψ + 2 C)` and `ψ(t) = tⁿ ‖g t‖ / (t + 1)`: the integral over
`(0, T]` is compared with `ψ`, the integral over `(T, ∞)` with
`∫_T^∞ 1 / (t (t + ‖z‖)) dt = (log (T + ‖z‖) - log T) / ‖z‖ ≤ 2 log ‖z‖ / ‖z‖`. -/
private theorem norm_integral_pow_mul_inv_add_smul_le_log {g : ℝ → E} {n : ℕ} {C T δ : ℝ}
    (hT : ∀ t, T ≤ t → ‖g t‖ ≤ C * ‖(t : ℂ) ^ (-((n : ℂ) + 1))‖) (hT1 : 1 ≤ T) (hC0 : 0 ≤ C)
    (hδ : 0 < δ) {z : ℂ} (hz : |z.arg| ≤ Real.pi - δ) (hlog : 1 ≤ Real.log ‖z‖)
    (hF : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t) (Ioi 0))
    (hψ : IntegrableOn (fun t : ℝ ↦ ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) • g t‖) (Ioi 0)) :
    ‖∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t‖ ≤
      ((Real.sin (δ / 2))⁻¹ * ((T + 1) *
          ∫ t in Ioi (0 : ℝ), ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) • g t‖) +
        (Real.sin (δ / 2))⁻¹ * (C * 2)) * (Real.log ‖z‖ / ‖z‖) := by
  have hT0 : 0 < T := one_pos.trans_le hT1
  -- `log ‖z‖ ≥ 1` forces `‖z‖ > 1`
  have hr0 : 0 < ‖z‖ := one_pos.trans ((Real.log_pos_iff (norm_nonneg z)).mp (by linarith))
  have hs : 0 ≤ (Real.sin (δ / 2))⁻¹ := inv_nonneg.mpr (sin_half_pos_of_abs_arg_le hδ hz).le
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi hT0.le))
  rw [Ioc_union_Ioi_eq_Ioi hT0.le] at hsplit
  -- on `(0, T]`, compare with `ψ`
  have h₁ : ‖∫ t in Ioc (0 : ℝ) T, ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t‖ ≤
      (Real.sin (δ / 2))⁻¹ * ((T + 1) / ‖z‖ *
        ∫ t in Ioi (0 : ℝ), ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) • g t‖) := by
    refine (norm_integral_le_of_norm_le ((hψ.mono_set (Ioc_subset_Ioi_self :
      Ioc (0 : ℝ) T ⊆ Ioi 0)).const_mul ((Real.sin (δ / 2))⁻¹ * ((T + 1) / ‖z‖))) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, htT⟩
      rw [mul_assoc]
      exact norm_pow_mul_inv_add_smul_le_of_le hδ hz hr0 ht0 htT (g t)
    · rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (setIntegral_mono_set hψ
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioi_self hx)) (by positivity)) hs
  -- on `(T, ∞)`, `tⁿ ‖g t‖ ≤ C t⁻¹`
  have hb := integrableOn_Ioi_one_div_mul_add hT0 (by positivity : 0 < T + ‖z‖)
  have hbval := integral_Ioi_one_div_mul_add hT0 (by positivity : 0 < T + ‖z‖) hr0.ne'
  have h₂ : ‖∫ t in Ioi T, ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) • g t‖ ≤
      (Real.sin (δ / 2))⁻¹ * (C * ((Real.log (T + ‖z‖) - Real.log T) / ‖z‖)) := by
    refine (norm_integral_le_of_norm_le ((hb.const_mul C).const_mul (Real.sin (δ / 2))⁻¹)
      ?_).trans (by rw [integral_const_mul, integral_const_mul, hbval])
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
    have ht0 : 0 < t := hT0.trans ht
    have h := norm_pow_mul_inv_add_smul_le_of_norm_le (α := 1) hδ hz ht0
      (by simpa only [ofReal_one] using hT t ht.le)
    have he : t⁻¹ / (t + ‖z‖) = 1 / (t * (t + ‖z‖)) := by rw [one_div, mul_inv, div_eq_mul_inv]
    rwa [Real.rpow_neg_one, he] at h
  have hlogT := log_add_sub_log_le_two_mul_log hT1 hlog
  rw [hsplit]
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ ≤ (Real.sin (δ / 2))⁻¹ * ((T + 1) *
          (∫ t in Ioi (0 : ℝ), ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) • g t‖) * Real.log ‖z‖ / ‖z‖) +
        (Real.sin (δ / 2))⁻¹ * (C * (2 * Real.log ‖z‖ / ‖z‖)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hs) (mul_le_mul_of_nonneg_left ?_ hs)
      · rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlog) hr0.le
      · gcongr
    _ = _ := by ring

/-- **The remainder of the Stieltjes expansion for `α = 1`** (DLMF 2.6.30). If `f` is locally
integrable on `[0, ∞)` and `f(t) - ∑_{k<n} a_k t^{-k-1} = O(t^{-n-1})` as `t → +∞`, then the
remainder `R_n(z) = (-1)ⁿ z⁻ⁿ ∫₀^∞ tⁿ f_n(t) / (t + z) dt` of `TauCeti.stieltjes_eq_log` is
`O(‖z‖^{-n-1} log ‖z‖)` as `z → ∞` in every closed sector `|arg z| ≤ π - δ`, `δ > 0`. The bound
holds for every `E`, but the integral is that remainder only for complete `E`, the setting of
`TauCeti.stieltjes_eq_log`; for incomplete `E` the Bochner integral is `0`. -/
theorem isBigO_stieltjes_log_remainder (hf : LocallyIntegrableOn f (Ici 0)) {n : ℕ}
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-((n : ℂ) + 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦ ((-1) ^ n * z⁻¹ ^ n) • ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n * ((t : ℂ) + z)⁻¹) •
        (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ}]
      fun z ↦ ‖z‖ ^ (-((n : ℝ) + 1)) * Real.log ‖z‖ := by
  have hF {z : ℂ} (hz : z ∈ slitPlane) : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ n *
      ((t : ℂ) + z)⁻¹) • (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k))
      (Ioi 0) := by
    simpa only [ofReal_one] using integrableOn_pow_mul_inv_add_smul_sub_sum (α := 1)
      (hf.mono_set (Ici_subset_Ici.mpr zero_le_one)) ((hf.integrableOn_Ioc_of_Ici 1).pow_smul_Ioc n)
      (by simpa only [ofReal_one] using hn) (by linarith) (by linarith) hz
  -- `‖f_n t‖ ≤ C t^{-n-1}` for `t ≥ T ≥ 1`
  obtain ⟨C, hC0, hC⟩ := hn.exists_pos
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hC.bound.and (eventually_ge_atTop 1))
  have hlow : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ},
      Real.exp 1 ≤ ‖z‖ ∧ |z.arg| ≤ Real.pi - δ :=
    ((tendsto_norm_cobounded_atTop.eventually_ge_atTop _).filter_mono inf_le_left).and
      (eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h))
  refine IsBigO.of_bound ((Real.sin (δ / 2))⁻¹ * ((T + 1) * ∫ t in Ioi (0 : ℝ),
      ‖((t : ℂ) ^ n * ((t : ℂ) + 1)⁻¹) •
        (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k)‖) +
    (Real.sin (δ / 2))⁻¹ * (C * 2)) ?_
  filter_upwards [hlow] with z ⟨hr, hz⟩
  have hr0 : 0 < ‖z‖ := (Real.exp_pos 1).trans_le hr
  have hlog : 1 ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hr0).mpr hr
  have hI := norm_integral_pow_mul_inv_add_smul_le_log (fun t ht ↦ (hT t ht).1) (hT T le_rfl).2
    hC0.le hδ hz hlog (hF (mem_slitPlane_of_abs_arg_le hδ hz (norm_pos_iff.mp hr0)))
    (hF one_mem_slitPlane).norm
  rw [norm_neg_one_pow_mul_inv_pow_smul,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (zero_le_one.trans hlog)),
    Real.rpow_neg_natCast_add hr0, Real.rpow_neg_one]
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  ring

end TauCeti
