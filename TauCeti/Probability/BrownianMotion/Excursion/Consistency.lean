/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Excursion
import TauCeti.Algebra.BigOperators.Fin.ConsecutivePairs
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ChapmanKolmogorov

/-!
# Consistency of the marginal densities of the normalized Brownian excursion

The marginals of the normalized Brownian excursion at times `0 < t₀ < ⋯ < t_p < 1` have the
Itô–McKean densities `TauCeti.excursionDensity`: `2 √(2π)` times the product of the entrance density
`q_{t₀}`, of the transition densities `p*` of Brownian motion killed at `0`, and of the exit density
`q_{1 - t_p}`.
This file proves that these densities form a consistent family of probability densities on
`(0, ∞)^(p+1)`: integrating out the value at one of the times gives the density at the other times,
and the total mass is `1` for every number of times. So local limit theorems with these limits can
be turned into convergence in distribution of the marginals.

Consistency is the Chapman–Kolmogorov identity for `p*` at an interior time, and says at the first
and at the last time that `q` is an entrance and an exit law for `p*`. All three follow from the
identities on the whole line for the Gaussian transition densities, since `p*` and `q` are odd:
the integral over `(0, ∞)` of an odd function against `p*_t(·, y)` is its integral over `ℝ` against
`p_t(·, y)`.

## Main results

For `s, t > 0`:

* `TauCeti.integral_killedHeatKernel_mul_killedHeatKernel`:
  `∫_0^∞ p*_s(x, y) p*_t(y, z) dy = p*_{s+t}(x, z)`.
* `TauCeti.integral_hittingDensity_mul_killedHeatKernel`:
  `∫_0^∞ q_s(x) p*_t(x, y) dx = q_{s+t}(y)`.
* `TauCeti.integral_killedHeatKernel_mul_hittingDensity`:
  `∫_0^∞ p*_s(x, y) q_t(y) dy = q_{s+t}(x)`.

For times `0 < t₀ < ⋯ < t_p < 1`, with `p ≥ 1` in the first two results:

* `TauCeti.integral_excursionDensity_insertNth`: integrating out the value at the time `t i`.
* `TauCeti.map_removeNth_withDensity_excursionDensity`: the same for the measures on `(0, ∞)^(p+1)`
  with these densities.
* `TauCeti.lintegral_excursionDensity`: the marginal densities have total mass `1`.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, Proposition 2.9 and (1), p. 11,
  for the densities.
-/

public section

open MeasureTheory Set Real ProbabilityTheory TauCeti.Probability

namespace TauCeti

/-! ### Semigroup identities -/

/-- The integral over `(0, ∞)` of an odd function against the killed transition density
`p*_t(·, y)` is its integral over `ℝ` against the Gaussian transition density `p_t(·, y)`. -/
private theorem integral_Ioi_mul_killedHeatKernel {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) {t y : ℝ}
    (hint : Integrable fun x ↦ f x * gaussianPDFReal x t.toNNReal y) :
    ∫ x in Ioi 0, f x * killedHeatKernel t x y = ∫ x, f x * gaussianPDFReal x t.toNNReal y := by
  simp only [mul_comm (f _)] at hint ⊢
  rw [integral_mul_eq_setIntegral_Ioi_of_odd (.of_forall hf) hint]
  simp only [killedHeatKernel_def, gaussianPDFReal_neg]

/-- **The Chapman–Kolmogorov identity** for Brownian motion killed at `0`:
`∫_0^∞ p*_s(x, y) p*_t(y, z) dy = p*_{s+t}(x, z)` for `s, t > 0` and all real `x` and `z`. -/
theorem integral_killedHeatKernel_mul_killedHeatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x z : ℝ) :
    ∫ y in Ioi 0, killedHeatKernel s x y * killedHeatKernel t y z =
      killedHeatKernel (s + t) x z := by
  have hs' := (toNNReal_pos.2 hs).ne'
  have ht' := (toNNReal_pos.2 ht).ne'
  have hi (a : ℝ) := integrable_gaussianPDFReal_mul_gaussianPDFReal a z s.toNNReal t.toNNReal
  have hsplit (y : ℝ) : killedHeatKernel s x y * gaussianPDFReal y t.toNNReal z =
      gaussianPDFReal x s.toNNReal y * gaussianPDFReal y t.toNNReal z -
        gaussianPDFReal (-x) s.toNNReal y * gaussianPDFReal y t.toNNReal z := by
    rw [killedHeatKernel_def, gaussianPDFReal_neg, sub_mul]
  rw [integral_Ioi_mul_killedHeatKernel (killedHeatKernel_neg_right s x)
    (((hi x).sub (hi (-x))).congr (.of_forall fun y ↦ (hsplit y).symm))]
  simp only [hsplit]
  rw [integral_sub (hi x) (hi (-x)), integral_gaussianPDFReal_mul_gaussianPDFReal _ _ hs' ht',
    integral_gaussianPDFReal_mul_gaussianPDFReal _ _ hs' ht', killedHeatKernel_def,
    toNNReal_add hs.le ht.le, gaussianPDFReal_neg]

/-- **The hitting density is an entrance law** for Brownian motion killed at `0`:
`∫_0^∞ q_s(x) p*_t(x, y) dx = q_{s+t}(y)` for `s, t > 0` and all real `y`. -/
theorem integral_hittingDensity_mul_killedHeatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (y : ℝ) :
    ∫ x in Ioi 0, hittingDensity s x * killedHeatKernel t x y = hittingDensity (s + t) y := by
  have hq {r : ℝ} (hr : 0 < r) (x : ℝ) :
      hittingDensity r x = x / r * gaussianPDFReal 0 r.toNNReal x := by
    have hsqrt : √(2 * π * r ^ 3) = r * √(2 * π * r) := by
      rw [show 2 * π * r ^ 3 = r ^ 2 * (2 * π * r) by ring, sqrt_mul (sq_nonneg r), sqrt_sq hr.le]
    rw [hittingDensity_def, gaussianPDFReal, hsqrt, coe_toNNReal r hr.le, sub_zero]
    field_simp
  -- On the whole line, this is the first moment of a product of two Gaussian densities.
  have hprod (x : ℝ) : hittingDensity s x * gaussianPDFReal x t.toNNReal y =
      s⁻¹ * (x * (gaussianPDFReal 0 s.toNNReal x * gaussianPDFReal x t.toNNReal y)) := by
    rw [hq hs]
    ring
  rw [integral_Ioi_mul_killedHeatKernel (hittingDensity_neg s)]
  · simp only [hprod]
    rw [integral_const_mul, integral_mul_gaussianPDFReal_mul_gaussianPDFReal _ _
      (toNNReal_pos.2 hs).ne' (toNNReal_pos.2 ht).ne', hq (add_pos hs ht), toNNReal_add hs.le ht.le,
      coe_toNNReal s hs.le, coe_toNNReal t ht.le]
    field_simp
    ring
  · simp only [hprod]
    exact (integrable_mul_gaussianPDFReal_mul_gaussianPDFReal _ _ _ _).const_mul _

/-- **The hitting density is an exit law** for Brownian motion killed at `0`:
`∫_0^∞ p*_s(x, y) q_t(y) dy = q_{s+t}(x)` for `s, t > 0` and all real `x`. For `x > 0` this is the
Markov property at time `s` for the density of the hitting time of `0`. -/
theorem integral_killedHeatKernel_mul_hittingDensity {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∫ y in Ioi 0, killedHeatKernel s x y * hittingDensity t y = hittingDensity (s + t) x := by
  -- The Gaussian density is symmetric in its mean and its argument, and so is `p*`.
  have hsymm (a b : ℝ) : gaussianPDFReal a s.toNNReal b = gaussianPDFReal b s.toNNReal a := by
    rw [gaussianPDFReal, gaussianPDFReal, sub_sq_comm]
  have hkilled (y : ℝ) : killedHeatKernel s x y = killedHeatKernel s y x := by
    rw [killedHeatKernel_def, killedHeatKernel_def, hsymm x y, hsymm x, gaussianPDFReal_neg]
  simp only [hkilled, mul_comm _ (hittingDensity t _)]
  rw [integral_hittingDensity_mul_killedHeatKernel ht hs, add_comm]

/-! ### Consistency of the marginal densities -/

/-- Integrating out the value at the first time. -/
private theorem integral_excursionDensity_insertNth_zero {p : ℕ} {t : Fin (p + 2) → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (x : Fin (p + 1) → ℝ) :
    ∫ y in Ioi 0, excursionDensity t (Fin.insertNth 0 y x) =
      excursionDensity (Fin.removeNth 0 t) x := by
  have h (y : ℝ) : excursionDensity t (Fin.insertNth 0 y x) =
      2 * √(2 * π) * (∏ i : Fin p,
        killedHeatKernel (t i.succ.succ - t i.castSucc.succ) (x i.castSucc) (x i.succ)) *
        hittingDensity (1 - t (Fin.last (p + 1))) (x (Fin.last p)) *
        (hittingDensity (t 0) y * killedHeatKernel (t 1 - t 0) y (x 0)) := by
    simp only [excursionDensity_def, Fin.prod_univ_succ, Fin.insertNth_zero', Fin.cons_zero,
      Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_last, ← Fin.succ_castSucc,
      Fin.succ_zero_eq_one]
    ring
  simp only [h]
  rw [integral_const_mul, integral_hittingDensity_mul_killedHeatKernel ht0
    (sub_pos.2 (ht Fin.zero_lt_one)), add_sub_cancel, excursionDensity_def]
  simp only [Fin.removeNth_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_last]
  ring

/-- Integrating out the value at the last time. -/
private theorem integral_excursionDensity_insertNth_last {p : ℕ} {t : Fin (p + 2) → ℝ}
    (ht : StrictMono t) (ht1 : t (Fin.last (p + 1)) < 1) (x : Fin (p + 1) → ℝ) :
    ∫ y in Ioi 0, excursionDensity t (Fin.insertNth (Fin.last (p + 1)) y x) =
      excursionDensity (Fin.removeNth (Fin.last (p + 1)) t) x := by
  have h (y : ℝ) : excursionDensity t (Fin.insertNth (Fin.last (p + 1)) y x) =
      2 * √(2 * π) * hittingDensity (t 0) (x 0) * (∏ i : Fin p,
        killedHeatKernel (t i.succ.castSucc - t i.castSucc.castSucc) (x i.castSucc) (x i.succ)) *
        (killedHeatKernel (t (Fin.last (p + 1)) - t (Fin.last p).castSucc) (x (Fin.last p)) y *
          hittingDensity (1 - t (Fin.last (p + 1))) y) := by
    simp only [excursionDensity_def, Fin.prod_univ_castSucc, Fin.insertNth_last', Fin.snoc_last,
      Fin.snoc_castSucc, Fin.succ_last, Fin.succ_castSucc, ← Fin.castSucc_zero]
    ring
  simp only [h]
  rw [integral_const_mul, integral_killedHeatKernel_mul_hittingDensity
    (sub_pos.2 (ht (Fin.castSucc_lt_last _))) (sub_pos.2 ht1), sub_add_sub_cancel',
    excursionDensity_def]
  simp only [Fin.removeNth_apply, Fin.succAbove_last, Fin.castSucc_zero]

/-- Integrating out the value at an interior time. -/
private theorem integral_excursionDensity_insertNth_castSucc_succ {p : ℕ} {t : Fin (p + 2) → ℝ}
    (ht : StrictMono t) (k : Fin p) (x : Fin (p + 1) → ℝ) :
    ∫ y in Ioi 0, excursionDensity t (Fin.insertNth k.castSucc.succ y x) =
      excursionDensity (Fin.removeNth k.castSucc.succ t) x := by
  set i := k.castSucc.succ with hi
  set r : Fin (p + 1) → ℝ := i.removeNth t
  -- The factors away from the time `t i` are those of the density at the remaining times `r`.
  set c := ∏ j ∈ Finset.univ.erase k,
    killedHeatKernel (r j.succ - r j.castSucc) (x j.castSucc) (x j.succ) with hc
  have hrem (j : Fin (p + 1)) : t (i.succAbove j) = r j := (Fin.removeNth_apply _ _ _).symm
  have hprev : k.castSucc.castSucc = i.succAbove k.castSucc := by
    rw [hi, Fin.succ_castSucc, Fin.castSucc_succAbove_castSucc, Fin.succAbove_succ_self]
  have hnext : k.succ.succ = i.succAbove k.succ := by
    rw [hi, Fin.succ_succAbove_succ, Fin.succAbove_castSucc_self]
  have hzero : (0 : Fin (p + 2)) = i.succAbove 0 := (Fin.succ_succAbove_zero _).symm
  have hlast : Fin.last (p + 1) = i.succAbove (Fin.last p) := by
    refine (Fin.succAbove_ne_last_last ?_).symm
    rw [hi, Fin.succ_castSucc]
    exact (Fin.castSucc_lt_last _).ne
  have h (y : ℝ) : excursionDensity t (i.insertNth y x) =
      2 * √(2 * π) * hittingDensity (r 0) (x 0) *
        hittingDensity (1 - r (Fin.last p)) (x (Fin.last p)) * c *
        (killedHeatKernel (t i - r k.castSucc) (x k.castSucc) y *
          killedHeatKernel (r k.succ - t i) y (x k.succ)) := by
    rw [excursionDensity_def, Fin.prod_castSucc_succ_eq_mul_prod_erase
      (fun a b ↦ killedHeatKernel (t b - t a) (i.insertNth (α := fun _ ↦ ℝ) y x a)
        (i.insertNth (α := fun _ ↦ ℝ) y x b)) k, ← hi, hprev, hnext, hzero, hlast]
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, hrem, ← hc]
    ring
  have hlt : r k.castSucc < t i := by
    rw [← hrem, ← hprev]
    exact ht Fin.castSucc_lt_succ
  have hlt' : t i < r k.succ := by
    rw [← hrem, ← hnext]
    exact ht (Fin.succ_lt_succ_iff.2 Fin.castSucc_lt_succ)
  simp only [h]
  rw [integral_const_mul, integral_killedHeatKernel_mul_killedHeatKernel (sub_pos.2 hlt)
    (sub_pos.2 hlt'), sub_add_sub_cancel', excursionDensity_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← hc]
  ring

/-- **Consistency of the marginal densities of the normalized excursion**: for times
`0 < t₀ < ⋯ < t_{p+1} < 1`, integrating the density at these times over the value in `(0, ∞)` at the
time `t i` gives the density at the other times. The other values `x` may be any real numbers. -/
theorem integral_excursionDensity_insertNth {p : ℕ} {t : Fin (p + 2) → ℝ} (ht : StrictMono t)
    (ht0 : 0 < t 0) (ht1 : t (Fin.last (p + 1)) < 1) (i : Fin (p + 2)) (x : Fin (p + 1) → ℝ) :
    ∫ y in Ioi 0, excursionDensity t (i.insertNth y x) = excursionDensity (i.removeNth t) x := by
  cases i using Fin.cases with
  | zero => exact integral_excursionDensity_insertNth_zero ht ht0 x
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact integral_excursionDensity_insertNth_last ht ht1 x
    | cast k => exact integral_excursionDensity_insertNth_castSucc_succ ht k x

/-- The times other than `t i` are still in `(0, 1)`. -/
private theorem removeNth_pos_and_lt_one {p : ℕ} {t : Fin (p + 2) → ℝ} (ht : StrictMono t)
    (ht0 : 0 < t 0) (ht1 : t (Fin.last (p + 1)) < 1) (i : Fin (p + 2)) :
    0 < i.removeNth t 0 ∧ i.removeNth t (Fin.last p) < 1 := by
  rw [Fin.removeNth_apply, Fin.removeNth_apply]
  exact ⟨ht0.trans_le (ht.monotone (Fin.zero_le _)),
    (ht.monotone (Fin.le_last _)).trans_lt ht1⟩

/-- **Consistency of the marginals of the normalized excursion**: for times
`0 < t₀ < ⋯ < t_{p+1} < 1`, the measure on `(0, ∞)^(p+2)` with the density at these times projects,
when the coordinate `i` is forgotten, to the measure with the density at the times other than
`t i`. -/
theorem map_removeNth_withDensity_excursionDensity {p : ℕ} {t : Fin (p + 2) → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht1 : t (Fin.last (p + 1)) < 1) (i : Fin (p + 2)) :
    ((volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (excursionDensity t x)).map i.removeNth =
      (volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (excursionDensity (i.removeNth t) x) := by
  obtain ⟨hr0, hr1⟩ := removeNth_pos_and_lt_one ht ht0 ht1 i
  simp only [volume_pi, Measure.restrict_pi_pi]
  rw [Measure.map_removeNth_withDensity_pi _ _ (by fun_prop)]
  refine withDensity_congr_ae ?_
  rw [← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
  have hx' (j) : 0 < x j := hx j (mem_univ j)
  -- The integral over the coordinate `i` is positive, so the integrand is integrable.
  have hpos := excursionDensity_pos (ht.removeNth i) hr0 hr1 hx'
  have hint := integral_excursionDensity_insertNth ht ht0 ht1 i x
  rw [← hint, ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (hint ▸ hpos.ne'))]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  refine (excursionDensity_pos ht ht0 ht1 (i.forall_iff_succAbove.2 ?_)).le
  simpa using ⟨hy, hx'⟩

/-- **The marginal densities of the normalized excursion have total mass `1`**, for every number of
times `0 < t₀ < ⋯ < t_p < 1`. -/
theorem lintegral_excursionDensity {p : ℕ} {t : Fin (p + 1) → ℝ} (ht : StrictMono t)
    (ht0 : 0 < t 0) (ht1 : t (Fin.last p) < 1) :
    ∫⁻ x in univ.pi fun _ ↦ Ioi (0 : ℝ), ENNReal.ofReal (excursionDensity t x) = 1 := by
  induction p with
  | zero =>
    have hconst : t = fun _ ↦ t 0 := funext fun i ↦ congrArg t (Fin.fin_one_eq_zero i)
    rw [hconst]
    exact lintegral_excursionDensity_fin_one ht0 ht1
  | succ p ih =>
    -- Forget the first time: the projection preserves the total mass.
    obtain ⟨hr0, hr1⟩ := removeNth_pos_and_lt_one ht ht0 ht1 0
    have h := congrArg (· univ) (map_removeNth_withDensity_excursionDensity ht ht0 ht1 0)
    simp only [Measure.map_apply (Fin.measurable_removeNth _) .univ, preimage_univ,
      withDensity_apply _ .univ, Measure.restrict_univ] at h
    rw [h]
    exact ih (ht.removeNth 0) hr0 hr1

end TauCeti
