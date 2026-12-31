/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.Improper.Decay
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The initial value theorem for the improper Laplace transform

Let the Laplace integral of `f : ℝ → E`, with values in a complex Banach space, converge at some
point `s₀` as an improper integral, and let `F(s) = ∫₀^∞ e^{-st} f(t) dt` for `Re s > Re s₀`. If
`t^{-ν} f(t) → A` as `t → 0+` for a complex `ν`, then

`s^{ν + 1} F(s) → Γ(ν + 1) A` as `s → ∞`

in every sector `δ |s| ≤ Re s` with `δ > 0`. Powers are principal. The interest is in `Re ν > -1`:
for `Re ν ≤ -1` the local integrability of `f` at `0` forces `A = 0`. For `ν = 0` this is the
initial value theorem: if `f(0+)` exists, then `s F(s) → f(0+)`.

The remainder `r(t) = f(t) - t^ν A` is `o(t^{Re ν})` as `t → 0+`, and the transform of `t^ν A` is
`Γ(ν + 1) s^{-(ν + 1)} A`, so the theorem follows from its little-o form: if `f(t) = o(t^a)` as
`t → 0+` for a real `a > -1`, then `F(s) = o(|s|^{-(a + 1)})` in the sector. For that, the integral
is split at a small `η`. On `(0, η)` the bound `‖f(t)‖ ≤ ε t^a` gives at most
`ε Γ(a + 1) (Re s)^{-(a + 1)}`, and `Re s ≥ δ |s|`. The integral over `(η, ∞)` need not converge
absolutely; it is the error of the transform truncated at `η`, which is `O(e^{-δη|s|/2})` by
`TauCeti.HasImproperLaplace.norm_improperLaplace_sub_intervalIntegral_le`.

The restriction to sectors is needed: `f = 1` on `[0, 1]` and `f = 0` elsewhere has `f(0+) = 1` and
`s F(s) = 1 - e^{-s}`, which has no limit as `s → ∞` along the imaginary axis. There is no converse:
for `f(t) = (πt)^{-1/2} cos(1/t)` one has `s^{1/2} F(s) → 0` in every sector, while `t^{1/2} f(t)`
has no limit as `t → 0+` (Doetsch, p. 226).

## Main results

* `TauCeti.isLittleO_improperLaplace_sector`: the little-o form, for every real `a`.
* `TauCeti.ImproperLaplaceConvergent.tendsto_cpow_smul_improperLaplace`: the Abelian theorem at
  infinity, in sectors.
* `TauCeti.ImproperLaplaceConvergent.tendsto_smul_improperLaplace`: the initial value theorem.

The theorem at the origin is `TauCeti.tendsto_cpow_smul_setIntegral_cexp_neg_mul_smul_nhdsZero`,
whose reduction to a remainder is followed here.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorems 33.3 and 33.4, p. 226.
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-Valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser (2011), Propositions 4.1.3 and 4.1.4(b), p. 246, for
  real `s`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {s₀ : ℂ} {δ : ℝ}

/-- In a sector `δ |s| ≤ Re s`, the improper transform differs from the transform truncated at
`T > 0` by less than every power of `|s|`. -/
private theorem ImproperLaplaceConvergent.isLittleO_sub_truncation_sector
    (hf : ImproperLaplaceConvergent f s₀) (hδ : 0 < δ) {T : ℝ} (hT : 0 < T) (p : ℝ) :
    (fun s : ℂ ↦ improperLaplace f s - ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t)
      =o[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}] fun s ↦ ‖s‖ ^ p := by
  have h := hf.hasImproperLaplace
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (C * (1 + 4 / δ)) ?_)
    ((isLittleO_exp_neg_mul_rpow_atTop (mul_pos (half_pos hδ) hT) p).comp_tendsto hnorm)
  filter_upwards [hnorm.eventually_gt_atTop 0, hnorm.eventually_ge_atTop ‖s₀‖,
    hnorm.eventually_ge_atTop (2 * ‖s₀‖ / δ), mem_inf_of_right (mem_principal_self _)]
    with s hs hs1 hs2 hsδ
  -- far out in the sector, `Re (s - s₀) ≥ δ |s| / 2` and `|s - s₀| ≤ 2 |s|`
  rw [div_le_iff₀ hδ] at hs2
  have hre : s₀.re + δ / 2 * ‖s‖ ≤ s.re := by
    linarith [hsδ, re_le_norm s₀]
  refine (h.norm_improperLaplace_sub_intervalIntegral_le hC (mul_pos (half_pos hδ) hs) hre
    (R := 2 * ‖s‖) ((norm_sub_le s s₀).trans (by linarith)) hT.le).trans_eq ?_
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 2
  · field_simp
    norm_num
  · ring

/-- `isLittleO_improperLaplace_sector` for `a > -1`, when the transform converges somewhere. -/
private theorem ImproperLaplaceConvergent.isLittleO_improperLaplace_sector_of_neg_one_lt
    (hf : ImproperLaplaceConvergent f s₀) {a : ℝ} (ha : -1 < a)
    (h0 : f =o[𝓝[>] 0] fun t ↦ t ^ a) (hδ : 0 < δ) :
    improperLaplace f =o[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}]
      fun s ↦ ‖s‖ ^ (-(a + 1)) := by
  have ha' : 0 < a + 1 := by linarith
  set K := Real.Gamma (a + 1) * δ ^ (-(a + 1))
  have hK : 0 < K := mul_pos (Real.Gamma_pos_of_pos ha') (Real.rpow_pos_of_pos hδ _)
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  -- choose `η` with `‖f(t)‖ ≤ ε t^a` on `(0, η]`, where `ε K = c / 2`
  have hε : 0 < c / (2 * K) := by positivity
  obtain ⟨η, hη0, hη⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h0.bound hε)
  have hfη (t : ℝ) (ht : t ∈ Ioc 0 η) : ‖‖f t‖‖ ≤ c / (2 * K) * t ^ (a + 1 - 1) := by
    have h : ‖f t‖ ≤ c / (2 * K) * ‖t ^ a‖ := hη ht
    rwa [norm_norm, add_sub_cancel_right, ← Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le a)]
  filter_upwards [(hf.isLittleO_sub_truncation_sector hδ hη0 (-(a + 1))).bound (half_pos hc),
    mem_inf_of_left (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
    mem_inf_of_right (mem_principal_self _)] with s htail hs0 hsδ
  have hs : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hre : 0 < s.re := (mul_pos hδ hs).trans_le hsδ
  rw [Real.norm_of_nonneg (by positivity)] at htail ⊢
  -- the integral over `(0, η)`
  have hhead : ‖∫ t in (0 : ℝ)..η, cexp (-s * t) • f t‖ ≤ c / 2 * ‖s‖ ^ (-(a + 1)) := by
    rw [intervalIntegral.integral_of_le (le_of_lt hη0)]
    calc ‖∫ t in Ioc 0 η, cexp (-s * t) • f t‖
        ≤ ∫ t in Ioc 0 η, ‖cexp (-s * t) • f t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Ioc 0 η, Real.exp (-s.re * t) • ‖f t‖ := by
          simp only [norm_smul, norm_exp, smul_eq_mul, neg_mul, neg_re, re_mul_ofReal]
      _ ≤ c / (2 * K) * Real.Gamma (a + 1) * s.re ^ (-(a + 1)) :=
          (le_abs_self _).trans (norm_setIntegral_Ioc_exp_neg_mul_smul_le ha' hre hε.le hfη)
      _ ≤ c / (2 * K) * Real.Gamma (a + 1) * (δ * ‖s‖) ^ (-(a + 1)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (mul_pos hδ hs) hsδ (neg_nonpos.mpr ha'.le))
            (mul_nonneg hε.le (Real.Gamma_pos_of_pos ha').le)
      _ = c / (2 * K) * K * ‖s‖ ^ (-(a + 1)) := by
          rw [Real.mul_rpow hδ.le hs.le]
          ring
      _ = c / 2 * ‖s‖ ^ (-(a + 1)) := by field_simp
  calc ‖improperLaplace f s‖
      ≤ ‖improperLaplace f s - ∫ t in (0 : ℝ)..η, cexp (-s * t) • f t‖ +
          ‖∫ t in (0 : ℝ)..η, cexp (-s * t) • f t‖ := norm_le_norm_sub_add _ _
    _ ≤ c / 2 * ‖s‖ ^ (-(a + 1)) + c / 2 * ‖s‖ ^ (-(a + 1)) := add_le_add htail hhead
    _ = c * ‖s‖ ^ (-(a + 1)) := by ring

/-- **The Abelian theorem at infinity, little-o form.** If `f(t) = o(t^a)` as `t → 0+`, then
`improperLaplace f s = o(|s|^{-(a + 1)})` as `s → ∞` in every sector `δ |s| ≤ Re s`, `δ > 0`. If the
improper Laplace integral of `f` converges at no point, then `improperLaplace f` is `0` by
definition; for `a ≤ -1` the statement is weaker than
`TauCeti.ImproperLaplaceConvergent.tendsto_improperLaplace_sector`. -/
theorem isLittleO_improperLaplace_sector {a : ℝ} (h0 : f =o[𝓝[>] 0] fun t ↦ t ^ a) (hδ : 0 < δ) :
    improperLaplace f =o[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}]
      fun s ↦ ‖s‖ ^ (-(a + 1)) := by
  by_cases hf : ∃ s₀, ImproperLaplaceConvergent f s₀
  swap
  · exact (isLittleO_zero _ _).congr_left fun s ↦
      (improperLaplace_of_not_improperLaplaceConvergent (not_exists.mp hf s)).symm
  obtain ⟨s₀, hf⟩ := hf
  rcases lt_or_ge (-1) a with ha | ha
  · exact hf.isLittleO_improperLaplace_sector_of_neg_one_lt ha h0 hδ
  refine ((isLittleO_one_iff ℝ).mpr (by simpa using hf.tendsto_improperLaplace_sector 0 hδ))
    |>.trans_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [((tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left)
    |>.eventually_ge_atTop 1] with s hs
  have h1 := Real.one_le_rpow hs (by linarith : 0 ≤ -(a + 1))
  rwa [norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans h1)]

/-- The improper transform of `t^ν A` on `Re s > 0`, where `A` is the limit of `t^{-ν} f(t)` as
`t → 0+` for a locally integrable `f`. For `Re ν ≤ -1` this forces `A = 0`. -/
private theorem hasImproperLaplace_cpow_smul {ν s : ℂ} {A : E} (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) (𝓝[>] 0) (𝓝 A)) (hs : 0 < s.re) :
    HasImproperLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν • A) s
      ((Gamma (ν + 1) * s ^ (-(ν + 1))) • A) := by
  rcases lt_or_ge (-1) ν.re with hν | hν
  · have hν' : 0 < (ν + 1).re := by simpa using neg_lt_iff_pos_add.mp hν
    simpa using (((ContinuousLinearMap.id ℂ ℂ).smulRight A).hasLaplace
      (hasLaplace_cpow_sub_one hν' hs)).hasImproperLaplace
  · obtain rfl := ((hf 0 self_mem_Ici).filter_mono
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)).eq_zero_of_tendsto_cpow_neg_smul hν hA
    simpa [Pi.zero_def] using (hasLaplace_zero (E := E) s).hasImproperLaplace

/-- **The Abelian theorem at infinity** (Doetsch, Theorems 33.3 and 33.4). If the improper Laplace
integral of `f` converges at some point and `t^{-ν} f(t) → A` as `t → 0+`, then
`s^{ν + 1} improperLaplace f s → Γ(ν + 1) A` as `s → ∞` in every sector `δ |s| ≤ Re s`, `δ > 0`.
For `Re ν ≤ -1` the hypotheses imply `A = 0`, and both sides are `0` in the limit. -/
theorem ImproperLaplaceConvergent.tendsto_cpow_smul_improperLaplace {ν : ℂ} {A : E}
    (hf : ImproperLaplaceConvergent f s₀)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) (𝓝[>] 0) (𝓝 A)) (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ s ^ (ν + 1) • improperLaplace f s)
      (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) (𝓝 (Gamma (ν + 1) • A)) := by
  set l := cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}
  have hνre : (ν + 1).re = ν.re + 1 := by simp
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) l atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  have hre : Tendsto re l atTop := tendsto_atTop_mono' l
    (mem_inf_of_right (mem_principal_self _)) (hnorm.const_mul_atTop hδ)
  -- the remainder `r(t) = f(t) - t^ν A = t^ν (t^{-ν} f(t) - A)` is `o(t^{Re ν})`
  have hrO : (f - fun t : ℝ ↦ (t : ℂ) ^ ν • A) =o[𝓝[>] 0] fun t ↦ t ^ ν.re := by
    have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    refine ((isTheta_ofReal_cpow_rpow ht0 ν).isBigO.smul_isLittleO
      ((isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hA))).congr' ?_ (by simp)
    filter_upwards [ht0] with t ht
    rw [smul_sub, smul_smul, ← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), add_neg_cancel, cpow_zero,
      one_smul, Pi.sub_apply]
  have hRO := isLittleO_improperLaplace_sector hrO hδ
  -- `s^{ν + 1}` times the transform of `r` tends to `0`
  have hpow : (fun s : ℂ ↦ s ^ (ν + 1)) =O[l] fun s ↦ ‖s‖ ^ (ν.re + 1) := by
    refine IsBigO.of_bound (Real.exp (Real.pi * |(ν + 1).im|)) (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_comm, ← hνre]
    exact Complex.norm_cpow_le_mul_exp s (ν + 1)
  have h0 : Tendsto (fun s : ℂ ↦ s ^ (ν + 1) •
      improperLaplace (f - fun t : ℝ ↦ (t : ℂ) ^ ν • A) s) l (𝓝 0) := by
    refine (isLittleO_one_iff ℝ).mp ((hpow.smul_isLittleO hRO).congr' EventuallyEq.rfl ?_)
    filter_upwards [hnorm.eventually_gt_atTop 0] with s hs
    rw [smul_eq_mul, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  rw [← zero_add (Gamma (ν + 1) • A)]
  refine (h0.add_const (Gamma (ν + 1) • A)).congr' ?_
  filter_upwards [hre.eventually_gt_atTop s₀.re, hre.eventually_gt_atTop 0] with s hs₀ hs
  have hs0 : s ^ (ν + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl fun h ↦ by simp [h] at hs)
  have hr := (hf.of_re_lt hs₀).hasImproperLaplace.sub
    (hasImproperLaplace_cpow_smul hf.hasImproperLaplace.locallyIntegrableOn hA hs)
  rw [hr.improperLaplace_eq, smul_sub, smul_smul, mul_left_comm, cpow_neg,
    mul_inv_cancel₀ hs0, mul_one, sub_add_cancel]

/-- **The initial value theorem** (Doetsch, Theorem 33.4). If the improper Laplace integral of `f`
converges at some point and `f(t) → A` as `t → 0+`, then `s improperLaplace f s → A` as `s → ∞` in
every sector `δ |s| ≤ Re s`, `δ > 0`. -/
theorem ImproperLaplaceConvergent.tendsto_smul_improperLaplace {A : E}
    (hf : ImproperLaplaceConvergent f s₀) (hA : Tendsto f (𝓝[>] 0) (𝓝 A)) (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ s • improperLaplace f s)
      (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) (𝓝 A) := by
  simpa using hf.tendsto_cpow_smul_improperLaplace (ν := 0) (by simpa using hA) hδ

end TauCeti
