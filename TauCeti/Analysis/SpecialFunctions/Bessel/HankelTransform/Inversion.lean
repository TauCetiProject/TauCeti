/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
import TauCeti.Analysis.Calculus.Hadamard.CompactSupport
public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Finite
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Decay
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Laguerre
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Operational
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Parseval
import TauCeti.Analysis.SpecialFunctions.Bessel.LommelIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Function.L1Space.Star
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Inversion of the Hankel transform

For real `ν > -1` and a smooth function `φ` with compact support in `(0, ∞)`, the Hankel transform
`H_ν φ(k) = ∫₀^∞ φ(r) J_ν(k r) r dr` satisfies `H_ν (H_ν φ) = φ` on `(0, ∞)`
(`TauCeti.hankelTransform_hankelTransform`) and the Plancherel formula
`∫₀^∞ |H_ν φ(k)|² k dk = ∫₀^∞ |φ(r)|² r dr` (`TauCeti.lintegral_hankelTransform`).

The proof uses no regularization. If `φ(1) = 0`, then `φ(r) = (r² - 1) χ(r)` with `χ` smooth and of
compact support in `(0, ∞)`, and by Lommel's integral
`∫₀^K H_ν φ(k) J_ν(k) k dk = K (J_ν(K) H_{ν+1}(r χ)(K) - J_{ν+1}(K) H_ν χ(K))`,
which tends to `0` as `K → ∞` by the decay of Hankel transforms. So `H_ν (H_ν φ)(1) = c φ(1)` with a
constant `c` that does not depend on `φ`, and by dilations `H_ν (H_ν φ) = c φ`. The Parseval
relation with the function `r^ν e^{-r²/2}`, which is its own Hankel transform
(degree zero of `TauCeti.hankelTransform_laguerre`), gives `c = 1`.

## Main results

* `TauCeti.hankelTransform_hankelTransform`: Hankel inversion.
* `TauCeti.lintegral_hankelTransform`: the Plancherel formula.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.4.2 (4)–(5), p. 196, and Vol. 2, Kluwer, 1993, §10.2.6 (3)–(5), p. 186.
* *NIST Digital Library of Mathematical Functions*, 10.22.51, <https://dlmf.nist.gov/10.22>, for the
  transform of `r^ν e^{-r²/2}`.

The statements of the inversion and Plancherel theorems follow B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/MotionGroups/Hankel.lean`, where they have no
proof.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

namespace TauCeti

variable {ν : ℝ} {φ : ℝ → ℂ}

/-! ### The iterated transform is a multiple of the function -/

/-- The truncated kernel belongs to the weighted space. -/
private theorem integrableOn_weight_mul_indicator_besselJ (hν : -1 < ν) (K : ℝ) :
    IntegrableOn (fun k ↦ (((k ^ ν + 1) * k : ℝ) : ℂ) *
      (Ioc 0 K).indicator (fun k : ℝ ↦ besselJ ν k) k) (Ioi 0) := by
  obtain ⟨A, -, hA⟩ := exists_norm_besselJ_le ν
  simp only [ofReal_re] at hA
  have h : IntegrableOn (fun k : ℝ ↦ (((k ^ ν + 1) * k : ℝ) : ℂ) * besselJ ν k) (Ioc 0 K) := by
    refine integrableOn_Ioc_weight_mul_of_norm_le (D := A) hν
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    simpa only [abs_of_pos hk.1] using hA k
  refine ((integrable_indicator_iff measurableSet_Ioc).2 h).integrableOn.congr_fun
    (fun k _ ↦ ?_) measurableSet_Ioi
  by_cases hk : k ∈ Ioc 0 K <;> simp [hk]

private theorem integral_indicator_Ioc {K : ℝ} (hK : 0 ≤ K) (f : ℝ → ℂ) :
    ∫ k in Ioi (0 : ℝ), (Ioc 0 K).indicator f k = ∫ k in (0 : ℝ)..K, f k := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le hK]

/-- Cutting off a profile on `(0, K]` gives its finite Hankel transform. -/
theorem hankelTransform_indicator_Ioc (μ : ℂ) {K : ℝ} (hK : 0 ≤ K) (f : ℝ → ℂ) (r : ℝ) :
    hankelTransform μ ((Ioc 0 K).indicator f) r = finiteHankelTransform μ K f r := by
  rw [hankelTransform_def, finiteHankelTransform_def]
  simp only [← indicator_mul_left _ _ (fun k : ℝ ↦ besselJ μ (r * k)),
    ← indicator_mul_left _ _ (fun k : ℝ ↦ (k : ℂ)), integral_indicator_Ioc hK]

/-- Lommel's integral as a Hankel transform of the truncated kernel. -/
private theorem sq_sub_one_mul_hankelTransform_indicator_besselJ (hν : -1 < ν) {K : ℝ}
    (hK : 0 ≤ K) (r : ℝ) :
    ((r : ℂ) ^ 2 - 1) * hankelTransform ν ((Ioc 0 K).indicator fun k : ℝ ↦ besselJ ν k) r =
      K * (r * besselJ (ν + 1) (r * K) * besselJ ν K - besselJ ν (r * K) * besselJ (ν + 1) K) := by
  have h := sq_sub_sq_mul_integral_mul_besselJ_mul_besselJ (ν := (ν : ℂ)) (Or.inl (by simpa))
    r 1 K
  simp only [one_pow, one_mul] at h
  rw [← h, hankelTransform_indicator_Ioc _ hK, finiteHankelTransform_def]
  congr 1
  exact intervalIntegral.integral_congr fun k _ ↦ by ring

/-- **The truncated iterated transform.** For `φ(r) = (r² - 1) χ(r)`, Lommel's integral gives
`∫₀^K H_ν φ(k) J_ν(k) k dk = K (J_ν(K) H_{ν+1}(r χ)(K) - J_{ν+1}(K) H_ν χ(K))`. -/
private theorem finiteHankelTransform_hankelTransform (hν : -1 < ν) {χ : ℝ → ℂ}
    (hχ : ContinuousOn χ (tsupport χ)) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioi 0)
    {K : ℝ} (hK : 0 ≤ K) :
    finiteHankelTransform ν K (hankelTransform ν fun r ↦ ((r : ℂ) ^ 2 - 1) * χ r) 1 =
      K * (besselJ ν K * hankelTransform (ν + 1) (fun r ↦ r * χ r) K) -
        K * (besselJ (ν + 1) K * hankelTransform ν χ K) := by
  -- The support of `p χ` is contained in that of `χ`.
  have hsub (p : ℝ → ℂ) : tsupport (fun r ↦ p r * χ r) ⊆ tsupport χ := tsupport_mul_subset_right
  have hf := integrableOn_weight_mul_of_hasCompactSupport ν
    (φ := fun r ↦ ((r : ℂ) ^ 2 - 1) * χ r)
    ((by fun_prop : Continuous fun r : ℝ ↦ (r : ℂ) ^ 2 - 1).continuousOn.mul (hχ.mono (hsub _)))
    hc.mul_left ((hsub _).trans hs)
  have hP := integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight
    (ν := (ν : ℂ)) (f := fun r ↦ ((r : ℂ) ^ 2 - 1) * χ r)
    (g := (Ioc 0 K).indicator fun k : ℝ ↦ besselJ ν k) (by simpa only [ofReal_re] using hf)
    (by simpa only [ofReal_re] using integrableOn_weight_mul_indicator_besselJ hν K)
  conv_rhs at hP =>
    simp only [← indicator_mul_right, ← indicator_mul_left]
  rw [finiteHankelTransform_def]
  simp only [ofReal_one, one_mul]
  rw [integral_indicator_Ioc hK] at hP
  have h1 := integrableOn_hankelIntegrand_of_hasCompactSupport (ν + 1) K
    (f := fun r ↦ r * χ r) (continuous_ofReal.continuousOn.mul (hχ.mono (hsub _)))
    hc.mul_left ((hsub _).trans hs)
  have h2 := integrableOn_hankelIntegrand_of_hasCompactSupport ν K hχ hc hs
  rw [← hP]
  conv_rhs =>
    simp only [hankelTransform_def, ← mul_assoc (K : ℂ), ← integral_const_mul]
    rw [← integral_sub (h1.const_mul _) (h2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [mul_right_comm _ (χ r), sq_sub_one_mul_hankelTransform_indicator_besselJ hν hK,
    mul_comm (r : ℂ) K]
  ring

/-- If a smooth function compactly supported in `(0, ∞)` vanishes at one, it factors there
as `(r² - 1) χ(r)` with `χ` smooth there and compactly supported in that interval. -/
private theorem exists_eq_sq_sub_one_mul (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) (h1 : φ 1 = 0) :
    ∃ χ : ℝ → ℂ, ContDiffOn ℝ ∞ χ (Ioi 0) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioi 0 ∧
      ∀ r, 0 < r → φ r = ((r : ℂ) ^ 2 - 1) * χ r := by
  obtain ⟨g, hg, hsub, he⟩ := hc.exists_contDiff_eq_sub_smul (k := ⊤) (by simpa) h1
  let χ (r : ℝ) := ((r : ℂ) + 1)⁻¹ * g r
  have ht : tsupport χ ⊆ tsupport φ := tsupport_mul_subset_right.trans hsub
  have hn (r : ℝ) (hr : 0 < r) : (r : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by linarith : r + 1 ≠ 0)
  refine ⟨χ, ((ofRealCLM.contDiff.add contDiff_const).contDiffOn.inv hn).mul hg.contDiffOn,
    hc.isCompact.of_isClosed_subset (isClosed_tsupport χ) ht, ht.trans hs, fun r hr ↦ ?_⟩
  rw [he, real_smul, ofReal_sub, ofReal_one]
  unfold χ
  have := hn r hr
  field_simp
  ring

/-- For `ν > -1`, iteration preserves vanishing at one for smooth data compactly supported
in `(0, ∞)`. -/
private theorem hankelTransform_hankelTransform_one_eq_zero (hν : -1 < ν) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) (h1 : φ 1 = 0) :
    hankelTransform ν (hankelTransform ν φ) 1 = 0 := by
  obtain ⟨χ, hχ, hχc, hχs, hφχ⟩ := exists_eq_sq_sub_one_mul hφ hc hs h1
  have hsub : tsupport (fun r : ℝ ↦ (r : ℂ) * χ r) ⊆ tsupport χ := tsupport_mul_subset_right
  have hint := integrableOn_hankelIntegrand_of_weight (ν := (ν : ℂ))
    (integrableOn_weight_mul_hankelTransform (ν := (ν : ℂ))
      (by simpa only [ofReal_re] using hν)
      hφ.contDiffOn hc hs) 1
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  rw [hankelTransform_def]
  have hdecay (σ : ℂ) {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hfs : tsupport f ⊆ tsupport χ) :
      hankelTransform σ f =o[atTop] fun K : ℝ ↦ K ^ (-(1 / 2) : ℝ) :=
    (isBigO_hankelTransform_atTop σ 1 (contDiffOn_infty.1 hf (2 * 1))
      (hχc.isCompact.of_isClosed_subset (isClosed_tsupport _) hfs)
        (hfs.trans hχs)).trans_isLittleO (isLittleO_rpow_rpow_atTop (by norm_num))
  refine tendsto_nhds_unique hlim (((tendsto_mul_besselJ_mul ν (hdecay (ν + 1)
    (f := fun r ↦ r * χ r) (ofRealCLM.contDiff.contDiffOn.mul hχ) hsub)).sub
    (tendsto_mul_besselJ_mul (ν + 1) (hdecay ν hχ subset_rfl))).congr' ?_ |>.trans_eq ?_)
  · filter_upwards [eventually_gt_atTop 0] with K hK
    rw [← finiteHankelTransform_hankelTransform hν (hχ.continuousOn.mono hχs) hχc hχs hK.le, id,
      finiteHankelTransform_def, ← hankelTransform_congr_ae ν
        ((ae_restrict_mem measurableSet_Ioi).mono hφχ)]
  · rw [sub_zero]

/-- A nonnegative smooth function with compact support in `(0, ∞)` and value `1` at `1`. -/
private theorem exists_bump : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ (fun r ↦ (ψ r : ℂ)) ∧
    HasCompactSupport (fun r ↦ (ψ r : ℂ)) ∧ tsupport (fun r ↦ (ψ r : ℂ)) ⊆ Ioi 0 ∧
      (∀ r, 0 ≤ ψ r) ∧ ψ 1 = 1 := by
  obtain ⟨ψ, hs, hc, hψ, h0, h1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Ioi_mem_nhds (one_pos : (0 : ℝ) < 1))
  have hsub : tsupport (fun r ↦ (ψ r : ℂ)) ⊆ tsupport ψ :=
    tsupport_comp_subset ofReal_zero ψ
  exact ⟨ψ, ofRealCLM.contDiff.comp hψ, hc.comp_left ofReal_zero, hsub.trans hs,
    fun r ↦ (h0 (mem_range_self r)).1, h1⟩

private theorem hankelTransform_add_smul {μ : ℂ} {f g : ℝ → ℂ} {k : ℝ} (c : ℂ)
    (hf : IntegrableOn (fun r ↦ f r * besselJ μ (k * r) * r) (Ioi 0))
    (hg : IntegrableOn (fun r ↦ g r * besselJ μ (k * r) * r) (Ioi 0)) :
    hankelTransform μ (f + c • g) k = hankelTransform μ f k + c * hankelTransform μ g k := by
  rw [hankelTransform_add hf, hankelTransform_smul]
  simpa only [IntegrableOn, Pi.smul_apply, smul_eq_mul, mul_assoc] using hg.const_mul c

/-- For `ν > -1` there is a constant `c` with `H_ν (H_ν φ) = c φ` on `(0, ∞)` for all smooth `φ`
with compact support in `(0, ∞)`. -/
private theorem exists_hankelTransform_hankelTransform_eq_mul (hν : -1 < ν) :
    ∃ c : ℂ, ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      ∀ r : ℝ, 0 < r → hankelTransform ν (hankelTransform ν φ) r = c * φ r := by
  obtain ⟨ψ, hψ, hψc, hψs, -, hψ1⟩ := exists_bump
  refine ⟨hankelTransform ν (hankelTransform ν fun r ↦ (ψ r : ℂ)) 1, fun φ hφ hc hs r hr ↦ ?_⟩
  -- The dilation `φr` takes `r` to `1`.
  let φr (s : ℝ) : ℂ := φ (r * s)
  have hφr : ContDiff ℝ ∞ φr := hφ.comp (contDiff_const.mul contDiff_id)
  have hφrc : HasCompactSupport φr :=
    hc.comp_homeomorph (Homeomorph.mulLeft₀ r hr.ne')
  have hφrs : tsupport φr ⊆ Ioi 0 := fun s hs' ↦ by
    have h := hs (tsupport_comp_subset_preimage φ (f := fun s ↦ r * s) (by fun_prop) hs')
    exact pos_of_mul_pos_right h hr.le
  -- Subtract the multiple of the bump function with the same value at `1`.
  let χ : ℝ → ℂ := φr + (-φ r) • fun s ↦ (ψ s : ℂ)
  have hsub : tsupport ((-φ r) • fun s ↦ (ψ s : ℂ)) ⊆ tsupport fun s ↦ (ψ s : ℂ) :=
    tsupport_smul_subset_right (fun _ ↦ -φ r) _
  have h0 : hankelTransform ν (hankelTransform ν χ) 1 = 0 := by
    refine hankelTransform_hankelTransform_one_eq_zero hν (hφr.add (contDiff_const.smul hψ))
      (hφrc.add hψc.smul_left) ((tsupport_add _ _).trans (union_subset hφrs (hsub.trans hψs))) ?_
    simp [χ, φr, hψ1]
  have h1 : hankelTransform ν χ =
      hankelTransform ν φr + (-φ r) • hankelTransform ν fun s ↦ (ψ s : ℂ) := by
    funext k
    exact hankelTransform_add_smul _
      (Complex.integrableOn_hankelIntegrand_of_hasCompactSupport ν k hφr.continuous.continuousOn
        hφrc hφrs)
      (Complex.integrableOn_hankelIntegrand_of_hasCompactSupport ν k hψ.continuous.continuousOn
        hψc hψs)
  have hi {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hfs : tsupport f ⊆ Ioi 0) := integrableOn_hankelIntegrand_of_weight (ν := (ν : ℂ))
    (integrableOn_weight_mul_hankelTransform (ν := (ν : ℂ))
      (by simpa only [ofReal_re] using hν)
      hf.contDiffOn hfc hfs) 1
  rw [h1, hankelTransform_add_smul _ (hi hφr hφrc hφrs) (hi hψ hψc hψs),
    hankelTransform_hankelTransform_comp_mul_left _ _ hr] at h0
  linear_combination h0

/-! ### Inversion and Plancherel -/

/-- A nonnegative bump supported in `(0, ∞)` with value one at one has nonzero integral
against `r^ν e^{-r²/2} r`. -/
private theorem integral_bump_mul_ne_zero {ψ : ℝ → ℝ} (hψ : Continuous fun r ↦ (ψ r : ℂ))
    (hc : HasCompactSupport fun r ↦ (ψ r : ℂ)) (hs : tsupport (fun r ↦ (ψ r : ℂ)) ⊆ Ioi 0)
    (h0 : ∀ r, 0 ≤ ψ r) (h1 : ψ 1 = 1) :
    ∫ r in Ioi (0 : ℝ), (ψ r : ℂ) * ((r ^ ν * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) * r ≠
      0 := by
  let G (r : ℝ) : ℝ := ψ r * (r ^ ν * Real.exp (-r ^ 2 / 2)) * r
  have hψr : Continuous ψ := (continuous_re.comp hψ).congr fun r ↦ ofReal_re _
  have hG : ContinuousOn G (Ioi 0) :=
    (hψr.continuousOn.mul ((continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne').mul
      (by fun_prop))).mul continuousOn_id
  have hint : IntegrableOn G (Ioi 0) := (((hG.mono hs).integrableOn_compact
    hc.isCompact).integrable_of_forall_notMem_eq_zero fun r hr ↦ by
      have h : ψ r = 0 := ofReal_eq_zero.1
        (image_eq_zero_of_notMem_tsupport (f := fun r ↦ (ψ r : ℂ)) hr)
      simp [G, h]).integrableOn
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), G r := by
    refine hG.setIntegral_pos_of_mem_closure_interior hint ?_ (mem_Ioi.mpr one_pos) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have := mem_Ioi.mp hr
      have := h0 r
      change 0 ≤ ψ r * (r ^ ν * Real.exp (-r ^ 2 / 2)) * r
      positivity
    · rw [isOpen_Ioi.interior_eq]
      exact subset_closure one_pos
    · simp [G, h1, Real.exp_pos]
  have h : ∫ r in Ioi (0 : ℝ), (ψ r : ℂ) * ((r ^ ν * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
      r = ((∫ r in Ioi (0 : ℝ), G r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [G, ofReal_mul]
  rw [h]
  exact ofReal_ne_zero.2 hpos.ne'

/-- The function `r^ν e^{-r²/2}` is integrable with weight `(r^ν + 1) r` for `ν > -1`. -/
private theorem integrableOn_rpow_add_one_mul_mul_rpow_mul_exp_neg_sq_div_two
    {ν : ℝ} (hν : -1 < ν) :
    IntegrableOn (fun r ↦ (((r ^ ν + 1) * r : ℝ) : ℂ) *
      ((r ^ ν * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ)) (Ioi 0) := by
  have h (s : ℝ) (hs : -1 < s) :
      IntegrableOn (fun r : ℝ ↦ r ^ s * Real.exp (-r ^ 2 / 2)) (Ioi 0) := by
    simpa only [neg_mul, one_div_mul_eq_div, neg_div] using
      integrableOn_rpow_mul_exp_neg_mul_sq one_half_pos hs
  refine IntegrableOn.congr_fun (ofRealCLM.integrable_comp ((h (2 * ν + 1) (by linarith)).add
    (h (ν + 1) (by linarith)))) (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  simp only [ofRealCLM_apply, Pi.add_apply, Real.rpow_add_one hr.ne', two_mul ν, Real.rpow_add hr,
    ofReal_add, ofReal_mul, ofReal_one]
  ring

/-- **Hankel inversion**: for real `ν > -1` and `φ` smooth with compact support in `(0, ∞)`,
`H_ν (H_ν φ) = φ` on `(0, ∞)`. -/
theorem hankelTransform_hankelTransform (hν : -1 < ν) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) {r : ℝ} (hr : 0 < r) :
    hankelTransform ν (hankelTransform ν φ) r = φ r := by
  obtain ⟨c, hc'⟩ := exists_hankelTransform_hankelTransform_eq_mul hν
  suffices c = 1 by rw [hc' φ hφ hc hs r hr, this, one_mul]
  -- Compare the integrals of `ψ` and of `H_ν (H_ν ψ)` against `g(r) = r^ν e^{-r²/2} = H_ν g(r)`.
  obtain ⟨ψ, hψ, hψc, hψs, hψ0, hψ1⟩ := exists_bump
  let g (r : ℝ) : ℝ := r ^ ν * Real.exp (-r ^ 2 / 2)
  have hg := integrableOn_rpow_add_one_mul_mul_rpow_mul_exp_neg_sq_div_two hν
  have hP1 :=
    integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight (ν := (ν : ℂ))
      (integrableOn_weight_mul_of_hasCompactSupport ν hψ.continuous.continuousOn hψc hψs) hg
  have hP2 :=
    integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight (ν := (ν : ℂ))
      (integrableOn_weight_mul_hankelTransform (ν := (ν : ℂ))
        (by simpa only [ofReal_re] using hν) hψ.contDiffOn hψc hψs) hg
  have hself (f : ℝ → ℂ) : ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν (fun r ↦ (g r : ℂ)) r * r =
      ∫ r in Ioi (0 : ℝ), f r * g r * r :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      have he : hankelTransform ν (fun x ↦ (g x : ℂ)) r = g r := by
        simpa [g, Polynomial.laguerre_zero] using hankelTransform_laguerre hν 0 hr.le
      rw [he]
  have hcI : ∫ k in Ioi (0 : ℝ), hankelTransform ν (hankelTransform ν fun r ↦ (ψ r : ℂ)) k *
      g k * k = c * ∫ r in Ioi (0 : ℝ), (ψ r : ℂ) * g r * r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hc' _ hψ hψc hψs r hr]
    ring
  have hI : ∫ r in Ioi (0 : ℝ), (ψ r : ℂ) * g r * r ≠ 0 :=
    integral_bump_mul_ne_zero hψ.continuous hψc hψs hψ0 hψ1
  rw [hself] at hP1 hP2
  refine mul_right_cancel₀ hI ?_
  rw [← hcI, one_mul, ← hP2, ← hP1]

/-- **Plancherel for the Hankel transform**: for real `ν > -1` and `φ` smooth with compact support
in `(0, ∞)`, `∫₀^∞ |H_ν φ(R)|² R dR = ∫₀^∞ |φ(r)|² r dr`. -/
theorem lintegral_hankelTransform (hν : -1 < ν) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    ∫⁻ R in Ioi (0 : ℝ), ‖hankelTransform ν φ R‖ₑ ^ 2 * ENNReal.ofReal R =
      ∫⁻ r in Ioi (0 : ℝ), ‖φ r‖ₑ ^ 2 * ENNReal.ofReal r := by
  have hw := integrableOn_weight_mul_of_hasCompactSupport ν hφ.continuous.continuousOn hc hs
  have hHw := integrableOn_weight_mul_hankelTransform (ν := (ν : ℂ))
      (by simpa only [ofReal_re] using hν)
      hφ.contDiffOn hc hs
  simp only [ofReal_re] at hHw
  have hconj : IntegrableOn (fun r ↦ (((r ^ ν + 1) * r : ℝ) : ℂ) * conj (φ r)) (Ioi 0) := by
    refine (integrable_star_iff.mpr hw).congr (.of_forall fun r ↦ ?_)
    change conj (_ * φ r) = _
    rw [map_mul, conj_ofReal]
  obtain ⟨hl, hr, hP⟩ := integrable_and_integral_mul_hankelTransform_eq
    (integrable_mul_besselJ_mul_mul_mul_of_weight (ν := (ν : ℂ)) hconj hHw)
  have he : (fun r : ℝ ↦ conj (φ r) * hankelTransform ν (hankelTransform ν φ) r * r)
      =ᵐ[volume.restrict (Ioi 0)] fun r ↦ conj (φ r) * φ r * r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r h
    rw [hankelTransform_hankelTransform hν φ hφ hc hs h]
  have he' : (fun k : ℝ ↦ hankelTransform ν (fun r ↦ conj (φ r)) k * hankelTransform ν φ k * k)
      =ᵐ[volume.restrict (Ioi 0)] fun k ↦
        conj (hankelTransform ν φ k) * hankelTransform ν φ k * k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k h
    rw [conj_hankelTransform ν φ h.le, conj_ofReal]
  have hp : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ id r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h ↦ (mem_Ioi.mp h).le
  rw [lintegral_enorm_sq_mul_eq_ofReal_integral_conj_mul (f := hankelTransform ν φ)
        (hr.congr he') hp,
    lintegral_enorm_sq_mul_eq_ofReal_integral_conj_mul (f := φ) (hl.congr he) hp]
  exact congrArg (fun z : ℂ ↦ ENNReal.ofReal z.re)
    ((integral_congr_ae he').symm.trans (hP.symm.trans (integral_congr_ae he)))

end TauCeti
