/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Decay
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Laguerre
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Operational
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Parseval
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.Analysis.SpecialFunctions.Bessel.LommelIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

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

/-- An integral over `(0, ∞)` of an expression in a function cut off at `K` is an integral over
`(0, K]`. -/
private theorem setIntegral_indicator_Ioc (F : ℝ → ℂ → ℂ) (hF : ∀ k, F k 0 = 0) (u : ℝ → ℂ)
    (K : ℝ) :
    ∫ k in Ioi (0 : ℝ), F k ((Ioc 0 K).indicator u k) = ∫ k in Ioc 0 K, F k (u k) := by
  have h : (fun k ↦ F k ((Ioc 0 K).indicator u k)) = (Ioc 0 K).indicator fun k ↦ F k (u k) := by
    funext k
    by_cases hk : k ∈ Ioc 0 K <;> simp [hk, hF]
  rw [h, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self]

/-- The truncated kernel belongs to the weighted space. -/
private theorem integrableOn_weight_mul_indicator_besselJ (hν : -1 < ν) (K : ℝ) :
    IntegrableOn (fun k ↦ (((k ^ ν + 1) * k : ℝ) : ℂ) *
      (Ioc 0 K).indicator (fun k : ℝ ↦ besselJ ν k) k) (Ioi 0) := by
  obtain ⟨A, -, hA⟩ := exists_norm_besselJ_le ν
  have h : IntegrableOn (fun k : ℝ ↦ (((k ^ ν + 1) * k : ℝ) : ℂ) * besselJ ν k) (Ioc 0 K) := by
    exact integrableOn_Ioc_weight_mul_of_norm_le hν
      (by fun_prop : Measurable _).aestronglyMeasurable (fun k hk ↦ hA k hk.1)
  refine ((integrable_indicator_iff measurableSet_Ioc).2 h).integrableOn.congr_fun
    (fun k _ ↦ ?_) measurableSet_Ioi
  by_cases hk : k ∈ Ioc 0 K <;> simp [hk]

/-- Lommel's integral as a Hankel transform of the truncated kernel. -/
private theorem sq_sub_one_mul_hankelTransform_indicator_besselJ (hν : -1 < ν) {K : ℝ}
    (hK : 0 < K) (r : ℝ) :
    ((r : ℂ) ^ 2 - 1) * hankelTransform ν ((Ioc 0 K).indicator fun k : ℝ ↦ besselJ ν k) r =
      K * (r * besselJ (ν + 1) (r * K) * besselJ ν K - besselJ ν (r * K) * besselJ (ν + 1) K) := by
  have h := sq_sub_sq_mul_integral_mul_besselJ_mul_besselJ (ν := (ν : ℂ)) (Or.inl (by simpa))
    r 1 K
  simp only [one_pow, one_mul] at h
  rw [← h, hankelTransform_def, intervalIntegral.integral_of_le hK.le,
    setIntegral_indicator_Ioc (fun k z ↦ z * besselJ ν (r * k) * k) (by simp)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun k ↦ by ring)

/-- **The truncated iterated transform.** For `φ(r) = (r² - 1) χ(r)`, Lommel's integral gives
`∫₀^K H_ν φ(k) J_ν(k) k dk = K (J_ν(K) H_{ν+1}(r χ)(K) - J_{ν+1}(K) H_ν χ(K))`. -/
private theorem setIntegral_hankelTransform_mul_besselJ (hν : -1 < ν) {χ : ℝ → ℂ}
    (hχ : ContinuousOn χ (tsupport χ)) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioi 0)
    {K : ℝ} (hK : 0 < K) :
    ∫ k in Ioc 0 K, hankelTransform ν (fun r ↦ ((r : ℂ) ^ 2 - 1) * χ r) k * besselJ ν k * k =
      K * (besselJ ν K * hankelTransform (ν + 1) (fun r ↦ r * χ r) K) -
        K * (besselJ (ν + 1) K * hankelTransform ν χ K) := by
  -- The support of `p χ` is contained in that of `χ`.
  have hsub (p : ℝ → ℂ) : tsupport (fun r ↦ p r * χ r) ⊆ tsupport χ := tsupport_mul_subset_right
  have hf := integrableOn_weight_mul_of_hasCompactSupport ν
    (φ := fun r ↦ ((r : ℂ) ^ 2 - 1) * χ r)
    ((by fun_prop : Continuous fun r : ℝ ↦ (r : ℂ) ^ 2 - 1).continuousOn.mul (hχ.mono (hsub _)))
    hc.mul_left ((hsub _).trans hs)
  have hP :=
    integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight (ν := (ν : ℂ)) hf
      (integrableOn_weight_mul_indicator_besselJ hν K)
  rw [setIntegral_indicator_Ioc (fun k z ↦
    hankelTransform ν (fun r ↦ ((r : ℂ) ^ 2 - 1) * χ r) k * z * k) (by simp)] at hP
  have h1 := integrableOn_hankelIntegrand_of_hasCompactSupport (ν + 1) K
    (f := fun r ↦ r * χ r) (continuous_ofReal.continuousOn.mul (hχ.mono (hsub _)))
    hc.mul_left ((hsub _).trans hs)
  have h2 := integrableOn_hankelIntegrand_of_hasCompactSupport ν K hχ hc hs
  rw [← hP, hankelTransform_def, hankelTransform_def, ← mul_assoc, ← mul_assoc,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (h1.const_mul _) (h2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [mul_right_comm _ (χ r), sq_sub_one_mul_hankelTransform_indicator_besselJ hν hK,
    mul_comm (r : ℂ) K]
  ring

/-- `K J_μ(K) F(K)` tends to `0` as `K → ∞` if `F(K) = o(K^{-1/2})`. -/
private theorem tendsto_mul_besselJ_mul (μ : ℂ) {F : ℝ → ℂ}
    (hF : F =o[atTop] fun K : ℝ ↦ K ^ (-(1 / 2) : ℝ)) :
    Tendsto (fun K : ℝ ↦ (K : ℂ) * (besselJ μ K * F K)) atTop (𝓝 0) := by
  have h1 : (fun K : ℝ ↦ (K : ℂ)) =O[atTop] fun K : ℝ ↦ K := isBigO_ofReal_left.2 (isBigO_refl _ _)
  refine (isLittleO_one_iff ℝ).1 ((h1.mul_isLittleO
    ((isBigO_besselJ_ofReal μ).mul_isLittleO hF)).congr' .rfl ?_)
  filter_upwards [eventually_gt_atTop 0] with K hK
  nth_rw 1 [← Real.rpow_one K]
  rw [← Real.rpow_add hK, ← Real.rpow_add hK]
  norm_num

/-- A smooth function with compact support in `(0, ∞)` that vanishes at `1` is divisible by
`r² - 1`. -/
private theorem exists_eq_sq_sub_one_mul (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) (h1 : φ 1 = 0) :
    ∃ χ : ℝ → ℂ, ContDiffOn ℝ ∞ χ (Ioi 0) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioi 0 ∧
      ∀ r, 0 < r → φ r = ((r : ℂ) ^ 2 - 1) * χ r := by
  have hfac (r : ℝ) : φ r = ((r : ℂ) - 1) * hadamardFactor φ 1 r 1 := by
    have h := ContDiff.sub_eq_hadamardFactor_apply φ (hφ.of_le (by simp)) 1 r
    rw [h1, sub_zero, ← mul_one (r - 1), ← smul_eq_mul (r - 1), map_smul, real_smul] at h
    simpa using h
  have hsub : tsupport (fun r : ℝ ↦ ((r : ℂ) + 1)⁻¹ * hadamardFactor φ 1 r 1) ⊆
      insert 1 (tsupport φ) := by
    refine closure_minimal (fun r hr ↦ ?_) ((isClosed_tsupport φ).insert 1)
    rcases eq_or_ne r 1 with rfl | hr1
    · exact mem_insert _ _
    refine mem_insert_of_mem _ (subset_tsupport φ ?_)
    rw [Function.mem_support, hfac]
    exact mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hr1)) (right_ne_zero_of_mul hr)
  refine ⟨_, ?_, (hc.isCompact.insert 1).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (insert_subset (mem_Ioi.2 one_pos) hs), fun r hr ↦ ?_⟩
  · refine ContDiffOn.mul (ContDiffOn.inv (ofRealCLM.contDiff.add contDiff_const).contDiffOn
        fun r (hr : 0 < r) ↦ ?_)
      ((hφ.contDiff_hadamardFactor φ 1).clm_apply contDiff_const).contDiffOn
    exact_mod_cast (by linarith : r + 1 ≠ 0)
  · have h : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : r + 1 ≠ 0)
    rw [hfac]
    field_simp
    ring

/-- If `φ(1) = 0`, then the iterated Hankel transform of `φ` vanishes at `1`. -/
private theorem hankelTransform_hankelTransform_one_eq_zero (hν : -1 < ν) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) (h1 : φ 1 = 0) :
    hankelTransform ν (hankelTransform ν φ) 1 = 0 := by
  obtain ⟨χ, hχ, hχc, hχs, hφχ⟩ := exists_eq_sq_sub_one_mul hφ hc hs h1
  have hsub : tsupport (fun r : ℝ ↦ (r : ℂ) * χ r) ⊆ tsupport χ := tsupport_mul_subset_right
  have hint := integrableOn_hankelIntegrand_of_weight (ν := (ν : ℂ))
    (integrableOn_weight_mul_hankelTransform (ν := (ν : ℂ)) hν hφ hc hs) one_pos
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
    rw [← setIntegral_hankelTransform_mul_besselJ hν (hχ.continuousOn.mono hχs) hχc hχs hK, id,
      intervalIntegral.integral_of_le hK.le, ← hankelTransform_congr_ae ν
        ((ae_restrict_mem measurableSet_Ioi).mono hφχ)]
    simp
  · rw [sub_zero]

/-- The iterated Hankel transform commutes with dilations. -/
private theorem hankelTransform_hankelTransform_comp_mul_left (ν : ℂ) (φ : ℝ → ℂ) {r : ℝ}
    (hr : 0 < r) :
    hankelTransform ν (hankelTransform ν fun s ↦ φ (r * s)) 1 =
      hankelTransform ν (hankelTransform ν φ) r := by
  have h : hankelTransform ν (fun s ↦ φ (r * s)) =
      ((r : ℂ) ^ 2)⁻¹ • fun k ↦ hankelTransform ν φ (r⁻¹ * k) := by
    funext k
    rw [TauCeti.hankelTransform_comp_mul_left ν φ hr, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [h, hankelTransform_smul, TauCeti.hankelTransform_comp_mul_left ν _ (inv_pos.2 hr), one_div,
    inv_inv, ofReal_inv]
  field_simp

/-- A nonnegative smooth function with compact support in `(0, ∞)` and value `1` at `1`. -/
private theorem exists_bump : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ (fun r ↦ (ψ r : ℂ)) ∧
    HasCompactSupport (fun r ↦ (ψ r : ℂ)) ∧ tsupport (fun r ↦ (ψ r : ℂ)) ⊆ Ioi 0 ∧
      (∀ r, 0 ≤ ψ r) ∧ ψ 1 = 1 := by
  obtain ⟨ψ, hs, hc, hψ, h0, h1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Ioi_mem_nhds (one_pos : (0 : ℝ) < 1))
  have hsub : tsupport (fun r ↦ (ψ r : ℂ)) ⊆ tsupport ψ :=
    closure_mono fun r hr h ↦ hr (by simp [h])
  exact ⟨ψ, ofRealCLM.contDiff.comp hψ, hc.comp_left ofReal_zero, hsub.trans hs,
    fun r ↦ (h0 (mem_range_self r)).1, h1⟩

/-- There is a constant `c` with `H_ν (H_ν φ) = c φ` on `(0, ∞)` for all smooth `φ` with compact
support in `(0, ∞)`. -/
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
    closure_mono (Function.support_const_smul_subset _ _)
  have h0 : hankelTransform ν (hankelTransform ν χ) 1 = 0 := by
    refine hankelTransform_hankelTransform_one_eq_zero hν (hφr.add (contDiff_const.smul hψ))
      (hφrc.add hψc.smul_left) ((tsupport_add _ _).trans (union_subset hφrs (hsub.trans hψs))) ?_
    simp [χ, φr, hψ1]
  have h1 : hankelTransform ν χ =
      hankelTransform ν φr + (-φ r) • hankelTransform ν fun s ↦ (ψ s : ℂ) := by
    funext k
    simp only [χ]
    rw [hankelTransform_add
      (Complex.integrableOn_hankelIntegrand_of_hasCompactSupport ν k hφr.continuous.continuousOn
        hφrc hφrs)
      (Complex.integrableOn_hankelIntegrand_of_hasCompactSupport ν k
        (f := (-φ r) • fun s ↦ (ψ s : ℂ)) (hψ.const_smul (-φ r)).continuous.continuousOn
        hψc.smul_left (hsub.trans hψs)),
      hankelTransform_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hi {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hfs : tsupport f ⊆ Ioi 0) := integrableOn_hankelIntegrand_of_weight (ν := (ν : ℂ))
    (integrableOn_weight_mul_hankelTransform (ν := (ν : ℂ)) hν hf hfc hfs) one_pos
  rw [h1, hankelTransform_add (hi hφr hφrc hφrs), hankelTransform_smul,
    hankelTransform_hankelTransform_comp_mul_left _ _ hr] at h0
  · linear_combination h0
  · refine ((hi hψ hψc hψs).const_mul (-φ r)).congr (Eventually.of_forall fun k ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Inversion and Plancherel -/

/-- The function `r^ν e^{-r²/2}` belongs to the weighted space. -/
private theorem integrableOn_weight_mul_rpow_mul_exp_neg_sq (hν : -1 < ν) :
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

/-- A bump function has nonzero integral against `r^ν e^{-r²/2} r`. -/
private theorem integral_bump_mul_ne_zero {ψ : ℝ → ℝ} (hψ : Continuous fun r ↦ (ψ r : ℂ))
    (hc : HasCompactSupport fun r ↦ (ψ r : ℂ)) (hs : tsupport (fun r ↦ (ψ r : ℂ)) ⊆ Ioi 0)
    (h0 : ∀ r, 0 ≤ ψ r) (h1 : ψ 1 = 1) :
    ∫ r in Ioi (0 : ℝ), (ψ r : ℂ) * ((r ^ ν * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) * r ≠
      0 := by
  let G (r : ℝ) : ℝ := ψ r * (r ^ ν * Real.exp (-r ^ 2 / 2)) * r
  have hψr : Continuous ψ := (continuous_re.comp hψ).congr fun r ↦ ofReal_re _
  have hG : ContinuousOn G (tsupport fun r ↦ (ψ r : ℂ)) :=
    (hψr.continuousOn.mul ((continuousOn_id.rpow_const fun r hr ↦ Or.inl (hs hr).ne').mul
      (by fun_prop))).mul continuousOn_id
  have hint : IntegrableOn G (Ioi 0) := ((hG.integrableOn_compact
    hc.isCompact).integrable_of_forall_notMem_eq_zero fun r hr ↦ by
      have h : ψ r = 0 := ofReal_eq_zero.1
        (image_eq_zero_of_notMem_tsupport (f := fun r ↦ (ψ r : ℂ)) hr)
      simp [G, h]).integrableOn
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), G r := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun r (hr : 0 < r) ↦ by have := h0 r; positivity) hint]
    refine ((hψr.isOpen_support.inter isOpen_Ioi).measure_pos volume
      ⟨1, by simp [h1], one_pos⟩).trans_le (measure_mono fun r hr ↦ ⟨?_, hr.2⟩)
    have hr0 : 0 < r := hr.2
    exact mul_ne_zero (mul_ne_zero hr.1 (by positivity)) hr0.ne'
  have h : ∫ r in Ioi (0 : ℝ), (ψ r : ℂ) * ((r ^ ν * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
      r = ((∫ r in Ioi (0 : ℝ), G r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [G, ofReal_mul]
  rw [h]
  exact ofReal_ne_zero.2 hpos.ne'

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
  have hg := integrableOn_weight_mul_rpow_mul_exp_neg_sq hν
  have hP1 :=
    integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight (ν := (ν : ℂ))
      (integrableOn_weight_mul_of_hasCompactSupport ν hψ.continuous.continuousOn hψc hψs) hg
  have hP2 :=
    integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight (ν := (ν : ℂ))
      (integrableOn_weight_mul_hankelTransform (ν := (ν : ℂ)) hν hψ hψc hψs) hg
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

/-- The square norm of a function of the weighted space of growth at most `r ^ ν + 1` is an
integral. -/
private theorem lintegral_enorm_sq_mul_eq {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (((r ^ ν + 1) * r : ℝ) : ℂ) * f r) (Ioi 0)) {D : ℝ}
    (hD : ∀ r, 0 < r → ‖f r‖ ≤ D * (r ^ ν + 1)) :
    ∫⁻ r in Ioi (0 : ℝ), ‖f r‖ₑ ^ 2 * ENNReal.ofReal r =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), conj (f r) * f r * r).re := by
  have hint : IntegrableOn (fun r ↦ ‖f r‖ ^ 2 * r) (Ioi 0) := by
    refine (hf.norm.const_mul D).mono'
      (((aestronglyMeasurable_of_weight hf).norm.pow 2).mul (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc ‖f r‖ ^ 2 * r = ‖f r‖ * (r * ‖f r‖) := by ring
      _ ≤ D * (r ^ ν + 1) * (r * ‖f r‖) := by gcongr; exact hD r hr
      _ = D * ((r ^ ν + 1) * r * ‖f r‖) := by ring
  have h : ∫ r in Ioi (0 : ℝ), conj (f r) * f r * r =
      ((∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [conj_mul', ofReal_mul, ofReal_pow]
  rw [h, ofReal_re, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by positivity)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Plancherel for the Hankel transform**: for real `ν > -1` and `φ` smooth with compact support
in `(0, ∞)`, `∫₀^∞ |H_ν φ(R)|² R dR = ∫₀^∞ |φ(r)|² r dr`. -/
theorem lintegral_hankelTransform (hν : -1 < ν) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    ∫⁻ R in Ioi (0 : ℝ), ‖hankelTransform ν φ R‖ₑ ^ 2 * ENNReal.ofReal R =
      ∫⁻ r in Ioi (0 : ℝ), ‖φ r‖ₑ ^ 2 * ENNReal.ofReal r := by
  have hw := integrableOn_weight_mul_of_hasCompactSupport ν hφ.continuous.continuousOn hc hs
  have hHw := integrableOn_weight_mul_hankelTransform (ν := (ν : ℂ)) hν hφ hc hs
  obtain ⟨D, hD⟩ := exists_norm_hankelTransform_le (ν := (ν : ℂ)) hw
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hC' (r : ℝ) (hr : 0 < r) : ‖φ r‖ ≤ C * (r ^ ν + 1) := by
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC r)
    nlinarith [hC r, mul_nonneg h0 (Real.rpow_nonneg hr.le ν)]
  have hsub : tsupport (fun r ↦ conj (φ r)) ⊆ tsupport φ :=
    closure_mono fun r hr h ↦ hr (by simp [h])
  have hconj : IntegrableOn (fun r ↦ (((r ^ ν + 1) * r : ℝ) : ℂ) * conj (φ r)) (Ioi 0) :=
    integrableOn_weight_mul_of_hasCompactSupport ν
      (continuous_conj.comp hφ.continuous).continuousOn
      (hc.comp_left (map_zero _)) (hsub.trans hs)
  have hP :=
    integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight (ν := (ν : ℂ)) hconj hHw
  rw [lintegral_enorm_sq_mul_eq hHw hD,
    lintegral_enorm_sq_mul_eq hw hC']
  congr 2
  calc ∫ R in Ioi (0 : ℝ), conj (hankelTransform ν φ R) * hankelTransform ν φ R * R
      = ∫ R in Ioi (0 : ℝ), hankelTransform ν (fun r ↦ conj (φ r)) R * hankelTransform ν φ R * R :=
        setIntegral_congr_fun measurableSet_Ioi fun R hR ↦ by
          rw [conj_hankelTransform ν φ hR.le, conj_ofReal]
    _ = ∫ r in Ioi (0 : ℝ), conj (φ r) * φ r * r := by
        rw [← hP]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [hankelTransform_hankelTransform hν φ hφ hc hs hr]

end TauCeti
