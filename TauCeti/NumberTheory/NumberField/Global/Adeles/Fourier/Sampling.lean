/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Translation

/-!
# One-sided adelic Poisson summation

A nonnegative integrable function can be sampled at finitely many rational points where it is
lower semicontinuous. The sum of the samples is bounded by the absolute sum of its Fourier
coefficients along the diagonal copy of the number field. The measure is the self-dual Haar
measure, for which the adelic quotient has mass one.

The argument uses translated Poisson summation for a nonnegative test function of integral one
with small support. For adelic Poisson summation see Tate, *Fourier analysis in number fields and
Hecke's zeta-functions*, §4.2. The sampling statement is the adelic case of
`New.IsDualFamily.sum_le_of_fourier` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/StrongApproximation.lean
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.mixedEmbedding Set Filter
open scoped NumberField.AdeleRing SchwartzMap Topology

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "ιK" => algebraMap K 𝔸[K]
local notation "μ" => adeleSelfDualHaar K
local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K
local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-- Poisson summation for a translated Schwartz–Bruhat function, with the positive phase
corresponding to translating its argument by `a`. -/
theorem hasSum_adeleSelfDualFourier_mul_adeleAddChar {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (a : 𝔸[K]) :
    HasSum (fun ξ : K ↦ adeleSelfDualFourier K f (ιK ξ) * (adeleAddChar K (a * ιK ξ) : ℂ))
      (∑' ξ : K, f (ιK ξ + a)) := by
  have hg := comp_add_right_mem_adeleSchwartzBruhat hf a
  have h := (hasSum_adeleFourier_algebraMap hg).mul_left (√|(discr K : ℝ)| : ℂ)⁻¹
  have h₀ : (√|(discr K : ℝ)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_abs_cast_discr_pos K).ne'
  simp only [inv_mul_cancel_left₀ h₀] at h
  refine h.congr_fun fun ξ ↦ ?_
  have hs (g : 𝔸[K] → ℂ) (y : 𝔸[K]) :
      adeleSelfDualFourier K g y = (√|(discr K : ℝ)| : ℂ)⁻¹ * adeleFourier K g y := by
    rw [adeleSelfDualFourier_apply_eq_smul, Complex.real_smul, Complex.ofReal_inv]
  simp only [← hs, adeleSelfDualFourier_eq_fourierIntegral]
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right (adeleAddChar K) μ
    (LinearMap.mul 𝔸[K] 𝔸[K]) f a) (ιK ξ)
  simpa only [LinearMap.mul_apply', Circle.smul_def, smul_eq_mul, Function.comp_def, mul_comm]
    using he.symm

/-- Choose a nonnegative test function nonzero at the origin, before imposing mass one. -/
private theorem exists_adeleSchwartzBruhat_bump {U : Set 𝔸[K]} (hU : U ∈ 𝓝 0) :
    ∃ k : 𝔸[K] → ℝ, (fun x ↦ (k x : ℂ)) ∈ adeleSchwartzBruhat K ∧
      0 ≤ k ∧ k 0 ≠ 0 ∧ Function.support k ⊆ U := by
  classical
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hU
  let e := ContinuousAddEquiv.symm (eMixed)
  have hVm : e ⁻¹' V ∈ 𝓝 (0 : mixedSpace K) := by
    apply (e.continuous.continuousAt (x := 0)).preimage_mem_nhds
    have he : e.toHomeomorph 0 = 0 := map_zero e
    rwa [he]
  obtain ⟨r, hr, hrV⟩ := (Metric.mem_nhds_iff (α := mixedSpace K)).mp hVm
  obtain ⟨t, ht⟩ := FiniteAdeleRing.exists_finiteAdelicIdeal_subset_of_mem_nhds_zero hW
  let I := FiniteAdeleRing.toFractionalIdeal t
  let L : OpenAddSubgroup 𝔸f :=
    ⟨(FiniteAdeleRing.finiteAdelicIdeal I).toAddSubgroup,
      FiniteAdeleRing.isOpen_finiteAdelicIdeal I⟩
  let b : ContDiffBump (0 : mixedSpace K) := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : 𝓢(mixedSpace K, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  let g : 𝔸[K] → ℝ := fun x ↦ φ (eMixed x.1) * (L : Set 𝔸f).indicator 1 x.2
  have hg : (fun x ↦ (g x : ℂ)) ∈ adeleSchwartzBruhat K := by
    convert adeleTensor_indicator_mem_adeleSchwartzBruhat
      (φ.postcompCLM Complex.ofRealCLM) (L := L) (Units.isCompact_finiteAdelicIdeal I) 0 using 1
    ext x
    by_cases hx : x.2 ∈ (L : Set 𝔸f) <;>
      simp [g, hx, SchwartzMap.postcompCLM_apply]
  have hgn : 0 ≤ g := fun x ↦ mul_nonneg b.nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  refine ⟨g, hg, hgn, ?_, ?_⟩
  · have hφ : φ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hL₀ : (0 : 𝔸f) ∈ (L : Set 𝔸f) := L.zero_mem
    simpa only [g, Prod.fst_zero, Prod.snd_zero, map_zero, hφ, Set.indicator_of_mem hL₀,
      Pi.one_apply, mul_one] using (one_ne_zero : (1 : ℝ) ≠ 0)
  · intro x hx
    apply hVW
    refine ⟨?_, ht ?_⟩
    · have hφ : eMixed x.1 ∈ Metric.ball 0 r := by
        rw [← b.support_eq]
        exact left_ne_zero_of_mul (by exact hx)
      have hm : e (eMixed x.1) ∈ V := hrV hφ
      simpa only [e, ContinuousAddEquiv.symm_apply_apply] using hm
    · by_contra hn
      exact hx (by simp [g, Set.indicator_of_notMem (s := (L : Set 𝔸f)) hn])

/-- The adeles admit nonnegative Schwartz–Bruhat functions of self-dual integral one supported
in any neighborhood of zero. -/
theorem exists_adeleSchwartzBruhat_integral_one_support_subset {U : Set 𝔸[K]} (hU : U ∈ 𝓝 0) :
    ∃ k : 𝔸[K] → ℝ, (fun x ↦ (k x : ℂ)) ∈ adeleSchwartzBruhat K ∧
      Integrable k μ ∧ (∫ x, k x ∂μ) = 1 ∧ 0 ≤ k ∧ Function.support k ⊆ U := by
  obtain ⟨g, hg, hgn, hg₀, hgU⟩ := exists_adeleSchwartzBruhat_bump hU
  have hgi : Integrable g μ := by
    have hi := integrable_of_mem_adeleSchwartzBruhat hg
    rw [adeleSelfDualHaar_eq_smul]
    exact (hi.re).smul_measure_nnreal
  have hgc : Continuous g := Complex.continuous_re.comp
    (continuous_of_mem_adeleSchwartzBruhat hg)
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hgc hgi hgn hg₀
  let c := (∫ x, g x ∂μ)⁻¹
  refine ⟨fun x ↦ c * g x, ?_, hgi.const_mul c, ?_,
    fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hgn x), ?_⟩
  · have hs : (fun x ↦ ((c * g x : ℝ) : ℂ)) = (c : ℂ) • (fun x ↦ (g x : ℂ)) := by
      ext x
      simp only [Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
    rw [hs]
    exact (adeleSchwartzBruhat K).smul_mem _ hg
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · exact fun _ hx ↦ hgU (right_ne_zero_of_mul hx)

/-- Integrating against the periodization of a real Schwartz–Bruhat test function pairs its
Fourier samples with the Fourier samples of `F` at opposite frequencies. -/
theorem integrable_and_integral_mul_tsum_eq {F k : 𝔸[K] → ℝ} (hF : Integrable F μ)
    (hkS : (fun x ↦ (k x : ℂ)) ∈ adeleSchwartzBruhat K) :
    Integrable (fun x ↦ F x * (∑' ξ : K, k (ιK ξ + x))) μ ∧
      (↑(∫ x, F x * (∑' ξ : K, k (ιK ξ + x)) ∂μ) : ℂ) =
        ∑' ξ : K, adeleSelfDualFourier K (fun x ↦ (k x : ℂ)) (ιK ξ) *
          adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK (-ξ)) := by
  let c (ξ : K) := adeleSelfDualFourier K (fun x ↦ (k x : ℂ)) (ιK ξ)
  let P (ξ : K) (x : 𝔸[K]) : ℂ := (adeleAddChar K (x * ιK ξ) : ℂ)
  let G (ξ : K) (x : 𝔸[K]) := c ξ * (P ξ x * F x)
  have hP (ξ : K) : Continuous (P ξ) :=
    continuous_subtypeVal.comp ((continuous_adeleAddChar (K := K)).comp
      (continuous_id.mul continuous_const))
  have hPn (ξ : K) (x : 𝔸[K]) : ‖P ξ x‖ = 1 := Circle.norm_coe _
  have hGc (ξ : K) (x : 𝔸[K]) : ‖G ξ x‖ = ‖c ξ‖ * ‖F x‖ := by
    simp [G, hPn]
  have hG (ξ : K) : Integrable (G ξ) μ :=
    (hF.norm.const_mul ‖c ξ‖).mono' ((hP ξ).aestronglyMeasurable.mul hF.ofReal.1 |>.const_mul _)
      (Eventually.of_forall fun x ↦ (hGc ξ x).le)
  have hc : Summable fun ξ ↦ ‖c ξ‖ := by
    simpa [c] using (hasSum_adeleSelfDualFourier_mul_adeleAddChar hkS 0).summable.norm
  have hGsum : Summable fun ξ ↦ ∫ x, ‖G ξ x‖ ∂μ := by
    simpa only [hGc, integral_const_mul] using hc.mul_right (∫ x, ‖F x‖ ∂μ)
  have hsum (x : 𝔸[K]) : ∑' ξ, G ξ x = ((F x * ∑' ξ : K, k (ιK ξ + x) : ℝ) : ℂ) := by
    have H := (hasSum_adeleSelfDualFourier_mul_adeleAddChar hkS x).mul_right (F x : ℂ)
    simpa only [c, P, G, mul_assoc, Complex.ofReal_mul, Complex.ofReal_tsum, mul_comm (F x : ℂ)]
      using H.tsum_eq
  have hI : Integrable (fun x ↦ F x * (∑' ξ : K, k (ιK ξ + x))) μ := by
    refine (hF.norm.const_mul (∑' ξ, ‖c ξ‖)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hcP : Continuous (fun x ↦ ∑' ξ, c ξ * P ξ x) :=
        continuous_tsum (fun ξ ↦ continuous_const.mul (hP ξ)) hc fun ξ x ↦ by
          rw [norm_mul, hPn, mul_one]
      have hh : Continuous (fun x ↦ ∑' ξ : K, k (ιK ξ + x)) := by
        refine (Complex.continuous_re.comp hcP).congr fun x ↦ ?_
        have H := (hasSum_adeleSelfDualFourier_mul_adeleAddChar hkS x).tsum_eq
        have he : (↑(∑' ξ : K, k (ιK ξ + x)) : ℂ) = ∑' ξ : K, (k (ιK ξ + x) : ℂ) :=
          Complex.ofReal_tsum _
        rw [← he] at H
        simpa only [c, P, Function.comp_apply, Complex.ofReal_re] using congrArg Complex.re H
      exact hF.1.mul hh.aestronglyMeasurable
    · rw [← Complex.norm_real, ← hsum]
      have hs : Summable fun ξ ↦ ‖G ξ x‖ := by simpa only [hGc] using hc.mul_right ‖F x‖
      simpa only [hGc, tsum_mul_right] using norm_tsum_le_tsum_norm hs
  refine ⟨hI, ?_⟩
  rw [← integral_complex_ofReal]
  simp only [← hsum, ← integral_tsum_of_summable_integral_norm hG hGsum]
  refine tsum_congr fun ξ ↦ ?_
  simp [G, P, c, adeleSelfDualFourier_apply, Circle.smul_def, integral_const_mul]

/-- The integral against a periodized nonnegative test function of mass one is bounded by the
absolute sum of the Fourier samples of the integrable function being averaged. -/
private theorem integral_mul_tsum_le {F k : 𝔸[K] → ℝ} (hF : Integrable F μ)
    (hkS : (fun x ↦ (k x : ℂ)) ∈ adeleSchwartzBruhat K) (hk₁ : ∫ x, k x ∂μ = 1)
    (hk₀ : 0 ≤ k) {B : ℝ}
    (hB : ∀ s : Finset K, ∑ ξ ∈ s, ‖adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK ξ)‖ ≤ B) :
    Integrable (fun x ↦ F x * (∑' ξ : K, k (ιK ξ + x))) μ ∧
      (∫ x, F x * (∑' ξ : K, k (ιK ξ + x)) ∂μ) ≤ B := by
  let c (ξ : K) := adeleSelfDualFourier K (fun x ↦ (k x : ℂ)) (ιK ξ)
  obtain ⟨hI, hInt⟩ := integrable_and_integral_mul_tsum_eq hF hkS
  refine ⟨hI, ?_⟩
  have hc₁ (ξ : K) : ‖c ξ‖ ≤ 1 := by
    simpa only [c, adeleSelfDualFourier_eq_fourierIntegral, Complex.norm_real,
      Real.norm_of_nonneg (hk₀ _), hk₁] using
      VectorFourier.norm_fourierIntegral_le_integral_norm (adeleAddChar K) μ
        (LinearMap.mul 𝔸[K] 𝔸[K]) (fun x ↦ (k x : ℂ)) (ιK ξ)
  have hD := summable_of_sum_le (fun ξ : K ↦ norm_nonneg
    (adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK ξ))) hB
  have hD' := (Equiv.neg K).summable_iff.mpr hD
  calc
    _ ≤ ‖((∫ x, F x * (∑' ξ : K, k (ιK ξ + x)) ∂μ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∑' ξ : K, ‖adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK (-ξ))‖ := by
      rw [hInt]
      have hle (ξ : K) : ‖c ξ * adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK (-ξ))‖ ≤
          ‖adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK (-ξ))‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc₁ ξ)
      have hs := hD'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
      exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hD')
    _ ≤ B := ((Equiv.neg K).tsum_eq _).trans_le (hD.tsum_le_of_sum_le hB)

/-- **One-sided adelic Poisson summation.** A finite sum of rational samples of a nonnegative
integrable function (nonnegative almost everywhere suffices) is bounded by a uniform bound for
finite absolute sums of its Fourier transform at rational frequencies, provided the function is
lower semicontinuous at the sample points. The transform uses the self-dual Haar measure. -/
theorem sum_le_of_adelic_fourier {F : 𝔸[K] → ℝ} (T : Finset K) (hF : Integrable F μ)
    (hF₀ : 0 ≤ᵐ[μ] F) (hcont : ∀ t ∈ T, LowerSemicontinuousAt F (ιK t)) {B : ℝ}
    (hB : ∀ s : Finset K, ∑ ξ ∈ s, ‖adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK ξ)‖ ≤ B) :
    ∑ t ∈ T, F (ιK t) ≤ B := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (T.card + 1)
  have hδ : 0 < δ := by positivity
  let U : Set 𝔸[K] := {x | ∀ t ∈ T, F (ιK t) - δ < F (x + ιK t)}
  have hU : U ∈ 𝓝 0 := by
    refine (Filter.eventually_all_finset T).mpr fun t ht ↦ ?_
    have he := (lowerSemicontinuousAt_iff.mp (hcont t ht)) (F (ιK t) - δ) (sub_lt_self _ hδ)
    have hc : ContinuousAt (fun x : 𝔸[K] ↦ x + ιK t) 0 :=
      (continuous_id.add continuous_const).continuousAt
    exact hc.eventually (by simpa only [zero_add] using he)
  obtain ⟨k, hkS, hk, hk₁, hk₀, hkU⟩ := exists_adeleSchwartzBruhat_integral_one_support_subset hU
  let H (x : 𝔸[K]) : ℝ := ∑' ξ : K, k (ιK ξ + x)
  have hks (x : 𝔸[K]) : Summable fun ξ : K ↦ k (ιK ξ + x) :=
    Complex.summable_ofReal.mp (summable_algebraMap_of_mem_adeleSchwartzBruhat
      (comp_add_right_mem_adeleSchwartzBruhat hkS x))
  obtain ⟨hH, hHB⟩ := integral_mul_tsum_le hF hkS hk₁ hk₀ hB
  have hi (t : K) : Integrable (fun x ↦ (F (ιK t) - δ) * k (x - ιK t)) μ :=
    (hk.comp_sub_right _).const_mul _
  have hl : ∑ t ∈ T, (F (ιK t) - δ) ≤ ∫ x, F x * H x ∂μ := by
    calc
      _ = ∫ x, ∑ t ∈ T, (F (ιK t) - δ) * k (x - ιK t) ∂μ := by
        rw [integral_finsetSum T (fun t _ ↦ hi t)]
        simp only [integral_const_mul, integral_sub_right_eq_self, hk₁, mul_one]
      _ ≤ _ := by
        refine integral_mono_ae (integrable_finsetSum T fun t _ ↦ hi t) hH ?_
        filter_upwards [hF₀] with x hx
        calc
          _ ≤ ∑ t ∈ T, F x * k (x - ιK t) := Finset.sum_le_sum fun t ht ↦ by
            by_cases h : k (x - ιK t) = 0
            · simp [h]
            · have hp := hkU h t ht
              exact mul_le_mul_of_nonneg_right (by simpa only [sub_add_cancel] using hp.le) (hk₀ _)
          _ ≤ F x * H x := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ hx
            have hs := (Equiv.neg K).summable_iff.mpr (hks x)
            have h := hs.sum_le_tsum T (fun ξ _ ↦ hk₀ (ιK (-ξ) + x))
            refine h.trans_eq ((Equiv.neg K).tsum_eq (fun ξ ↦ k (ιK ξ + x))) |>.trans' ?_
            simp only [map_neg, neg_add_eq_sub, le_rfl]
  have hupper := hl.trans hHB
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hupper
  have hδε : (T.card : ℝ) * δ ≤ ε := by
    dsimp [δ]
    calc
      _ ≤ ((T.card : ℝ) + 1) * (ε / (T.card + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  linarith

end TauCeti.GlobalNumberFields
