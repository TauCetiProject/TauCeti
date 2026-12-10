/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
public import Mathlib.Topology.Semicontinuity.Defs
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson.Basic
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

open MeasureTheory NumberField Set Filter
open scoped NumberField.AdeleRing Topology

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "ιK" => algebraMap K 𝔸[K]
local notation "μ" => adeleSelfDualHaar K

/-- Poisson summation for a translated Schwartz–Bruhat function, with the positive phase
corresponding to translating its argument by `a`. -/
theorem hasSum_adeleSelfDualFourier_mul_adeleAddChar {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (a : 𝔸[K]) :
    HasSum (fun ξ : K ↦ adeleSelfDualFourier K f (ιK ξ) * (adeleAddChar K (a * ιK ξ) : ℂ))
      (∑' ξ : K, f (ιK ξ + a)) := by
  have hg := comp_add_right_mem_adeleSchwartzBruhat hf a
  have hs := summable_algebraMap_of_mem_adeleSchwartzBruhat
    (adeleSelfDualFourier_mem_adeleSchwartzBruhat hg)
  have h : (∑' ξ : K, adeleSelfDualFourier K (fun x ↦ f (x + a)) (ιK ξ)) =
      ∑' ξ : K, f (ιK ξ + a) := by
    simpa only [adeleSelfDualFourier_apply_eq_smul, Complex.real_smul, Complex.ofReal_inv]
      using (tsum_algebraMap_eq_tsum_inv_sqrt_abs_discr_mul_adeleFourier hg).symm
  refine (h ▸ hs.hasSum).congr_fun fun ξ ↦ ?_
  simp only [adeleSelfDualFourier_eq_fourierIntegral]
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right (adeleAddChar K) μ
    (LinearMap.mul 𝔸[K] 𝔸[K]) f a) (ιK ξ)
  simpa only [LinearMap.mul_apply', Circle.smul_def, smul_eq_mul, Function.comp_def, mul_comm]
    using he.symm

/-- The adeles admit nonnegative Schwartz–Bruhat functions of self-dual integral one supported
in any neighborhood of zero. -/
theorem exists_mem_adeleSchwartzBruhat_nonneg_integral_eq_one_support_subset {U : Set 𝔸[K]}
    (hU : U ∈ 𝓝 0) :
    ∃ k : 𝔸[K] → ℝ, (fun x ↦ (k x : ℂ)) ∈ adeleSchwartzBruhat K ∧
      Integrable k μ ∧ (∫ x, k x ∂μ) = 1 ∧ 0 ≤ k ∧ Function.support k ⊆ U := by
  obtain ⟨g, hg, hgn, hg₀, hgU⟩ := exists_mem_adeleSchwartzBruhat_nonneg_ne_zero_support_subset hU
  have hgi : Integrable g μ := by
    rw [adeleSelfDualHaar_eq_smul]
    exact (Integrable.iff_ofReal.mpr (integrable_of_mem_adeleSchwartzBruhat hg)).smul_measure_nnreal
  have hgc : Continuous g := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.comp (continuous_of_mem_adeleSchwartzBruhat hg)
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
  · intro x hx
    rw [Function.mem_support] at hx
    exact hgU (Function.mem_support.mpr (right_ne_zero_of_mul hx))

/-- Integrating against the periodization of a real Schwartz–Bruhat test function pairs its
Fourier samples with the Fourier samples of `F` at opposite frequencies. -/
theorem
  _root_.MeasureTheory.Integrable.integrable_and_integral_mul_tsum_eq_tsum_adeleSelfDualFourier_mul
    {F k : 𝔸[K] → ℝ} (hF : Integrable F μ)
    (hkS : (fun x ↦ (k x : ℂ)) ∈ adeleSchwartzBruhat K) :
    Integrable (fun x ↦ F x * (∑' ξ : K, k (ιK ξ + x))) μ ∧
      (↑(∫ x, F x * (∑' ξ : K, k (ιK ξ + x)) ∂μ) : ℂ) =
        ∑' ξ : K, adeleSelfDualFourier K (fun x ↦ (k x : ℂ)) (ιK ξ) *
          adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK (-ξ)) := by
  let c (ξ : K) := adeleSelfDualFourier K (fun x ↦ (k x : ℂ)) (ιK ξ)
  let G (ξ : K) (x : 𝔸[K]) := c ξ * (adeleAddChar K (-(x * ιK (-ξ))) • (F x : ℂ))
  have hG (ξ : K) : Integrable (G ξ) μ := by
    have hi := (VectorFourier.fourierIntegral_convergent_iff (e := adeleAddChar K)
      (L := LinearMap.mul 𝔸[K] 𝔸[K]) continuous_adeleAddChar continuous_mul
      (f := fun x ↦ (F x : ℂ)) (ιK (-ξ))).mpr hF.ofReal
    exact hi.const_mul (c ξ)
  have hc : Summable fun ξ ↦ ‖c ξ‖ := (summable_algebraMap_of_mem_adeleSchwartzBruhat
    (adeleSelfDualFourier_mem_adeleSchwartzBruhat hkS)).norm
  have hGc (ξ : K) (x : 𝔸[K]) : ‖G ξ x‖ = ‖c ξ‖ * ‖F x‖ := by
    simp only [G, norm_mul, Circle.norm_smul, Complex.norm_real]
  have hGsum : Summable fun ξ ↦ ∫ x, ‖G ξ x‖ ∂μ := by
    simpa only [hGc, integral_const_mul] using hc.mul_right (∫ x, ‖F x‖ ∂μ)
  have hsum (x : 𝔸[K]) : HasSum (fun ξ ↦ G ξ x) ((F x * ∑' ξ : K, k (ιK ξ + x) : ℝ) : ℂ) := by
    have H := (hasSum_adeleSelfDualFourier_mul_adeleAddChar hkS x).mul_right (F x : ℂ)
    simpa only [c, G, map_neg, mul_neg, neg_neg, Circle.smul_def, smul_eq_mul, mul_assoc,
      Complex.ofReal_mul, Complex.ofReal_tsum, mul_comm (F x : ℂ)] using H
  refine ⟨Integrable.iff_ofReal.mpr
    (integrable_of_hasSum_of_summable_integral_norm hG hGsum (Eventually.of_forall hsum)), ?_⟩
  have hpoint (x : 𝔸[K]) := (hsum x).tsum_eq
  rw [← integral_complex_ofReal]
  simp only [← hpoint, ← integral_tsum_of_summable_integral_norm hG hGsum]
  exact tsum_congr fun ξ ↦ by simp only [G, c, integral_const_mul, adeleSelfDualFourier_apply]

/-- The integral against a periodized nonnegative test function of mass one is bounded by the
absolute sum of the Fourier samples of the integrable function being averaged. -/
private theorem integrable_and_integral_mul_tsum_le_of_sum_norm_adeleSelfDualFourier_le
    {F k : 𝔸[K] → ℝ} (hF : Integrable F μ)
    (hkS : (fun x ↦ (k x : ℂ)) ∈ adeleSchwartzBruhat K) (hk₁ : ∫ x, k x ∂μ = 1)
    (hk₀ : 0 ≤ k) {B : ℝ}
    (hB : ∀ s : Finset K, ∑ ξ ∈ s, ‖adeleSelfDualFourier K (fun x ↦ (F x : ℂ)) (ιK ξ)‖ ≤ B) :
    Integrable (fun x ↦ F x * (∑' ξ : K, k (ιK ξ + x))) μ ∧
      (∫ x, F x * (∑' ξ : K, k (ιK ξ + x)) ∂μ) ≤ B := by
  let c (ξ : K) := adeleSelfDualFourier K (fun x ↦ (k x : ℂ)) (ιK ξ)
  obtain ⟨hI, hInt⟩ := hF.integrable_and_integral_mul_tsum_eq_tsum_adeleSelfDualFourier_mul hkS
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
      exact tsum_of_norm_bounded hD'.hasSum hle
    _ ≤ B := ((Equiv.neg K).tsum_eq _).trans_le (hD.tsum_le_of_sum_le hB)

/-- **One-sided adelic Poisson summation.** A finite sum of rational samples of a nonnegative
integrable function (nonnegative almost everywhere suffices) is bounded by a uniform bound for
finite absolute sums of its Fourier transform at rational frequencies, provided the function is
lower semicontinuous at the sample points. The transform uses the self-dual Haar measure. -/
theorem sum_le_of_sum_norm_adeleSelfDualFourier_le {F : 𝔸[K] → ℝ} (T : Finset K)
    (hF : Integrable F μ) (hF₀ : 0 ≤ᵐ[μ] F) (hcont : ∀ t ∈ T, LowerSemicontinuousAt F (ιK t))
    {B : ℝ}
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
  obtain ⟨k, hkS, hk, hk₁, hk₀, hkU⟩ :=
    exists_mem_adeleSchwartzBruhat_nonneg_integral_eq_one_support_subset hU
  let H (x : 𝔸[K]) : ℝ := ∑' ξ : K, k (ιK ξ + x)
  have hks (x : 𝔸[K]) : Summable fun ξ : K ↦ k (ιK ξ + x) :=
    Complex.summable_ofReal.mp (summable_algebraMap_of_mem_adeleSchwartzBruhat
      (comp_add_right_mem_adeleSchwartzBruhat hkS x))
  obtain ⟨hH, hHB⟩ :=
    integrable_and_integral_mul_tsum_le_of_sum_norm_adeleSelfDualFourier_le hF hkS hk₁ hk₀ hB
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
