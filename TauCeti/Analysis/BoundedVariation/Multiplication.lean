/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Restriction
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Multiplication of a function of bounded variation by a smooth function

Let `Ω` and `Ω'` be open sets of a finite-dimensional real inner product space `E`. For `χ` smooth
on `Ω'` with `|χ| ≤ c` there, this file bounds the total variation of `χ u` by

`|D(χ u)|(Ω') ≤ c |Du|(Ω) + ∫_{Ω'} ‖Dχ‖ |u|`

whenever `tsupport χ ∩ Ω' ⊆ Ω`, by the product rule `div (χ φ) = χ div φ + Dχ φ` for test vector
fields. With a smooth cutoff supported in `Ω` and `Ω'` the whole space, this turns a function of
bounded variation on `Ω` into one of bounded variation on the whole space.

If moreover `‖Dχ‖ ≤ c'` on `Ω' ∩ Ω`, then `|D(χ u)|(Ω') ≤ c |Du|(Ω) + c' ‖u‖_{L¹(Ω)}`. For
`Ω' = Ω` this shows that multiplication by `χ` preserves `TauCeti.MemBV μ Ω`. On almost-everywhere
classes it is a bounded linear operator on the Banach space `TauCeti.BV μ Ω`, of norm at most
`c + c'`, and it commutes with restriction to open subsets. The operator is additive and
multiplicative in `χ`, and depends only on the values of `χ` on `Ω`. Such multiplications localize
BV functions by partitions of unity, for instance near the boundary of a domain.

## Main results

* `TauCeti.totalVariationOn_mul_le`: the variation of `χ u` for a smooth bounded `χ`.
* `TauCeti.totalVariationOn_splice_le`: the variation of a smooth interpolation of two functions.
* `TauCeti.totalVariationOn_top_mul_le`: the variation on the whole space of `χ u` for a smooth
  cutoff `χ` supported in `Ω` with bounded derivative.
* `TauCeti.totalVariationOn_mul_le_of_norm_fderiv_le`: the bound
  `|D(χ u)|(Ω') ≤ c |Du|(Ω) + c' ‖u‖_{L¹(Ω)}` when `‖Dχ‖ ≤ c'` on `Ω' ∩ Ω`.
* `TauCeti.MemBV.mul_left`: multiplication by a smooth function with bounded values and bounded
  derivative preserves BV membership.
* `TauCeti.BV.mulL`: multiplication by such a function as a continuous linear operator on
  `TauCeti.BV μ Ω`, with `TauCeti.BV.norm_mulL_le` bounding its norm by `c + c'`.
* `TauCeti.BV.mulL_one`, `TauCeti.BV.mulL_add`, `TauCeti.BV.mulL_sum`, `TauCeti.BV.mulL_mulL`: the
  dependence of the operator on the multiplier.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Function Set TopologicalSpace TestFunction
open scoped ENNReal ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u : E → ℝ}

/-- **Multiplication by a smooth function.** Let `Ω'` be an open set, and let `χ` be smooth on
`Ω'` with `|χ| ≤ c` there and `tsupport χ ∩ Ω' ⊆ Ω`. Every `u` locally integrable on `Ω` satisfies

`|D(χ u)|(Ω') ≤ c |Du|(Ω) + ∫_{Ω'} ‖Dχ‖ |u|`.

For `Ω' = Ω` this is the Leibniz bound on `Ω`. For a cutoff with `tsupport χ ⊆ Ω` and `Ω'` the
whole space, it bounds the variation on the whole space of `χ u`, which vanishes off `Ω`. -/
theorem totalVariationOn_mul_le {χ : E → ℝ} {Ω' : Opens E} (hχ : ContDiffOn ℝ ∞ χ Ω') {c : ℝ}
    (hχc : ∀ x ∈ Ω', |χ x| ≤ c) (hΩ' : tsupport χ ∩ Ω' ⊆ Ω)
    (hu : LocallyIntegrableOn u Ω μ) :
    totalVariationOn μ Ω' (χ * u) ≤
      ENNReal.ofReal c * totalVariationOn μ Ω u + ∫⁻ x in Ω', ‖fderiv ℝ χ x‖ₑ * ‖u x‖ₑ ∂μ := by
  refine totalVariationOn_le_iff.mpr fun φ hφ => ?_
  obtain ⟨χφ, a, _, hχφ, ha, hdiv⟩ := φ.exists_divergenceCLM_smul_eq hφ hχ hχc hΩ'
  have hint (ψ : 𝓓(Ω, ℝ)) : Integrable (fun x => ψ x * u x) μ := by
    simpa using ψ.integrable_smul hu
  have hsplit : ∫ x, divergenceCLM φ x * (χ * u) x ∂μ =
      ∫ x, divergenceCLM χφ x * u x ∂μ - ∫ x, a x * u x ∂μ := by
    rw [← integral_sub (hint _) (hint a)]
    congr 1 with x
    rw [hdiv, Pi.mul_apply]
    ring
  have hrem : ENNReal.ofReal |∫ x, a x * u x ∂μ| ≤
      ∫⁻ x in Ω', ‖fderiv ℝ χ x‖ₑ * ‖u x‖ₑ ∂μ := by
    have h := φ.enorm_integral_apply_le_setLIntegral_enorm hφ (μ := μ)
      (fun x => u x • fderiv ℝ χ x)
    rw [← Real.eNorm_eq_ofReal_abs]
    simpa only [smul_apply, smul_eq_mul, eNorm_smul, ha, mul_comm] using h
  rw [hsplit]
  calc ENNReal.ofReal (∫ x, divergenceCLM χφ x * u x ∂μ - ∫ x, a x * u x ∂μ)
      ≤ ENNReal.ofReal (∫ x, divergenceCLM χφ x * u x ∂μ) +
          ENNReal.ofReal |∫ x, a x * u x ∂μ| := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        linarith [neg_abs_le (∫ x, a x * u x ∂μ)]
    _ ≤ _ := add_le_add ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
          (by simpa using ofReal_abs_integral_le_ofReal_mul_totalVariationOn χφ hχφ)) hrem

/-- The variation of a smooth splice is at most the sum of the variations of the two functions
on their respective open regions, plus the derivative of the cutoff weighted by their difference.
The open regions need only cover the respective contributions inside the test domain. -/
theorem totalVariationOn_splice_le {a b χ : E → ℝ} {W Wi Wo : Opens E}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1)
    (hWi : tsupport χ ∩ W ⊆ Wi) (hWo : tsupport (fun x ↦ 1 - χ x) ∩ W ⊆ Wo)
    (ha : LocallyIntegrableOn a Wo μ) (hb : LocallyIntegrableOn b Wi μ) :
    totalVariationOn μ W (fun x ↦ χ x * b x + (1 - χ x) * a x) ≤
      totalVariationOn μ Wi b + totalVariationOn μ Wo a +
        ∫⁻ x in W, ‖fderiv ℝ χ x‖ₑ * ‖b x - a x‖ₑ ∂μ := by
  refine totalVariationOn_le_iff.2 fun φ hφ ↦ ?_
  obtain ⟨ψi, ηi, _, hψi, hηi, hdivi⟩ := φ.exists_divergenceCLM_smul_eq hφ hχ.contDiffOn
    (fun x _ ↦ by rw [abs_of_nonneg (hχ₀ x)]; exact hχ₁ x) hWi
  obtain ⟨ψo, ηo, _, hψo, hηo, hdivo⟩ := φ.exists_divergenceCLM_smul_eq hφ
    (contDiff_const.sub hχ).contDiffOn (fun x _ ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (hχ₁ x))]
      exact sub_le_self _ (hχ₀ x)) hWo
  rw [max_eq_left zero_le_one] at hψi hψo
  have hηneg (x : E) : ηo x = -ηi x := by
    rw [hηo, fderiv_const_sub, neg_apply, hηi]
  have hintb (ψ : 𝓓(Wi, ℝ)) : Integrable (fun x ↦ ψ x * b x) μ := by
    simpa using ψ.integrable_smul hb
  have hinta (ψ : 𝓓(Wo, ℝ)) : Integrable (fun x ↦ ψ x * a x) μ := by
    simpa using ψ.integrable_smul ha
  have hremi : Integrable (fun x ↦ ηi x * (b x - a x)) μ := by
    convert (hintb ηi).add (hinta ηo) using 1
    ext x
    rw [Pi.add_apply, hηneg, mul_sub, neg_mul, sub_eq_add_neg]
  set B := ∫ x, divergenceCLM ψi x * b x ∂μ
  set A := ∫ x, divergenceCLM ψo x * a x ∂μ
  set R := ∫ x, ηi x * (b x - a x) ∂μ
  have hsplit : (∫ x, divergenceCLM φ x * (χ x * b x + (1 - χ x) * a x) ∂μ) = B + A - R := by
    dsimp only [B, A, R]
    have hi := hintb (divergenceCLM ψi)
    have ho := hinta (divergenceCLM ψo)
    have h := integral_sub (hi.add ho) hremi
    simp only [Pi.add_apply] at h
    rw [integral_add hi ho] at h
    rw [← h]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [hdivi, hdivo, hηneg]
    ring
  have hrem : ENNReal.ofReal |R| ≤ ∫⁻ x in W, ‖fderiv ℝ χ x‖ₑ * ‖b x - a x‖ₑ ∂μ := by
    dsimp only [R]
    rw [← Real.eNorm_eq_ofReal_abs]
    simpa only [smul_apply, smul_eq_mul, eNorm_smul, hηi, mul_comm] using
      φ.enorm_integral_apply_le_setLIntegral_enorm hφ (μ := μ)
        (fun x ↦ (b x - a x) • fderiv ℝ χ x)
  rw [hsplit]
  calc
    ENNReal.ofReal (B + A - R) ≤ ENNReal.ofReal ((B + A) + |R|) :=
      ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le R])
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add
      (ENNReal.ofReal_add_le.trans (add_le_add
        (ofReal_integral_le_totalVariationOn ψi hψi)
        (ofReal_integral_le_totalVariationOn ψo hψo))) hrem)

/-- **Multiplication by a smooth function with bounded derivative.** Let `Ω'` be an open set, and
let `χ` be smooth on `Ω'` with `|χ| ≤ c` there, `tsupport χ ∩ Ω' ⊆ Ω`, and `‖Dχ‖ ≤ c'` on
`Ω' ∩ Ω`. Every `u` locally integrable on `Ω` satisfies

`|D(χ u)|(Ω') ≤ c |Du|(Ω) + c' ‖u‖_{L¹(Ω)}`. -/
theorem totalVariationOn_mul_le_of_norm_fderiv_le {χ : E → ℝ} {Ω' : Opens E}
    (hχ : ContDiffOn ℝ ∞ χ Ω') {c c' : ℝ} (hχc : ∀ x ∈ Ω', |χ x| ≤ c)
    (hΩ' : tsupport χ ∩ Ω' ⊆ Ω) (hdχ : ∀ x ∈ Ω' ⊓ Ω, ‖fderiv ℝ χ x‖ ≤ c')
    (hu : LocallyIntegrableOn u Ω μ) :
    totalVariationOn μ Ω' (χ * u) ≤
      ENNReal.ofReal c * totalVariationOn μ Ω u + ENNReal.ofReal c' * ∫⁻ x in Ω, ‖u x‖ₑ ∂μ := by
  refine (totalVariationOn_mul_le hχ hχc hΩ' hu).trans (add_le_add le_rfl ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator Ω.isOpen.measurableSet]
  refine (setLIntegral_mono_ae' Ω'.isOpen.measurableSet (ae_of_all _ fun x hx' => ?_)).trans
    (setLIntegral_le_lintegral (Ω' : Set E) _)
  by_cases hx : x ∈ (Ω : Set E)
  · rw [indicator_of_mem hx, ← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hdχ x ⟨hx', hx⟩)) le_rfl
  · have h0 : fderiv ℝ χ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hx (hΩ' ⟨tsupport_fderiv_subset ℝ hmem, hx'⟩)
    rw [indicator_of_notMem hx, h0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_mul]

/-- **Variation of a cut-off function on the whole space.** If `χ` is smooth with `|χ| ≤ c`,
`‖Dχ‖ ≤ C` and `tsupport χ ⊆ Ω`, then every `u` locally integrable on `Ω` satisfies
`|D(χ u)|(E) ≤ c |Du|(Ω) + C ∫_Ω |u|`. -/
theorem totalVariationOn_top_mul_le {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {c : ℝ}
    (hχc : ∀ x, |χ x| ≤ c) (hχΩ : tsupport χ ⊆ Ω) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C)
    (hu : LocallyIntegrableOn u Ω μ) :
    totalVariationOn μ ⊤ (χ * u) ≤
      ENNReal.ofReal c * totalVariationOn μ Ω u + ENNReal.ofReal C * ∫⁻ x in Ω, ‖u x‖ₑ ∂μ :=
  totalVariationOn_mul_le_of_norm_fderiv_le hχ.contDiffOn (fun x _ => hχc x)
    (inter_subset_left.trans hχΩ) (fun x _ => hC x) hu

/-- **Multiplication by a smooth function preserves BV.** If `χ` is smooth on `Ω`, and `χ`
and its derivative are bounded on `Ω`, then `χ u` belongs to `BV(Ω)` whenever `u` does. -/
theorem MemBV.mul_left {χ : E → ℝ} (hu : MemBV μ Ω u) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (hχb : ∃ c, ∀ x ∈ Ω, |χ x| ≤ c) (hdχb : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ χ x‖ ≤ c') :
    MemBV μ Ω (χ * u) := by
  obtain ⟨c, hχc⟩ := hχb
  obtain ⟨c', hdχ⟩ := hdχb
  refine memBV_iff.mpr ⟨?_, ?_⟩
  · exact hu.integrableOn.bdd_mul (hχ.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx =>
        (Real.norm_eq_abs _).trans_le (hχc x hx))
  · refine (totalVariationOn_mul_le_of_norm_fderiv_le hχ hχc inter_subset_right
      (fun x hx => hdχ x hx.2) hu.integrableOn.locallyIntegrableOn).trans_lt ?_
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      hu.totalVariationOn_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      hu.integrableOn.hasFiniteIntegral⟩

namespace BV

variable {χ : E → ℝ} {c c' : ℝ}

/-- The BV norm of `χ u` is at most `(c + c') ‖u‖` when `0 ≤ c` bounds `|χ|` and `0 ≤ c'` bounds
`‖Dχ‖` on `Ω`. -/
private theorem norm_ofFunction_mul_le (hχ : ContDiffOn ℝ ∞ χ Ω) (hχc : ∀ x ∈ Ω, |χ x| ≤ c)
    (hdχ : ∀ x ∈ Ω, ‖fderiv ℝ χ x‖ ≤ c') (hc : 0 ≤ c) (hc' : 0 ≤ c') (u : BV μ Ω)
    (hχu : MemBV μ Ω (χ * (u : E → ℝ))) :
    ‖ofFunction (χ * (u : E → ℝ)) hχu‖ ≤ (c + c') * ‖u‖ := by
  set a := ∫ x in Ω, ‖u x‖ ∂μ
  have hL1u : ‖u.toL1‖ = a := L1.norm_eq_integral_norm _
  have hL1 : ‖(ofFunction (χ * (u : E → ℝ)) hχu).toL1‖ ≤ c * a := by
    rw [toL1_ofFunction, L1.norm_of_fun_eq_integral_norm, ← integral_const_mul]
    refine setIntegral_mono_on hχu.integrableOn.norm (u.integrableOn.norm.const_mul c)
      Ω.isOpen.measurableSet fun x hx => ?_
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (χ x)]
    exact mul_le_mul_of_nonneg_right (hχc x hx) (norm_nonneg _)
  have hlint : ∫⁻ x in Ω, ‖u x‖ₑ ∂μ = ENNReal.ofReal a :=
    (ofReal_integral_norm_eq_lintegral_eNorm u.integrableOn).symm
  have hvar : (totalVariationOn μ Ω (ofFunction (χ * (u : E → ℝ)) hχu)).toReal ≤
      c * (totalVariationOn μ Ω u).toReal + c' * a := by
    have hbound := totalVariationOn_mul_le_of_norm_fderiv_le (μ := μ) hχ hχc inter_subset_right
      (fun x hx => hdχ x hx.2) u.integrableOn.locallyIntegrableOn
    rw [hlint] at hbound
    rw [totalVariationOn_ofFunction]
    have htv := u.totalVariationOn_lt_top.ne
    refine (ENNReal.toReal_mono (by finiteness) hbound).trans_eq ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hc',
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  have hv0 : 0 ≤ (totalVariationOn μ Ω u).toReal := ENNReal.toReal_nonneg
  rw [norm_def, norm_def, hL1u]
  nlinarith

/-- **Multiplication by a smooth function** as a continuous linear operator on `BV(Ω)`: the class
of `u` goes to the class of `χ u`, for `χ` smooth on `Ω` with `χ` and `Dχ` bounded there. Its norm
is at most `c + c'` when `0 ≤ c` bounds `|χ|` and `0 ≤ c'` bounds `‖Dχ‖` on `Ω`
(`TauCeti.BV.norm_mulL_le`). -/
def mulL (hχ : ContDiffOn ℝ ∞ χ Ω) (hχb : ∃ c, ∀ x ∈ Ω, |χ x| ≤ c)
    (hdχb : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ χ x‖ ≤ c') : BV μ Ω →L[ℝ] BV μ Ω :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := ofFunction (χ * (u : E → ℝ)) (u.memBV.mul_left hχ hχb hdχb)
      map_add' u v := by
        apply ext
        filter_upwards [coeFn_ofFunction _ ((u + v).memBV.mul_left hχ hχb hdχb),
          coeFn_add (ofFunction _ (u.memBV.mul_left hχ hχb hdχb))
            (ofFunction _ (v.memBV.mul_left hχ hχb hdχb)),
          coeFn_ofFunction _ (u.memBV.mul_left hχ hχb hdχb),
          coeFn_ofFunction _ (v.memBV.mul_left hχ hχb hdχb), coeFn_add u v]
          with x h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply, Pi.mul_apply] at h₁ h₂ h₃ h₄ h₅ ⊢
        rw [h₁, h₂, h₃, h₄, h₅, mul_add]
      map_smul' a u := by
        apply ext
        filter_upwards [coeFn_ofFunction _ ((a • u).memBV.mul_left hχ hχb hdχb),
          coeFn_smul a (ofFunction _ (u.memBV.mul_left hχ hχb hdχb)),
          coeFn_ofFunction _ (u.memBV.mul_left hχ hχb hdχb), coeFn_smul a u]
          with x h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, RingHom.id_apply] at h₁ h₂ h₃ h₄ ⊢
        rw [h₁, h₂, h₃, h₄, mul_left_comm] } <| by
    obtain ⟨c, hχc⟩ := hχb
    obtain ⟨c', hdχ⟩ := hdχb
    exact ⟨max c 0 + max c' 0, fun u => norm_ofFunction_mul_le hχ
      (fun x hx => (hχc x hx).trans (le_max_left _ _))
      (fun x hx => (hdχ x hx).trans (le_max_left _ _)) (le_max_right _ _) (le_max_right _ _) u _⟩

variable {hχ : ContDiffOn ℝ ∞ χ Ω} {hχb : ∃ c, ∀ x ∈ Ω, |χ x| ≤ c}
  {hdχb : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ χ x‖ ≤ c'}

/-- The class `mulL hχ hχb hdχb u` is represented by `χ u` almost everywhere on `Ω`. -/
theorem coeFn_mulL (u : BV μ Ω) :
    (mulL hχ hχb hdχb u : E → ℝ) =ᵐ[μ.restrict Ω] χ * (u : E → ℝ) :=
  coeFn_ofFunction _ (u.memBV.mul_left hχ hχb hdχb)

/-- Characterization of multiplication by `χ`, without a choice of pointwise representatives. -/
theorem mulL_eq_iff (u v : BV μ Ω) :
    mulL hχ hχb hdχb u = v ↔ χ * (u : E → ℝ) =ᵐ[μ.restrict Ω] v := by
  constructor
  · rintro rfl
    exact (coeFn_mulL u).symm
  · intro h
    exact ext ((coeFn_mulL u).trans h)

/-- Forming a BV class commutes with multiplication by `χ`. -/
@[simp]
theorem mulL_ofFunction (u : E → ℝ) (hu : MemBV μ Ω u) :
    mulL hχ hχb hdχb (ofFunction u hu) = ofFunction (χ * u) (hu.mul_left hχ hχb hdχb) := by
  refine (mulL_eq_iff _ _).mpr ?_
  filter_upwards [coeFn_ofFunction u hu, coeFn_ofFunction _ (hu.mul_left hχ hχb hdχb)]
    with x h₁ h₂
  rw [h₂, Pi.mul_apply, Pi.mul_apply, h₁]

/-- The total variation of the class `mulL hχ hχb hdχb u` is that of the product `χ u`. -/
@[simp]
theorem totalVariationOn_mulL (u : BV μ Ω) :
    totalVariationOn μ Ω (mulL hχ hχb hdχb u) = totalVariationOn μ Ω (χ * (u : E → ℝ)) :=
  totalVariationOn_congr_ae (coeFn_mulL u)

/-- **Multiplication by a smooth function is bounded on `BV(Ω)`.** If `0 ≤ c` bounds `|χ|` and
`0 ≤ c'` bounds `‖Dχ‖` on `Ω`, multiplication by `χ` has operator norm at most `c + c'`. -/
theorem norm_mulL_le (hχc : ∀ x ∈ Ω, |χ x| ≤ c) (hdχ : ∀ x ∈ Ω, ‖fderiv ℝ χ x‖ ≤ c')
    (hc : 0 ≤ c) (hc' : 0 ≤ c') : ‖mulL (μ := μ) hχ hχb hdχb‖ ≤ c + c' :=
  ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hc hc')
    fun u => norm_ofFunction_mul_le hχ hχc hdχ hc hc' u _

section Multiplier

variable {χ₁ χ₂ : E → ℝ}
  {hχ₁ : ContDiffOn ℝ ∞ χ₁ Ω} {hχb₁ : ∃ c, ∀ x ∈ Ω, |χ₁ x| ≤ c}
  {hdχb₁ : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ χ₁ x‖ ≤ c'}
  {hχ₂ : ContDiffOn ℝ ∞ χ₂ Ω} {hχb₂ : ∃ c, ∀ x ∈ Ω, |χ₂ x| ≤ c}
  {hdχb₂ : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ χ₂ x‖ ≤ c'}

/-- Multiplication by `χ` depends only on the values of `χ` on `Ω`. -/
theorem mulL_congr (h : EqOn χ₁ χ₂ Ω) :
    mulL (μ := μ) hχ₁ hχb₁ hdχb₁ = mulL hχ₂ hχb₂ hdχb₂ := by
  ext1 u
  refine (mulL_eq_iff _ _).mpr ?_
  filter_upwards [coeFn_mulL (hχ := hχ₂) (hχb := hχb₂) (hdχb := hdχb₂) u,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, Pi.mul_apply, Pi.mul_apply, h hxΩ]

/-- Multiplication by the constant function `1` is the identity. -/
@[simp]
theorem mulL_one {hχ : ContDiffOn ℝ ∞ (1 : E → ℝ) Ω} {hχb : ∃ c, ∀ x ∈ Ω, |(1 : E → ℝ) x| ≤ c}
    {hdχb : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ (1 : E → ℝ) x‖ ≤ c'} :
    mulL hχ hχb hdχb = ContinuousLinearMap.id ℝ (BV μ Ω) := by
  ext1 u
  exact (mulL_eq_iff _ _).mpr (by simp)

/-- Multiplication by `χ₁ + χ₂` is the sum of the multiplications by `χ₁` and `χ₂`. -/
theorem mulL_add {hχ : ContDiffOn ℝ ∞ (χ₁ + χ₂) Ω} {hχb : ∃ c, ∀ x ∈ Ω, |(χ₁ + χ₂) x| ≤ c}
    {hdχb : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ (χ₁ + χ₂) x‖ ≤ c'} :
    mulL (μ := μ) hχ hχb hdχb = mulL hχ₁ hχb₁ hdχb₁ + mulL hχ₂ hχb₂ hdχb₂ := by
  ext1 u
  refine (mulL_eq_iff _ _).mpr ?_
  filter_upwards [coeFn_add (mulL hχ₁ hχb₁ hdχb₁ u) (mulL hχ₂ hχb₂ hdχb₂ u),
    coeFn_mulL (hχ := hχ₁) (hχb := hχb₁) (hdχb := hdχb₁) u,
    coeFn_mulL (hχ := hχ₂) (hχb := hχb₂) (hdχb := hdχb₂) u] with x h h₁ h₂
  rw [add_apply, h, Pi.add_apply, h₁, h₂, add_mul, Pi.add_apply]

/-- Multiplication by a finite sum of functions is the sum of the multiplications. -/
theorem mulL_sum {ι : Type*} (s : Finset ι) {χ : ι → E → ℝ}
    {hχ : ∀ i, ContDiffOn ℝ ∞ (χ i) Ω} {hχb : ∀ i, ∃ c, ∀ x ∈ Ω, |χ i x| ≤ c}
    {hdχb : ∀ i, ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ (χ i) x‖ ≤ c'}
    {hs : ContDiffOn ℝ ∞ (∑ i ∈ s, χ i) Ω} {hsb : ∃ c, ∀ x ∈ Ω, |(∑ i ∈ s, χ i) x| ≤ c}
    {hdsb : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ (∑ i ∈ s, χ i) x‖ ≤ c'} :
    mulL (μ := μ) hs hsb hdsb = ∑ i ∈ s, mulL (hχ i) (hχb i) (hdχb i) := by
  ext1 u
  refine (mulL_eq_iff _ _).mpr ?_
  have hsum : ((∑ i ∈ s, mulL (hχ i) (hχb i) (hdχb i) u : BV μ Ω) : E → ℝ)
      =ᵐ[μ.restrict Ω] (∑ i ∈ s, χ i) * (u : E → ℝ) := by
    clear hs hsb hdsb
    induction s using Finset.cons_induction with
    | empty => simpa using coeFn_zero (μ := μ) (Ω := Ω)
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_mul]
      exact (coeFn_add (mulL (hχ i) (hχb i) (hdχb i) u) _).trans ((coeFn_mulL u).add ih)
  rw [sum_apply]
  exact hsum.symm

/-- Multiplying by `χ₂` and then by `χ₁` is multiplication by `χ₁ * χ₂`. -/
theorem mulL_mulL {hχ : ContDiffOn ℝ ∞ (χ₁ * χ₂) Ω} {hχb : ∃ c, ∀ x ∈ Ω, |(χ₁ * χ₂) x| ≤ c}
    {hdχb : ∃ c', ∀ x ∈ Ω, ‖fderiv ℝ (χ₁ * χ₂) x‖ ≤ c'} (u : BV μ Ω) :
    mulL hχ₁ hχb₁ hdχb₁ (mulL hχ₂ hχb₂ hdχb₂ u) = mulL hχ hχb hdχb u := by
  refine (mulL_eq_iff _ _).mpr ?_
  filter_upwards [coeFn_mulL (hχ := hχ₂) (hχb := hχb₂) (hdχb := hdχb₂) u,
    coeFn_mulL (hχ := hχ) (hχb := hχb) (hdχb := hdχb) u] with x h₂ h
  rw [h, Pi.mul_apply, h₂, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, mul_assoc]

end Multiplier

/-- Multiplication by `χ` commutes with restriction to an open subset. -/
@[simp]
theorem restrictL_mulL {U : Opens E} (hU : U ≤ Ω) (u : BV μ Ω) :
    restrictL hU (mulL hχ hχb hdχb u) =
      mulL (hχ.mono hU) (hχb.imp fun _ h x hx => h x (hU hx))
        (hdχb.imp fun _ h x hx => h x (hU hx)) (restrictL hU u) := by
  refine ((restrictL_eq_iff _ _ _).mpr ?_)
  filter_upwards [coeFn_mulL (restrictL hU u), coeFn_restrictL hU u,
    ae_restrict_of_ae_restrict_of_subset hU (coeFn_mulL (hχ := hχ) (hχb := hχb) (hdχb := hdχb) u)]
    with x h₁ h₂ h₃
  rw [h₁, Pi.mul_apply, h₂, h₃, Pi.mul_apply]

end BV

end TauCeti
