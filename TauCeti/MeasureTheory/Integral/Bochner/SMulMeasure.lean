/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Function.L1Space.HasFiniteIntegral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals for multiples and sums of measures

For `c ∈ (0, ∞]`, an integral formula for `c • q` gives one for `q`: there is a real `a ≠ 0`
such that `∫ F ∂(c • q) = V • I` implies `∫ F ∂q = a • I`, together with integrability for `q`
(`MeasureTheory.exists_integral_eq_mul_of_smul_measure`). The constant `a` depends only on `c`
and `V`. For `c = ∞` the function vanishes almost everywhere, by
`TauCeti.MeasureTheory.ae_eq_zero_of_hasFiniteIntegral_top_smul`.

A finite constant pushforward density transfers integrability and the integral of a weight
to the preimage of any measurable subset of the density domain.

The integral against a finite weighted sum of image measures `∑ k, q k • μ.map (f k)` is the
weighted sum of the integrals of the compositions `g ∘ f k` against `μ`
(`TauCeti.integral_sum_smul_map`).

Adding to `μ` a measure for which `f` vanishes almost everywhere does not change the integral of
`f`, whether or not `f` is integrable (`TauCeti.integral_add_measure_of_ae_eq_zero`).

## Further results

* `MeasureTheory.integrable_of_ofReal_smul_le`: If `α ν ≤ μ` with `0 < α`, then every function
  integrable for `μ` is integrable for `ν`.
* `MeasureTheory.mul_integral_le_integral_of_smul_le`: minorization bounds the integral
  of an almost everywhere nonnegative integrable function.
* `MeasureTheory.abs_integral_sub_mul_integral_le_of_minorization`: minorization bounds
  the difference of integrals using an integrable weight.
* `MeasureTheory.abs_integral_sub_integral_le_of_smul_le_of_forall_abs_sub_le`:
  a common minorant and bounds on the difference from a constant give a bound on the
  difference of integrals for two probability measures.
-/

public section

open MeasureTheory Measure Set

open scoped ENNReal

namespace MeasureTheory

/-- **Dividing an integral formula by a factor of the measure.** For `c ∈ (0, ∞]` and finite
nonzero `V` there is a real `a ≠ 0` such that whenever `F` is integrable for `c • q` with
`∫ F ∂(c • q) = V • I`, then `F` is integrable for `q` with `∫ F ∂q = a • I`. For `c = ∞` this
uses that a function integrable for `∞ • q` vanishes `q`-almost everywhere. -/
theorem exists_integral_eq_mul_of_smul_measure {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Measure X) {c V : ℝ≥0∞} (hc : c ≠ 0)
    (hV_zero : V ≠ 0) (hV_top : V ≠ ∞) :
    ∃ a ≠ (0 : ℝ), ∀ (F : X → E) (I : E), Integrable F (c • q) →
      ∫ x, F x ∂(c • q) = V.toReal • I → Integrable F q ∧ ∫ x, F x ∂q = a • I := by
  have hV : V.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hV_zero, hV_top⟩
  rcases eq_or_ne c ∞ with rfl | hc_top
  · -- for `c = ∞` integrability forces `F = 0` almost everywhere
    refine ⟨1, one_ne_zero, fun F I h_int h_eq ↦ ?_⟩
    have hF_zero : F =ᵐ[q] 0 := TauCeti.MeasureTheory.ae_eq_zero_of_hasFiniteIntegral_top_smul
      (h_int.aestronglyMeasurable.mono_ac (absolutelyContinuous_smul ENNReal.top_ne_zero))
      h_int.hasFiniteIntegral
    obtain rfl : I = 0 := by
      rw [integral_smul_measure, ENNReal.toReal_top, zero_smul, eq_comm, smul_eq_zero] at h_eq
      exact h_eq.resolve_left hV
    exact ⟨(integrable_zero X E q).congr hF_zero.symm, by simp [integral_eq_zero_of_ae hF_zero]⟩
  · have hc_real : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc, hc_top⟩
    refine ⟨V.toReal / c.toReal, div_ne_zero hV hc_real,
      fun F I h_int h_eq ↦ ⟨(integrable_smul_measure hc hc_top).1 h_int, ?_⟩⟩
    rw [integral_smul_measure] at h_eq
    rw [div_eq_inv_mul, mul_smul, ← h_eq, smul_smul, inv_mul_cancel₀ hc_real, one_smul]

namespace Measure

/-- Under a finite constant pushforward density on `t`, a weight integrable on a measurable
subset `s ⊆ t` pulls back to an integrable weight with the stated scaled integral. -/
theorem integrableOn_preimage_and_setIntegral_eq_smul_of_restrict_map_eq
    {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (μ : Measure α) {ν : Measure β} {f : α → β} (hf : AEMeasurable f μ)
    {t s : Set β} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : (μ.map f).restrict t = c • ν.restrict t)
    (hs : MeasurableSet s) (hst : s ⊆ t) {g : β → G} (hg : IntegrableOn g s ν) :
    IntegrableOn (g ∘ f) (f ⁻¹' s) μ ∧
      (∫ x in f ⁻¹' s, g (f x) ∂μ) = c.toReal • ∫ y in s, g y ∂ν := by
  have hrestrict := congrArg (fun m : Measure β ↦ m.restrict s) hmap
  rw [Measure.restrict_restrict_of_subset hst, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hst,
    Measure.restrict_map_of_aemeasurable hf hs] at hrestrict
  have hgi : Integrable g ((μ.restrict (f ⁻¹' s)).map f) := by
    rw [hrestrict]
    exact hg.smul_measure hc
  exact ⟨hgi.comp_aemeasurable hf.restrict, by
    rw [← integral_map hf.restrict hgi.aestronglyMeasurable, hrestrict, integral_smul_measure]⟩

end Measure

end MeasureTheory

namespace TauCeti

/-- Adding to `μ` a measure `ν` for which `f` vanishes almost everywhere does not change the
integral of `f`: `∫ f d(μ + ν) = ∫ f dμ`. The function need not be integrable for `μ`. -/
theorem integral_add_measure_of_ae_eq_zero {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure X} {f : X → E} (hf : f =ᵐ[ν] 0) :
    ∫ x, f x ∂(μ + ν) = ∫ x, f x ∂μ := by
  by_cases hμ : Integrable f μ
  · rw [integral_add_measure hμ ((integrable_zero X E ν).congr hf.symm),
      integral_eq_zero_of_ae hf, add_zero]
  · rw [integral_undef hμ, integral_undef (mt Integrable.left_of_add_measure hμ)]

/-- The integral against a finite weighted sum of image measures `∑ k, q k • μ.map (f k)` is the
weighted sum of the integrals of the compositions `g ∘ f k` against `μ`. -/
theorem integral_sum_smul_map {κ X Y E : Type*} [Fintype κ] [MeasurableSpace X]
    [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {q : κ → ℝ≥0∞}
    {f : κ → X → Y} (hf : ∀ k, AEMeasurable (f k) μ) {g : Y → E}
    (hg : Integrable g (∑ k, q k • μ.map (f k))) :
    ∫ x, g x ∂(∑ k, q k • μ.map (f k)) = ∑ k, (q k).toReal • ∫ x, g (f k x) ∂μ := by
  have hint := integrable_finsetSum_measure.1 hg
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_smul_measure]
  -- A vanishing or infinite weight kills both sides; otherwise the image measure is integrable.
  by_cases h0 : q k = 0
  · simp [h0]
  by_cases htop : q k = ⊤
  · simp [htop]
  rw [integral_map (hf k) ((integrable_smul_measure h0 htop).1 (hint k hk)).aestronglyMeasurable]

end TauCeti

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E]

/-- If `α ν ≤ μ` with `0 < α`, then every function integrable for `μ` is integrable for `ν`. -/
theorem integrable_of_ofReal_smul_le {μ ν : Measure E} {α : ℝ} (hα : 0 < α)
    (hle : ENNReal.ofReal α • ν ≤ μ) {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hgi : Integrable g μ) : Integrable g ν :=
  (integrable_smul_measure (ENNReal.ofReal_pos.2 hα).ne' ENNReal.ofReal_ne_top).1
    (hgi.mono_measure hle)

/-- If `α ν ≤ μ` with `0 ≤ α`, and `g` is a.e. nonnegative and integrable for `μ`, then
`α * ∫ g ∂ν ≤ ∫ g ∂μ`. -/
theorem mul_integral_le_integral_of_smul_le {μ ν : Measure E}
    {α : ℝ} (hα : 0 ≤ α) (hle : ENNReal.ofReal α • ν ≤ μ) {g : E → ℝ}
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hgi : Integrable g μ) :
    α * ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ := by
  have := integral_mono_measure hle hg0 hgi
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hα, smul_eq_mul] at this

/-- If `α ν ≤ μ` with `0 ≤ α`, `φ` is a.e. strongly measurable, `|φ| ≤ w` almost everywhere,
and `w` is integrable for `μ`, then
`|∫ φ ∂μ - α * ∫ φ ∂ν| ≤ ∫ w ∂μ - α * ∫ w ∂ν`. -/
theorem abs_integral_sub_mul_integral_le_of_minorization {μ ν : Measure E}
    {α : ℝ} (hα : 0 ≤ α) (hmin : ENNReal.ofReal α • ν ≤ μ)
    {φ w : E → ℝ} (hφ : AEStronglyMeasurable φ μ) (habs : ∀ᵐ y ∂μ, |φ y| ≤ w y)
    (hwi : Integrable w μ) :
    |∫ y, φ y ∂μ - α * ∫ y, φ y ∂ν| ≤ ∫ y, w y ∂μ - α * ∫ y, w y ∂ν := by
  have hφi : Integrable φ μ := hwi.mono' hφ (by simpa [Real.norm_eq_abs] using habs)
  have hsub := integral_mono_measure hmin
    (habs.mono fun y hy ↦ sub_nonneg.2 ((le_abs_self (φ y)).trans hy)) (hwi.sub hφi)
  have hadd := integral_mono_measure (f := fun y ↦ w y + φ y) hmin
    (habs.mono fun y hy ↦ show 0 ≤ w y + φ y by
      linarith [neg_abs_le (φ y)]) (hwi.add hφi)
  have hφs := hφi.mono_measure hmin
  have hws := hwi.mono_measure hmin
  rw [integral_sub hwi hφi, integral_sub hws hφs] at hsub
  rw [integral_add hwi hφi, integral_add hws hφs] at hadd
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hα, smul_eq_mul] at hsub hadd
  rw [abs_le]
  constructor <;> linarith

/-- Let `μ` and `τ` be probability measures with `α ν ≤ μ` and `α ν ≤ τ`, where `0 ≤ α`.
For `φ` a.e. strongly measurable and `w` integrable for each measure, if `|φ - a| ≤ w` almost
everywhere for each, then `|∫ φ ∂μ - ∫ φ ∂τ|` is at most
`(∫ w ∂μ - α ∫ w ∂ν) + (∫ w ∂τ - α ∫ w ∂ν)`. -/
theorem abs_integral_sub_integral_le_of_smul_le_of_forall_abs_sub_le {μ τ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] {α : ℝ} (hα : 0 ≤ α)
    (hx : ENNReal.ofReal α • ν ≤ μ) (hy : ENNReal.ofReal α • ν ≤ τ)
    {φ w : E → ℝ} {a : ℝ} (hφμ : AEStronglyMeasurable φ μ) (hφτ : AEStronglyMeasurable φ τ)
    (hwμ : Integrable w μ) (hwτ : Integrable w τ)
    (haμ : ∀ᵐ z ∂μ, |φ z - a| ≤ w z) (haτ : ∀ᵐ z ∂τ, |φ z - a| ≤ w z) :
    |∫ z, φ z ∂μ - ∫ z, φ z ∂τ| ≤
      (∫ z, w z ∂μ - α * ∫ z, w z ∂ν) + (∫ z, w z ∂τ - α * ∫ z, w z ∂ν) := by
  have hψμ : AEStronglyMeasurable (fun z ↦ φ z - a) μ := hφμ.sub aestronglyMeasurable_const
  have hψτ : AEStronglyMeasurable (fun z ↦ φ z - a) τ := hφτ.sub aestronglyMeasurable_const
  have hcx := abs_integral_sub_mul_integral_le_of_minorization hα hx hψμ haμ hwμ
  have hcy := abs_integral_sub_mul_integral_le_of_minorization hα hy hψτ haτ hwτ
  have hμ : Integrable φ μ :=
    ((hwμ.mono' hψμ (by simpa [Real.norm_eq_abs] using haμ)).add (integrable_const a)).congr
      (ae_of_all _ fun z ↦ sub_add_cancel (φ z) a)
  have hτ : Integrable φ τ :=
    ((hwτ.mono' hψτ (by simpa [Real.norm_eq_abs] using haτ)).add (integrable_const a)).congr
      (ae_of_all _ fun z ↦ sub_add_cancel (φ z) a)
  rw [integral_sub_const_of_isProbabilityMeasure hμ] at hcx
  rw [integral_sub_const_of_isProbabilityMeasure hτ] at hcy
  rw [← sub_sub_sub_cancel_right (∫ z, φ z ∂μ) (∫ z, φ z ∂τ) a]
  rw [abs_sub_comm] at hcy
  linarith [abs_sub_le ((∫ z, φ z ∂μ) - a) (α * ∫ z, (φ z - a) ∂ν) ((∫ z, φ z ∂τ) - a)]

end MeasureTheory

end

end
