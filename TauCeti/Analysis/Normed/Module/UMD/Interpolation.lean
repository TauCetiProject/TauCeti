/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Symmetry
import TauCeti.Analysis.Normed.Module.UMD.Dyadic
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Probability.Martingale.Transform.Interpolation

/-!
# UMD bounds on interpolation spaces

Endpoint Paley–Walsh cube bounds interpolate with their geometric mean on the
Lions–Peetre second mean space (`TauCeti.UMD.beta_meanSpace_le`) and, for couples of complex
Banach spaces, on Calderón's complex interpolation space
(`TauCeti.UMD.beta_complexMethodSpace_le`). The same deterministic phase transform is used at
both endpoints on each finite uniform cube. Taking the attained endpoint constants gives
log-convexity of the optimal cube bound, including infinite constants and zero fibres.

The finite-transform interpolation theorems used here are
`MeasureTheory.Filtration.eLpNorm_scalarTransform_meanSpace_le` and
`MeasureTheory.Filtration.eLpNorm_scalarTransform_complexMethodSpace_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 292–294.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*,
  Publ. Math. IHÉS 19 (1964), Chapter I.
* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀]
  [IsScalarTower ℝ 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {A : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (θ ∈ Ioo 0 1)]

omit [NormedAlgebra ℝ 𝕜] in
/-- A cube bound follows from the same bound for the deterministic phase transforms of all
martingales of the dyadic filtrations on the finite uniform cubes. Both interpolation methods
supply such bounds through their finite-transform interpolation theorems. -/
private theorem cubeBound_of_eLpNorm_scalarTransform_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} {M : ℝ≥0}
    (h : ∀ (n : ℕ) (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin n → Bool))),
      (∀ j ≤ n, DyadicLevel (uniformOn univ) (F j)) → ∀ a : ℕ → 𝕜, (∀ i ≤ n, ‖a i‖ = 1) →
      ∀ f : ℕ → (Fin n → Bool) → E, Martingale f F (uniformOn univ) →
        eLpNorm (scalarTransform (fun i _ ↦ a i) f n) p (uniformOn univ) ≤
          M * eLpNorm (f n) p (uniformOn univ)) :
    CubeBound 𝕜 E p M := by
  refine cubeBound_iff.mpr fun n v c hc ↦ ?_
  let μ : Measure (Fin n → Bool) := uniformOn univ
  let r := finiteWordBits n
  have hr (k : ℕ) : Measurable (r k) := .of_discrete
  have hind : iIndepFun (fun i : Fin n ↦ r i) μ := iIndepFun_finiteWordBits n
  have hfair (k : ℕ) (hk : k < n) (b : Bool) : μ (r k ⁻¹' {b}) = 2⁻¹ :=
    uniformOn_finiteWordBits_preimage_singleton hk b
  let F := (binaryFiltration hr).comp (τ := fun j : ℕ ↦ (j : ℤ)) Nat.mono_cast
  have hdy (j : ℕ) (hj : j ≤ n) : DyadicLevel μ (F j) := by
    simp only [F, Filtration.comp_apply, binaryFiltration_apply, Int.toNat_natCast]
    exact dyadicLevel_comap_bitPrefix j
      (measure_bitPrefix_preimage_singleton hind hfair hj)
  have ht := h n F hdy (fun j ↦ c (j - 1)) (fun i _ ↦ hc (i - 1)) _
    (martingale_paleyWalshProcess_min hr hind hfair (0 : E) v)
  rw [scalarTransform_paleyWalshProcess_min r v c n, Nat.min_self] at ht
  simp_rw [eLpNorm_paleyWalshProcess_eq_cube (E := E) (μ := uniformOn univ) 0 _ n p .of_discrete
    (map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton hr
      (measure_bitPrefix_preimage_singleton hind hfair le_rfl))] at ht
  exact ht

omit [NormedAlgebra ℝ 𝕜] in
/-- The optimal cube constant of a space `E` is at most the geometric mean of the endpoint optimal
constants when `E` is zero as soon as an endpoint is, and endpoint cube bounds give the
geometric-mean cube bound on `E`. This settles the infinite constants and zero endpoints for both
interpolation methods. -/
private theorem beta_le_of_cubeBound {Y₀ Y₁ E : Type*} [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
    (hY₀ : Subsingleton Y₀ → Subsingleton E) (hY₁ : Subsingleton Y₁ → Subsingleton E)
    (h : ∀ C₀ C₁ : ℝ≥0, CubeBound 𝕜 Y₀ p₀ C₀ → CubeBound 𝕜 Y₁ p₁ C₁ →
      CubeBound 𝕜 E p (C₀ ^ (1 - θ) * C₁ ^ θ)) :
    beta 𝕜 E p ≤ beta 𝕜 Y₀ p₀ ^ (1 - θ) * beta 𝕜 Y₁ p₁ ^ θ := by
  rcases subsingleton_or_nontrivial Y₀ with h₀ | h₀
  · have := hY₀ h₀
    rw [beta_of_indiscreteTopology]
    exact zero_le
  rcases subsingleton_or_nontrivial Y₁ with h₁ | h₁
  · have := hY₁ h₁
    rw [beta_of_indiscreteTopology]
    exact zero_le
  have hb₀ : beta 𝕜 Y₀ p₀ ≠ 0 := ne_of_gt
    (zero_lt_one.trans_le (one_le_beta (zero_lt_one.trans_le Fact.out).ne'))
  have hb₁ : beta 𝕜 Y₁ p₁ ≠ 0 := ne_of_gt
    (zero_lt_one.trans_le (one_le_beta (zero_lt_one.trans_le Fact.out).ne'))
  by_cases ht₀ : beta 𝕜 Y₀ p₀ = ∞
  · simp [ht₀, ENNReal.top_rpow_of_pos (sub_pos.mpr hθ.2),
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hb₁) hθ.1.le).ne']
  by_cases ht₁ : beta 𝕜 Y₁ p₁ = ∞
  · simp [ht₁, ENNReal.top_rpow_of_pos hθ.1,
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hb₀) (sub_nonneg.mpr hθ.2.le)).ne']
  have h := h _ _ (cubeBound_beta_toNNReal ht₀) (cubeBound_beta_toNNReal ht₁)
  simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr hθ.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.1.le, ENNReal.coe_toNNReal ht₀,
    ENNReal.coe_toNNReal ht₁] using h.beta_le

/-- Endpoint cube bounds give the geometric-mean cube bound on the Lions–Peetre second
mean space at the interpolated exponent. Endpoint exponents may be infinite and the
constants may be zero. -/
theorem CubeBound.meanSpace {C₀ C₁ : ℝ≥0}
    (h₀ : CubeBound 𝕜 X₀ p₀ C₀) (h₁ : CubeBound 𝕜 X₁ p₁ C₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    CubeBound 𝕜 (A.MeanSpace θ p₀ p₁) p (C₀ ^ (1 - θ) * C₁ ^ θ) := by
  -- The martingale and transform interpolation lemmas require the real scalar structure.
  let := NormedSpace.restrictScalars ℝ 𝕜 (A.MeanSpace θ p₀ p₁)
  let := IsScalarTower.restrictScalars ℝ 𝕜 (A.MeanSpace θ p₀ p₁)
  refine cubeBound_of_eLpNorm_scalarTransform_le fun n F hdy a ha f hf ↦ ?_
  have ht := F.eLpNorm_scalarTransform_meanSpace_le (uniformOn univ) hp (fun j _ ↦ a j) n
    (fun f hf ↦ h₀.eLpNorm_scalarTransform_le_of_dyadic hf hdy a ha)
    (fun f hf ↦ h₁.eLpNorm_scalarTransform_le_of_dyadic hf hdy a ha) hf
  simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg,
    sub_nonneg.mpr (le_of_lt (Fact.out : θ ∈ Ioo 0 1).2),
    le_of_lt (Fact.out : θ ∈ Ioo 0 1).1] using ht

/-- The optimal cube constant of the second mean space is at most the geometric mean
of the endpoint optimal constants. This includes infinite constants and zero endpoint
spaces, with the usual extended-nonnegative multiplication convention. -/
theorem beta_meanSpace_le
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    beta 𝕜 (A.MeanSpace θ p₀ p₁) p ≤
      beta 𝕜 X₀ p₀ ^ (1 - θ) * beta 𝕜 X₁ p₁ ^ θ := by
  have hθ : θ ∈ Ioo 0 1 := Fact.out
  have htrivial (hi : Subsingleton A.inter) : Subsingleton (A.MeanSpace θ p₀ p₁) :=
    let := hi
    CompatibleCouple.MeanSpace.subsingleton_of_subsingleton_inter
  exact beta_le_of_cubeBound hθ (fun _ ↦ htrivial A.interFst_injective.subsingleton)
    (fun _ ↦ htrivial A.interSnd_injective.subsingleton) fun _ _ h₀ h₁ ↦ h₀.meanSpace h₁ hp

section ComplexMethod

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {A : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- Endpoint cube bounds give the geometric-mean cube bound on Calderón's complex
interpolation space at the interpolated exponent. Endpoint exponents may be infinite and the
constants may be zero. -/
theorem CubeBound.complexMethodSpace {C₀ C₁ : ℝ≥0} (hθ : θ ∈ Ioo 0 1)
    (h₀ : CubeBound ℂ X₀ p₀ C₀) (h₁ : CubeBound ℂ X₁ p₁ C₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    CubeBound ℂ (A.ComplexMethodSpace θ) p (C₀ ^ (1 - θ) * C₁ ^ θ) := by
  refine cubeBound_of_eLpNorm_scalarTransform_le fun n F hdy a ha f hf ↦ ?_
  have ht := F.eLpNorm_scalarTransform_complexMethodSpace_le (uniformOn univ) hθ hp
    (fun j _ ↦ a j) n (fun f hf ↦ h₀.eLpNorm_scalarTransform_le_of_dyadic hf hdy a ha)
    (fun f hf ↦ h₁.eLpNorm_scalarTransform_le_of_dyadic hf hdy a ha) hf
  simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg, sub_nonneg.mpr hθ.2.le,
    hθ.1.le] using ht

/-- **Complex interpolation of the UMD constant.** The optimal cube constant of Calderón's
complex interpolation space `[X₀, X₁]_θ` is at most the geometric mean of the endpoint optimal
constants at exponents with `1 / p = (1 - θ) / p₀ + θ / p₁`. This includes infinite constants and
zero endpoint spaces, with the usual extended-nonnegative multiplication convention. -/
theorem beta_complexMethodSpace_le (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    beta ℂ (A.ComplexMethodSpace θ) p ≤
      beta ℂ X₀ p₀ ^ (1 - θ) * beta ℂ X₁ p₁ ^ θ :=
  beta_le_of_cubeBound hθ
    (fun _ ↦ CompatibleCouple.ComplexMethodSpace.subsingleton_of_subsingleton_fst θ)
    (fun _ ↦ CompatibleCouple.ComplexMethodSpace.subsingleton_of_subsingleton_snd θ)
    fun _ _ h₀ h₁ ↦ h₀.complexMethodSpace hθ h₁ hp

end ComplexMethod

end TauCeti.UMD
