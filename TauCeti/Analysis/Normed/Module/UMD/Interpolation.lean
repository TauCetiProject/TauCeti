/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Module.UMD.Dyadic
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Probability.Martingale.Transform.Interpolation
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# UMD bounds on the second mean space

Endpoint Paley–Walsh cube bounds interpolate with their geometric mean on the
Lions–Peetre second mean space. The same deterministic phase transform is used at both
endpoints on each finite uniform cube. Taking the attained endpoint constants gives
log-convexity of the optimal cube bound, including infinite constants and zero fibres.

The finite-transform interpolation theorem used here is
`MeasureTheory.Filtration.eLpNorm_scalarTransform_meanSpace_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 292–294.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*,
  Publ. Math. IHÉS 19 (1964), Chapter I.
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

/-- Endpoint cube bounds give the geometric-mean cube bound on the Lions–Peetre second
mean space at the interpolated exponent. Endpoint exponents may be infinite and the
constants may be zero. -/
theorem CubeBound.meanSpace {C₀ C₁ : ℝ≥0}
    (h₀ : CubeBound 𝕜 X₀ p₀ C₀) (h₁ : CubeBound 𝕜 X₁ p₁ C₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    CubeBound 𝕜 (A.MeanSpace θ p₀ p₁) p (C₀ ^ (1 - θ) * C₁ ^ θ) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (A.MeanSpace θ p₀ p₁)
  let := IsScalarTower.restrictScalars ℝ 𝕜 (A.MeanSpace θ p₀ p₁)
  refine cubeBound_iff.mpr fun n v c hc ↦ ?_
  let μ : Measure (Fin n → Bool) := uniformOn univ
  let r := finiteWordBits n
  have hr (k : ℕ) : Measurable (r k) := .of_discrete
  have hrval (i : Fin n) : r i = Function.eval i :=
    funext fun ω ↦ finiteWordBits_apply i.isLt ω
  have hpi : μ = Measure.pi (fun _ : Fin n ↦ uniformOn (univ : Set Bool)) :=
    Probability.uniformOn_univ_pi
  have hind : iIndepFun (fun i : Fin n ↦ r i) μ := by
    simp_rw [hrval, hpi]
    exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hfair (k : ℕ) (hk : k < n) (b : Bool) : μ (r k ⁻¹' {b}) = 2⁻¹ := by
    rw [hrval ⟨k, hk⟩, hpi,
      (measurePreserving_eval (fun _ : Fin n ↦ uniformOn (univ : Set Bool))
        ⟨k, hk⟩).measure_preimage (measurableSet_singleton b).nullMeasurableSet, uniformOn_univ]
    simp
  let F := (binaryFiltration hr).comp (τ := fun j : ℕ ↦ (j : ℤ)) Nat.mono_cast
  have hdy (j : ℕ) (hj : j ≤ n) : DyadicLevel μ (F j) := by
    simp only [F, Filtration.comp_apply, binaryFiltration_apply, Int.toNat_natCast]
    exact dyadicLevel_comap_bitPrefix j
      (measure_bitPrefix_preimage_singleton_of_finite hind hfair hj)
  let a (j : ℕ) : 𝕜 := c (j - 1)
  have hf := martingale_paleyWalshProcess_min hr hind hfair (0 : A.MeanSpace θ p₀ p₁) v
  have ht := F.eLpNorm_scalarTransform_meanSpace_le μ hp (fun j _ ↦ a j) n
    (fun f hf ↦ h₀.eLpNorm_scalarTransform_le_of_dyadic hf hdy a (fun i _ ↦ hc (i - 1)))
    (fun f hf ↦ h₁.eLpNorm_scalarTransform_le_of_dyadic hf hdy a (fun i _ ↦ hc (i - 1))) hf
  have htransform : scalarTransform (fun j _ ↦ a j)
      (fun j : ℕ ↦ paleyWalshProcess r (0 : A.MeanSpace θ p₀ p₁) v ((min j n : ℕ) : ℤ)) n =
      paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n := by
    funext ω
    simp only [scalarTransform_apply, zero_min, Nat.cast_zero]
    rw [paleyWalshProcess_of_nonpos (r := r) (x := (0 : A.MeanSpace θ p₀ p₁))
      (v := v) (j := 0) le_rfl, smul_zero, zero_add]
    conv_rhs => rw [paleyWalshProcess_apply, Int.toNat_natCast, zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [Nat.min_eq_left (by omega : k + 1 ≤ n), Nat.min_eq_left hkn.le,
      Nat.cast_add_one]
    simp [paleyWalshIncrement_apply, a, smul_ite]
  rw [htransform, Nat.min_self] at ht
  simp_rw [eLpNorm_paleyWalshProcess_eq_cube (E := A.MeanSpace θ p₀ p₁) 0 _ n p .of_discrete
    (map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton hr
      (measure_bitPrefix_preimage_singleton_of_finite hind hfair le_rfl))] at ht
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
  have htrivial (hi : Subsingleton A.inter) : beta 𝕜 (A.MeanSpace θ p₀ p₁) p = 0 := by
    let := hi
    have hz (x : A.MeanSpace θ p₀ p₁) : CompatibleCouple.MeanSpace.toSumₗ x = 0 := by
      obtain ⟨u, hu, _⟩ := A.exists_isMeanRepresentation_max_lt
        (A.mem_secondMeanDomain_iff.mp (CompatibleCouple.MeanSpace.toSumₗ_mem x))
      exact hu.eq_zero_of_ae_eq_zero (.of_forall fun t ↦ Subsingleton.elim (u t) 0)
    have : Subsingleton (A.MeanSpace θ p₀ p₁) := ⟨fun x y ↦
      CompatibleCouple.MeanSpace.toSumₗ_injective ((hz x).trans (hz y).symm)⟩
    exact beta_of_indiscreteTopology
  rcases subsingleton_or_nontrivial X₀ with hX₀ | hX₀
  · rw [htrivial A.interFst_injective.subsingleton]
    exact zero_le
  rcases subsingleton_or_nontrivial X₁ with hX₁ | hX₁
  · rw [htrivial A.interSnd_injective.subsingleton]
    exact zero_le
  have hb₀ : beta 𝕜 X₀ p₀ ≠ 0 := ne_of_gt
    (zero_lt_one.trans_le (one_le_beta (zero_lt_one.trans_le Fact.out).ne'))
  have hb₁ : beta 𝕜 X₁ p₁ ≠ 0 := ne_of_gt
    (zero_lt_one.trans_le (one_le_beta (zero_lt_one.trans_le Fact.out).ne'))
  by_cases ht₀ : beta 𝕜 X₀ p₀ = ∞
  · simp [ht₀, ENNReal.top_rpow_of_pos (sub_pos.mpr hθ.2),
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hb₁) hθ.1.le).ne']
  by_cases ht₁ : beta 𝕜 X₁ p₁ = ∞
  · simp [ht₁, ENNReal.top_rpow_of_pos hθ.1,
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hb₀) (sub_nonneg.mpr hθ.2.le)).ne']
  have h := (cubeBound_beta_toNNReal ht₀).meanSpace (A := A)
    (cubeBound_beta_toNNReal ht₁) hp
  simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr hθ.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.1.le, ENNReal.coe_toNNReal ht₀,
    ENNReal.coe_toNNReal ht₁] using h.beta_le

end TauCeti.UMD
