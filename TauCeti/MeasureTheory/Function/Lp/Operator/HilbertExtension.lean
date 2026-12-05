/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.TensorProduct
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Distributions.Gaussian.LpSpan
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.HasLaw

/-!
# Hilbert-valued extensions of operators between scalar Lebesgue spaces

Let `1 ≤ p, q < ∞` and let `T : Lᵖ(μ) → L^q(ν)` be a bounded operator between scalar Lebesgue
spaces over arbitrary measure spaces. Unlike the positive operators of
`TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension`, a general `T` need not extend to
Bochner spaces with values in an arbitrary Banach space, but it always extends to Hilbert-valued
functions (Marcinkiewicz and Zygmund): for every Hilbert space `H` there is a bounded operator
`T_H : Lᵖ(μ; H) → L^q(ν; H)` with `T_H (φ ⊗ x) = (T φ) ⊗ x`, and

`‖T_H‖ ≤ max 1 (cₚ / c_q) ‖T‖`,

where `cᵣ` is the `Lʳ` norm of a standard Gaussian: real for `𝕜 = ℝ`
(`ContinuousLinearMap.hasTensorExtension_real`,
`ContinuousLinearMap.norm_tensorExtension_le_real`) and circular complex for `𝕜 = ℂ`
(`ContinuousLinearMap.hasTensorExtension_complex`,
`ContinuousLinearMap.norm_tensorExtension_le_complex`). Closed forms of `cᵣ` are
`TauCeti.Probability.eLpNorm_id_gaussianReal` and
`TauCeti.Probability.eLpNorm_id_properComplexGaussianScalar`. For a nonzero `H` also
`‖T‖ ≤ ‖T_H‖`, so the two norms agree when `p ≤ q`
(`ContinuousLinearMap.norm_tensorExtension_real`,
`ContinuousLinearMap.norm_tensorExtension_complex`).

The only property of the Gaussian law `γ` on `𝕜` that is used is its stability: under the
product law of independent coordinates `z i` with law `γ`, the combination `∑ i, a i * z i` has
the law of `√(∑ i, ‖a i‖ ^ 2) * z` for `z` with law `γ`. The general statements take any
probability measure `γ` on an `RCLike` field with this property, and with `cᵣ = ‖id‖_{Lʳ(γ)}`:

* `ContinuousLinearMap.eLpNorm_mul_eLpNorm_sqrt_sum_sq_le`: the square function estimate
  `c_q ‖(∑ i, |T ψᵢ|²)^{1/2}‖_q ≤ c_{max p q} ‖T‖ ‖(∑ i, |ψᵢ|²)^{1/2}‖ₚ` for every finite family
  `ψ` in `Lᵖ(μ)`, in `ℝ≥0∞` and without any hypothesis on the moments of `γ`.
* `ContinuousLinearMap.hasTensorExtension_of_map_sum_mul_pi`,
  `ContinuousLinearMap.norm_tensorExtension_le_of_map_sum_mul_pi` and
  `ContinuousLinearMap.norm_tensorExtension_eq_of_map_sum_mul_pi`: the Hilbert-valued extension,
  its norm bound, and the equality of norms for `p ≤ q`.

## Implementation notes

Write a finite tensor as `f = ∑ i, ψᵢ ⊗ eᵢ` with an orthonormal family `e`
(`TensorProduct.exists_orthonormal_sum_tmul_eq`), so that `‖f(s)‖ = (∑ i, |ψᵢ(s)|²)^{1/2}` and
`T_H f = ∑ i, T ψᵢ ⊗ eᵢ`. For independent coordinates `z i` with law `γ`, stability gives
`c_q (∑ i, |T ψᵢ(t)|²)^{1/2} = ‖∑ i, (T ψᵢ)(t) z i‖_{L^q(z)}`. Exchanging the two `L^q` norms
(`TauCeti.eLpNorm_eLpNorm_swap_le_of_support_subset`), the inner norm becomes
`‖T (∑ i, z i ψᵢ)‖_q ≤ ‖T‖ ‖∑ i, z i ψᵢ‖ₚ`. Raise the outer exponent from `q` to `r = max p q`,
which only increases a norm over a probability space, and exchange the `Lᵖ` and `Lʳ` norms by
Minkowski's inequality, valid as `p ≤ r`. Stability once more turns the inner norm into
`c_r (∑ i, |ψᵢ(s)|²)^{1/2}`. The measures `μ` and `ν` need not be σ-finite: the functions
involved live on σ-finite sets. The extension is then the bounded extension from the dense span
of the elementary tensors.

## References

* J. Marcinkiewicz and A. Zygmund, *Quelques inégalités pour les opérations linéaires*, Fund.
  Math. 32 (1939), 115–121.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (Hilbert space-valued extensions).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set
open scoped ENNReal TensorProduct

namespace ContinuousLinearMap

section General

variable {𝕜 S R ι : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {γ : Measure 𝕜} [IsProbabilityMeasure γ]

omit [IsProbabilityMeasure γ] in
/-- Under the stability hypothesis on `γ`, the linear combination `∑ i, a i * z i` of independent
coordinates with law `γ` has `Lʳ` norm `√(∑ i, ‖a i‖ ^ 2) * ‖id‖_{Lʳ(γ)}`. -/
private theorem eLpNorm_sum_mul_pi [Fintype ι]
    (hγ : ∀ a : ι → 𝕜, (Measure.pi fun _ : ι ↦ γ).map (fun z ↦ ∑ i, a i * z i) =
      γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z) (a : ι → 𝕜) (r : ℝ≥0∞) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, a i * z i) r (Measure.pi fun _ ↦ γ) =
      ‖√(∑ i, ‖a i‖ ^ 2)‖ₑ * eLpNorm id r γ := by
  have h : HasLaw (fun z : ι → 𝕜 ↦ ∑ i, a i * z i)
      (γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z) (Measure.pi fun _ ↦ γ) :=
    ⟨(by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, a i * z i).measurable.aemeasurable, hγ a⟩
  rw [h.eLpNorm_eq_enorm_mul_of_map_mul, ← eNorm_norm, RCLike.norm_ofReal, ← Real.norm_eq_abs,
    eNorm_norm]

/-- The Gaussian kernel `(s, z) ↦ ∑ i, φ i s * z i` of a finite family `φ` in `Lʳ(m)`,
`0 < r < ∞`: it is strongly measurable, and supported over a set on which `m` is σ-finite. -/
private theorem exists_sigmaFinite_kernel {X : Type*} [MeasurableSpace X] {m : Measure X}
    {r : ℝ≥0∞} [Fintype ι] (hr₀ : r ≠ 0) (hr : r ≠ ∞) (φ : ι → Lp 𝕜 r m) :
    ∃ A : Set X, SigmaFinite (m.restrict A) ∧
      StronglyMeasurable (fun x : X × (ι → 𝕜) ↦ ∑ i, φ i x.1 * x.2 i) ∧
      Function.support (fun x : X × (ι → 𝕜) ↦ ∑ i, φ i x.1 * x.2 i) ⊆ (A ×ˢ univ) := by
  choose A _ hφA hAσ using fun i ↦ (Lp.finStronglyMeasurable (φ i) hr₀ hr).exists_set_sigmaFinite
  refine ⟨⋃ i, A i, Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite,
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      ((Lp.finStronglyMeasurable (φ i) hr₀ hr).stronglyMeasurable.comp_measurable
        measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd).stronglyMeasurable,
    fun x hx ↦ ⟨?_, mem_univ _⟩⟩
  by_contra h
  simp only [mem_iUnion, not_exists] at h
  exact hx (Finset.sum_eq_zero fun i _ ↦ by rw [hφA i x.1 (h i), zero_mul])

/-- The sections of the Gaussian kernel of a finite family `φ` in `Lʳ(m)` represent the linear
combinations `∑ i, z i • φ i`. -/
private theorem eLpNorm_sum_mul_eq_eNorm {X : Type*} [MeasurableSpace X] {m : Measure X}
    {r : ℝ≥0∞} [Fintype ι] (φ : ι → Lp 𝕜 r m) (z : ι → 𝕜) :
    eLpNorm (fun s ↦ ∑ i, φ i s * z i) r m = ‖∑ i, z i • φ i‖ₑ := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae ((Lp.coeFn_finsetSum _ _).trans
    (eventuallyEq_sum fun _ _ ↦ Lp.coeFn_smul _ _))]
  simp only [Finset.sum_fn, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The square function `(∑ i, |φᵢ|²)^{1/2}` of a finite family in `Lʳ(m)`, `0 < r < ∞`, is
measurable. -/
private theorem aestronglyMeasurable_sqrt_sum_sq {X : Type*} [MeasurableSpace X]
    {m : Measure X} {r : ℝ≥0∞} [Fintype ι] (φ : ι → Lp 𝕜 r m) :
    AEStronglyMeasurable (fun s ↦ √(∑ i, ‖φ i s‖ ^ 2)) m :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦ (Lp.aestronglyMeasurable _).norm.pow 2)

/-- The Gaussian average in `L^q` of the linear combinations `∑ i, z i • φ i` of a finite family
in `L^q(ν)` dominates `c_q` times the `L^q` norm of its square function. -/
private theorem mul_eLpNorm_sqrt_sum_sq_le [Fintype ι]
    (hγ : ∀ a : ι → 𝕜, (Measure.pi fun _ : ι ↦ γ).map (fun z ↦ ∑ i, a i * z i) =
      γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z)
    (hq : q ≠ ∞) (φ : ι → Lp 𝕜 q ν) :
    eLpNorm id q γ * eLpNorm (fun t ↦ √(∑ i, ‖φ i t‖ ^ 2)) q ν ≤
      eLpNorm (fun z : ι → 𝕜 ↦ ‖∑ i, z i • φ i‖ₑ) q (Measure.pi fun _ ↦ γ) := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  obtain ⟨B, _, hG, hGB⟩ := exists_sigmaFinite_kernel hq₀ hq φ
  -- Exchange the two `L^q` norms of the swapped kernel `(z, t) ↦ ∑ i, φ i t * z i`.
  have hswap := eLpNorm_eLpNorm_swap_le_of_support_subset (μ := Measure.pi fun _ ↦ γ) (ν := ν)
    (hG.comp_measurable measurable_swap) (A := univ) (B := B)
    (fun x hx ↦ ⟨mem_univ _, (hGB hx).1⟩) le_rfl hq
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, eLpNorm_sum_mul_pi hγ,
    eLpNorm_sum_mul_eq_eNorm] at hswap
  simp only [mul_comm _ (eLpNorm id q γ)] at hswap
  rwa [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq₀),
    eLpNorm_eNorm _ (aestronglyMeasurable_sqrt_sum_sq φ)] at hswap

/-- For `p ≤ r < ∞`, the Gaussian average in `Lʳ` of the `Lᵖ` norms of the linear combinations
`∑ i, z i • ψ i` of a finite family in `Lᵖ(μ)` is at most `c_r` times the `Lᵖ` norm of its square
function. -/
private theorem eLpNorm_eNorm_sum_smul_le [Fintype ι]
    (hγ : ∀ a : ι → 𝕜, (Measure.pi fun _ : ι ↦ γ).map (fun z ↦ ∑ i, a i * z i) =
      γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z)
    {r : ℝ≥0∞} (hp : p ≠ ∞) (hpr : p ≤ r) (hr : r ≠ ∞) (ψ : ι → Lp 𝕜 p μ) :
    eLpNorm (fun z : ι → 𝕜 ↦ ‖∑ i, z i • ψ i‖ₑ) r (Measure.pi fun _ ↦ γ) ≤
      eLpNorm id r γ * eLpNorm (fun s ↦ √(∑ i, ‖ψ i s‖ ^ 2)) p μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨A, _, hF, hFA⟩ := exists_sigmaFinite_kernel hp₀ hp ψ
  -- Minkowski's inequality moves the `Lᵖ` norm inside the `Lʳ` norm, as `p ≤ r`.
  have hswap := eLpNorm_eLpNorm_swap_le_of_support_subset (μ := μ)
    (ν := Measure.pi fun _ ↦ γ) hF (A := A) (B := univ) hFA hpr hr
  simp only [eLpNorm_sum_mul_pi hγ, eLpNorm_sum_mul_eq_eNorm] at hswap
  simp only [mul_comm _ (eLpNorm id r γ)] at hswap
  rwa [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hp₀),
    eLpNorm_eNorm _ (aestronglyMeasurable_sqrt_sum_sq ψ)] at hswap

/-- **The square function estimate of Marcinkiewicz and Zygmund.** Let `γ` be a probability
measure on `𝕜` such that a linear combination `∑ i, a i * z i` of independent coordinates with
law `γ` has the law of `√(∑ i, ‖a i‖ ^ 2) * z` for `z` with law `γ`, as for a standard real or
circular complex Gaussian. Write `cᵣ` for the `Lʳ` norm of `γ`. Then for `1 ≤ p, q < ∞`, every
bounded operator `T : Lᵖ(μ) → L^q(ν)` and every finite family `ψ` in `Lᵖ(μ)`,

`c_q ‖(∑ i, |T ψᵢ|²)^{1/2}‖_q ≤ c_{max p q} ‖T‖ ‖(∑ i, |ψᵢ|²)^{1/2}‖ₚ`.

The measures `μ` and `ν` are arbitrary. -/
theorem eLpNorm_mul_eLpNorm_sqrt_sum_sq_le [Fintype ι]
    (hγ : ∀ a : ι → 𝕜, (Measure.pi fun _ : ι ↦ γ).map (fun z ↦ ∑ i, a i * z i) =
      γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) (ψ : ι → Lp 𝕜 p μ) :
    eLpNorm id q γ * eLpNorm (fun t ↦ √(∑ i, ‖T (ψ i) t‖ ^ 2)) q ν ≤
      eLpNorm id (max p q) γ * ‖T‖ₑ * eLpNorm (fun s ↦ √(∑ i, ‖ψ i s‖ ^ 2)) p μ := by
  set P : Measure (ι → 𝕜) := Measure.pi fun _ ↦ γ
  have hq₀ : 0 < q := zero_lt_one.trans_le Fact.out
  have hc : Continuous fun z : ι → 𝕜 ↦ ‖T (∑ i, z i • ψ i)‖ₑ := by fun_prop
  calc eLpNorm id q γ * eLpNorm (fun t ↦ √(∑ i, ‖T (ψ i) t‖ ^ 2)) q ν
      ≤ eLpNorm (fun z ↦ ‖∑ i, z i • T (ψ i)‖ₑ) q P := mul_eLpNorm_sqrt_sum_sq_le hγ hq _
    _ = eLpNorm (fun z ↦ ‖T (∑ i, z i • ψ i)‖ₑ) q P := by simp only [map_sum, map_smul]
    _ ≤ eLpNorm (fun z ↦ ‖T‖ₑ * ‖∑ i, z i • ψ i‖ₑ) q P :=
        eLpNorm_mono_eNorm hc.measurable.aestronglyMeasurable fun z ↦ by
          simpa only [eNorm_eq_self] using T.le_opENorm _
    _ = ‖T‖ₑ * eLpNorm (fun z ↦ ‖∑ i, z i • ψ i‖ₑ) q P := eLpNorm_const_mul_ennreal_of_pos hq₀
    -- On a probability space, raising the exponent to `max p q` increases the norm.
    _ ≤ ‖T‖ₑ * eLpNorm (fun z ↦ ‖∑ i, z i • ψ i‖ₑ) (max p q) P := by
        gcongr
        exact eLpNorm_le_eLpNorm_of_exponent_le (le_max_right p q)
    _ ≤ ‖T‖ₑ * (eLpNorm id (max p q) γ * eLpNorm (fun s ↦ √(∑ i, ‖ψ i s‖ ^ 2)) p μ) := by
        gcongr
        exact eLpNorm_eNorm_sum_smul_le hγ hp (le_max_left p q)
          (max_lt hp.lt_top hq.lt_top).ne ψ
    _ = eLpNorm id (max p q) γ * ‖T‖ₑ * eLpNorm (fun s ↦ √(∑ i, ‖ψ i s‖ ^ 2)) p μ := by ring

end General

section Hilbert

variable {𝕜 S R H : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {γ : Measure 𝕜} [IsProbabilityMeasure γ]

omit [IsProbabilityMeasure γ] in
/-- On a finite sum of elementary tensors with orthonormal second factors, the norm of
`MeasureTheory.Lp.tensorToLp` is the norm of the square function of the first factors. -/
private theorem eNorm_tensorToLp_sum_tmul {r : ℝ≥0∞} {n : ℕ} (ψ : Fin n → Lp 𝕜 r μ)
    {e : Fin n → H} (he : Orthonormal 𝕜 e) :
    ‖Lp.tensorToLp 𝕜 H r μ (∑ i, ψ i ⊗ₜ e i)‖ₑ = eLpNorm (fun s ↦ √(∑ i, ‖ψ i s‖ ^ 2)) r μ := by
  have hnorm (c : Fin n → 𝕜) : ‖∑ i, c i • e i‖ = √(∑ i, ‖c i‖ ^ 2) := by
    have h := he.synthesisMapIsometry.norm_map (WithLp.toLp 2 c : EuclideanSpace 𝕜 (Fin n))
    rw [Orthonormal.synthesisMapIsometry_apply, EuclideanSpace.norm_eq] at h
    simpa using h
  rw [Lp.eNorm_def, map_sum]
  simp only [Lp.tensorToLp_tmul]
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (aestronglyMeasurable_sqrt_sum_sq ψ) ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ (toSpanSingleton 𝕜 (e i)).compLp (ψ i),
    ae_all_iff.2 fun i ↦ (toSpanSingleton 𝕜 (e i)).coeFn_compLp (ψ i)] with s hs hc
  rw [hs, Finset.sum_apply]
  simp only [hc, toSpanSingleton_apply, hnorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- On finite tensors, the termwise action of `T` is bounded by `(c_{max p q} / c_q) ‖T‖`. -/
private theorem norm_tensorToLp_rTensor_le
    (hγ : ∀ (n : ℕ) (a : Fin n → 𝕜), (Measure.pi fun _ : Fin n ↦ γ).map
      (fun z ↦ ∑ i, a i * z i) = γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hq₀ : eLpNorm id q γ ≠ 0) (hq_top : eLpNorm id q γ ≠ ∞)
    (hr : eLpNorm id (max p q) γ ≠ ∞) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν)
    (x : Lp 𝕜 p μ ⊗[𝕜] H) :
    ‖Lp.tensorToLp 𝕜 H q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor H x)‖ ≤
      (eLpNorm id (max p q) γ / eLpNorm id q γ).toReal * ‖T‖ * ‖Lp.tensorToLp 𝕜 H p μ x‖ := by
  obtain ⟨n, ψ, e, he, rfl⟩ := TensorProduct.exists_orthonormal_sum_tmul_eq x
  have hrT : (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor H (∑ i, ψ i ⊗ₜ e i) =
      ∑ i, T (ψ i) ⊗ₜ e i := by
    simp [map_sum]
  rw [hrT, ← toReal_eNorm (Lp.tensorToLp 𝕜 H q ν _), ← toReal_eNorm (Lp.tensorToLp 𝕜 H p μ _),
    eNorm_tensorToLp_sum_tmul _ he, eNorm_tensorToLp_sum_tmul _ he]
  set c := eLpNorm id (max p q) γ / eLpNorm id q γ
  set X := eLpNorm (fun t ↦ √(∑ i, ‖T (ψ i) t‖ ^ 2)) q ν
  set Y := eLpNorm (fun s ↦ √(∑ i, ‖ψ i s‖ ^ 2)) p μ
  have hY : Y ≠ ∞ := by
    have h : ‖Lp.tensorToLp 𝕜 H p μ (∑ i, ψ i ⊗ₜ e i)‖ₑ ≠ ∞ := eNorm_ne_top
    rwa [eNorm_tensorToLp_sum_tmul ψ he] at h
  -- Divide the square function estimate by `c_q`.
  have hX : X ≤ c * ‖T‖ₑ * Y := by
    have key := eLpNorm_mul_eLpNorm_sqrt_sum_sq_le (hγ n) hp hq T ψ
    rw [mul_comm] at key
    calc X ≤ eLpNorm id (max p q) γ * ‖T‖ₑ * Y / eLpNorm id q γ :=
          (ENNReal.le_div_iff_mul_le (.inl hq₀) (.inl hq_top)).2 key
      _ = c * ‖T‖ₑ * Y := by simp only [c, div_eq_mul_inv]; ring
  calc X.toReal ≤ (c * ‖T‖ₑ * Y).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.div_ne_top hr hq₀) eNorm_ne_top) hY) hX
    _ = c.toReal * ‖T‖ * Y.toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm]

/-- The extension of `T` to `H`-valued functions, with norm at most `(c_{max p q} / c_q) ‖T‖`. -/
private theorem exists_tensorExtension_norm_le [CompleteSpace H]
    (hγ : ∀ (n : ℕ) (a : Fin n → 𝕜), (Measure.pi fun _ : Fin n ↦ γ).map
      (fun z ↦ ∑ i, a i * z i) = γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hq₀ : eLpNorm id q γ ≠ 0) (hq_top : eLpNorm id q γ ≠ ∞)
    (hr : eLpNorm id (max p q) γ ≠ ∞) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) :
    ∃ U : Lp H p μ →L[𝕜] Lp H q ν, (∀ (φ : Lp 𝕜 p μ) (x : H),
      U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)) ∧
      ∀ f, ‖U f‖ ≤ (eLpNorm id (max p q) γ / eLpNorm id q γ).toReal * ‖T‖ * ‖f‖ := by
  set f := Lp.tensorToLp 𝕜 H q ν ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor H
  have hL : ∀ x, ‖f x‖ ≤ (eLpNorm id (max p q) γ / eLpNorm id q γ).toReal * ‖T‖ *
      ‖Lp.tensorToLp 𝕜 H p μ x‖ :=
    norm_tensorToLp_rTensor_le hγ hp hq hq₀ hq_top hr T
  have hd := Lp.denseRange_tensorToLp (𝕜 := 𝕜) (X := H) (μ := μ) hp
  refine ⟨f.extendOfBound (Lp.tensorToLp 𝕜 H p μ) _ hL, fun φ x ↦ ?_,
    LinearMap.norm_extendOfBound_apply_le f _ _ hL hd⟩
  simpa only [f, LinearMap.comp_apply, LinearMap.rTensor_tmul, Lp.tensorToLp_tmul, coe_coe] using
    LinearMap.extendOfBound_apply f _ _ hL hd (φ ⊗ₜ x)

variable (H) in
/-- **Hilbert-valued extensions.** Let `γ` be a probability measure on `𝕜` such that a linear
combination `∑ i, a i * z i` of independent coordinates with law `γ` has the law of
`√(∑ i, ‖a i‖ ^ 2) * z` for `z` with law `γ`, with nonzero finite `Lᵖ` and `L^q` norms. Then for
`1 ≤ p, q < ∞` every bounded operator `T : Lᵖ(μ) → L^q(ν)` has a tensor extension to every
Hilbert space `H`. -/
theorem hasTensorExtension_of_map_sum_mul_pi [CompleteSpace H]
    (hγ : ∀ (n : ℕ) (a : Fin n → 𝕜), (Measure.pi fun _ : Fin n ↦ γ).map
      (fun z ↦ ∑ i, a i * z i) = γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hq₀ : eLpNorm id q γ ≠ 0) (hp_top : eLpNorm id p γ ≠ ∞)
    (hq_top : eLpNorm id q γ ≠ ∞) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : T.HasTensorExtension H :=
  let ⟨U, hU, _⟩ := exists_tensorExtension_norm_le (H := H) hγ hp hq hq₀ hq_top
    ((max_choice p q).elim (fun h ↦ by rwa [h]) fun h ↦ by rwa [h]) T
  .intro U hU

/-- **The norm of a Hilbert-valued extension.** Under the hypotheses of
`ContinuousLinearMap.hasTensorExtension_of_map_sum_mul_pi`, the extension of `T` to `H` has
norm at most `max 1 (cₚ / c_q) ‖T‖`, where `cᵣ` is the `Lʳ` norm of `γ`. -/
theorem norm_tensorExtension_le_of_map_sum_mul_pi [CompleteSpace H]
    (hγ : ∀ (n : ℕ) (a : Fin n → 𝕜), (Measure.pi fun _ : Fin n ↦ γ).map
      (fun z ↦ ∑ i, a i * z i) = γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hq₀ : eLpNorm id q γ ≠ 0) (hp_top : eLpNorm id p γ ≠ ∞)
    (hq_top : eLpNorm id q γ ≠ ∞) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) :
    ‖T.tensorExtension H‖ ≤ max 1 ((eLpNorm id p γ).toReal / (eLpNorm id q γ).toReal) * ‖T‖ := by
  obtain ⟨U, hU, hUb⟩ := exists_tensorExtension_norm_le (H := H) hγ hp hq hq₀ hq_top
    ((max_choice p q).elim (fun h ↦ by rwa [h]) fun h ↦ by rwa [h]) T
  rw [← eq_tensorExtension_of_forall hp hU]
  refine (opNorm_le_bound _ (by positivity) hUb).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg T))
  rcases max_choice p q with h | h <;> rw [h]
  · rw [ENNReal.toReal_div]
    exact le_max_right _ _
  · rw [ENNReal.div_self hq₀ hq_top, ENNReal.toReal_one]
    exact le_max_left _ _

/-- **Hilbert-valued extensions are isometric for `p ≤ q`.** Under the hypotheses of
`ContinuousLinearMap.hasTensorExtension_of_map_sum_mul_pi`, if `p ≤ q` and `H` is nonzero, the
extension of `T` to `H` has norm `‖T‖`. -/
theorem norm_tensorExtension_eq_of_map_sum_mul_pi [CompleteSpace H] [Nontrivial H]
    (hγ : ∀ (n : ℕ) (a : Fin n → 𝕜), (Measure.pi fun _ : Fin n ↦ γ).map
      (fun z ↦ ∑ i, a i * z i) = γ.map fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : 𝕜) * z)
    (hq : q ≠ ∞) (hpq : p ≤ q) (hq₀ : eLpNorm id q γ ≠ 0) (hq_top : eLpNorm id q γ ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : ‖T.tensorExtension H‖ = ‖T‖ := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hr : eLpNorm id (max p q) γ ≠ ∞ := by rwa [max_eq_right hpq]
  obtain ⟨U, hU, hUb⟩ := exists_tensorExtension_norm_le (H := H) hγ hp hq hq₀ hq_top hr T
  rw [max_eq_right hpq, ENNReal.div_self hq₀ hq_top, ENNReal.toReal_one, one_mul] at hUb
  refine le_antisymm ?_ (HasTensorExtension.intro U hU).norm_le_norm_tensorExtension
  rw [← eq_tensorExtension_of_forall hp hU]
  exact opNorm_le_bound _ (norm_nonneg T) hUb

end Hilbert

section Gaussian

variable {S R H : Type*} [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [NormedAddCommGroup H]

/-- A finite exponent `r ≥ 1` has a nonzero finite standard real Gaussian moment. -/
private theorem eLpNorm_id_gaussianReal_ne_zero_and_ne_top {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r ≠ ∞) : eLpNorm id r (gaussianReal 0 1) ≠ 0 ∧ eLpNorm id r (gaussianReal 0 1) ≠ ∞ := by
  have h := toReal_eLpNorm_id_gaussianReal_pos one_ne_zero
    (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  exact ⟨fun h0 ↦ by simp [h0] at h, fun ht ↦ by simp [ht] at h⟩

/-- A finite exponent `r ≥ 1` has a nonzero finite standard complex Gaussian moment. -/
private theorem eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : r ≠ ∞) :
    eLpNorm id r properComplexGaussianScalar ≠ 0 ∧
      eLpNorm id r properComplexGaussianScalar ≠ ∞ := by
  have h := toReal_eLpNorm_id_properComplexGaussianScalar_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  exact ⟨fun h0 ↦ by simp [h0] at h, fun ht ↦ by simp [ht] at h⟩

section Real

variable [InnerProductSpace ℝ H] [CompleteSpace H]

variable (H) in
/-- **Real Hilbert-valued extensions** (Marcinkiewicz–Zygmund). For `1 ≤ p, q < ∞`, every bounded
operator `T : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` has a tensor extension to every real Hilbert space `H`. -/
theorem hasTensorExtension_real (hp : p ≠ ∞) (hq : q ≠ ∞) (T : Lp ℝ p μ →L[ℝ] Lp ℝ q ν) :
    T.HasTensorExtension H :=
  hasTensorExtension_of_map_sum_mul_pi H (fun _ a ↦ map_sum_mul_pi_gaussianReal a)
    hp hq (eLpNorm_id_gaussianReal_ne_zero_and_ne_top hq).1
    (eLpNorm_id_gaussianReal_ne_zero_and_ne_top hp).2
    (eLpNorm_id_gaussianReal_ne_zero_and_ne_top hq).2 T

/-- **The norm of a real Hilbert-valued extension.** For `1 ≤ p, q < ∞`, the extension of a bounded
operator `T : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` to a real Hilbert space `H` has norm at most
`max 1 (cₚ / c_q) ‖T‖`, where `cᵣ` is the `Lʳ` norm of a standard real Gaussian, given by
`TauCeti.Probability.eLpNorm_id_gaussianReal`. -/
theorem norm_tensorExtension_le_real (hp : p ≠ ∞) (hq : q ≠ ∞) (T : Lp ℝ p μ →L[ℝ] Lp ℝ q ν) :
    ‖T.tensorExtension H‖ ≤ max 1 ((eLpNorm id p (gaussianReal 0 1)).toReal /
      (eLpNorm id q (gaussianReal 0 1)).toReal) * ‖T‖ :=
  norm_tensorExtension_le_of_map_sum_mul_pi (fun _ a ↦ map_sum_mul_pi_gaussianReal a)
    hp hq (eLpNorm_id_gaussianReal_ne_zero_and_ne_top hq).1
    (eLpNorm_id_gaussianReal_ne_zero_and_ne_top hp).2
    (eLpNorm_id_gaussianReal_ne_zero_and_ne_top hq).2 T

/-- **Real Hilbert-valued extensions are isometric for `p ≤ q`.** For `1 ≤ p ≤ q < ∞` and a
nonzero real Hilbert space `H`, the extension of a bounded operator `T : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` to
`H` has norm `‖T‖`. -/
theorem norm_tensorExtension_real [Nontrivial H] (hq : q ≠ ∞) (hpq : p ≤ q)
    (T : Lp ℝ p μ →L[ℝ] Lp ℝ q ν) : ‖T.tensorExtension H‖ = ‖T‖ :=
  norm_tensorExtension_eq_of_map_sum_mul_pi (fun _ a ↦ map_sum_mul_pi_gaussianReal a)
    hq hpq (eLpNorm_id_gaussianReal_ne_zero_and_ne_top hq).1
    (eLpNorm_id_gaussianReal_ne_zero_and_ne_top hq).2 T

end Real

section Complex

variable [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- **Complex Hilbert-valued extensions** (Marcinkiewicz–Zygmund). For `1 ≤ p, q < ∞`, every
bounded operator `T : Lᵖ(μ; ℂ) → L^q(ν; ℂ)` has a tensor extension to every complex Hilbert space
`H`. -/
theorem hasTensorExtension_complex (hp : p ≠ ∞) (hq : q ≠ ∞) (T : Lp ℂ p μ →L[ℂ] Lp ℂ q ν) :
    T.HasTensorExtension H :=
  hasTensorExtension_of_map_sum_mul_pi H
    (fun _ a ↦ map_sum_mul_pi_properComplexGaussianScalar a)
    hp hq (eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top hq).1
    (eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top hp).2
    (eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top hq).2 T

/-- **The norm of a complex Hilbert-valued extension.** For `1 ≤ p, q < ∞`, the extension of a
bounded operator `T : Lᵖ(μ; ℂ) → L^q(ν; ℂ)` to a complex Hilbert space `H` has norm at most
`max 1 (cₚ / c_q) ‖T‖`, where `cᵣ` is the `Lʳ` norm of a standard circular complex Gaussian, given
by `TauCeti.Probability.eLpNorm_id_properComplexGaussianScalar`. -/
theorem norm_tensorExtension_le_complex (hp : p ≠ ∞) (hq : q ≠ ∞)
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ q ν) :
    ‖T.tensorExtension H‖ ≤ max 1 ((eLpNorm id p properComplexGaussianScalar).toReal /
      (eLpNorm id q properComplexGaussianScalar).toReal) * ‖T‖ :=
  norm_tensorExtension_le_of_map_sum_mul_pi
    (fun _ a ↦ map_sum_mul_pi_properComplexGaussianScalar a)
    hp hq (eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top hq).1
    (eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top hp).2
    (eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top hq).2 T

/-- **Complex Hilbert-valued extensions are isometric for `p ≤ q`.** For `1 ≤ p ≤ q < ∞` and a
nonzero complex Hilbert space `H`, the extension of a bounded operator
`T : Lᵖ(μ; ℂ) → L^q(ν; ℂ)` to `H` has norm `‖T‖`. -/
theorem norm_tensorExtension_complex [Nontrivial H] (hq : q ≠ ∞) (hpq : p ≤ q)
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ q ν) : ‖T.tensorExtension H‖ = ‖T‖ :=
  norm_tensorExtension_eq_of_map_sum_mul_pi
    (fun _ a ↦ map_sum_mul_pi_properComplexGaussianScalar a)
    hq hpq (eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top hq).1
    (eLpNorm_id_properComplexGaussianScalar_ne_zero_and_ne_top hq).2 T

end Complex

end Gaussian

end ContinuousLinearMap
