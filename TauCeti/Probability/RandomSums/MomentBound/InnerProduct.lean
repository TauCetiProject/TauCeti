/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Moment multipliers for random sums in inner-product spaces

Fix a σ-finite measure `ν` on `𝕜 = ℝ` or `ℂ`, and compare moments of random sums
`∑ i, z i • x i` under the product measure `Measure.pi (fun _ ↦ ν)` on the coefficients `z`, as in
`TauCeti.MomentBound`. For a probability measure `ν` the coefficients are independent with law
`ν`.

For `0 < p ≤ q < ∞`, the admissible multipliers on a nonzero inner-product space are exactly
those of the scalar field (`TauCeti.momentBound_innerProduct_iff`). Testing a sum against a
standard Gaussian vector `g` on the finite-dimensional span of the family turns
`‖∑ i, z i • x i‖ ^ q` into a constant times the `q`-th moment of the scalar sum
`∑ i, z i • ⟪g, x i⟫`. The scalar comparison applies for each fixed `g`, and Minkowski's integral
inequality at exponent `q / p ≥ 1` moves the moment in `g` inside the `p`-th moment in `z`
(`TauCeti.lintegral_rpow_le_of_lintegral_rpow_eq_mul`). The converse direction is
`TauCeti.MomentBound.scalar`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The transfer of scalar moment comparisons to finite families in a Euclidean space: test the
random sum against a standard Gaussian vector. -/
private theorem eLpNorm_sum_smul_le_of_forall_scalar_euclidean
    {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : Measure 𝕜) [SigmaFinite ν] {p q : ℝ≥0∞}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞) {K : ℝ≥0∞}
    (hK : ∀ c : ι → 𝕜, eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) p (Measure.pi fun _ ↦ ν))
    (y : ι → EuclideanSpace 𝕜 κ) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • y i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • y i) p (Measure.pi fun _ ↦ ν) := by
  classical
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hs : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp'
  have hq0 : q ≠ 0 := (hp.trans_le hpq).ne'
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hS : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • y i := by fun_prop
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · have hS0 : (fun z : ι → 𝕜 ↦ ∑ i, z i • y i) = 0 := funext fun z ↦ Subsingleton.elim _ _
    rw [hS0, eLpNorm_zero]
    exact zero_le
  -- Instance search does not find `SFinite` for this measure directly; give a finite instance.
  have : IsFiniteMeasure (stdGaussian (EuclideanSpace 𝕜 κ)) := inferInstance
  -- Gaussian moments of `⟪g, v⟫` are `‖v‖ ^ q` times the positive finite constant `c`.
  set e : EuclideanSpace 𝕜 κ := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  have hc0 := (Probability.lintegral_eNorm_inner_rpow_stdGaussian_pos (𝕜 := 𝕜)
    (ne_zero_of_norm_ne_zero (by simp [he]) : e ≠ 0) q.toReal).ne'
  have hctop := (Probability.lintegral_eNorm_inner_rpow_stdGaussian_lt_top (𝕜 := 𝕜) e hr.le).ne
  have hF : Measurable fun w : EuclideanSpace 𝕜 κ × (ι → 𝕜) ↦ ‖⟪w.1, ∑ i, w.2 i • y i⟫_𝕜‖ₑ :=
    by fun_prop
  refine (eLpNorm_le_mul_eLpNorm_iff_lintegral_rpow hS.aestronglyMeasurable hp.ne' hp' hq0 hq
    K).2
    (lintegral_rpow_le_of_lintegral_rpow_eq_mul hF hs (ENNReal.toReal_mono hq hpq) hc0 hctop
      (fun z ↦ Probability.lintegral_eNorm_inner_rpow_stdGaussian he _ _) fun g ↦ ?_)
  -- For fixed `g`, the test function is the norm of the scalar sum `∑ i, z i • ⟪g, y i⟫`.
  have hinner (z : ι → 𝕜) : ⟪g, ∑ i, z i • y i⟫_𝕜 = ∑ i, z i • ⟪g, y i⟫_𝕜 := by
    simp [inner_sum, inner_smul_right]
  simpa only [hinner] using (eLpNorm_le_mul_eLpNorm_iff_lintegral_rpow
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • ⟪g, y i⟫_𝕜).aestronglyMeasurable
    hp.ne' hp' hq0 hq K).1 (hK _)

/-- In an inner-product space, a moment comparison for random sums under the product measure
`Measure.pi (fun _ ↦ ν)` that holds for every scalar family indexed by `ι` holds for every family
of vectors indexed by `ι`, with the same constant. Here `0 < p ≤ q < ∞` and `ν` is σ-finite. -/
theorem eLpNorm_sum_smul_le_mul_eLpNorm_of_forall_scalar
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]
    (ν : Measure 𝕜) [SigmaFinite ν] {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞)
    {K : ℝ≥0∞}
    (hK : ∀ c : ι → 𝕜, eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) p (Measure.pi fun _ ↦ ν))
    (x : ι → H) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) := by
  -- Transport the family isometrically to Euclidean coordinates on its span.
  let V := Submodule.span 𝕜 (Set.range x)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let b := stdOrthonormalBasis 𝕜 V
  let L : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)) →ₗᵢ[𝕜] H :=
    V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let y : ι → EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)) :=
    fun i ↦ b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hLy (z : ι → 𝕜) : L (∑ i, z i • y i) = ∑ i, z i • x i := by
    simp [L, y]
  have heq (r : ℝ≥0∞) : eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) r (Measure.pi fun _ ↦ ν) =
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • y i) r (Measure.pi fun _ ↦ ν) := by
    simp only [← hLy, LinearIsometry.eLpNorm_comp]
  rw [heq, heq]
  exact eLpNorm_sum_smul_le_of_forall_scalar_euclidean ν hp hpq hq hK y

/-- On a nonzero inner-product space, the admissible multipliers for moment comparisons of
random sums under the product measure `Measure.pi (fun _ ↦ ν)` are exactly those for scalar-valued
sums with the same coefficient measure `ν`, whenever `0 < p ≤ q < ∞`. For a probability measure
`ν` the coefficients are independent with law `ν`. -/
theorem momentBound_innerProduct_iff {ν : Measure 𝕜} [SigmaFinite ν] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Nontrivial H] {p q : ℝ≥0∞} (hp : 0 < p)
    (hpq : p ≤ q) (hq : q ≠ ∞) (K : ℝ≥0) :
    MomentBound ν H q p K ↔ MomentBound ν 𝕜 q p K :=
  ⟨MomentBound.scalar, fun h ↦ momentBound_iff.2 fun n x ↦
    eLpNorm_sum_smul_le_mul_eLpNorm_of_forall_scalar ν hp hpq hq (momentBound_iff.1 h n) x⟩

end TauCeti
