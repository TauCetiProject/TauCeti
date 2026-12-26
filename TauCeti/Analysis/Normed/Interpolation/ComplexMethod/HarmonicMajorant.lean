/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.VerticalStrip.Disk
public import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Basic
import TauCeti.Analysis.Complex.VerticalStrip.HarmonicMajorant
import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.CircleAverage
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Harmonic majorants bound the complex interpolation norm

Let `(X₀, X₁)` be a compatible couple of complex normed spaces, `0 < θ < 1`, and let `F` be a
bounded-boundary strip function with boundary traces `g = (g₀, g₁)` and `F θ = u`. The
three-lines bound `‖u‖_θ ≤ max ‖g₀‖ ‖g₁‖` uses only the suprema of the boundary norms. The bound
proved here lets the boundary bounds vary along the two lines. Transport the lines to the unit
circle by the map `TauCeti.Complex.HadamardThreeLines.stripToDisk θ`, which sends `θ` to the
centre. If `φ` is a continuous function on the circle with

`‖g₀ t‖ ≤ exp (φ (stripToDisk θ (t i)))` and `‖g₁ t‖ ≤ exp (φ (stripToDisk θ (1 + t i)))`

for all real `t`, then `‖u‖_θ ≤ exp (⨍ φ)`, where `⨍ φ` is the average of `φ` over the unit
circle (`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_exp_circleAverage`). Since the
average over the circle is the harmonic measure of the strip seen from `θ`, the continuous
majorant `φ` of the logarithmic boundary norms is averaged against that harmonic measure. Written
on the strip, `⨍ φ` is the sum of the integrals of `φ ∘ stripToDisk θ` along the two boundary
lines against the strip Poisson kernels `P(θ, ·)` and `P(1 - θ, ·)`
(`TauCeti.Complex.HadamardThreeLines.circleAverage_eq_stripPoisson_integrals`), so the bound reads
`‖u‖_θ ≤ exp (∫ P(θ, ·) φ∘stripToDisk + ∫ P(1 - θ, ·) φ∘stripToDisk)`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_exp_stripPoisson_integrals`).

Taking the infimum over such majorants bounds `log ‖u‖_θ` by the integrals of the logarithms of
the boundary norms against the Poisson kernels of the strip. That is the estimate which compares
complex interpolation of vector-valued `ℓ^q` sums with the `ℓ^q` sums of the interpolation spaces
of the coordinates.

## The argument

For `η > 0`, multiply `F` by a bounded holomorphic function `m` on the strip with
`‖m‖ ≤ exp (η - φ ∘ stripToDisk θ)` on both boundary lines and `‖m θ‖ = exp (-⨍ φ)`
(`TauCeti.Complex.HadamardThreeLines.exists_diffContOnCl_norm_le_exp_sub_stripToDisk`). The
product has boundary traces of norm at most `exp η` and value `m θ • u` at `θ`, so
`exp (-⨍ φ) ‖u‖_θ ≤ exp η`. Let `η → 0`.

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Lemma 4.3.2 and §5.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma C.2.10.
-/

public section

open Complex Complex.HadamardThreeLines Metric Set
open scoped BoundedContinuousFunction

namespace TauCeti.CompatibleCouple.ComplexMethodSpace

open TauCeti.Complex.HadamardThreeLines

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ}

/-- **Harmonic majorant bound.** Let `0 < θ < 1` and let `F` be a bounded-boundary strip function
with traces `g` and `F θ = u`. Let `φ` be continuous on the unit circle with
`‖g₀ t‖ ≤ exp (φ (stripToDisk θ (t i)))` and `‖g₁ t‖ ≤ exp (φ (stripToDisk θ (1 + t i)))` for all
real `t`. Then `‖u‖_θ ≤ exp (⨍ φ)`, where `⨍ φ` is the average of `φ` over the unit circle. -/
theorem norm_le_exp_circleAverage (hθ : θ ∈ Ioo 0 1) {u : C.ComplexMethodSpace θ}
    {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)} (hF : C.IsBoundedStripFunction F g)
    (hu : toSum u = F θ) {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1))
    (h₀ : ∀ t : ℝ, ‖g.1 t‖ ≤ Real.exp (φ (stripToDisk θ (t * I))))
    (h₁ : ∀ t : ℝ, ‖g.2 t‖ ≤ Real.exp (φ (stripToDisk θ (1 + t * I)))) :
    ‖u‖ ≤ Real.exp (Real.circleAverage φ 0 1) := by
  refine Real.le_of_forall_pos_le_exp_mul (c := 1) fun η hη ↦ ?_
  obtain ⟨m, hm, ⟨K, hK⟩, hm₀, hm₁, hmθ⟩ :=
    exists_diffContOnCl_norm_le_exp_sub_stripToDisk hθ hφ hη
  have hmc : ContinuousOn m (verticalClosedStrip 0 1) := by
    simpa [closure_verticalStrip zero_lt_one] using hm.continuousOn
  -- The multiplied boundary traces have norm at most `exp η`.
  have hb {a : ℂ} {x s : ℝ} (ha : ‖a‖ ≤ Real.exp (η - s)) (hx : x ≤ Real.exp s) (hx0 : 0 ≤ x) :
      ‖a‖ * x ≤ Real.exp η := by
    calc ‖a‖ * x ≤ Real.exp (η - s) * Real.exp s := by gcongr
      _ = Real.exp η := by rw [← Real.exp_add, sub_add_cancel]
  have hB₀ (t : ℝ) : ‖m (t * I) • g.1 t‖ ≤ Real.exp η :=
    (norm_smul _ _).trans_le (hb (hm₀ t) (h₀ t) (norm_nonneg _))
  have hB₁ (t : ℝ) : ‖m (1 + t * I) • g.2 t‖ ≤ Real.exp η :=
    (norm_smul _ _).trans_le (hb (hm₁ t) (h₁ t) (norm_nonneg _))
  have hc₀ : Continuous fun t : ℝ ↦ m (t * I) • g.1 t :=
    (hmc.comp_continuous (by fun_prop) fun t ↦ by simp).smul g.1.continuous
  have hc₁ : Continuous fun t : ℝ ↦ m (1 + t * I) • g.2 t :=
    (hmc.comp_continuous (by fun_prop) fun t ↦ by simp).smul g.2.continuous
  have hG := hF.smul hm hK (g' := (.ofNormedAddCommGroup _ hc₀ (Real.exp η) hB₀,
      .ofNormedAddCommGroup _ hc₁ (Real.exp η) hB₁))
    (fun t ↦ by simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup])
    (fun t ↦ by simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup])
  -- The three-lines bound for the product: `exp (-⨍ φ) ‖u‖_θ ≤ exp η`.
  have hle : Real.exp (-Real.circleAverage φ 0 1) * ‖u‖ ≤ Real.exp η := by
    rw [← hmθ, ← norm_smul]
    refine (norm_le_of_isBoundedStripFunction ⟨hθ.1.le, hθ.2.le⟩ hG
      (by rw [map_smul, hu])).trans (max_le ?_ ?_)
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₀ (Real.exp_pos η).le hB₀
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₁ (Real.exp_pos η).le hB₁
  rw [← le_div_iff₀' (Real.exp_pos _), Real.exp_neg, div_inv_eq_mul] at hle
  rwa [mul_one]

/-- **Harmonic majorant bound, Poisson form.** Under the hypotheses of `norm_le_exp_circleAverage`,
`‖u‖_θ` is at most the exponential of the integrals of `φ ∘ stripToDisk θ` along the two boundary
lines against the strip Poisson kernels `P(θ, ·)` and `P(1 - θ, ·)`. -/
theorem norm_le_exp_stripPoisson_integrals (hθ : θ ∈ Ioo 0 1) {u : C.ComplexMethodSpace θ}
    {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)} (hF : C.IsBoundedStripFunction F g)
    (hu : toSum u = F θ) {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1))
    (h₀ : ∀ t : ℝ, ‖g.1 t‖ ≤ Real.exp (φ (stripToDisk θ (t * I))))
    (h₁ : ∀ t : ℝ, ‖g.2 t‖ ≤ Real.exp (φ (stripToDisk θ (1 + t * I)))) :
    ‖u‖ ≤ Real.exp ((∫ t : ℝ, stripPoissonKernel θ t * φ (stripToDisk θ (t * I))) +
      ∫ t : ℝ, stripPoissonKernel (1 - θ) t * φ (stripToDisk θ (1 + t * I))) := by
  simpa only [circleAverage_eq_stripPoisson_integrals hθ (hφ.circleIntegrable zero_le_one),
    smul_eq_mul] using norm_le_exp_circleAverage hθ hF hu hφ h₀ h₁

end TauCeti.CompatibleCouple.ComplexMethodSpace
