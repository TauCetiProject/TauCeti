/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Adjoint
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Lp.BochnerDual

/-!
# Bounds for the adjoint martingale transform

A terminal bound for an operator-valued martingale transform gives the same bound for its
pointwise adjoint transform at the conjugate exponent, provided the adjoint coefficients have
strongly measurable evaluations at their current levels. Both conjugate endpoint pairs are
included. The fibres need not be reflexive or separable, and coefficient bounds may have
vector-dependent exceptional null sets.

The proof uses simple primal functions to norm the dual-valued output, conditions these tests
onto the terminal level, and applies
`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`. Integrability of the scalar
pairings follows directly from the primal coefficient bounds, without first establishing a
norm bound for the adjoint coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5.a, especially Proposition 3.5.5.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}
  {a b : ℤ} {p q : ℝ≥0∞} [p.HolderConjugate q]

variable [CompleteSpace E] {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]

/-- A terminal bound for every primal martingale implies the same bound for the
pointwise adjoint transform at the conjugate exponent, including both endpoint pairs.
Only the evaluations of the adjoint coefficients need be strongly measurable; reflexivity
and separability of the fibres are unnecessary. -/
theorem eLpNorm_martingaleTransform_adjoint_le_of_bound {C : ℝ≥0∞}
    (hab : a ≤ b)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hzC : ∃ K, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ K * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j ∈ Ioc a b, ∃ K, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ K * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[ℱ a] fun ω ↦ l.comp (z ω))
    (hv' : ∀ j ∈ Ioc a b, ∀ l : StrongDual ℝ Y,
      StronglyMeasurable[ℱ j] fun ω ↦ l.comp (v j ω))
    (hC : ∀ f : ℤ → Ω → E, MartingaleOnCover f ℱ μ → MemLp (f b) p μ →
      eLpNorm (martingaleTransform z v a f b) p μ ≤ C * eLpNorm (f b) p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (hgb : MemLp (g b) q μ) :
    eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) q μ ≤
        C * eLpNorm (g b) q μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le a)
  have hp := ENNReal.HolderConjugate.one_le p q
  have hq := ENNReal.HolderConjugate.one_le q p
  have hm := stronglyMeasurable_martingaleTransform
    (z := fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
    (v := fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω))
    (fun j _ ↦ hg.stronglyAdapted j) hab hz' hv'
  have hI {u : Ω → E} (hu : MemLp u p μ) :=
    hu.integrable_martingaleTransform_adjoint_apply (hg.memLp_of_le hab hq hgb)
      (fun j hj ↦ (hg.memLp_of_le (mem_Ioc.mp hj).2 hq hgb).sub
        (hg.memLp_of_le (by have := (mem_Ioc.mp hj).2; omega) hq hgb))
      (fun x ↦ ((hz x).mono (ℱ.le a)).aestronglyMeasurable) hzC
      (fun j hj x ↦ ((hv j hj x).mono (ℱ.le _)).aestronglyMeasurable) hvC
  have hmμ := (hm.mono (ℱ.le b)).aestronglyMeasurable (μ := μ)
  refine hmμ.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p) fun u hu ↦ ?_
  have hup : MemLp u p μ := by
    by_cases hpt : p = ∞
    · simpa [hpt] using u.memLp_top μ
    · exact (u.memLp_iff_integrable hpt).mpr hu
  let f : ℤ → Ω → E := fun j ↦ μ[u | ℱ j]
  have hf : MartingaleOnCover f ℱ μ := (martingale_condExp u ℱ μ).martingaleOnCover
  have hfb : MemLp (f b) p μ := hup.condExp hp
  have hres := MeasureTheory.integral_bilin_sub_condExp
    (ContinuousLinearMap.id ℝ (StrongDual ℝ E)) (ℱ.le b) hm.aestronglyMeasurable hu
  simp only [ContinuousLinearMap.id_apply, map_sub] at hres
  rw [integral_sub (hI hup) (hI hfb), sub_eq_zero] at hres
  rw [hres, ← integral_martingaleTransform_adjoint_pairing_of_memLp
    hf hg hab hfb hgb hz hzC hv hvC]
  calc
    _ ≤ eLpNorm (g b) q μ * eLpNorm (martingaleTransform z v a f b) p μ :=
      enorm_integral_clm_apply_le
    _ ≤ eLpNorm (g b) q μ * (C * eLpNorm (f b) p μ) := by gcongr; exact hC f hf hfb
    _ ≤ eLpNorm (g b) q μ * (C * eLpNorm u p μ) := by
      gcongr
      exact eLpNorm_condExp_le_eLpNorm _ hp
    _ = _ := by ac_rfl

end TauCeti
