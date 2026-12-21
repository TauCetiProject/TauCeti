/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Adjoint
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming

/-!
# Dual bounds for operator-valued martingale transforms

A bound on the transform with pointwise adjoint coefficients gives the same bound on the
original transform at the conjugate exponent. The estimate holds on sigma-finite filtrations,
including the conjugate endpoint pairs, without reflexivity or separability of the fibres.
The coefficient bounds are tested separately on each vector, so their exceptional null sets
may depend on that vector.

The norm is tested against integrable simple dual functions. Their conditional expectations
form dual-valued martingales, to which
`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp` applies. Thus the argument does
not identify the full dual of a Bochner space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5.a, especially Proposition 3.5.5.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}
  {a b : ℤ} {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- A terminal bound for every dual-valued martingale with the pointwise adjoint
coefficients implies the same bound for the original transform at the conjugate exponent.
This includes both endpoint pairs and needs no reflexivity of either fibre. -/
theorem eLpNorm_martingaleTransform_le_of_adjoint_bound {C : ℝ≥0∞}
    (hab : a ≤ b)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hzC : ∃ K, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ K * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j ∈ Ioc a b, ∃ K, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ K * ‖x‖)
    (hC : ∀ g : ℤ → Ω → StrongDual ℝ Y, MartingaleOnCover g ℱ μ → MemLp (g b) q μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) q μ ≤
          C * eLpNorm (g b) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (hfb : MemLp (f b) p μ) :
    eLpNorm (martingaleTransform z v a f b) p μ ≤ C * eLpNorm (f b) p μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le a)
  have hp := ENNReal.HolderConjugate.one_le p q
  have hq := ENNReal.HolderConjugate.one_le q p
  have hm := stronglyMeasurable_martingaleTransform
    (fun j _ ↦ hf.stronglyAdapted j) hab hz
    (fun j hj x ↦ (hv j hj x).mono (ℱ.mono (by omega)))
  have hT := memLp_martingaleTransform (hf.memLp_of_le hab hp hfb)
    (fun j hj ↦ hf.memLp_of_le (mem_Ioc.mp hj).2 hp hfb)
    (fun x ↦ ((hz x).mono (ℱ.le a)).aestronglyMeasurable) hzC
    (fun j hj x ↦ ((hv j hj x).mono (ℱ.le _)).aestronglyMeasurable) hvC
  refine (hm.mono (ℱ.le b)).aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le
    (𝕜 := ℝ) (Y := ⊤) (q' := q) (fun y r hr ↦ ?_) fun u _ hu ↦ ?_
  · obtain ⟨l, hl, hly⟩ := exists_dual_vector'' ℝ y
    exact ⟨l, Submodule.mem_top, hl, by simpa [hly] using hr⟩
  · have huq : MemLp u q μ := by
      by_cases hqt : q = ∞
      · simpa [hqt] using u.memLp_top μ
      · exact (u.memLp_iff_integrable hqt).mpr hu
    let g : ℤ → Ω → StrongDual ℝ Y := fun j ↦ μ[u | ℱ j]
    have hg : MartingaleOnCover g ℱ μ := (martingale_condExp u ℱ μ).martingaleOnCover
    have hgb : MemLp (g b) q μ := huq.condExp hq
    have hpair := integral_martingaleTransform_adjoint_pairing_of_memLp
      hf hg hab hfb hgb hz hzC hv hvC
    have hres := MeasureTheory.integral_bilin_sub_condExp
      (ContinuousLinearMap.apply ℝ ℝ) (ℱ.le b) hm.aestronglyMeasurable hu
    simp only [ContinuousLinearMap.apply_apply, sub_apply] at hres
    rw [integral_sub (huq.integrable_apply hT) (hgb.integrable_apply hT), sub_eq_zero] at hres
    rw [hres, hpair]
    calc
      _ ≤ eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
          (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) q μ *
            eLpNorm (f b) p μ := enorm_integral_clm_apply_le
      _ ≤ (C * eLpNorm (g b) q μ) * eLpNorm (f b) p μ := by gcongr; exact hC g hg hgb
      _ ≤ (C * eLpNorm u q μ) * eLpNorm (f b) p μ := by
        gcongr
        exact eLpNorm_condExp_le_eLpNorm _ hq
      _ = _ := by ac_rfl

end TauCeti
