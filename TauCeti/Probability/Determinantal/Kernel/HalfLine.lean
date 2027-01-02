/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Integral
import TauCeti.Analysis.Normed.Operator.Spectrum
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.MeasureTheory.Integral.RankOne
import TauCeti.Probability.Determinantal.Kernel.Gram

/-!
# Fredholm determinants of Gram kernels on half-lines

Let `a : ℝ → E` be a continuous curve in a separable real Hilbert space which is square-integrable
on `(s, ∞)`, and let `G_t = ∫ₜ^∞ a(x) ⊗ a(x) dx`. The kernel `K(x, y) = ⟪a x, a y⟫` on `L²(t, ∞)`
is `T T†` for the operator `T f = ⟪a ·, f⟫`, while `G_t = T† T`, so the resolvent kernel
`R_t = K (1 - K)⁻¹` on `L²(t, ∞)` is `R_t(x, y) = ⟪a x, (1 - G_t)⁻¹ a y⟫`. If `‖G_s‖ < 1`, the
Fredholm determinant on `L²(s, ∞)` is recovered from the diagonal of the resolvents:

`det(I - K) = exp(-∫ₛ^∞ R_t(t, t) dt)`.

The Airy kernel, where `a t` is the translate `Ai(· + t)` in `L²(0, ∞)`, is the motivating example.

## Proof

The operators `G_t` decrease in `t`, so they all have norm less than `1`, and `G_t' = -a(t) ⊗ a(t)`.
Jacobi's formula for Gram kernels (`TauCeti.fredholmDet_inner_eq_mul_exp`) compares the determinants
on `L²(s, ∞)` and on `L²(R, ∞)`, and the latter tend to `1` as `R → ∞`.

## Main results

* `TauCeti.fredholmDet_inner_restrict_Ioi`: the Fredholm determinant of `⟪a x, a y⟫` on `L²(s, ∞)`
  is the exponential of minus the integral of the diagonal resolvent kernel.

## References

* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  159 (1994), 151–174.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.4 and §3.8.
-/

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal Ring

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator `∫_t^∞ a(x) ⊗ a(x) dx`. -/
private noncomputable def tailGram (a : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  ∫ x in Ioi t, rankOne ℝ (a x) (a x)

variable {a : ℝ → E} {s t : ℝ}

omit [InnerProductSpace ℝ E] in
private theorem memLp_tail (ha : MemLp a 2 (volume.restrict (Ioi s))) (hst : s ≤ t) :
    MemLp a 2 (volume.restrict (Ioi t)) :=
  ha.mono_measure (Measure.restrict_mono_set volume (Ioi_subset_Ioi hst))

private theorem integrableOn_rankOne (ha : MemLp a 2 (volume.restrict (Ioi s))) :
    IntegrableOn (fun x ↦ rankOne ℝ (a x) (a x)) (Ioi s) :=
  ha.integrable_rankOne ha

private theorem norm_tailGram_le (ha : MemLp a 2 (volume.restrict (Ioi s))) (hst : s ≤ t) :
    ‖tailGram a t‖ ≤ ‖tailGram a s‖ := by
  refine ContinuousLinearMap.norm_le_norm_of_nonneg_of_le
    (ContinuousLinearMap.nonneg_iff_isPositive.2 (ContinuousLinearMap.isPositive_integral
      fun x ↦ isPositive_rankOne_self _)) ?_
  rw [ContinuousLinearMap.le_def, tailGram, tailGram,
    ← setIntegral_sdiff measurableSet_Ioi (integrableOn_rankOne ha) (Ioi_subset_Ioi hst)]
  exact ContinuousLinearMap.isPositive_integral fun x ↦ isPositive_rankOne_self _

private theorem hasDerivWithinAt_tailGram [CompleteSpace E] (hac : Continuous a)
    (ha : MemLp a 2 (volume.restrict (Ioi s))) (hst : s ≤ t) :
    HasDerivWithinAt (tailGram a) (-rankOne ℝ (a t) (a t)) (Ici s) t := by
  have hc : Continuous fun x ↦ rankOne ℝ (a x) (a x) :=
    ((rankOne ℝ).continuous.comp hac).clm_apply hac
  refine ((hc.integral_hasStrictDerivAt s t).hasDerivAt.const_sub
    (tailGram a s)).hasDerivWithinAt.congr_of_mem (fun u (hu : s ≤ u) ↦ ?_) hst
  rw [tailGram, tailGram, eq_sub_iff_add_eq', intervalIntegral.integral_interval_add_Ioi
    (integrableOn_rankOne ha) (integrableOn_rankOne (memLp_tail ha hu))]

/-- The determinants on `L²(R, ∞)` tend to `1` as `R → ∞`. -/
private theorem tendsto_fredholmDet_inner_restrict_Ioi (hac : Continuous a)
    (ha : MemLp a 2 (volume.restrict (Ioi s))) :
    Tendsto (fun R ↦ fredholmDet (fun x y ↦ ⟪a x, a y⟫) (volume.restrict (Ioi R))) atTop
      (𝓝 1) := by
  have hw := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero (by simp) ha.eLpNorm_lt_top
  -- Every point eventually leaves `(R, ∞)`, so the windows shrink to `∅`.
  have h := tendsto_fredholmDet_restrict_of_norm_le_mul (μ := volume.restrict (Ioi s)) (l := atTop)
    (K := fun x y ↦ ⟪a x, a y⟫) (A := Ioi) (A₀ := ∅) (w := fun x ↦ ‖a x‖₊) (c := 1) (s := univ)
    (.of_forall fun R ↦ measurableSet_Ioi) MeasurableSet.empty
    (Continuous.measurable (by fun_prop)) hac.nnNorm.measurable.aemeasurable
    (by simpa [eNorm_eq_nnNorm] using hw.ne) (by simp)
    (fun x _ y _ ↦ by simpa using norm_inner_le_norm (𝕜 := ℝ) (a x) (a y))
    (ae_of_all _ fun x ↦ (eventually_ge_atTop x).mono fun R hR ↦
      iff_of_false (notMem_Ioi.2 hR) (notMem_empty x))
  rw [Measure.restrict_empty, fredholmDet_zero_measure] at h
  refine h.congr' ((eventually_ge_atTop s).mono fun R hR ↦ ?_)
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hR)]

variable [CompleteSpace E]

private theorem continuousOn_inner_resolvent (hac : Continuous a)
    (ha : MemLp a 2 (volume.restrict (Ioi s))) (hs : ‖tailGram a s‖ < 1) :
    ContinuousOn (fun t ↦ ⟪a t, (1 - tailGram a t)⁻¹ʳ (a t)⟫) (Ici s) := by
  have hG : ContinuousOn (tailGram a) (Ici s) := fun t ht ↦
    (hasDerivWithinAt_tailGram hac ha ht).continuousWithinAt
  have hinv : ContinuousOn (fun t ↦ (1 - tailGram a t)⁻¹ʳ) (Ici s) :=
    NormedRing.continuousOn_inverse.comp (continuousOn_const.sub hG) fun t ht ↦
      isUnit_one_sub_of_norm_lt_one ((norm_tailGram_le ha ht).trans_lt hs)
  exact hac.continuousOn.inner (𝕜 := ℝ) (hinv.clm_apply hac.continuousOn)

private theorem integrableOn_inner_resolvent (hac : Continuous a)
    (ha : MemLp a 2 (volume.restrict (Ioi s))) (hs : ‖tailGram a s‖ < 1) :
    IntegrableOn (fun t ↦ ⟪a t, (1 - tailGram a t)⁻¹ʳ (a t)⟫) (Ioi s) := by
  refine ((ha.integrable_norm_pow two_ne_zero).const_mul (1 - ‖tailGram a s‖)⁻¹).mono'
    (((continuousOn_inner_resolvent hac ha hs).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  have h := (1 - tailGram a t)⁻¹ʳ.le_of_opNorm_le (by
    simpa [ContinuousLinearMap.ringInverse_eq_inverse] using
      ContinuousLinearMap.norm_inverse_one_sub_le (norm_tailGram_le ha (le_of_lt ht)) hs) (a t)
  calc _ ≤ ‖a t‖ * ‖(1 - tailGram a t)⁻¹ʳ (a t)‖ := norm_inner_le_norm _ _
    _ ≤ ‖a t‖ * ((1 - ‖tailGram a s‖)⁻¹ * ‖a t‖) := by gcongr
    _ = _ := by ring

/-- Jacobi's formula compares the determinants on `L²(s, ∞)` and on `L²(R, ∞)`. -/
private theorem fredholmDet_inner_restrict_Ioi_eq_mul_exp [TopologicalSpace.SeparableSpace E]
    (hac : Continuous a) (ha : MemLp a 2 (volume.restrict (Ioi s))) (hs : ‖tailGram a s‖ < 1)
    {R : ℝ} (hsR : s ≤ R) : fredholmDet (fun x y ↦ ⟪a x, a y⟫) (volume.restrict (Ioi s)) =
      fredholmDet (fun x y ↦ ⟪a x, a y⟫) (volume.restrict (Ioi R)) *
        Real.exp (-∫ t in s..R, ⟪a t, (1 - tailGram a t)⁻¹ʳ (a t)⟫) := by
  have hle (t : ℝ) (ht : t ∈ uIcc R s) : s ≤ t := (uIcc_of_ge hsR ▸ ht).1
  have h := fredholmDet_inner_eq_mul_exp (κ := Unit) (G := tailGram a) (α := R) (β := s)
    (c := fun _ ↦ a) (d := fun _ t ↦ -a t) (memLp_tail ha hsR) ha rfl rfl
    (fun t ht ↦ (norm_tailGram_le ha (hle t ht)).trans_lt hs)
    (fun _ ↦ hac.continuousOn) (fun _ ↦ hac.neg.continuousOn)
    fun t ht ↦ ((hasDerivWithinAt_tailGram hac ha (hle t ht)).mono hle).congr_deriv (by simp)
  rw [h, intervalIntegral.integral_symm]
  simp

/-- **The Fredholm determinant of a Gram kernel on a half-line.** Let `a` be a continuous curve in
a separable real Hilbert space, square-integrable on `(s, ∞)`, and put
`G_t = ∫ₜ^∞ a(x) ⊗ a(x) dx`. If `‖G_s‖ < 1`, then the Fredholm determinant of the kernel
`⟪a x, a y⟫` on `L²(s, ∞)` is `exp(-∫ₛ^∞ ⟪a t, (1 - G_t)⁻¹ (a t)⟫ dt)`. The integrand is the value
at `(t, t)` of the resolvent kernel of `⟪a x, a y⟫` on `L²(t, ∞)`. -/
public theorem fredholmDet_inner_restrict_Ioi [TopologicalSpace.SeparableSpace E]
    (hac : Continuous a) (ha : MemLp a 2 (volume.restrict (Ioi s)))
    (hs : ‖∫ x in Ioi s, rankOne ℝ (a x) (a x)‖ < 1) :
    fredholmDet (fun x y ↦ ⟪a x, a y⟫) (volume.restrict (Ioi s)) =
      Real.exp (-∫ t in Ioi s,
        ⟪a t, (1 - ∫ x in Ioi t, rankOne ℝ (a x) (a x))⁻¹ʳ (a t)⟫) := by
  have hlim := (tendsto_fredholmDet_inner_restrict_Ioi hac ha).mul
    ((Real.continuous_exp.tendsto _).comp (intervalIntegral_tendsto_integral_Ioi s
      (integrableOn_inner_resolvent hac ha hs) tendsto_id).neg)
  rw [one_mul] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ((eventually_ge_atTop s).mono
    fun R hR ↦ (fredholmDet_inner_restrict_Ioi_eq_mul_exp hac ha hs hR).symm))

end TauCeti
