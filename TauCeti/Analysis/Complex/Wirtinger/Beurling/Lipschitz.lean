/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Complex.Pompeiu.Lipschitz
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Analysis.Complex.Wirtinger.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# The Calderón–Zygmund estimate for compactly supported Lipschitz functions

For `1 < p < ∞` there is a constant `C` with `‖Dv‖_p ≤ C ‖\bar∂v‖_p` for every compactly supported
Lipschitz function `v : ℂ → F`, with values in a finite-dimensional complex normed space, whatever
its Lipschitz constant
(`TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_lipschitzWith`). For smooth
functions into a complex Hilbert space this is
`TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_hasCompactSupport`.

Such a function is the Cauchy transform of its `\bar∂`
(`LipschitzWith.cauchyTransform_conjWirtingerDeriv`), so its derivative is, almost everywhere, the
image of `\bar∂v` under the Beurling transform and the identity, which are bounded on `Lᵖ`. For an
inner product space of values this is `TauCeti.eLpNorm_wirtingerPartsCLM_beurlingLp_le`; a general
finite-dimensional space is carried to a Euclidean one by a complex-linear isomorphism, at the cost
of the norms of the isomorphism and its inverse.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Section 9.4.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

/-- The Calderón–Zygmund estimate for compactly supported Lipschitz functions into a
finite-dimensional complex inner product space. -/
private theorem exists_eLpNorm_fderiv_le_of_lipschitzWith_of_inner (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {v : ℂ → F} {K : ℝ≥0}, LipschitzWith K v → HasCompactSupport v →
      eLpNorm (fderiv ℝ v) p volume ≤
        C * eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) p volume := by
  have := FiniteDimensional.completeSpace ℂ F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  refine ⟨‖beurlingLp (F := F) p hp hp_top‖₊ + 1, fun {v K} hv hc ↦ ?_⟩
  have hgL := hv.memLp_conjWirtingerDeriv hc p
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support (fun z ↦ conjWirtingerDeriv v z 1) ⊆ Metric.closedBall 0 r :=
    (support_conjWirtingerDeriv_apply_subset v 1).trans hr
  have hT := hasWeakFDerivOn_cauchyTransform_of_memLp hp hp_top hgL hsupp ⊤
  rw [hv.cauchyTransform_conjWirtingerDeriv hc] at hT
  have hv' := (hv.locallyLipschitz.locallyLipschitzOn (s := ((⊤ : Opens ℂ) : Set ℂ)))
    |>.hasWeakFDerivOn_fderiv (μ := volume)
  have he := hv'.ae_eq hT
  rw [Opens.coe_top, Measure.restrict_univ] at he
  rw [eLpNorm_congr_ae he]
  exact_mod_cast eLpNorm_wirtingerPartsCLM_beurlingLp_le hp hp_top hgL

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The Calderón–Zygmund estimate for compactly supported Lipschitz functions.** For
`1 < p < ∞` there is a constant `C` with `‖Dv‖_p ≤ C ‖\bar∂v‖_p` for every compactly supported
Lipschitz function `v : ℂ → F`, whatever its Lipschitz constant. For smooth functions into a
Hilbert space this is
`TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_hasCompactSupport`. -/
theorem exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_lipschitzWith {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {v : ℂ → F} {K : ℝ≥0}, LipschitzWith K v → HasCompactSupport v →
      eLpNorm (fderiv ℝ v) p volume ≤
        C * eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) p volume := by
  have := FiniteDimensional.completeSpace ℂ F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  -- Carry `F` to a Euclidean space by a complex-linear isomorphism `e`.
  let G := EuclideanSpace ℂ (Fin (Module.finrank ℂ F))
  let e : F ≃L[ℂ] G := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e' : G ≃L[ℝ] F := e.symm.restrictScalars' ℝ
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le_of_lipschitzWith_of_inner G hp hp_top
  refine ⟨‖(e' : G →L[ℝ] F)‖₊ * C * ‖(e : F →L[ℂ] G)‖₊, fun {v K} hv hc ↦ ?_⟩
  set w : ℂ → G := fun z ↦ e (v z)
  have hw : LipschitzWith (‖(e : F →L[ℂ] G)‖₊ * K) w := (e : F →L[ℂ] G).lipschitzWith.comp hv
  have hwc : HasCompactSupport w := hc.comp_left e.map_zero
  -- `Dv = e⁻¹ ∘ Dw` and `\bar∂w = e (\bar∂v)`.
  have hvw : v = e' ∘ w := funext fun z ↦ by simp [e', w]
  have hD (z : ℂ) : fderiv ℝ v z = (e' : G →L[ℝ] F).comp (fderiv ℝ w z) := by
    rw [hvw, e'.comp_fderiv]
  have hdbar (z : ℂ) : conjWirtingerDeriv w z 1 = e (conjWirtingerDeriv v z 1) := by
    rw [e.conjWirtingerDeriv_comp_left_apply, conjWirtingerDeriv_apply_eq_complexAntilinearPartL]
  borelize (ℂ →L[ℝ] F)
  have h1 : eLpNorm (fderiv ℝ v) p volume ≤
      ‖(e' : G →L[ℝ] F)‖₊ * eLpNorm (fderiv ℝ w) p volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (measurable_fderiv ℝ v).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [hD, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
        exact ContinuousLinearMap.opNNNorm_comp_le _ _) p
  have h2 : eLpNorm (fun z ↦ conjWirtingerDeriv w z 1) p volume ≤
      ‖(e : F →L[ℂ] G)‖₊ * eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) p volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
      (hw.memLp_conjWirtingerDeriv hwc p).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [hdbar, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
        exact (e : F →L[ℂ] G).le_opNNNorm _) p
  calc eLpNorm (fderiv ℝ v) p volume
      ≤ ‖(e' : G →L[ℝ] F)‖₊ * eLpNorm (fderiv ℝ w) p volume := h1
    _ ≤ ‖(e' : G →L[ℝ] F)‖₊ * (C * eLpNorm (fun z ↦ conjWirtingerDeriv w z 1) p volume) := by
        gcongr
        exact hC hw hwc
    _ ≤ ‖(e' : G →L[ℝ] F)‖₊ * (C * (‖(e : F →L[ℂ] G)‖₊ *
          eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) p volume)) := by
        gcongr
    _ = _ := by
        push_cast
        ring

end TauCeti
