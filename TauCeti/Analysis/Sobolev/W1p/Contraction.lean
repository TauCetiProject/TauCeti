/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Comp

/-!
# The contraction of a Sobolev one-form with the position vector field

Let `a` be a one-form on a bounded open subset `Ω` of a finite-dimensional real inner product space
`E`, with values in a real normed space `V`. If `a` and its weak derivative are in `Lᵖ(Ω)`, then for
every continuous linear functional `ℓ` on `V` the function `x ↦ ℓ (a x x)` is in `W^{1,p}(Ω)`. On
the unit sphere this function is the normal component of `ℓ ∘ a`, so this is what gives a meaning
to boundary conditions on the normal component of `a`.

## Main statement

* `TauCeti.HasWeakFDerivOn.exists_w1p_value_ae_eq_apply_self`.
-/

public section

open ContinuousLinearMap MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure E}
  [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : E → E →L[ℝ] V}
  {U : E → E →L[ℝ] E →L[ℝ] V}

/-- **The contraction of a `W^{1,p}` one-form with the position vector field is a `W^{1,p}`
function.** If the one-form `a` with values in `V` lies in `Lᵖ` of the bounded open set `Ω` together
with its weak derivative, then for every continuous linear functional `ℓ` on `V` the function
`x ↦ ℓ (a x x)` belongs to `W^{1,p}(Ω)`. -/
theorem HasWeakFDerivOn.exists_w1p_value_ae_eq_apply_self (hΩ : Bornology.IsBounded (Ω : Set E))
    (h : HasWeakFDerivOn μ Ω a U) (ha : MemLp a p (μ.restrict Ω)) (hU : MemLp U p (μ.restrict Ω))
    (ℓ : V →L[ℝ] ℝ) : ∃ w : W1p μ Ω p, W1p.value w =ᵐ[μ.restrict Ω] fun x ↦ ℓ (a x x) := by
  obtain ⟨R, hR⟩ := hΩ.exists_norm_le
  have hR' : ∀ᵐ x ∂μ.restrict Ω, ‖x‖ ≤ R :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hR x hx
  -- The product rule for the evaluation of `ℓ ∘ a` at `x`.
  set L := compL ℝ E V ℝ ℓ
  have hb : MemLp (fun x ↦ L (a x)) p (μ.restrict Ω) := L.comp_memLp' ha
  have hW : MemLp (fun x ↦ L.comp (U x)) p (μ.restrict Ω) := hU.const_clm_comp L
  have hD := (h.clm_comp L).contDiffOn_clm_apply_of_ne_zero (n := 1)
    (Φ := ContinuousLinearMap.apply ℝ ℝ) (ContinuousLinearMap.contDiff _).contDiffOn one_ne_zero
  have hval : MemLp (fun x ↦ ContinuousLinearMap.apply ℝ ℝ x (L (a x))) p (μ.restrict Ω) := by
    refine hb.of_le_mul (c := R) hD.locallyIntegrableOn.aestronglyMeasurable
      (hR'.mono fun x hx ↦ ?_)
    rw [mul_comm]
    exact ((L (a x)).le_opNorm x).trans (by gcongr)
  have hder : MemLp (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).comp (L.comp (U x)) +
      (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] _) x).flip (L (a x))) p
      (μ.restrict Ω) := by
    have hWn : MemLp (fun x ↦ ‖L.comp (U x)‖) p (μ.restrict Ω) :=
      MemLp.norm (E := E →L[ℝ] E →L[ℝ] ℝ) hW
    refine ((hWn.const_mul R).add hb.norm).mono'
      hD.locallyIntegrableOn_deriv.aestronglyMeasurable (hR'.mono fun x hx ↦ ?_)
    have hR0 : 0 ≤ R := (norm_nonneg x).trans hx
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · refine opNorm_le_bound _ (mul_nonneg hR0 (opNorm_nonneg _)) fun v ↦ ?_
      calc ‖L.comp (U x) v x‖ ≤ ‖L.comp (U x)‖ * ‖v‖ * ‖x‖ := (L.comp (U x)).le_opNorm₂ v x
        _ ≤ ‖L.comp (U x)‖ * ‖v‖ * R :=
          mul_le_mul_of_nonneg_left hx (mul_nonneg (opNorm_nonneg _) (norm_nonneg v))
        _ = R * ‖L.comp (U x)‖ * ‖v‖ := by ring
    · congr 1
      ext v
      simp
  obtain ⟨w, hw, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hval hder hD
  exact ⟨w, hw⟩

end TauCeti
