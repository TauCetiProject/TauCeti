/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Linearized operators on the cylinder along maps close to an orbit

The linearized Floer operator along a map depends on the map only through its values and first
derivatives. So along a map that is close in `C¹` to an orbit `x`, its coefficient field on jets is
close to a field `M(t)` depending only on the orbit and the data, and the Floer operator of the map
is small. This file proves this as an `ε`-`δ` estimate at a point of the cylinder. It does not
assume that the map solves the Floer equation. Its form on the ends of a pair of pants is
`TauCeti.SymplecticForm.exists_forall_pos_exists_norm_floerConformalJetCoeff_sub_le`.

## Main results

* `TauCeti.SymplecticForm.exists_forall_pos_exists_norm_floerJetCoeff_sub_le`: the coefficient field
  along a map close to the orbit is close to a field depending only on the time, and the Floer
  operator of the map is small.
-/

public section

open Set Function Filter Topology
open scoped Uniformity

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The two quantities controlling the linearized operator on an end are continuous functions of the
time `t`, the value `y` and the derivative `A` of a map: the coefficient field on jets of the
linearized operator of structures `J_t` and Hamiltonian vector fields `X_t`, and the factor
`(1 + ‖J_t(y)‖)² ‖dJ_t(y)‖` times the norm of the Floer operator. -/
private theorem continuous_firstOrderJetCoeff_prodMk_norm {J : ℝ → V → V →L[ℝ] V} {X : ℝ → V → V}
    (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) (hXc : Continuous fun p : ℝ × V ↦ X p.1 p.2)
    (hdJ : Continuous fun p : ℝ × V ↦ fderiv ℝ (J p.1) p.2)
    (hdX : Continuous fun p : ℝ × V ↦ fderiv ℝ (X p.1) p.2) :
    Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦
    (firstOrderJetCoeff (J p.1.1 p.1.2) ((fderiv ℝ (J p.1.1) p.1.2).flip
        (p.2 (0, 1) - X p.1.1 p.1.2) - (J p.1.1 p.1.2).comp (fderiv ℝ (X p.1.1) p.1.2)),
      (1 + ‖J p.1.1 p.1.2‖) ^ 2 * ‖fderiv ℝ (J p.1.1) p.1.2‖ *
        ‖p.2 (1, 0) + J p.1.1 p.1.2 (p.2 (0, 1) - X p.1.1 p.1.2)‖) := by
  have hev (v : ℝ × ℝ) : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ p.2 v :=
    continuous_snd.clm_apply continuous_const
  have hJ' : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ J p.1.1 p.1.2 :=
    hJc.comp continuous_fst
  have hdJ' : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ fderiv ℝ (J p.1.1) p.1.2 :=
    hdJ.comp continuous_fst
  have hdX' : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ fderiv ℝ (X p.1.1) p.1.2 :=
    hdX.comp continuous_fst
  have hη : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ p.2 (0, 1) - X p.1.1 p.1.2 :=
    (hev (0, 1)).sub (hXc.comp continuous_fst)
  have hF : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦
      p.2 (1, 0) + J p.1.1 p.1.2 (p.2 (0, 1) - X p.1.1 p.1.2) :=
    (hev (1, 0)).add (hJ'.clm_apply hη)
  have hflip : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦
      (fderiv ℝ (J p.1.1) p.1.2).flip (p.2 (0, 1) - X p.1.1 p.1.2) :=
    ((flipₗᵢ ℝ V V V).continuous.comp hdJ').clm_apply hη
  have hN : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ (1 + ‖J p.1.1 p.1.2‖) ^ 2 *
      ‖fderiv ℝ (J p.1.1) p.1.2‖ * ‖p.2 (1, 0) + J p.1.1 p.1.2 (p.2 (0, 1) - X p.1.1 p.1.2)‖ := by
    have h₁ : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ (1 + ‖J p.1.1 p.1.2‖) ^ 2 :=
      (continuous_const.add hJ'.norm).pow 2
    have h₂ : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ ‖fderiv ℝ (J p.1.1) p.1.2‖ :=
      (continuous_norm (E := V →L[ℝ] V →L[ℝ] V)).comp hdJ'
    exact (h₁.mul h₂).mul hF.norm
  exact .prodMk (continuous_iff_continuousAt.2 fun p ↦ continuousAt_firstOrderJetCoeff
    hJ'.continuousAt (hflip.sub (hJ'.clm_comp hdX')).continuousAt) hN

/-- **The linearized operator near an orbit.** Let `x` be a continuous curve, and let the structures
`J_e(t)` be of class `C¹` and the Hamiltonians `H(t)` of class `C²`. There are a field `M(t)` of
operators on jets, bounded on `[0, 1]`, and for every `ε > 0` some `δ > 0` such that, for a map `w`
within `δ` of `x` at a point `ζ = (s, t)`, `t ∈ [0, 1]`, with derivative within `δ` of `X_H(x) dt`:

* the coefficient field on jets of the linearized operator along `w` at `ζ` is within `ε` of `M(t)`;
* the Floer operator of `w` at `ζ`, weighted by the factor `(1 + ‖J_e‖)² ‖dJ_e‖` at `w ζ` with which
  it enters the comparison of that operator with its reading in a chart, is at most `ε`. -/
theorem exists_forall_pos_exists_norm_floerJetCoeff_sub_le (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {x : ℝ → V} (hx : Continuous x) :
    ∃ M : ℝ → V × V × V →L[ℝ] V, ∃ B, (∀ t ∈ Icc (0 : ℝ) 1, ‖M t‖ ≤ B) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (w : ℝ × ℝ → V) (ζ : ℝ × ℝ), ζ.2 ∈ Icc (0 : ℝ) 1 →
        ‖w ζ - x ζ.2‖ < δ →
        ‖fderiv ℝ w ζ -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H ζ.2) (x ζ.2))‖ < δ →
        ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) w ζ - M ζ.2‖ ≤ ε ∧
        (1 + ‖(Je ζ.2 (w ζ)).toLinearMap.toContinuousLinearMap‖) ^ 2 *
          ‖fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap) (w ζ)‖ *
          ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) w ζ‖ ≤ ε := by
  -- Both quantities are continuous functions of the time, the value and the derivative.
  set J : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  set X : ℝ → V → V := fun t ↦ ω.hamiltonianVectorField (H t)
  have hX1 : ContDiff ℝ 1 (uncurry X) := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2 := hJe.continuous
  have hdJ : Continuous fun p : ℝ × V ↦ fderiv ℝ (J p.1) p.2 := continuous_fderiv_slice_right hJe
  have hdX : Continuous fun p : ℝ × V ↦ fderiv ℝ (X p.1) p.2 := continuous_fderiv_slice_right hX1
  have hXc : Continuous fun p : ℝ × V ↦ X p.1 p.2 := hX1.continuous
  set Φ : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) → (V × V × V →L[ℝ] V) × ℝ := fun p ↦
    (firstOrderJetCoeff (J p.1.1 p.1.2) ((fderiv ℝ (J p.1.1) p.1.2).flip
        (p.2 (0, 1) - X p.1.1 p.1.2) - (J p.1.1 p.1.2).comp (fderiv ℝ (X p.1.1) p.1.2)),
      (1 + ‖J p.1.1 p.1.2‖) ^ 2 * ‖fderiv ℝ (J p.1.1) p.1.2‖ *
        ‖p.2 (1, 0) + J p.1.1 p.1.2 (p.2 (0, 1) - X p.1.1 p.1.2)‖)
  have hΦ : Continuous Φ := continuous_firstOrderJetCoeff_prodMk_norm hJc hXc hdJ hdX
  -- They are uniformly continuous along the compact curve of jets of the orbit.
  set γ : ℝ → (ℝ × V) × (ℝ × ℝ →L[ℝ] V) := fun t ↦
    ((t, x t), (snd ℝ ℝ ℝ).smulRight (X t (x t)))
  have hγ : Continuous γ := (continuous_id.prodMk hx).prodMk
    ((smulRightL ℝ ℝ ℝ (ℝ × ℝ) V (snd ℝ ℝ ℝ)).continuous.comp
      (hXc.comp (continuous_id.prodMk hx)))
  have hγ₂ (t : ℝ) : (Φ (γ t)).2 = 0 := by simp [Φ, γ]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_fst.comp (hΦ.comp hγ)).continuousOn
  refine ⟨fun t ↦ (Φ (γ t)).1, B, hB, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    ((isCompact_Icc.image hγ).uniformContinuousAt_of_continuousAt Φ
      (fun _ _ ↦ hΦ.continuousAt) (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun w ζ hζ h₀ h₁ ↦ ?_⟩
  have hw := h (a := γ ζ.2) (b := ((ζ.2, w ζ), fderiv ℝ w ζ)) (by
    rw [dist_comm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm, dist_eq_norm]
    exact max_lt (max_lt hδ h₀) h₁) (mem_image_of_mem γ hζ)
  rw [mem_ofPred_eq, dist_comm, Prod.dist_eq, max_lt_iff, hγ₂, dist_zero_right, dist_eq_norm] at hw
  refine ⟨?_, ?_⟩
  · convert hw.1.le using 3
    rw [floerJetCoeff_def]
    congr 1
    ext v
    simp [floerLinearizationCoeff_apply, J, X, stdComplexLineImag_eq]
  · refine (le_of_eq ?_).trans ((le_abs_self _).trans hw.2.le)
    simp [Φ, J, X, floerOperator_def, stdComplexLineImag_eq, stdComplexLineReal_eq]

end TauCeti.SymplecticForm
