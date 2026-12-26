/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# The conformal jet and the orthonormal jet in `L²`

Let `ρ > 0` be a weight on an open set `U` of the plane. The Sobolev space `W^{1,2}_0(U, V)` of the
conformal metric `ρ (ds² + dt²)` is realized in two ways: as the closure
`TauCeti.ConformalSobolev.H1` of the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of test sections in `L²` of
Lebesgue measure, and as the case `p = 2` of the closure `TauCeti.ConformalSobolev.W1p` of their
orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` in `Lᵖ(U, ρ ds dt)`. On `U` the conformal jet
is `√ρ` times the orthonormal jet, so the two have the same `L²` norm. This file records that
comparison for maps that need not be test sections.

## Main results

* `TauCeti.ConformalSobolev.eLpNorm_jet_eq_eLpNorm_orthonormalJet`: the `L²(U)` norm of the
  conformal jet is the `L²(U, ρ ds dt)` norm of the orthonormal jet.
* `TauCeti.ConformalSobolev.toLp_jet_mem_H1_of_toLp_orthonormalJet_mem_W1p`: a map whose orthonormal
  jet lies in `W1p` for `p = 2` has its conformal jet in `H1`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on surfaces with cylindrical ends.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V}

/-- Where the weight is positive, the conformal jet `(√ρ ξ, ∂s ξ, ∂t ξ)` is `√ρ` times the
orthonormal jet. -/
theorem jet_eq_sqrt_smul_orthonormalJet {z : ℝ × ℝ} (hz : 0 < ρ z) (ξ : ℝ × ℝ → V) :
    jet ρ ξ z = √(ρ z) • orthonormalJet ρ ξ z := by
  rw [orthonormalJet_eq_inv_sqrt_smul_jet hz, smul_inv_smul₀ (Real.sqrt_pos.2 hz).ne']

/-- Multiplication by `√ρ` carries the `L²(U, ρ ds dt)` norm to the `L²(U)` norm. -/
private theorem eLpNorm_eq_of_eqOn_sqrt_smul (hρ : IsWeight U ρ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ × ℝ → E} (hg : AEStronglyMeasurable g (areaMeasure U ρ))
    (h : ∀ z ∈ U, f z = √(ρ z) • g z) :
    eLpNorm f 2 (volume.restrict U) = eLpNorm g 2 (areaMeasure U ρ) := by
  have hU := hρ.isOpen.measurableSet
  rw [areaMeasure_def, ← eLpNorm_sqrt_smul_eq_eLpNorm_withDensity _ _
    (hρ.continuousOn.aemeasurable hU) (hg.mono_ac hρ.volume_restrict_absolutelyContinuous)]
  exact eLpNorm_congr_ae ((ae_restrict_mem hU).mono h)

/-- **The conformal and the orthonormal jet have the same `L²` norm**, the first for Lebesgue
measure and the second for the area measure `ρ ds dt`. -/
theorem eLpNorm_jet_eq_eLpNorm_orthonormalJet (hρ : IsWeight U ρ)
    (hξ : AEStronglyMeasurable (orthonormalJet ρ ξ) (areaMeasure U ρ)) :
    eLpNorm (jet ρ ξ) 2 (volume.restrict U) =
      eLpNorm (orthonormalJet ρ ξ) 2 (areaMeasure U ρ) :=
  eLpNorm_eq_of_eqOn_sqrt_smul hρ hξ fun z hz ↦ jet_eq_sqrt_smul_orthonormalJet (hρ.pos z hz) ξ

/-- If the orthonormal jet of a map lies in `L²(U, ρ ds dt)`, its conformal jet lies in `L²(U)`. -/
theorem memLp_jet_of_memLp_orthonormalJet (hρ : IsWeight U ρ)
    (hξ : MemLp (orthonormalJet ρ ξ) 2 (areaMeasure U ρ)) :
    MemLp (jet ρ ξ) 2 (volume.restrict U) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_jet_eq_eLpNorm_orthonormalJet hρ hξ.aestronglyMeasurable]
  exact hξ.eLpNorm_lt_top

/-- **Maps in the orthonormal realization of `W^{1,2}_0(U, V)` lie in the conformal one.** If the
class of the orthonormal jet of a map lies in the closure `TauCeti.ConformalSobolev.W1p` of the jets
of test sections in `L²(U, ρ ds dt)`, then the class of its conformal jet lies in the closure
`TauCeti.ConformalSobolev.H1` of the jets of test sections in `L²(U)`. -/
theorem toLp_jet_mem_H1_of_toLp_orthonormalJet_mem_W1p (hρ : IsWeight U ρ)
    (hξ : MemLp (orthonormalJet ρ ξ) 2 (areaMeasure U ρ))
    (h : hξ.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ 2) :
    (memLp_jet_of_memLp_orthonormalJet hρ hξ).toLp (jet ρ ξ) ∈ H1 V U ρ := by
  rw [← SetLike.mem_coe, coe_W1p 2 hρ, EMetric.mem_closure_iff] at h
  rw [H1_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨η, rfl⟩, hη⟩ := h ε hε
  refine ⟨_, toLp_jet_mem_jetSubmodule hρ η.property, ?_⟩
  have hηm := memLp_orthonormalJet hρ η.property 2
  have hj : jetLp 2 hρ η = hηm.toLp _ := Lp.ext ((coeFn_jetLp 2 hρ η).trans hηm.coeFn_toLp.symm)
  rw [hj, Lp.edist_toLp_toLp] at hη
  -- The distance of the conformal jets is that of the orthonormal jets.
  rwa [Lp.edist_toLp_toLp, eLpNorm_eq_of_eqOn_sqrt_smul hρ
    (hξ.sub hηm).aestronglyMeasurable fun z hz ↦ ?_]
  rw [Pi.sub_apply, Pi.sub_apply, jet_eq_sqrt_smul_orthonormalJet (hρ.pos z hz),
    jet_eq_sqrt_smul_orthonormalJet (hρ.pos z hz), smul_sub]

end TauCeti.ConformalSobolev
