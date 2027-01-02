/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.GaugeIdentities
public import TauCeti.Analysis.PDE.YangMills.Rough.GoodRepresentative
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAtInfinity.Uniqueness
import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint.Homotopy

/-!
# Checks for the uniqueness of gauges at infinity: the group `U(1)`

Let `O = e^{iθ}`, `O' = e^{iθ'}` and `P = e^{iψ}` be maps to `U(1)`, with real-valued phases. The
Maurer–Cartan form of `O` is `i dθ`, and that of `U = O'⁻¹ P O` is `i (-dθ' + dψ + dθ)`. Where the
remainders of two good representatives vanish, the potentials are `A = -i dθ` and `A' = -i dθ'`. If
`A' = P·A`, then `dθ' = dθ + dψ`, and the Maurer–Cartan form of `U` is zero. This agrees with the
general formula `U;x = Ad(O'⁻¹ P) B - Ad(O'⁻¹) B'` for `B = B' = 0`.

Let `e` be a unit vector. The map `O = e^{iθ}` with `θ(x) = ⟪e, x⟫ / |x|` is smooth, homogeneous of
degree zero and homotopic to the constant map `1` on the unit sphere, which is a gauge at infinity
for the potential `0`. But `O` is not one if `d ≠ 1`, since it is not constant. So the gauges at
infinity of a fixed potential are not closed under homotopy.

## Main declarations

* `TauCeti.GaugeAtInfinityExample.phase`: the map `e^{iθ}`.
* `TauCeti.GaugeAtInfinityExample.rightMaurerCartan_inv_mul_mul_phase`,
  `TauCeti.GaugeAtInfinityExample.rightMaurerCartan_inv_mul_mul_phase_eq_zero`: the form of `U`.
* `TauCeti.GaugeAtInfinityExample.homotopic_one_axialPhase` and
  `TauCeti.GaugeAtInfinityExample.not_isGaugeAtInfinity_axialPhase`: a map homotopic to `1` that is
  not a gauge at infinity for the potential `0`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Proposition 1.6 and
  Remark 1.7.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius unitInterval

namespace TauCeti.GaugeAtInfinityExample

/-! ### Phases -/

section Phase

variable {X : Type*}

/-- The map `e^{iθ}` to `U(1)`, as a map to the `1 × 1` matrices. -/
def phase (θ : X → ℝ) (x : X) : Matrix (Fin 1) (Fin 1) ℂ :=
  Complex.exp (Complex.I * θ x) • 1

theorem phase_apply (θ : X → ℝ) (x : X) :
    phase θ x = Complex.exp (Complex.I * θ x) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  (rfl)

@[simp]
theorem phase_zero : phase (0 : X → ℝ) = 1 := by
  ext1 x
  simp [phase_apply]

theorem phase_add (θ ψ : X → ℝ) : phase (θ + ψ) = phase θ * phase ψ := by
  ext1 x
  simp [phase_apply, mul_add, Complex.exp_add, smul_smul, mul_comm]

theorem phase_neg (θ : X → ℝ) : phase (-θ) = (phase θ)⁻¹ := by
  ext1 x
  have h : phase θ x * phase (-θ) x = 1 := by
    rw [← Pi.mul_apply, ← phase_add, add_neg_cancel, phase_zero, Pi.one_apply]
  exact (Matrix.inv_eq_right_inv h).symm

theorem phase_mem (θ : X → ℝ) (x : X) : phase θ x ∈
    ((↑) : Matrix.unitaryGroup (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) ''
      (ClosedSubgroup.unitaryGroup (Fin 1) ℂ) := by
  refine ⟨⟨phase θ x, Matrix.mem_unitaryGroup_iff.2 ?_⟩, by simp, rfl⟩
  have h : Complex.exp (Complex.I * θ x) * star (Complex.exp (Complex.I * θ x)) = 1 := by
    simp [← Complex.exp_conj, ← Complex.exp_add]
  rw [phase_apply, star_smul, star_one, smul_mul_smul_comm, mul_one, h, one_smul]

end Phase

/-! ### The Maurer–Cartan form -/

section MaurerCartan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ θ' ψ : E → ℝ} {x : E}

/-- The Maurer–Cartan form of `e^{iθ}` is `i dθ`. -/
theorem rightMaurerCartan_phase (hθ : DifferentiableAt ℝ θ x) (v : E) :
    rightMaurerCartan ℝ (phase θ) x v =
      (Complex.I * (fderiv ℝ θ x v : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have h : HasFDerivAt (phase θ) _ x :=
    (((Complex.ofRealCLM.hasFDerivAt.comp x hθ.hasFDerivAt).const_mul Complex.I).cexp).smul_const
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
  rw [h.rightMaurerCartan_apply, ← Matrix.nonsing_inv_eq_ringInverse, ← Pi.inv_apply, ← phase_neg,
    phase_apply]
  simp [smul_smul, Complex.exp_neg, mul_comm, mul_assoc, mul_left_comm]

/-- The Maurer–Cartan form of `U = O'⁻¹ P O` for `O = e^{iθ}`, `O' = e^{iθ'}` and `P = e^{iψ}` is
`i (-dθ' + dψ + dθ)`. -/
theorem rightMaurerCartan_inv_mul_mul_phase (hθ : DifferentiableAt ℝ θ x)
    (hθ' : DifferentiableAt ℝ θ' x) (hψ : DifferentiableAt ℝ ψ x) (v : E) :
    rightMaurerCartan ℝ ((phase θ')⁻¹ * phase ψ * phase θ) x v =
      (Complex.I * ((-fderiv ℝ θ' x v + fderiv ℝ ψ x v + fderiv ℝ θ x v : ℝ) : ℂ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [← phase_neg, ← phase_add, ← phase_add, rightMaurerCartan_phase ((hθ'.neg.add hψ).add hθ),
    fderiv_add (hθ'.neg.add hψ) hθ, fderiv_add hθ'.neg hψ, fderiv_neg]
  simp

/-- If `P = e^{iψ}` transforms `-i dθ` to `-i dθ'`, the Maurer–Cartan form of `U = O'⁻¹ P O`
vanishes. -/
theorem rightMaurerCartan_inv_mul_mul_phase_eq_zero (hθ : DifferentiableAt ℝ θ x)
    (hθ' : DifferentiableAt ℝ θ' x) (hψ : DifferentiableAt ℝ ψ x)
    (h : gaugeAction ℝ (phase ψ) (-rightMaurerCartan ℝ (phase θ)) x =
      -rightMaurerCartan ℝ (phase θ') x) :
    rightMaurerCartan ℝ ((phase θ')⁻¹ * phase ψ * phase θ) x = 0 := by
  ext1 v
  have hu : IsUnit (phase ψ x) := by
    obtain ⟨g, -, hg⟩ := phase_mem ψ x
    exact hg ▸ Unitary.isUnit_coe
  have hv := congrArg (fun L ↦ L v 0 0) h
  simp only [gaugeAction_apply, Pi.neg_apply, neg_apply, rightMaurerCartan_phase hθ,
    rightMaurerCartan_phase hθ', rightMaurerCartan_phase hψ, mul_neg, neg_mul, mul_smul_comm,
    mul_one, smul_mul_assoc, Ring.mul_inverse_cancel _ hu] at hv
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hv
  rw [rightMaurerCartan_inv_mul_mul_phase hθ hθ' hψ, zero_apply]
  have h0 : Complex.I * ((-fderiv ℝ θ' x v + fderiv ℝ ψ x v + fderiv ℝ θ x v : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination -hv
  rw [h0, zero_smul]

end MaurerCartan

/-! ### A map homotopic to `1` that is not a gauge at infinity for the potential `0` -/

section Axial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The phase `θ(x) = ⟪e, x⟫ / |x|`, homogeneous of degree zero. -/
def axialPhase (e x : E) : ℝ := ⟪e, x⟫_ℝ / ‖x‖

theorem axialPhase_apply (e x : E) : axialPhase e x = ⟪e, x⟫_ℝ / ‖x‖ := (rfl)

theorem isSmoothHomogeneous_axialPhase (e : E) :
    (ClosedSubgroup.unitaryGroup (Fin 1) ℂ).IsSmoothHomogeneous (phase (axialPhase e)) where
  contDiffOn := by
    have h : ContDiffOn ℝ ∞ (axialPhase e) {0}ᶜ :=
      (innerSL ℝ e).contDiff.contDiffOn.div
        (fun x hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt) fun x hx ↦ norm_ne_zero_iff.2 hx
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn h)).cexp.smul
      contDiffOn_const
  mem x _ := phase_mem _ x
  smul_eq c hc x _ := by
    rw [phase_apply, phase_apply, axialPhase_apply, axialPhase_apply, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']

/-- On the unit sphere, `e^{iθ}` with `θ(x) = ⟪e, x⟫ / |x|` is homotopic to the constant map `1`
through the maps `e^{itθ}`. -/
theorem homotopic_one_axialPhase (e : E) : ContinuousMap.Homotopic
    1 (isSmoothHomogeneous_axialPhase e).sphereRestriction := by
  let θ : I × sphere (0 : E) 1 → ℝ := fun p ↦ p.1 * axialPhase e p.2
  have hθ : Continuous θ := by
    simp only [θ, axialPhase_apply, norm_eq_of_mem_sphere, div_one]
    fun_prop
  have hθ' : Continuous (phase θ) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hθ))).smul continuous_const
  exact ClosedSubgroup.homotopic_of_continuous_coe hθ' (phase_mem θ)
    (fun x ↦ by simp [phase_apply, θ]) fun x ↦ by simp [phase_apply, θ]

/-- For a unit vector `e` and in dimension `d ≠ 1`, the map `e^{iθ}` with `θ(x) = ⟪e, x⟫ / |x|` is
not a gauge at infinity for the potential `0`, although it is homotopic to one. -/
theorem not_isGaugeAtInfinity_axialPhase [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] (hd : finrank ℝ E ≠ 1) {e : E}
    (he : ‖e‖ = 1) : ¬ (CompactMatrixStructureGroup.unitary (Fin 1)).IsGaugeAtInfinity
      (phase (axialPhase e)) 0 μ := by
  intro h
  obtain ⟨g, hg⟩ := ((CompactMatrixStructureGroup.isGaugeAtInfinity_const_iff
    (S := CompactMatrixStructureGroup.unitary (Fin 1)) (μ := μ) 1).2
      memD1p_zero).exists_eq_mul_const h hd
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  have h1 := congrFun (congrFun ((hg e he0).trans (hg (-e) (neg_ne_zero.2 he0)).symm) 0) 0
  have h2 := congrArg Complex.im h1
  simp only [phase_apply, axialPhase_apply, inner_neg_right, real_inner_self_eq_norm_sq, he,
    norm_neg, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.exp_im,
    mul_comm Complex.I, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re,
    Complex.I_im] at h2
  have h3 := Real.sin_pos_of_pos_of_le_one one_pos le_rfl
  norm_num [Real.sin_neg] at h2
  linarith

end Axial

end TauCeti.GaugeAtInfinityExample
