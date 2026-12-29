/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Equiv
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds.Flow
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Topology.Separation.Basic

/-!
# The flow along the associativity path

The input end `i` of the member `τ` of the associativity family
`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` has center `c_i(τ)` and scale `a_i(τ)`
(`TauCeti.Floer.associativityCenter f τ`, `TauCeti.Floer.associativityScale f τ`, for the
plumbing factor `f = exp (-2πL) / 4` of the neck length `L`), and is the image of the end lift
`z ↦ c_i(τ) + a_i(τ) φ₀(z)`; the output end is the end at `∞` of the pair of pants. The discs
`‖w - c_i(τ)‖ < ‖a_i(τ)‖ / 2` stay pairwise disjoint and inside the disc `‖w‖ ≤ 2 exp (2π)` along
the whole path, which is smooth
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`). So the
flow `TauCeti.ThricePuncturedSphere.configurationFlow` moving the input discs of the path from
time `0` to time `τ`, `Φ_τ = TauCeti.Floer.associativityFlow L τ`, is a homeomorphism of `ℂ`
(`TauCeti.Floer.configurationFlow_associativityFlow`,
`TauCeti.Floer.associativityFlow_configurationFlow`) which

* carries the part `s ≥ 1` of the input end `i` at `0` to the same part of the input end `i` at
  `τ`, point by point in the end coordinates: `Φ_τ (c_i(0) + a_i(0) φ₀(z)) = c_i(τ) + a_i(τ) φ₀(z)`
  (`TauCeti.Floer.associativityFlow_add_mul_cylindricalEndLift`);
* is the identity on the part `s ≤ -2` of the output end
  (`TauCeti.Floer.associativityFlow_of_lt_norm`), and for `τ ≤ 0`, where the configuration does not
  move, everywhere (`TauCeti.Floer.associativityFlow_of_nonpos`); for `τ ≥ 1`, where it does not
  move either, it is `Φ_1` (`TauCeti.Floer.associativityFlow_of_one_le`);
* carries the plumbed sphere `ℂ ∖ {0, ψ(1), 1}` of `(x₁ x₂) x₃`, the sphere of the member `0`, onto
  the sphere `ℂ ∖ {c_0(τ), c_1(τ), c_2(τ)}` of the member `τ`
  (`TauCeti.Floer.associativityFlow_ne_iff`);
* depends continuously on `τ` and the point (`TauCeti.Floer.continuous_associativityFlow`);
* is smooth with positive Jacobian determinant (`TauCeti.Floer.contDiff_associativityFlow`,
  `TauCeti.Floer.det_fderiv_associativityFlow_pos`).

So a map `u` of the sphere of the member `τ` with convergent loops along its ends is read as the map
`u ∘ Φ_τ` of the plumbed sphere of `(x₁ x₂) x₃` with the same loops along its ends
(`TauCeti.Floer.continuousOn_comp_realChart_associativityFlow`,
`TauCeti.Floer.tendsto_comp_realChart_associativityFlow_of_eq`,
`TauCeti.Floer.tendsto_comp_realChart_associativityFlow_endChart_inf`), and so are families of
such maps over moving members, locally uniformly in the parameter (the `_family` forms).

## Main definitions

* `TauCeti.Floer.associativityFlow`: the flow `Φ_τ` carrying the member `0` of the associativity
  path to the member `τ`.

## Main results

* `TauCeti.Floer.associativityFlow_add_mul_cylindricalEndLift`,
  `TauCeti.Floer.associativityFlow_of_lt_norm`, `TauCeti.Floer.associativityFlow_ne_iff`,
  `TauCeti.Floer.continuous_associativityFlow`: the flow carries the ends of the member `0` to
  those of the member `τ`, and the plumbed sphere onto the sphere of the member `τ`.
* `TauCeti.Floer.associativityFlow_mem_puncturedSphereTruncation_iff`,
  `TauCeti.Floer.image_realChart_associativityFlow_preimage_puncturedSphereTruncation`: it carries
  the truncations of the plumbed sphere at heights `R ≥ 1` onto those of the member `τ`.
* `TauCeti.Floer.associativityFlow_of_nonpos`, `TauCeti.Floer.associativityFlow_of_one_le`: it
  does not change where the configuration does not move.
* `TauCeti.Floer.continuousOn_comp_realChart_associativityFlow`,
  `TauCeti.Floer.tendsto_comp_realChart_associativityFlow_of_eq`,
  `TauCeti.Floer.tendsto_comp_realChart_associativityFlow_endChart_inf`: maps of the sphere of a
  member, read through the flow, are maps of the plumbed sphere with the same loops.
* `TauCeti.Floer.contDiff_realChart_associativityFlow`,
  `TauCeti.Floer.det_fderiv_realChart_associativityFlow_pos`,
  `TauCeti.Floer.realChart_associativityFlow_injective`,
  `TauCeti.Floer.image_realChart_associativityFlow`: in real coordinates the flow is an injective
  smooth map with positive Jacobian determinant carrying the sphere of the member `0` onto that of
  the member `τ`, so integrals over the two spheres are compared by the change of variables
  formula, and smooth maps of the latter read through it are smooth maps of the former
  (`TauCeti.Floer.contMDiffOn_comp_realChart_associativityFlow`,
  `ContMDiffOn.mdifferentiableAt_realChart_associativityFlow_apply`).

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, §1 (isotopy extension
  by compactly supported time-dependent vector fields).
-/

public section

noncomputable section

open Filter Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)
open scoped Real Manifold

namespace TauCeti.Floer

/-! ### The flow along the associativity path -/

section Flow

variable {L τ : ℝ}

/-- **The flow along the associativity path**: the flow
`TauCeti.ThricePuncturedSphere.configurationFlow` moving the input discs of the associativity
path of plumbing factor `exp (-2πL) / 4` from time `0` to time `τ`. It carries the plumbed sphere
of `(x₁ x₂) x₃`, the sphere of the member `0`, to the sphere of the member `τ`. -/
def associativityFlow (L τ : ℝ) (w : ℂ) : ℂ :=
  configurationFlow (associativityCenter (Real.exp (-(2 * π * L)) / 4))
    (associativityScale (Real.exp (-(2 * π * L)) / 4)) 0 τ w

/-- The flow along the associativity path is the flow moving its input discs from time `0` to
time `τ`. -/
theorem associativityFlow_def (L τ : ℝ) (w : ℂ) :
    associativityFlow L τ w =
      configurationFlow (associativityCenter (Real.exp (-(2 * π * L)) / 4))
        (associativityScale (Real.exp (-(2 * π * L)) / 4)) 0 τ w :=
  (rfl)

variable (hL : 0 ≤ L)
include hL

/-- The scales of the associativity path are nonzero. -/
private theorem associativityScale_ne_zero_of_nonneg (τ : ℝ) (i : Fin 3) :
    associativityScale (Real.exp (-(2 * π * L)) / 4) τ i ≠ 0 :=
  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le hL τ).1 i

/-- The input discs of the associativity path are pairwise disjoint. -/
private theorem pairwise_add_le_norm_associativityCenter_sub_of_nonneg (τ : ℝ) :
    Pairwise fun i j ↦ ‖associativityScale (Real.exp (-(2 * π * L)) / 4) τ i‖ / 2 +
        ‖associativityScale (Real.exp (-(2 * π * L)) / 4) τ j‖ / 2 ≤
      ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i -
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j‖ :=
  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le hL τ).2.1

/-- The input discs of the associativity path lie in the disc of radius `2 exp (2π)`. -/
private theorem norm_associativityCenter_add_le_of_nonneg (τ : ℝ) (i : Fin 3) :
    ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i‖ +
      ‖associativityScale (Real.exp (-(2 * π * L)) / 4) τ i‖ / 2 ≤ 2 * Real.exp (2 * π) :=
  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le hL τ).2.2 i

/-- **The flow along the associativity path carries the input ends of the member `0` to those of
the member `τ`**, point by point in the end coordinates, beyond the height `1`. -/
theorem associativityFlow_add_mul_cylindricalEndLift (τ : ℝ) (i : Fin 3) {z : ℂ}
    (hz : 1 ≤ z.re) :
    associativityFlow L τ (associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i * zero.cylindricalEndLift z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z := by
  exact configurationFlow_add_mul (contDiff_associativityCenter _) (contDiff_associativityScale _)
    (associativityScale_ne_zero_of_nonneg hL)
    (pairwise_add_le_norm_associativityCenter_sub_of_nonneg hL) i
    (by simpa using norm_cylindricalEndLift_sub_endCenter_le_quarter (q := zero) (by decide) hz)
    0 τ

/-- **The flow along the associativity path is the identity outside the disc of radius
`2 exp (2π)`**, in particular on the part `s ≤ -2` of the output end. -/
theorem associativityFlow_of_lt_norm (τ : ℝ) {w : ℂ} (hw : 2 * Real.exp (2 * π) < ‖w‖) :
    associativityFlow L τ w = w :=
  configurationFlow_of_lt_norm (contDiff_associativityCenter _) (contDiff_associativityScale _)
    (associativityScale_ne_zero_of_nonneg hL) (norm_associativityCenter_add_le_of_nonneg hL) hw 0 τ

/-- **The flow along the associativity path is inverted by the flow moving the input discs back
from the member `τ` to the member `0`.** -/
theorem configurationFlow_associativityFlow (τ : ℝ) (w : ℂ) :
    configurationFlow (associativityCenter (Real.exp (-(2 * π * L)) / 4))
      (associativityScale (Real.exp (-(2 * π * L)) / 4)) τ 0 (associativityFlow L τ w) = w :=
  configurationFlow_configurationFlow (contDiff_associativityCenter _)
    (contDiff_associativityScale _) (associativityScale_ne_zero_of_nonneg hL)
    (norm_associativityCenter_add_le_of_nonneg hL) 0 τ w

/-- **The flow moving the input discs back from the member `τ` to the member `0` is inverted by
the flow along the associativity path.** -/
theorem associativityFlow_configurationFlow (τ : ℝ) (w : ℂ) :
    associativityFlow L τ (configurationFlow (associativityCenter (Real.exp (-(2 * π * L)) / 4))
      (associativityScale (Real.exp (-(2 * π * L)) / 4)) τ 0 w) = w :=
  configurationFlow_configurationFlow (contDiff_associativityCenter _)
    (contDiff_associativityScale _) (associativityScale_ne_zero_of_nonneg hL)
    (norm_associativityCenter_add_le_of_nonneg hL) τ 0 w

/-- **The flow along the associativity path carries the sphere of the member `0` onto the sphere
of the member `τ`**: a point is off the centers at `τ` after the flow exactly when it is off the
centers at `0`. -/
theorem associativityFlow_ne_iff (τ : ℝ) (w : ℂ) :
    (∀ i, associativityFlow L τ w ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) ↔
      ∀ i, w ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i :=
  configurationFlow_ne_iff (contDiff_associativityCenter _) (contDiff_associativityScale _)
    (associativityScale_ne_zero_of_nonneg hL) (norm_associativityCenter_add_le_of_nonneg hL)
    (pairwise_add_le_norm_associativityCenter_sub_of_nonneg hL) 0 τ w

/-- **The flow along the associativity path carries the truncations of the sphere of the member `0`
onto those of the sphere of the member `τ`**, cut along the circles at height `R ≥ 1` of the
ends. -/
theorem associativityFlow_mem_puncturedSphereTruncation_iff (τ : ℝ) {R : ℝ} (hR : 1 ≤ R) (w : ℂ) :
    associativityFlow L τ w ∈
        puncturedSphereTruncation (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) R ↔
      w ∈ puncturedSphereTruncation (associativityCenter (Real.exp (-(2 * π * L)) / 4) 0)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) 0) R := by
  have hπ : 2 ≤ 2 * π * R := by nlinarith [Real.two_le_pi]
  refine configurationFlow_mem_puncturedSphereTruncation_iff (contDiff_associativityCenter _)
    (contDiff_associativityScale _) (associativityScale_ne_zero_of_nonneg hL)
    (norm_associativityCenter_add_le_of_nonneg hL)
    (pairwise_add_le_norm_associativityCenter_sub_of_nonneg hL) ?_ ?_ 0 τ w
  · rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (2 * π * R)])
  · have := Real.exp_le_exp.2 (le_mul_of_one_le_right Real.two_pi_pos.le hR)
    linarith

/-- **The flow along the associativity path is jointly continuous** in the member and the point. -/
theorem continuous_associativityFlow :
    Continuous fun p : ℝ × ℂ ↦ associativityFlow L p.1 p.2 :=
  (continuous_configurationFlow (contDiff_associativityCenter _) (contDiff_associativityScale _)
    (associativityScale_ne_zero_of_nonneg hL) (norm_associativityCenter_add_le_of_nonneg hL)).comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

/-- **The flow along the associativity path is the identity at the members `τ ≤ 0`**, where the
configuration is that of the plumbed sphere of `(x₁ x₂) x₃` throughout. -/
theorem associativityFlow_of_nonpos (hτ : τ ≤ 0) (w : ℂ) : associativityFlow L τ w = w :=
  configurationFlow_eq_self_of_forall_mem_uIcc (contDiff_associativityCenter _)
    (contDiff_associativityScale _) (associativityScale_ne_zero_of_nonneg hL)
    (fun σ hσ ↦ by
      rw [uIcc_of_ge hτ] at hσ
      rw [associativityCenter_of_nonpos hσ.2, associativityCenter_of_nonpos le_rfl])
    (fun σ hσ ↦ by
      rw [uIcc_of_ge hτ] at hσ
      rw [associativityScale_of_nonpos hσ.2, associativityScale_of_nonpos le_rfl]) w

/-- **The flow along the associativity path does not change at the members `τ ≥ 1`**, where the
configuration is that of the plumbed sphere of `x₁ (x₂ x₃)` throughout. -/
theorem associativityFlow_of_one_le (hτ : 1 ≤ τ) (w : ℂ) :
    associativityFlow L τ w = associativityFlow L 1 w := by
  rw [associativityFlow_def, associativityFlow_def,
    ← configurationFlow_trans (contDiff_associativityCenter _) (contDiff_associativityScale _)
      (associativityScale_ne_zero_of_nonneg hL) (norm_associativityCenter_add_le_of_nonneg hL)
      0 1 τ w]
  refine configurationFlow_eq_self_of_forall_mem_uIcc (contDiff_associativityCenter _)
    (contDiff_associativityScale _) (associativityScale_ne_zero_of_nonneg hL) (fun σ hσ ↦ ?_)
    (fun σ hσ ↦ ?_) _
  · rw [uIcc_of_le hτ] at hσ
    rw [associativityCenter_of_one_le hσ.1, associativityCenter_of_one_le le_rfl]
  · rw [uIcc_of_le hτ] at hσ
    rw [associativityScale_of_one_le hσ.1, associativityScale_of_one_le le_rfl]

/-- **The flow along the associativity path is smooth** in the point. -/
theorem contDiff_associativityFlow {n : ℕ∞} (τ : ℝ) : ContDiff ℝ n (associativityFlow L τ) := by
  rw [funext (associativityFlow_def L τ)]
  exact (contDiff_configurationFlow (associativityScale_ne_zero_of_nonneg hL)
    (norm_associativityCenter_add_le_of_nonneg hL) (m := ⊤) (n := ⊤) le_top le_top
    (contDiff_associativityCenter _) (contDiff_associativityScale _) 0 τ).of_le
      (by exact_mod_cast le_top)

/-- **The flow along the associativity path preserves orientation**: its Jacobian determinant is
positive at every point. -/
theorem det_fderiv_associativityFlow_pos (τ : ℝ) (w : ℂ) :
    0 < (fderiv ℝ (associativityFlow L τ) w).det := by
  rw [funext (associativityFlow_def L τ)]
  exact det_fderiv_configurationFlow_pos (contDiff_associativityCenter _)
    (contDiff_associativityScale _) (associativityScale_ne_zero_of_nonneg hL)
    (norm_associativityCenter_add_le_of_nonneg hL) 0 τ w

end Flow

/-! ### The ends of the member `0` as ends of the plumbed sphere -/

section Ends

variable {L τ : ℝ}

/-- The plumbed sphere of `(x₁ x₂) x₃` is the sphere of the member `0` of the associativity path:
its punctures `0`, `ψ(1)`, `1` are the centers at `0`. -/
private theorem plumbed_iff_forall_ne_associativityCenter (w : ℂ) :
    ((w ≠ 0 ∧ w ≠ 1) ∧ w ≠ zero.plumbingMap L 1) ↔
      ∀ i, w ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i := by
  rw [associativityCenter_eq_plumbedCenters_of_nonpos le_rfl, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [plumbedCenters_def, Matrix.cons_val_zero, Matrix.cons_val_succ, endCenter_zero,
    endCenter_one]
  tauto

/-- At the member `0`, the input end lifts of the associativity path are those of the plumbed
sphere of `(x₁ x₂) x₃`: the inputs `0` and `1` of the inserted pair of pants read through the
plumbing map `ψ`, and the input `1` of the receiving one. -/
private theorem plumbingMap_cylindricalEndLift_zero (z : ℂ) :
    zero.plumbingMap L (zero.cylindricalEndLift z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 0 * zero.cylindricalEndLift z := by
  rw [associativityCenter_of_nonpos le_rfl, associativityScale_of_nonpos le_rfl, plumbingMap_apply,
    plumbingFactor_zero]
  simp

private theorem plumbingMap_cylindricalEndLift_one (z : ℂ) :
    zero.plumbingMap L (one.cylindricalEndLift z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 1 * zero.cylindricalEndLift z := by
  rw [associativityCenter_of_nonpos le_rfl, associativityScale_of_nonpos le_rfl, plumbingMap_apply,
    plumbingFactor_zero]
  simp only [endCenter_zero, cylindricalEndLift_one, cylindricalEndLift_zero, zero_add,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

private theorem cylindricalEndLift_one_eq (z : ℂ) :
    one.cylindricalEndLift z =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 2 * zero.cylindricalEndLift z := by
  rw [associativityCenter_of_nonpos le_rfl, associativityScale_of_nonpos le_rfl]
  simp only [cylindricalEndLift_one, cylindricalEndLift_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

/-- **Reading an input end of the plumbed sphere through the flow.** If a chart `e` of an end of
the plumbed sphere is the end lift of the input `i` of the member `0`, then beyond the height `1`
the flow to the member `τ` reads it as the end lift of the input `i` of the member `τ`. -/
theorem realChart_associativityFlow_of_eq (hL : 0 ≤ L) (i : Fin 3) {e : ℝ × ℝ → ℝ × ℝ}
    (he : ∀ z, Complex.equivRealProdCLM.symm (e z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    {z : ℝ × ℝ} (hz : 1 ≤ z.1) :
    realChart (associativityFlow L τ) (e z) =
      realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift w) z := by
  rw [realChart_apply, he, associativityFlow_add_mul_cylindricalEndLift hL τ i (by simpa using hz),
    realChart_apply]

/-- The chart of the input `0` of the inserted pair of pants of the plumbed sphere is the end lift
of the input `0` of the member `0`. -/
theorem equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero_eq_associativityCenter_add_mul
    (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (realChart (zero.plumbingMap L) (endChart zero z)) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 0 *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) := by
  rw [equivRealProdCLM_symm_realChart, endChart_eq_realChart, equivRealProdCLM_symm_realChart,
    plumbingMap_cylindricalEndLift_zero]

/-- The chart of the input `1` of the inserted pair of pants of the plumbed sphere is the end lift
of the input `1` of the member `0`. -/
theorem equivRealProdCLM_symm_realChart_plumbingMap_endChart_one_eq_associativityCenter_add_mul
    (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (realChart (zero.plumbingMap L) (endChart one z)) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 1 *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) := by
  rw [equivRealProdCLM_symm_realChart, endChart_eq_realChart, equivRealProdCLM_symm_realChart,
    plumbingMap_cylindricalEndLift_one]

/-- The chart of the input `1` of the receiving pair of pants of the plumbed sphere is the end lift
of the input `2` of the member `0`. -/
theorem equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (endChart one z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 2 *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) := by
  rw [endChart_eq_realChart, equivRealProdCLM_symm_realChart, cylindricalEndLift_one_eq]

/-- **The output end of the plumbed sphere is fixed by the flow** below the height `-2`. -/
theorem realChart_associativityFlow_endChart_inf (hL : 0 ≤ L) {z : ℝ × ℝ}
    (hz : z.1 ≤ -2) : realChart (associativityFlow L τ) (endChart inf z) = endChart inf z := by
  rw [realChart_apply, endChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    associativityFlow_of_lt_norm hL τ]
  have h := two_mul_exp_le_norm_cylindricalEndLift_inf (R := 2)
    (z := Complex.equivRealProdCLM.symm z) (by simpa using hz)
  have : Real.exp (2 * π) < Real.exp (2 * π * 2) := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  linarith

end Ends

/-! ### Maps of the sphere of a member read on the plumbed sphere -/

section Transfer

variable {X : Type*} [TopologicalSpace X] {L τ : ℝ} {u : ℝ × ℝ → X}

/-- The flow along the associativity path, in real coordinates, is continuous. -/
private theorem continuous_realChart_associativityFlow (hL : 0 ≤ L) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ realChart (associativityFlow L p.1) p.2 := by
  simp_rw [realChart_apply]
  exact Complex.equivRealProdCLM.continuous.comp ((continuous_associativityFlow hL).comp
    (continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd)))

/-- A point of the plumbed sphere is carried by the flow onto the sphere of the member `τ`. -/
private theorem forall_symm_realChart_associativityFlow_ne (hL : 0 ≤ L) {z : ℝ × ℝ}
    (hz : (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1) (τ : ℝ) (i : Fin 3) :
    Complex.equivRealProdCLM.symm (realChart (associativityFlow L τ) z) ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i := by
  rw [equivRealProdCLM_symm_realChart]
  exact (associativityFlow_ne_iff hL τ _).2 ((plumbed_iff_forall_ne_associativityCenter _).1 hz) i

/-- **A map of the sphere of the member `τ`, read through the flow, is continuous on the plumbed
sphere.** -/
theorem continuousOn_comp_realChart_associativityFlow (hL : 0 ≤ L)
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    ContinuousOn (u ∘ realChart (associativityFlow L τ)) {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1} :=
  hu.comp ((continuous_realChart_associativityFlow hL).comp
      (continuous_const.prodMk continuous_id)).continuousOn
    fun _ hz ↦ forall_symm_realChart_associativityFlow_ne hL hz τ

/-- **The loops of a map of the sphere of the member `τ` along an input end, read through the flow
on the plumbed sphere.** If the chart `e` of an end of the plumbed sphere is the end lift of the
input `i` of the member `0`, then the loops of `u ∘ Φ_τ` along it converge to the limit of the
loops of `u` along the input end `i` of the member `τ`. -/
theorem tendsto_comp_realChart_associativityFlow_of_eq (hL : 0 ≤ L) (i : Fin 3)
    {e : ℝ × ℝ → ℝ × ℝ} (he : ∀ z, Complex.equivRealProdCLM.symm (e z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    {t : ℝ} {x : X}
    (h : Tendsto (u ∘ realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift w))
        (atTop ×ˢ 𝓝 t) (𝓝 x)) :
    Tendsto (u ∘ realChart (associativityFlow L τ) ∘ e) (atTop ×ˢ 𝓝 t) (𝓝 x) :=
  h.congr' <| ((eventually_ge_atTop 1).prod_inl (𝓝 t)).mono fun z hz ↦ by
    simp only [Function.comp_apply, realChart_associativityFlow_of_eq hL i he hz]

/-- **The loops of a map along the output end, read through the flow on the plumbed sphere**, are
the loops of the map: the flow is the identity on the part `s ≤ -2` of the output end. -/
theorem tendsto_comp_realChart_associativityFlow_endChart_inf (hL : 0 ≤ L) {t : ℝ} {x : X}
    (h : Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 t) (𝓝 x)) :
    Tendsto (u ∘ realChart (associativityFlow L τ) ∘ endChart inf) (atBot ×ˢ 𝓝 t) (𝓝 x) :=
  h.congr' <| ((eventually_le_atBot (-2)).prod_inl (𝓝 t)).mono fun z hz ↦ by
    simp only [Function.comp_apply, realChart_associativityFlow_endChart_inf hL hz]

/-- **Continuous families of maps of the spheres of moving members, read through the flow on the
plumbed sphere**, are continuous families. -/
theorem continuousOn_comp_realChart_associativityFlow_family {Λ : Type*} [TopologicalSpace Λ]
    (hL : 0 ≤ L) {u : Λ → ℝ × ℝ → X} {τ : Λ → ℝ} (hτ : Continuous τ)
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) {z : Λ × ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z.2 ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4)
        (τ z.1) i}) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (associativityFlow L (τ z.1)) z.2))
      (univ ×ˢ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
          Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1}) :=
  hU.comp (continuous_fst.prodMk ((continuous_realChart_associativityFlow hL).comp
      ((hτ.comp continuous_fst).prodMk continuous_snd))).continuousOn
    fun z hz ↦ forall_symm_realChart_associativityFlow_ne hL hz.2 (τ z.1)

/-- The family form of `TauCeti.Floer.tendsto_comp_realChart_associativityFlow_of_eq`, locally
uniformly in the parameter. -/
theorem tendsto_comp_realChart_associativityFlow_of_eq_family {Λ : Type*} [TopologicalSpace Λ]
    (hL : 0 ≤ L) (i : Fin 3) {e : ℝ × ℝ → ℝ × ℝ}
    (he : ∀ z, Complex.equivRealProdCLM.symm (e z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    {u : Λ → ℝ × ℝ → X} {τ : Λ → ℝ} {μ : Λ} {t : ℝ} {x : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ z.1) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ z.1) i * zero.cylindricalEndLift w)
          z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 x)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (associativityFlow L (τ z.1)) (e z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 x) :=
  h.congr' <| (((eventually_ge_atTop 1).prod_inl (𝓝 t)).prod_inr (𝓝 μ)).mono fun z hz ↦ by
    simp only [realChart_associativityFlow_of_eq hL i he hz]

/-- The family form of `TauCeti.Floer.tendsto_comp_realChart_associativityFlow_endChart_inf`. -/
theorem tendsto_comp_realChart_associativityFlow_endChart_inf_family {Λ : Type*}
    [TopologicalSpace Λ] (hL : 0 ≤ L) {u : Λ → ℝ × ℝ → X} {τ : Λ → ℝ} {μ : Λ} {t : ℝ} {x : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart inf z.2)) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t))
      (𝓝 x)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (associativityFlow L (τ z.1))
      (endChart inf z.2))) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 x) :=
  h.congr' <| (((eventually_le_atBot (-2)).prod_inl (𝓝 t)).prod_inr (𝓝 μ)).mono fun z hz ↦ by
    simp only [realChart_associativityFlow_endChart_inf hL hz]

end Transfer

/-! ### The flow in real coordinates -/

section RealChart

variable {L : ℝ} (hL : 0 ≤ L)
include hL

/-- **The flow along the associativity path is smooth in real coordinates.** -/
theorem contDiff_realChart_associativityFlow {n : ℕ∞} (τ : ℝ) :
    ContDiff ℝ n (realChart (associativityFlow L τ)) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    TauCeti.Complex.contDiffAt_realChart_of_real (contDiff_associativityFlow hL τ).contDiffAt

/-- **The flow along the associativity path preserves orientation in real coordinates**: its
Jacobian determinant is positive at every point. -/
theorem det_fderiv_realChart_associativityFlow_pos (τ : ℝ) (z : ℝ × ℝ) :
    0 < (fderiv ℝ (realChart (associativityFlow L τ)) z).det := by
  rw [show realChart (associativityFlow L τ) = Complex.equivRealProdCLM.symm.symm ∘
      associativityFlow L τ ∘ Complex.equivRealProdCLM.symm from
    funext (realChart_apply _), ContinuousLinearEquiv.det_fderiv_symm_comp_comp]
  exact det_fderiv_associativityFlow_pos hL τ _

/-- The flow along the associativity path is injective in real coordinates. -/
theorem realChart_associativityFlow_injective (τ : ℝ) :
    Function.Injective (realChart (associativityFlow L τ)) :=
  TauCeti.Complex.realChart_injective
    (Function.LeftInverse.injective (configurationFlow_associativityFlow hL τ))

/-- **The flow along the associativity path carries the sphere of the member `0` onto the sphere
of the member `τ`**, in real coordinates. -/
theorem image_realChart_associativityFlow (τ : ℝ) :
    realChart (associativityFlow L τ) '' {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i} =
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨realChart (configurationFlow
    (associativityCenter (Real.exp (-(2 * π * L)) / 4))
      (associativityScale (Real.exp (-(2 * π * L)) / 4)) τ 0) z, ?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ofPred_eq, equivRealProdCLM_symm_realChart]
    exact (associativityFlow_ne_iff hL τ _).2 hw
  · rw [mem_ofPred_eq, equivRealProdCLM_symm_realChart, ← associativityFlow_ne_iff hL τ,
      associativityFlow_configurationFlow hL]
    exact hz
  · rw [realChart_apply, equivRealProdCLM_symm_realChart, associativityFlow_configurationFlow hL,
      ContinuousLinearEquiv.apply_symm_apply]

/-- The flow along the associativity path carries the points of the sphere of the member `0` to
points of the sphere of the member `τ`, in real coordinates. -/
theorem realChart_associativityFlow_mem (τ : ℝ) {w : ℝ × ℝ}
    (hw : w ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i}) :
    realChart (associativityFlow L τ) w ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} :=
  image_realChart_associativityFlow hL τ ▸ mem_image_of_mem _ hw

/-- **A `C^n` map of the sphere of the member `τ`, read through the flow, is `C^n` on the sphere of
the member `0`.** -/
theorem contMDiffOn_comp_realChart_associativityFlow {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞} (τ : ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ realChart (associativityFlow L τ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i} :=
  hu.comp (contDiff_realChart_associativityFlow hL τ).contMDiff.contMDiffOn fun _ hw ↦
    realChart_associativityFlow_mem hL τ hw

/-- A map `C¹` on the sphere of the member `τ` is differentiable at the image under the flow of
every point of the sphere of the member `0`. -/
theorem _root_.ContMDiffOn.mdifferentiableAt_realChart_associativityFlow_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] (τ : ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) {w : ℝ × ℝ}
    (hw : w ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i}) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (associativityFlow L τ) w) :=
  (hu.contMDiffAt ((isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).mem_nhds
    (realChart_associativityFlow_mem hL τ hw))).mdifferentiableAt one_ne_zero

/-- **The flow along the associativity path carries the truncations of the sphere of the member `0`
onto those of the sphere of the member `τ`**, in real coordinates. -/
theorem image_realChart_associativityFlow_preimage_puncturedSphereTruncation (τ : ℝ) {R : ℝ}
    (hR : 1 ≤ R) :
    realChart (associativityFlow L τ) '' (Complex.equivRealProdCLM.symm ⁻¹'
        puncturedSphereTruncation (associativityCenter (Real.exp (-(2 * π * L)) / 4) 0)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) 0) R) =
      Complex.equivRealProdCLM.symm ⁻¹'
        puncturedSphereTruncation (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) R := by
  have hpre : puncturedSphereTruncation (associativityCenter (Real.exp (-(2 * π * L)) / 4) 0)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) 0) R = associativityFlow L τ ⁻¹'
        puncturedSphereTruncation (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) R :=
    Set.ext fun w ↦ (associativityFlow_mem_puncturedSphereTruncation_iff hL τ hR w).symm
  rw [TauCeti.Complex.image_realChart_preimage, hpre, image_preimage_eq _
    (Function.RightInverse.surjective (associativityFlow_configurationFlow hL τ))]

end RealChart

end TauCeti.Floer
