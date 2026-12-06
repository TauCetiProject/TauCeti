/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart

/-!
# Capping the ends of the pair of pants with PSS planes

The Piunikhin–Salamon–Schwarz map from Morse to Floer theory counts *negative planes*: maps from
the plane `ℂ` with a Morse incidence at the pole `0` and a negative (output) cylindrical end at
`∞`, solving the perturbed Cauchy–Riemann equation for a perturbation one-form that vanishes on a
disc about the pole and equals `H(t) dt` far out on the end. Its value on the fundamental cycle is
the unit of the pair-of-pants product, and the unit property is proved with *capping families*: a
negative plane is glued into an input `q ∈ {0, 1}` of the pair of pants along a neck of length
`L`, and the result is a cylinder with the remaining input and the output as its two ends.

This file constructs the perturbation data of these domains. The negative plane uses the
cylindrical end at `∞` of the thrice-punctured sphere `ℂ ∖ {0, 1}`, with end lift
`z ↦ 2 exp (-2πz)` on the half-plane `Re z < 0`, so that the plumbing maps
`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap` glue it into the input ends of the pair of
pants. Its perturbation is `TauCeti.Floer.negativePlanePerturbation H`, which is
`β(-s - 1) H(t) dt` in the end coordinates `(s, t)` and vanishes off the part `-s > 1` of the end.
It is the pair-of-pants perturbation whose two input Hamiltonians are zero
(`TauCeti.Floer.pairOfPantsPerturbation_single_inf`), and this identification transfers the
curvature estimates and the energy identity of the pair of pants to the plane.

The capping family at the input `q` is the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation (Pi.single inf (Hb q)) Hb q L`, which inserts the negative plane
with Hamiltonian `Hb q` into the end `q` of the pair of pants with Hamiltonians `Hb`. Since the
plane datum vanishes on its pole disc, the capped datum vanishes on the image of that disc, the
disc of radius `exp (-2π(L - 1)) / 2` about the capped puncture `c_q`. It is therefore smooth
across `c_q` and across the image of the point `1` of the plane, on the cylinder `ℂ ∖ {c_q'}`,
where `q'` is the other input.

Dually, the Floer-to-Morse direction of the PSS comparison counts *positive planes*, with a
positive (input) cylindrical end and a Morse incidence at the pole. The positive plane here uses
the input end at `0` of the thrice-punctured sphere, with end lift `z ↦ exp (-2πz) / 2` on
`Re z > 0`, and its pole is `∞`. Its perturbation `TauCeti.Floer.positivePlanePerturbation H` is
`β(s - 1) H(t) dt` in the end coordinates and vanishes off the disc `‖w‖ < exp (-2π) / 2`, so it
extends by zero across the pole. It is the pair-of-pants perturbation whose only nonzero
Hamiltonian is the input Hamiltonian at `0` (`TauCeti.Floer.pairOfPantsPerturbation_single_zero`).
Gluing a positive plane to the output of the pair of pants is the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L`, which inserts the pair
of pants with Hamiltonians `Ha` into the input end of the positive plane with Hamiltonian `Ha ∞`.
The result is a datum on the sphere with the two input punctures `0` and `ψ(1)` of the pair of
pants, which vanishes on a neighbourhood of the pole `∞`. This is the output piece of the comparison
between the pair-of-pants product and the quantum product, in which both inputs are capped by
negative planes and the output by a positive plane.

## Main definitions

* `TauCeti.Floer.negativePlanePerturbation H`: the perturbation of the negative plane with
  output Hamiltonian `H`.
* `TauCeti.Floer.positivePlanePerturbation H`: the perturbation of the positive plane with
  input Hamiltonian `H`.

## Main results

* `TauCeti.Floer.pairOfPantsPerturbation_eq_update_inf_add_negativePlanePerturbation`: the
  pair-of-pants datum is its input part plus the plane datum of its output Hamiltonian.
* `TauCeti.Floer.negativePlanePerturbation_neg`: the half turn `w ↦ -w` pulls the plane datum of
  the half-period rotation of `H` back to the plane datum of `H`.
* `TauCeti.Floer.negativePlanePerturbation_eq_zero_of_norm_le`: the plane datum vanishes on the
  pole disc `‖w‖ ≤ 2 exp (2π)`.
* `TauCeti.Floer.negativePlanePerturbation_cylindricalEndLift`: far out on the end it is
  `H(t) dt`.
* `TauCeti.Floer.contMDiff_negativePlanePerturbation`: for a period-one Hamiltonian of class
  `C^n`, the plane datum is of class `C^n` on all of `ℂ × M`, including the pole;
  `TauCeti.Floer.contMDiff_negativePlanePerturbation_apply` is the same for its components in real
  coordinates.
* `TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le`: its
  integrated curvature along any map into a manifold is at most a bound for `|H|`.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_negativePlanePerturbation_closedBall`:
  the energy identity over the disc bounded by the circle `s = -R` of the end, for a manifold
  target.
* `IsNondegenerate.abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le`:
  the resulting energy bound, uniform in `R`.
* `TauCeti.Floer.plumbedPerturbation_single_inf_eq_zero`: the capped datum vanishes on the disc of
  radius `exp (-2π(L - 1)) / 2` about the capped puncture.
* `TauCeti.Floer.plumbedPerturbation_single_inf_eq_smul_endAngularForm`: beyond the height `L` of
  each end of `ℂ ∖ {0, 1}`, the capped datum is cylindrical, with the Hamiltonian of the capped end
  set to `0`.
* `TauCeti.Floer.perturbationPullback_realChart_plumbedPerturbation_single_inf`: read in the
  inserted plane through the plumbing chart, the capped datum is the negative plane datum, outside
  the circle `s_∞ = -L/2` of the end of the plane and including its pole.
* `SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf`: there,
  composing with the plumbing chart turns solutions of the capped Floer equation into solutions of
  the Floer equation of the negative plane, for a vector space target.
* `SymplecticForm.integral_floerEnergyDensity_image_plumbingMap_single_inf`: the energy over the
  image of a region of the inserted plane is the plane energy over the region.
* `SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf` and
  `SmoothTwoForm.integral_floerEnergyDensity_image_plumbingMap_single_inf`: the same two
  statements for a manifold target.
* `TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_inf_family`: for `L > 4` the capped datum
  is of class `C^n` on the cylinder obtained by capping, jointly with the neck length;
  `TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_inf` is the statement at a fixed length,
  and `TauCeti.Floer.mdifferentiableAt_plumbedPerturbation_single_inf` its consequence that the
  datum is differentiable in the target point.
* `TauCeti.Floer.contDiffAt_uncurry_plumbedPerturbation_single_inf_family`,
  `TauCeti.Floer.contDiffAt_uncurry_plumbedPerturbation_single_inf`: the same for a vector space
  target, in real coordinates on the domain.
* `TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le`:
  the integrated curvature of the capping family is bounded uniformly in the neck length.
* `TauCeti.Floer.positivePlanePerturbation_eq_zero_of_le_norm`: the positive plane datum vanishes
  off the disc `‖w‖ < exp (-2π) / 2`, in particular near its pole `∞`.
* `TauCeti.Floer.positivePlanePerturbation_cylindricalEndLift`: far out on the end it is
  `H(t) dt`.
* `TauCeti.Floer.contMDiffAt_positivePlanePerturbation`: for a period-one Hamiltonian of class
  `C^n`, the positive plane datum is of class `C^n` on `(ℂ ∖ {0}) × M`.
* `TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le`: its
  integrated curvature along any map into a manifold is at most a bound for `|H|`.
* `IsNondegenerate.integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball`:
  the energy identity over the annulus whose inner boundary is the circle `s = R` of the end, for a
  manifold target.
* `abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le`, in
  `SmoothTwoForm.IsNondegenerate`: the resulting energy bound, uniform in `R` and in the outer
  radius of the annulus.
* `TauCeti.Floer.plumbedPerturbation_single_zero_eq_zero`: the output-capped datum vanishes off the
  disc `‖w‖ < exp (-2π) / 2`.
* `TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_zero`: for `L > 4` the output-capped datum
  is of class `C^n` off the two input punctures.
* `TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_zero_le`:
  the integrated curvature of the output-capping family is bounded uniformly in the neck length.

The four curvature bounds hold for Hamiltonians on a manifold `M` with a smooth two-form, such as
a closed symplectic manifold. The energy identities on discs and annuli, and the energy bounds they
give, hold on a finite-dimensional manifold with a nondegenerate two-form, with the intrinsic area
density `u^*ω` on `T_{u(z)} M`. On the truncation `S_R` of the pair of pants they are the energy
identity of the pair of pants with zero inputs or with a single input; the rest of the disc or
annulus lies where the perturbation vanishes, and there the energy density is the area density
and the curvature vanishes. A symplectic vector space is the case of the constant form
`TauCeti.SymplecticForm.constSmooth`, and the `TauCeti.SymplecticForm` versions of the curvature
bounds, energy identities and energy bounds are derived from the manifold ones in this way.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps and the unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants and gluing perturbation data.
-/

public noncomputable section

open Set Real Manifold Topology Function
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)

namespace TauCeti.Floer

variable {M : Type*} {H : ℝ → M → ℝ}

/-- The Hamiltonian perturbation one-form on the negative PSS plane with output Hamiltonian `H`.
At `w ∈ ℂ` and `x ∈ M` it is the covector `β(-s(w) - 1) H(t(w), x) dt`, where `(s, t)` are the
coordinates of the end at `∞` of the thrice-punctured sphere, with end lift `z ↦ 2 exp (-2πz)`
on `Re z < 0`, and `β = smoothTransition` is the smooth transition from `0` on `(-∞, 0]` to `1` on
`[1, ∞)`. -/
def negativePlanePerturbation (H : ℝ → M → ℝ) (w : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (smoothTransition (-(inf.endCoord w).re - 1) * H (inf.endCoord w).im x) • inf.endAngularForm w

theorem negativePlanePerturbation_def (H : ℝ → M → ℝ) (w : ℂ) (x : M) :
    negativePlanePerturbation H w x =
      (smoothTransition (-(inf.endCoord w).re - 1) * H (inf.endCoord w).im x) •
        inf.endAngularForm w :=
  (rfl)

/-- The negative plane datum of the zero Hamiltonian vanishes. -/
@[simp]
theorem negativePlanePerturbation_zero (w : ℂ) (x : M) :
    negativePlanePerturbation (0 : ℝ → M → ℝ) w x = 0 := by
  ext v
  simp [negativePlanePerturbation_def]

/-- **The plane is a pair of pants with zero inputs.** The pair-of-pants perturbation whose input
Hamiltonians vanish and whose output Hamiltonian is `H` is the negative plane perturbation of
`H`. -/
@[simp]
theorem pairOfPantsPerturbation_single_inf (H : ℝ → M → ℝ) :
    pairOfPantsPerturbation (Pi.single inf H) = negativePlanePerturbation H := by
  funext w x
  rw [pairOfPantsPerturbation_def, Fintype.sum_eq_single inf fun q hq => by
    simp [Pi.single_eq_of_ne hq]]
  simp [negativePlanePerturbation_def]

/-- **The pair-of-pants datum splits into its input part and a plane datum.** The pair-of-pants
datum of `H` is the datum of its input Hamiltonians, with the output Hamiltonian replaced by zero,
plus the negative plane datum of the output Hamiltonian `H_∞`. -/
theorem pairOfPantsPerturbation_eq_update_inf_add_negativePlanePerturbation
    (H : Puncture → ℝ → M → ℝ) (w : ℂ) (x : M) :
    pairOfPantsPerturbation H w x =
      pairOfPantsPerturbation (update H inf 0) w x + negativePlanePerturbation (H inf) w x := by
  simp [pairOfPantsPerturbation_def, negativePlanePerturbation_def, Puncture.sum_univ]

/-- **The half turn of the negative plane.** The half turn `ρ(w) = -w` rotates the end at `∞` by
half a period, so it pulls the negative plane datum of the rotated Hamiltonian
`t ↦ H(t + 1/2)` back to the negative plane datum of `H`: since `dρ = -1`, this is the identity
`K_{H(· + 1/2)}(-w) = -K_H(w)`. -/
theorem negativePlanePerturbation_neg (hH : Periodic H 1) (w : ℂ) (x : M) :
    negativePlanePerturbation (fun t => H (t + 1 / 2)) (-w) x =
      -negativePlanePerturbation H w x := by
  rcases eq_or_ne w 0 with rfl | hw
  · -- At the pole both sides vanish.
    have h : (inf.endCoord 0).re = 0 := by simpa using re_endCoord_endCenter inf
    simp [negativePlanePerturbation_def, h, smoothTransition.zero_of_nonpos]
  · simp only [negativePlanePerturbation_def, re_endCoord_inf_neg, endAngularForm_inf_neg,
      apply_im_endCoord_inf_neg_add_half hH hw, smul_neg]

/-- A bound `|H| ≤ B` gives the bounds `Pi.single p B` for the family that is `H` at the end `p`
and zero at the other two ends. -/
private theorem abs_single_le (p : Puncture) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B) (r : Puncture)
    (t : ℝ) (x : M) :
    |(Pi.single p H : Puncture → ℝ → M → ℝ) r t x| ≤ (Pi.single p B : Puncture → ℝ) r := by
  rcases eq_or_ne r p with rfl | hr
  · simpa using hB t x
  · simp [Pi.single_eq_of_ne hr]

/-- **The pole disc.** The negative plane perturbation vanishes on the disc `‖w‖ ≤ 2 exp (2π)`
about the pole, where the signed longitudinal coordinate `-s` of the end is at most `1`. -/
theorem negativePlanePerturbation_eq_zero_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 2 * Real.exp (2 * π))
    (x : M) : negativePlanePerturbation H w x = 0 := by
  rw [negativePlanePerturbation_def, smoothTransition_neg_endCoord_inf_eq_zero_of_norm_le hw,
    zero_mul, zero_smul]

/-- Near a point of the open pole disc `‖w‖ < 2 exp (2π)`, the negative plane perturbation
vanishes. -/
private theorem eventually_negativePlanePerturbation_eq_zero {w : ℂ}
    (hw : ‖w‖ < 2 * Real.exp (2 * π)) :
    ∀ᶠ w' in 𝓝 w, negativePlanePerturbation H w' = fun _ ↦ 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with w' hw'
  exact funext (negativePlanePerturbation_eq_zero_of_norm_le hw'.le)

/-- **The perturbation on the end.** The pullback of the negative plane perturbation along the end
lift `φ` is the continuation datum `β(-s - 1) H(t) dt`: it sends a tangent vector `v` of the
cylinder to `Im v · β(-Re z - 1) H(Im z)`. On the half-plane `Re z ≥ 0` both sides vanish. -/
theorem negativePlanePerturbation_cylindricalEndLift_apply (hH : Periodic H 1) (z : ℂ) (x : M)
    (v : ℂ) :
    negativePlanePerturbation H (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) =
      v.im * (smoothTransition (-z.re - 1) * H z.im x) := by
  rcases lt_or_ge z.re 0 with hz | hz
  · have h := pairOfPantsPerturbation_cylindricalEndLift_of_pos (H := Pi.single inf H) (q := inf)
      (by simpa using hH) (z := z) (by simpa using hz) x v
    simpa [pairOfPantsPerturbation_single_inf] using h
  · -- The end lift lands in the pole disc, where the perturbation vanishes.
    have hw : ‖inf.cylindricalEndLift z‖ ≤ 2 * Real.exp (2 * π) := by
      have h := norm_cylindricalEndLift_sub_endCenter inf z
      rw [endRadius_def, endCenter_inf, sub_zero, endScale_inf, Complex.norm_ofNat] at h
      rw [h]
      gcongr
      nlinarith [Real.pi_pos]
    rw [negativePlanePerturbation_eq_zero_of_norm_le hw, smoothTransition.zero_of_nonpos
      (by linarith), zero_mul, mul_zero, zero_apply]

/-- **The perturbation is `H(t) dt` far out on the end.** On the half-plane `Re z ≤ -2`, the
pullback of the negative plane perturbation along the end lift sends a tangent vector `v` of the
cylinder to `Im v · H(Im z)`. -/
theorem negativePlanePerturbation_cylindricalEndLift (hH : Periodic H 1) {z : ℂ}
    (hz : z.re ≤ -2) (x : M) (v : ℂ) :
    negativePlanePerturbation H (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) =
      v.im * H z.im x := by
  rw [negativePlanePerturbation_cylindricalEndLift_apply hH,
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-! ### The positive plane -/

/-- The Hamiltonian perturbation one-form on the positive PSS plane with input Hamiltonian `H`.
At `w ∈ ℂ` and `x ∈ M` it is the covector `β(s(w) - 1) H(t(w), x) dt`, where `(s, t)` are the
coordinates of the input end at `0` of the thrice-punctured sphere, with end lift
`z ↦ exp (-2πz) / 2` on `Re z > 0`, and `β = smoothTransition` is the smooth transition from `0`
on `(-∞, 0]` to `1` on `[1, ∞)`. It vanishes off the disc `‖w‖ < exp (-2π) / 2`, so it extends by
zero across `∞`, the pole of the plane. -/
def positivePlanePerturbation (H : ℝ → M → ℝ) (w : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (smoothTransition ((zero.endCoord w).re - 1) * H (zero.endCoord w).im x) • zero.endAngularForm w

theorem positivePlanePerturbation_def (H : ℝ → M → ℝ) (w : ℂ) (x : M) :
    positivePlanePerturbation H w x =
      (smoothTransition ((zero.endCoord w).re - 1) * H (zero.endCoord w).im x) •
        zero.endAngularForm w :=
  (rfl)

/-- **The positive plane is a pair of pants with one input.** The pair-of-pants perturbation
whose input Hamiltonian at `0` is `H` and whose other two Hamiltonians vanish is the positive plane
perturbation of `H`. -/
@[simp]
theorem pairOfPantsPerturbation_single_zero (H : ℝ → M → ℝ) :
    pairOfPantsPerturbation (Pi.single zero H) = positivePlanePerturbation H := by
  funext w x
  rw [pairOfPantsPerturbation_def, Fintype.sum_eq_single zero fun q hq => by
    simp [Pi.single_eq_of_ne hq]]
  simp [positivePlanePerturbation_def]

/-- The radius `exp (-2π) / 2` of the support disc of the positive plane datum is less than `1`. -/
private theorem exp_neg_two_mul_pi_div_two_lt_one : Real.exp (-(2 * π)) / 2 < 1 := by
  rw [div_lt_one two_pos]
  exact (Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])).trans one_lt_two

/-- **The pole disc.** The positive plane perturbation vanishes off the disc `‖w‖ < exp (-2π) / 2`,
where the longitudinal coordinate `s` of the end at `0` is at most `1`. In particular it vanishes
on a neighbourhood of `∞`, the pole of the plane. -/
theorem positivePlanePerturbation_eq_zero_of_le_norm {w : ℂ}
    (hw : Real.exp (-(2 * π)) / 2 ≤ ‖w‖) (x : M) : positivePlanePerturbation H w x = 0 := by
  rw [positivePlanePerturbation_def, smoothTransition_endCoord_zero_eq_zero_of_le_norm hw, zero_mul,
    zero_smul]

/-- Near a point outside the closed disc `‖w‖ ≤ exp (-2π) / 2`, the positive plane perturbation
vanishes. -/
private theorem eventually_positivePlanePerturbation_eq_zero {w : ℂ}
    (hw : Real.exp (-(2 * π)) / 2 < ‖w‖) :
    ∀ᶠ w' in 𝓝 w, positivePlanePerturbation H w' = fun _ ↦ 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw)] with w' hw'
  exact funext (positivePlanePerturbation_eq_zero_of_le_norm hw'.le)

/-- The positive plane perturbation vanishes near the point `1`. -/
private theorem eventually_positivePlanePerturbation_eq_zero_one :
    ∀ᶠ w in 𝓝 (1 : ℂ), positivePlanePerturbation H w = fun _ ↦ 0 :=
  eventually_positivePlanePerturbation_eq_zero (by simpa using exp_neg_two_mul_pi_div_two_lt_one)

/-- **The perturbation on the end.** The pullback of the positive plane perturbation along the end
lift `φ` of the end at `0` is the continuation datum `β(s - 1) H(t) dt`: it sends a tangent vector
`v` of the cylinder to `Im v · β(Re z - 1) H(Im z)`. On the half-plane `Re z ≤ 0` both sides
vanish. -/
theorem positivePlanePerturbation_cylindricalEndLift_apply (hH : Periodic H 1) (z : ℂ) (x : M)
    (v : ℂ) :
    positivePlanePerturbation H (zero.cylindricalEndLift z) x
        (deriv zero.cylindricalEndLift z * v) =
      v.im * (smoothTransition (z.re - 1) * H z.im x) := by
  rcases lt_or_ge 0 z.re with hz | hz
  · have h := pairOfPantsPerturbation_cylindricalEndLift_of_pos (H := Pi.single zero H) (q := zero)
      (by simpa using hH) (z := z) (by simpa using hz) x v
    simpa [pairOfPantsPerturbation_single_zero] using h
  · -- The end lift lies off the disc of radius `exp (-2π) / 2`, where the perturbation vanishes.
    have hw : Real.exp (-(2 * π)) / 2 ≤ ‖zero.cylindricalEndLift z‖ := by
      have h := norm_cylindricalEndLift_sub_endCenter zero z
      rw [endRadius_def, endCenter_zero, sub_zero, endScale_zero, norm_div, norm_one,
        Complex.norm_ofNat] at h
      have h' : -(2 * π) ≤ -(2 * π * z.re) := by nlinarith [Real.pi_pos]
      have := Real.exp_le_exp.2 h'
      rw [h]
      linarith
    rw [positivePlanePerturbation_eq_zero_of_le_norm hw, smoothTransition.zero_of_nonpos
      (by linarith), zero_mul, mul_zero, zero_apply]

/-- **The perturbation is `H(t) dt` far out on the end.** On the half-plane `Re z ≥ 2`, the
pullback of the positive plane perturbation along the end lift of the end at `0` sends a tangent
vector `v` of the cylinder to `Im v · H(Im z)`. -/
theorem positivePlanePerturbation_cylindricalEndLift (hH : Periodic H 1) {z : ℂ}
    (hz : 2 ≤ z.re) (x : M) (v : ℂ) :
    positivePlanePerturbation H (zero.cylindricalEndLift z) x
        (deriv zero.cylindricalEndLift z * v) =
      v.im * H z.im x := by
  rw [positivePlanePerturbation_cylindricalEndLift_apply hH,
    smoothTransition.one_of_one_le (by linarith), one_mul]

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- **The plane perturbation is smooth.** For a Hamiltonian of period one which is `C^n` on
`ℝ × M`, the negative plane perturbation is `C^n` on `ℂ × M`. Off the open pole disc it is the
pair-of-pants perturbation with zero inputs, and on that disc it vanishes. -/
theorem contMDiff_negativePlanePerturbation {n : ℕ∞} (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry H)) :
    ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M => negativePlanePerturbation H p.1 p.2) := by
  rintro ⟨w, x⟩
  rcases lt_or_ge ‖w‖ (2 * Real.exp (2 * π)) with hlt | hge
  · -- On the open pole disc, the perturbation vanishes.
    refine (contMDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
    exact negativePlanePerturbation_eq_zero_of_norm_le hp.le p.2
  · -- Off it, the point lies in the pair of pants with zero inputs.
    have h1 : 1 ≤ Real.exp (2 * π) := Real.one_le_exp (by positivity)
    have hw₀ : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hge
      linarith
    have hw₁ : w ≠ 1 := by
      rintro rfl
      rw [norm_one] at hge
      linarith
    rw [← pairOfPantsPerturbation_single_inf]
    exact contMDiffAt_pairOfPantsPerturbation
      (hH.piSingle_apply inf)
      (hHs.uncurry_piSingle_apply inf) ⟨w, hw₀, hw₁⟩ x

/-- For a period-one Hamiltonian of class `C^n` on `ℝ × M`, the components of the negative plane
perturbation in real coordinates are `C^n` jointly in the domain point and the target point, on the
whole plane. The vector-space case is `SymplecticForm.contDiff_negativePlanePerturbation_apply`. -/
theorem contMDiff_negativePlanePerturbation_apply {n : ℕ∞} (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry H)) (v : ℂ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v) :=
  ((contMDiff_negativePlanePerturbation hH hHs).comp
    ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)).clm_apply contMDiff_const

/-- For a period-one `C¹` Hamiltonian, each component `x ↦ K_z(v)` of the negative plane
perturbation at a point `z` of the plane, in real coordinates, is differentiable in the target
point. -/
theorem mdifferentiableAt_negativePlanePerturbation_apply (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (z : ℝ × ℝ) (v : ℂ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) y v) x :=
  (((contMDiff_negativePlanePerturbation_apply hH hHs v).comp
    (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero) x

/-- **The positive plane perturbation is smooth.** For a Hamiltonian of period one which is `C^n`
on `ℝ × M`, the positive plane perturbation is `C^n` at every point of `(ℂ ∖ {0}) × M`. Off the
point `1` it is the pair-of-pants perturbation with one nonzero input, and near `1` it vanishes.
Since it also vanishes on a neighbourhood of `∞`, it is a smooth datum on the plane
`ℂP¹ ∖ {0}`. -/
theorem contMDiffAt_positivePlanePerturbation {n : ℕ∞} (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry H)) {w : ℂ} (hw : w ≠ 0) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M => positivePlanePerturbation H p.1 p.2) (w, x) := by
  rcases eq_or_ne w 1 with rfl | hw₁
  · -- Near `1`, the perturbation vanishes.
    refine (contMDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually eventually_positivePlanePerturbation_eq_zero_one]
      with p hp
    exact congrFun hp p.2
  · -- Off it, the point lies in the pair of pants with one nonzero input.
    rw [← pairOfPantsPerturbation_single_zero]
    exact contMDiffAt_pairOfPantsPerturbation
      (hH.piSingle_apply zero)
      (hHs.uncurry_piSingle_apply zero) ⟨w, hw, hw₁⟩ x

/-! ### Capping an input of the pair of pants -/

variable {Hb : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- **The capped disc.** Plumb a negative plane into the input end `q` of a pair of pants with
Hamiltonians `Hb`, along a neck of length `L > 2`. The capped datum vanishes on the disc of radius
`exp (-2π(L - 1)) / 2` about the capped puncture `c_q`, the image under the plumbing map of the
pole disc of the plane. -/
theorem plumbedPerturbation_single_inf_eq_zero (hq : q ≠ inf) (hL : 2 < L) {w : ℂ}
    (hw : ‖w - q.endCenter‖ ≤ Real.exp (-(2 * π * (L - 1))) / 2) (x : M) :
    plumbedPerturbation (Pi.single inf H) Hb q L w x = 0 := by
  rcases eq_or_ne w q.endCenter with rfl | hc
  · -- At the capped puncture itself the datum is that of the receiving pair of pants.
    rw [plumbedPerturbation_def, re_endCoord_endCenter, ite_eq_right (by linarith),
      pairOfPantsPerturbation_endCenter]
  · -- Elsewhere the point corresponds to a point of the pole disc of the plane.
    have hw' : ‖(w - q.endCenter) / q.plumbingFactor L‖ ≤ 2 * Real.exp (2 * π * 1) :=
      (norm_sub_endCenter_div_plumbingFactor_le_iff hq L 1).2 hw
    have hre := le_re_endCoord_of_norm_sub_endCenter_le hq hc hw
    rw [plumbedPerturbation_def, ite_eq_left (by linarith), pairOfPantsPerturbation_single_inf,
      negativePlanePerturbation_eq_zero_of_norm_le (by simpa using hw'),
      ContinuousLinearMap.zero_comp]

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- **The capped datum is cylindrical on the three ends.** For `L > 2`, beyond the height `L` of
each end `r` of `ℂ ∖ {0, 1}`, the datum obtained by plumbing the negative plane with Hamiltonian
`Hb q` into the input end `q` is `H_r(t) dt` for the Hamiltonians `Hb` with the end `q` set to `0`:
it vanishes on the capped end `q`, and it is the pair-of-pants datum `Hb r (t) dt` on the two other
ends. -/
theorem plumbedPerturbation_single_inf_eq_smul_endAngularForm (hq : q ≠ inf) (hL : 2 < L)
    (r : Puncture) {w : ℂ} (hw : L ≤ r.endSign * (r.endCoord w).re) (x : M) :
    plumbedPerturbation (Pi.single inf (Hb q)) Hb q L w x =
      update Hb q 0 r (r.endCoord w).im x • r.endAngularForm w := by
  rcases eq_or_ne r q with rfl | hrq
  · -- Beyond the height `L` of the capped end lies the image of the pole disc of the plane.
    rw [update_self, Pi.zero_apply, Pi.zero_apply, zero_smul]
    rw [endSign_eq_one hq, one_mul] at hw
    refine plumbedPerturbation_single_inf_eq_zero hq hL ?_ x
    rcases eq_or_ne w r.endCenter with rfl | hw₀
    · rw [sub_self, norm_zero]
      positivity
    · exact (not_le.1 ((re_endCoord_le_iff hq (r := L - 1) hw₀).not.1 (by linarith))).le
  · -- On the other ends the longitudinal coordinate of the end `q` is nonpositive, where the
    -- datum is that of the receiving pair of pants.
    have h := endSign_mul_re_endCoord_nonpos hrq (w := w) (by linarith)
    rw [endSign_eq_one hq, one_mul] at h
    rw [plumbedPerturbation_of_re_endCoord_le hq (by simp) (by linarith),
      pairOfPantsPerturbation_eq_smul_endAngularForm (by linarith), update_of_ne hrq]

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- **The capped datum read in the inserted plane.** For neck length `L > 4`, the pullback of the
capped datum along the plumbing chart `ψ_L` is the negative plane datum of `Hb q`, at every point of
the plane outside the circle `s_∞ = -L/2` of its end, including the pole `0` and the point `1`,
which the capping fills in. -/
theorem perturbationPullback_realChart_plumbedPerturbation_single_inf (hq : q ≠ inf) (hL : 4 < L)
    {w : ℝ × ℝ}
    (hwL : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L / 2)
    (v : ℝ × ℝ) (x : M) :
    perturbationPullback (realChart (q.plumbingMap L))
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) v w x =
      negativePlanePerturbation (Hb q) (Complex.equivRealProdCLM.symm w) x
        (Complex.equivRealProdCLM.symm v) := by
  rcases eq_or_ne (Complex.equivRealProdCLM.symm w) 0 with hw | hw
  · -- The pole is carried to the capped puncture, where both data vanish.
    rw [perturbationPullback_realChart _ (q.hasDerivAt_plumbingMap L _), hw, plumbingMap_zero,
      plumbedPerturbation_single_inf_eq_zero hq (by linarith)
        (by rw [sub_self, norm_zero]; positivity),
      negativePlanePerturbation_eq_zero_of_norm_le (by rw [norm_zero]; positivity),
      zero_apply, zero_apply]
  · rw [perturbationPullback_realChart_plumbedPerturbation hq (by simp) hw
        (hwL.trans (by linarith)),
      pairOfPantsPerturbation_single_inf]

/-- **The capped datum is smooth along the capping family.** For period-one Hamiltonians `Hb` of
class `C^n` on `ℝ × M`, the perturbation obtained by plumbing the negative plane with Hamiltonian
`Hb q` into the input end `q` of the pair of pants with Hamiltonians `Hb` is `C^n` jointly in the
neck length `L > 4`, the domain point and the target point, at every domain point which is the
capped puncture `c_q` or a point of `ℂ ∖ {0, 1}`: it is smooth on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. -/
theorem contMDiffAt_plumbedPerturbation_single_inf_family {n : ℕ∞} (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Hb r))) (hL : 4 < L) {w : ℂ}
    (hw : w = q.endCenter ∨ w ≠ 0 ∧ w ≠ 1) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℝ × (ℂ × M) => plumbedPerturbation (Pi.single inf (Hb q)) Hb q p.1 p.2.1 p.2.2)
      (L, (w, x)) := by
  set ρ : ℝ → ℝ := fun l => Real.exp (-(2 * π * (l - 1))) / 2
  rcases lt_or_ge ‖w - q.endCenter‖ (ρ L) with hlt | hge
  · -- Near a point of the open capped disc, for nearby neck lengths, the datum vanishes.
    refine (contMDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    have hdisc : ∀ᶠ p : ℝ × (ℂ × M) in 𝓝 (L, (w, x)), ‖p.2.1 - q.endCenter‖ < ρ p.1 :=
      ((continuous_fst.comp continuous_snd).sub continuous_const).norm.continuousAt.eventually_lt
        ((by fun_prop : Continuous ρ).comp continuous_fst).continuousAt hlt
    have hlen : ∀ᶠ p : ℝ × (ℂ × M) in 𝓝 (L, (w, x)), 2 < p.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hdisc, hlen] with p hp hp₂
    exact plumbedPerturbation_single_inf_eq_zero hq hp₂ hp.le p.2.2
  · -- Off it, the point lies in the plumbed four-punctured sphere.
    exact contMDiffAt_plumbedPerturbation_family hq ((hHb q).piSingle_apply inf) hHb
      ((hHbs q).uncurry_piSingle_apply inf) hHbs (by simp) hL
      (mem_plumbedSphere_of_le_norm_sub_endCenter hw hge) x

/-- **The capped datum is smooth.** For period-one Hamiltonians `Hb` of class `C^n` on `ℝ × M` and
neck length `L > 4`, the perturbation obtained by plumbing the negative plane with Hamiltonian
`Hb q` into the input end `q` of the pair of pants with Hamiltonians `Hb` is `C^n` at every point
of `ℂ × M` whose domain point is the capped puncture `c_q` or a point of `ℂ ∖ {0, 1}`: it is
smooth on the capped cylinder `ℂ ∖ {c_q'}`, where `q'` is the other input. -/
theorem contMDiffAt_plumbedPerturbation_single_inf {n : ℕ∞} (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Hb r))) (hL : 4 < L) {w : ℂ}
    (hw : w = q.endCenter ∨ w ≠ 0 ∧ w ≠ 1) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M => plumbedPerturbation (Pi.single inf (Hb q)) Hb q L p.1 p.2) (w, x) :=
  (contMDiffAt_plumbedPerturbation_single_inf_family hq hHb hHbs hL hw x).comp (w, x)
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- At the capped puncture `c_q` and at every point of `ℂ ∖ {0, 1}`, the capped datum evaluated at
a fixed direction is differentiable in the target point. -/
theorem mdifferentiableAt_plumbedPerturbation_single_inf (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L) {w : ℂ}
    (hw : w = q.endCenter ∨ w ≠ 0 ∧ w ≠ 1) (v : ℂ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L w y v) x :=
  (((contMDiffAt_plumbedPerturbation_single_inf (n := 1) hq hHb hHbs hL hw x).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)).clm_apply contMDiffAt_const).mdifferentiableAt
    one_ne_zero

/-- **The components of the capping family in real coordinates.** For period-one Hamiltonians `Hb`
of class `C^n` on `ℝ × M`, every component of the datum obtained by plumbing the negative plane with
Hamiltonian `Hb q` into the input end `q` is `C^n` jointly in the neck length `L > 4`, the domain
point in real coordinates and the target point, at every domain point which is the capped puncture
`c_q` or a point of `ℂ ∖ {0, 1}`. -/
theorem contMDiffAt_uncurry_plumbedPerturbation_single_inf_apply {n : ℕ∞} (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Hb r))) (v : ℂ)
    {p : ℝ × (ℝ × ℝ)} (hpL : 4 < p.1)
    (hp : Complex.equivRealProdCLM.symm p.2 = q.endCenter ∨
      Complex.equivRealProdCLM.symm p.2 ≠ 0 ∧ Complex.equivRealProdCLM.symm p.2 ≠ 1) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ × (ℝ × ℝ)).prod I) 𝓘(ℝ) n
      (uncurry fun (p : ℝ × (ℝ × ℝ)) x ↦
        plumbedPerturbation (Pi.single inf (Hb q)) Hb q p.1 (Complex.equivRealProdCLM.symm p.2) x
          v) (p, x) :=
  ((contMDiffAt_plumbedPerturbation_single_inf_family hq hHb hHbs hpL hp x).comp (p, x)
    contMDiff_prodMk_equivRealProdCLM_symm.contMDiffAt).clm_apply contMDiffAt_const

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Hb : Puncture → ℝ → V → ℝ}

/-- The change to real coordinates `(L, (a, b), x) ↦ (L, a + b i, x)` from `ℝ × ((ℝ × ℝ) × V)` to
`ℝ × (ℂ × V)` is `C^n` from the self-model to the product of the self-models of `ℝ`, `ℂ` and
`V`. -/
theorem contMDiff_prodMap_equivRealProdCLM_symm {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ × ((ℝ × ℝ) × V)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V))) n
      (Prod.map (id : ℝ → ℝ) (Prod.map Complex.equivRealProdCLM.symm (id : V → V))) :=
  contDiff_fst.contMDiff.prodMk ((Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.comp contDiff_snd)).contMDiff.prodMk (contDiff_snd.comp contDiff_snd).contMDiff)

/-- **The capped datum is smooth along the capping family**, for a vector space target, in real
coordinates. For period-one Hamiltonians `Hb` of class `C^n` on `ℝ × V`, every component of the
perturbation obtained by plumbing the negative plane with Hamiltonian `Hb q` into the input end
`q` of the pair of pants with Hamiltonians `Hb` is `C^n` jointly in the neck length `L > 4`, the
domain point and the target point, at every point whose domain point is the capped puncture `c_q`
or a point of `ℂ ∖ {0, 1}`. -/
theorem contDiffAt_uncurry_plumbedPerturbation_single_inf_family {n : ℕ∞} (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ n (uncurry (Hb r))) (hL : 4 < L)
    {y : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm y = q.endCenter ∨
      Complex.equivRealProdCLM.symm y ≠ 0 ∧ Complex.equivRealProdCLM.symm y ≠ 1)
    (x : V) (v : ℂ) :
    ContDiffAt ℝ n (fun p : ℝ × ((ℝ × ℝ) × V) => plumbedPerturbation (Pi.single inf (Hb q)) Hb q
      p.1 (Complex.equivRealProdCLM.symm p.2.1) p.2.2 v) (L, y, x) :=
  ((contMDiffAt_plumbedPerturbation_single_inf_family hq hHb
    (fun r => contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hL hw x).comp
      (L, y, x) contMDiff_prodMap_equivRealProdCLM_symm.contMDiffAt).contDiffAt.clm_apply
    contDiffAt_const

/-- **The capped datum is smooth**, for a vector space target, in real coordinates. For period-one
Hamiltonians `Hb` of class `C^n` on `ℝ × V` and neck length `L > 4`, every component of the
perturbation obtained by plumbing the negative plane with Hamiltonian `Hb q` into the input end
`q` of the pair of pants with Hamiltonians `Hb` is `C^n` at every point whose domain point is the
capped puncture `c_q` or a point of `ℂ ∖ {0, 1}`. -/
theorem contDiffAt_uncurry_plumbedPerturbation_single_inf {n : ℕ∞} (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ n (uncurry (Hb r))) (hL : 4 < L)
    {y : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm y = q.endCenter ∨
      Complex.equivRealProdCLM.symm y ≠ 0 ∧ Complex.equivRealProdCLM.symm y ≠ 1)
    (x : V) (v : ℂ) :
    ContDiffAt ℝ n (uncurry fun y x => plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
      (Complex.equivRealProdCLM.symm y) x v) (y, x) :=
  (contDiffAt_uncurry_plumbedPerturbation_single_inf_family hq hHb hHbs hL hw x v).comp (y, x)
    (contDiffAt_const.prodMk contDiffAt_id)

end VectorSpace

/-! ### Capping the output of the pair of pants -/

variable {Ha : Puncture → ℝ → M → ℝ}

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- **The capped exterior.** Plumb the output end of a pair of pants with Hamiltonians `Ha` into
the input end `0` of the positive plane with Hamiltonian `Ha ∞`, along a neck of length `L ≥ 2`.
The capped datum vanishes off the disc `‖w‖ < exp (-2π) / 2`, where it is the positive plane
datum; in particular it vanishes on a neighbourhood of the pole `∞` of the plane. -/
theorem plumbedPerturbation_single_zero_eq_zero (hL : 2 ≤ L) {w : ℂ}
    (hw : Real.exp (-(2 * π)) / 2 ≤ ‖w‖) (x : M) :
    plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L w x = 0 := by
  rw [plumbedPerturbation_def, ite_eq_right (by linarith [re_endCoord_zero_le_one hw]),
    pairOfPantsPerturbation_single_zero, positivePlanePerturbation_eq_zero_of_le_norm hw]

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- For neck length `L ≥ 2`, the output-capped datum vanishes near the point `1`, which lies
outside the disc `‖w‖ < exp (-2π) / 2`. -/
private theorem eventually_plumbedPerturbation_single_zero_eq_zero_one (hL : 2 ≤ L) :
    ∀ᶠ w in 𝓝 (1 : ℂ), plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L w = fun _ ↦ 0 := by
  have h : Real.exp (-(2 * π)) / 2 < ‖(1 : ℂ)‖ := by
    simpa using exp_neg_two_mul_pi_div_two_lt_one
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with w hw
  exact funext (plumbedPerturbation_single_zero_eq_zero hL hw.le)

/-- **The output-capped datum is smooth.** For period-one Hamiltonians `Ha` of class `C^n` on
`ℝ × M` and neck length `L > 4`, the perturbation obtained by plumbing the output end of the pair
of pants with Hamiltonians `Ha` into the positive plane with Hamiltonian `Ha ∞` is `C^n` at every
point of `ℂ × M` whose domain point is neither `0` nor `ψ(1)`, the two remaining input punctures,
where `ψ` is the plumbing map of the end at `0`. Since it vanishes near `∞`, it is a smooth datum
on the sphere with two input punctures. -/
theorem contMDiffAt_plumbedPerturbation_single_zero {n : ℕ∞} (hHa : ∀ r, Periodic (Ha r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Ha r))) (hL : 4 < L) {w : ℂ}
    (hw : w ≠ 0 ∧ w ≠ zero.plumbingMap L 1) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M => plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L p.1 p.2)
      (w, x) := by
  rcases eq_or_ne w 1 with rfl | hw₁
  · -- Near `1`, which lies in the exterior of the plane, the datum vanishes.
    refine (contMDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually
      (eventually_plumbedPerturbation_single_zero_eq_zero_one (Ha := Ha) (by linarith))] with p hp
    exact congrFun hp p.2
  · -- Off it, the point lies in the plumbed four-punctured sphere.
    exact contMDiffAt_plumbedPerturbation (by decide) hHa
      ((hHa inf).piSingle_apply zero)
      hHas ((hHas inf).uncurry_piSingle_apply zero) (by simp) hL ⟨⟨hw.1, hw₁⟩, hw.2⟩ x

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer MeasureTheory

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]
  {H : ℝ → M → ℝ} {Hb : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

/-- **The integrated curvature of the negative plane, for a manifold target.** Let `K` be the
negative plane perturbation of a period-one `C¹` Hamiltonian `H` on a manifold `M` with a two-form
`ω`, with `|H| ≤ B`, and write its components in the global coordinate `z = s + i t` of `ℂ` as
`K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. Then for every map `u` into `M`, the integral of
`|R_K(z, u(z))|` over the plane is at most `B`. -/
theorem lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  have h := ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le
    (hH.piSingle_apply inf)
    (hHs.uncurry_piSingle_apply inf)
    (abs_single_le inf hB) u
  rwa [pairOfPantsPerturbation_single_inf, Fintype.sum_eq_single inf fun r hr => by
    simp [Pi.single_eq_of_ne hr], Pi.single_eq_same] at h

/-- **The integrated curvature of the capping family, for a manifold target.** Plumb the negative
plane with Hamiltonian `Hb q` into the input end `q` of the pair of pants with period-one `C¹`
Hamiltonians `Hb` on a manifold `M` with a two-form `ω`, along a neck of length `L > 4`. If
`|Hb r| ≤ Bb r`, then for every map `u` into `M` the integral of `|R_K(z, u(z))|` over the plane
is at most `Bb q + ∑ r, Bb r`, which does not depend on `L`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal (Bb q) + ∑ r, ENNReal.ofReal (Bb r) := by
  have h := ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le hq
    ((hHb q).piSingle_apply inf) hHb
    ((hHbs q).uncurry_piSingle_apply inf) hHbs
    (by simp) hL (abs_single_le inf (hBb q)) hBb u
  rwa [Fintype.sum_eq_single inf fun r hr => by simp [Pi.single_eq_of_ne hr],
    Pi.single_eq_same] at h

/-- **The integrated curvature of the positive plane, for a manifold target.** Let `K` be the
positive plane perturbation of a period-one `C¹` Hamiltonian `H` on a manifold `M` with a two-form
`ω`, with `|H| ≤ B`, and write its components in the global coordinate `z = s + i t` of `ℂ` as
`K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. Then for every map `u` into `M`, the integral of
`|R_K(z, u(z))|` over the plane is at most `B`. -/
theorem lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  have h := ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le
    (hH.piSingle_apply zero)
    (hHs.uncurry_piSingle_apply zero)
    (abs_single_le zero hB) u
  rwa [pairOfPantsPerturbation_single_zero, Fintype.sum_eq_single zero fun r hr => by
    simp [Pi.single_eq_of_ne hr], Pi.single_eq_same] at h

/-- **The integrated curvature of the output-capping family, for a manifold target.** Plumb the
output end of the pair of pants with period-one `C¹` Hamiltonians `Ha` on a manifold `M` with a
two-form `ω` into the input end of the positive plane with Hamiltonian `Ha ∞`, along a neck of
length `L > 4`. If `|Ha r| ≤ Ba r`, then for every map `u` into `M` the integral of
`|R_K(z, u(z))|` over the plane is at most `∑ r, Ba r + Ba ∞`, which does not depend on `L`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_zero_le
    (ω : SmoothTwoForm I M) {Ha : Puncture → ℝ → M → ℝ} (hHa : ∀ r, Periodic (Ha r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r))) (hL : 4 < L)
    {Ba : Puncture → ℝ} (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ r, ENNReal.ofReal (Ba r) + ENNReal.ofReal (Ba inf) := by
  have h := ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le (q := zero) (by decide)
    hHa ((hHa inf).piSingle_apply zero) hHas
    ((hHas inf).uncurry_piSingle_apply zero)
    (by simp) hL hBa (abs_single_le zero (hBa inf)) u
  have hs : ∑ r, ENNReal.ofReal ((Pi.single zero (Ba inf) : Puncture → ℝ) r) =
      ENNReal.ofReal (Ba inf) := by
    rw [Fintype.sum_eq_single zero fun r hr => by simp [Pi.single_eq_of_ne hr], Pi.single_eq_same]
  rwa [hs] at h

/-! ### The energy identities of the planes, for a manifold target -/

/-- A point of the truncation `S_R` outside the annulus `exp (-2πR) / 2 ≤ ‖w‖ ≤ ρ` lies outside
the circle `‖w‖ = ρ`, hence in the region `‖w‖ > exp (-2π) / 2` when `ρ ≥ exp (-2π) / 2`. -/
private theorem lt_norm_of_mem_truncation_of_notMem_annulus {R ρ : ℝ}
    (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) {w : ℂ} (hT : w ∈ truncation R)
    (hD : w ∉ Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)) :
    Real.exp (-(2 * π)) / 2 < ‖w‖ := by
  rw [truncation_eq] at hT
  have hlt : ρ < ‖w‖ := by
    by_contra! h
    exact hD ⟨by simpa using h, by simpa using hT.1.1⟩
  linarith

/-- For `R ≥ 0`, a point of the annulus `exp (-2πR) / 2 ≤ ‖w‖ ≤ ρ` outside the truncation `S_R`
lies near `1` or outside the circle `‖w‖ = 2 exp (2πR)`, hence in the region
`‖w‖ > exp (-2π) / 2`. -/
private theorem lt_norm_of_mem_annulus_of_notMem_truncation {R ρ : ℝ} (hR : 0 ≤ R) {w : ℂ}
    (hD : w ∈ Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2))
    (hT : w ∉ truncation R) : Real.exp (-(2 * π)) / 2 < ‖w‖ := by
  have he : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have he' : Real.exp (-(2 * π)) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  have h1 : 1 ≤ Real.exp (2 * π * R) := Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hD' : Real.exp (-(2 * π * R)) / 2 ≤ ‖w‖ := by simpa using hD.2
  rw [truncation_eq] at hT
  have hnorm : 1 - ‖w‖ ≤ ‖w - 1‖ := by simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) w
  by_cases h₁ : Real.exp (-(2 * π * R)) / 2 ≤ ‖w - 1‖
  · -- Away from `1`, the point lies outside the outer circle of the truncation.
    have h₂ : 2 * Real.exp (2 * π * R) < ‖w‖ := by
      by_contra! h
      exact hT ⟨⟨hD', h₁⟩, by simpa using h⟩
    linarith
  · linarith

namespace IsNondegenerate

/-- **The energy identity on discs of the negative plane, for a manifold target.** Let `K` be the
negative plane perturbation of a period-one `C¹` Hamiltonian `H` on a finite-dimensional manifold
`M` with a nondegenerate two-form `ω`, with components `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`
in the global coordinate `z = s + i t` of `ℂ`, and let `u` be a `C¹` map into `M`. For `R ≥ 1`,
over the disc `‖w‖ ≤ 2 exp (2πR)`, bounded by the circle `s = -R` of the end, the Floer energy of
`u` is its symplectic area, minus `β(R - 1)` times the integral of `H(t)` along the boundary
circle, minus the integrated curvature:

`∫_{D_R} E = ∫_{D_R} u^*ω - β(R - 1) ∫₀¹ H(t, u(φ(-R + i t))) dt - ∫_{D_R} R_K(u)`.

Here `u^*ω` is the intrinsic area density on `T_{u(z)} M`, `φ` is the end lift `z ↦ 2 exp (-2πz)`
and `β = smoothTransition`, so `β(R - 1) = 1` for `R ≥ 2`. The energy, area and curvature densities
are integrable over the disc automatically. -/
theorem integral_floerEnergyDensity_negativePlanePerturbation_closedBall
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (inf.cylindricalEndLift (-R + t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          ω.hamiltonianCurvature
            (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  have hHi := hH.piSingle_apply inf
  have hHsi := hHs.uncurry_piSingle_apply inf
  -- On the truncation, this is the energy identity of the pair of pants with zero inputs.
  have hT := hω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation hHi hHsi
    isOpen_univ (subset_univ _) hu.contMDiffOn hR
  rw [pairOfPantsPerturbation_single_inf, Fintype.sum_eq_single inf fun r hr => by
    simp [Pi.single_eq_of_ne hr]] at hT
  simp only [Pi.single_eq_same, endSign_inf, neg_one_mul, Complex.ofReal_neg] at hT
  set D := Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall (0 : ℂ) (2 * Real.exp (2 * π * R))
  set T := Complex.equivRealProdCLM.symm ⁻¹' truncation R
  -- The disc is the truncation of the pair of pants together with small discs about `0` and
  -- `1`, which lie in the pole disc where the perturbation vanishes.
  have hTD : T ⊆ D := fun z hz => by
    rw [mem_preimage, truncation_eq] at hz
    exact hz.2
  have hD : IsCompact D :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hK₀ (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ D \ T) :
      (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v) =ᶠ[𝓝 z] 0 :=
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually
      (eventually_negativePlanePerturbation_eq_zero (H := H)
        (mem_ball_zero_iff.1 (closedBall_sdiff_truncation_subset_ball hz)))).mono
      fun _ h ↦ funext fun _ ↦ by simp [h]
  -- The perturbation is `C¹` on the whole plane.
  have hK (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (univ ×ˢ univ) :=
    (contMDiff_negativePlanePerturbation_apply hH hHs v).contMDiffOn
  -- The curvature is integrable over the truncation and vanishes on the rest of the disc.
  have hRi : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) D := by
    have h := integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hHi hHsi
      hu.continuous.continuousOn
    rw [pairOfPantsPerturbation_single_inf] at h
    refine (h.mono_set (preimage_truncation_subset_thricePuncturedSphereReal R))
      |>.of_forall_sdiff_eq_zero hD.isClosed.measurableSet fun z hz => ?_
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hK₀ 1 z hz) (hK₀ Complex.I z hz)]
    exact ω.hamiltonianCurvature_zero z (u z)
  have hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) D :=
    ω.integrableOn_eval₂_mfderiv isOpen_univ hu.contMDiffOn hD (subset_univ D) _ _
  have hE := hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn (hK 1) (hK Complex.I)
    hD (subset_univ D) hRi
  have h := integral_floerEnergyDensity_sub_add_eq_of_eventuallyEq_zero
    hD.isClosed.measurableSet hTD (hK₀ 1) (hK₀ Complex.I) hE hA hRi
  linarith

/-- **The energy bound on discs of the negative plane, for a manifold target.** If `|H| ≤ B`,
then for every `R ≥ 1` the Floer energy over the disc `‖w‖ ≤ 2 exp (2πR)` differs from the
symplectic area minus the Hamiltonian boundary term by at most `B`, uniformly in `R`. -/
theorem abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hR : 1 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (inf.cylindricalEndLift (-R + t * Complex.I)))))| ≤
      B := by
  have hsub (a b c : ℝ) : a - b - c - a + b = -c := by ring
  rw [hω.integral_floerEnergyDensity_negativePlanePerturbation_closedBall hH hHs hu hR, hsub,
    abs_neg]
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (u 0))
  rw [← ENNReal.ofReal_le_ofReal_iff hB₀, ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le hH hHs hB u))

/-- **The energy identity on annuli of the positive plane, for a manifold target.** Let `K` be the
positive plane perturbation of a period-one `C¹` Hamiltonian `H` on a finite-dimensional manifold
`M` with a nondegenerate two-form `ω`, with components `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`
in the global coordinate `z = s + i t` of `ℂ`, and let `u` be a map into `M` which is `C¹` on
`ℂ ∖ {0}`. For `R ≥ 1` and `ρ ≥ exp (-2π) / 2`, over the closed annulus
`A = {exp (-2πR) / 2 ≤ ‖w‖ ≤ ρ}`, whose inner boundary is the circle `s = R` of the input end at
`0`, the Floer energy of `u` is its symplectic area, plus `β(R - 1)` times the integral of `H(t)`
along the inner boundary circle, minus the integrated curvature:

`∫_A E = ∫_A u^*ω + β(R - 1) ∫₀¹ H(t, u(φ(R + i t))) dt - ∫_A R_K(u)`.

Here `u^*ω` is the intrinsic area density on `T_{u(z)} M`, `φ` is the end lift
`z ↦ exp (-2πz) / 2` and `β = smoothTransition`, so `β(R - 1) = 1` for `R ≥ 2`. The perturbation
vanishes where `‖w‖ ≥ exp (-2π) / 2`, so the outer radius `ρ` only changes the region where the
energy is the area, and the outer circle contributes no boundary term. The energy, area and
curvature densities are integrable over the annulus automatically. -/
theorem integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0}) {R ρ : ℝ}
    (hR : 1 ≤ R) (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (zero.cylindricalEndLift (R + t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          ω.hamiltonianCurvature
            (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  set P := {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0}
  have hHi := hH.piSingle_apply zero
  have hHsi := hHs.uncurry_piSingle_apply zero
  have huS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal :=
    hu.mono fun z hz => (mem_thricePuncturedSphereReal_iff.1 hz).1
  -- On the truncation, this is the energy identity of the pair of pants with one input.
  have hT := hω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation hHi hHsi
    isOpen_thricePuncturedSphereReal (preimage_truncation_subset_thricePuncturedSphereReal R) huS hR
  rw [pairOfPantsPerturbation_single_zero, Fintype.sum_eq_single zero fun r hr => by
    simp [Pi.single_eq_of_ne hr]] at hT
  simp only [Pi.single_eq_same, endSign_zero, one_mul] at hT
  set D := Complex.equivRealProdCLM.symm ⁻¹' (Metric.closedBall (0 : ℂ) ρ \
    Metric.ball 0 (Real.exp (-(2 * π * R)) / 2))
  set T := Complex.equivRealProdCLM.symm ⁻¹' truncation R
  have hDc : IsCompact D := Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  have hTc : IsCompact T := isCompact_preimage_truncation R
  -- Both the annulus and the truncation avoid the puncture `0`.
  have hDP : D ∪ T ⊆ P := by
    rintro z (hz | hz) h₀
    · exact hz.2 (by rw [h₀]; exact Metric.mem_ball_self (by positivity))
    · exact (mem_truncation.1 (show Complex.equivRealProdCLM.symm z ∈ truncation R from hz)).1 h₀
  have hP : IsOpen P := isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const
  -- The perturbation is `C¹` on `ℂ ∖ {0}`, which contains the compact set `D ∪ T`.
  have hK (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (P ×ˢ univ) := by
    rintro ⟨z, x⟩ ⟨hz, -⟩
    have hφ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, ℂ).prod I) 1
        (fun p : (ℝ × ℝ) × M ↦ (Complex.equivRealProdCLM.symm p.1, p.2)) (z, x) :=
      (Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp _
        contMDiffAt_fst).prodMk contMDiffAt_snd
    exact (((contMDiffAt_positivePlanePerturbation hH hHs hz x).comp (z, x) hφ).clm_apply
      contMDiffAt_const).contMDiffWithinAt
  -- The annulus and the truncation differ only where `‖w‖ > exp (-2π) / 2`, where the
  -- perturbation vanishes.
  have hK₀ (v : ℂ) {z : ℝ × ℝ}
      (hz : Real.exp (-(2 * π)) / 2 < ‖Complex.equivRealProdCLM.symm z‖) :
      (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v) =ᶠ[𝓝 z] 0 :=
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually
      (eventually_positivePlanePerturbation_eq_zero (H := H) hz)).mono
      fun _ h ↦ funext fun _ ↦ by simp [h]
  have hDT {z : ℝ × ℝ} (hz : z ∈ (D ∪ T) \ T) :
      Real.exp (-(2 * π)) / 2 < ‖Complex.equivRealProdCLM.symm z‖ :=
    lt_norm_of_mem_annulus_of_notMem_truncation (by linarith) (hz.1.resolve_right hz.2) hz.2
  have hTD {z : ℝ × ℝ} (hz : z ∈ (D ∪ T) \ D) :
      Real.exp (-(2 * π)) / 2 < ‖Complex.equivRealProdCLM.symm z‖ :=
    lt_norm_of_mem_truncation_of_notMem_annulus hρ (hz.1.resolve_left hz.2) hz.2
  have hm : MeasurableSet (D ∪ T) := (hDc.union hTc).isClosed.measurableSet
  -- The curvature is integrable over the truncation and vanishes on the rest of `D ∪ T`.
  have hRi : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) (D ∪ T) := by
    have h := integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hHi hHsi huS.continuousOn
    rw [pairOfPantsPerturbation_single_zero] at h
    refine (h.mono_set (preimage_truncation_subset_thricePuncturedSphereReal R))
      |>.of_forall_sdiff_eq_zero hm fun z hz => ?_
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hK₀ 1 (hDT hz)) (hK₀ Complex.I (hDT hz))]
    exact ω.hamiltonianCurvature_zero z (u z)
  have hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (D ∪ T) :=
    ω.integrableOn_eval₂_mfderiv hP hu (hDc.union hTc) hDP _ _
  have hE := hω.integrableOn_floerEnergyDensity hP hu (hK 1) (hK Complex.I) (hDc.union hTc) hDP
    hRi
  have h₁ := integral_floerEnergyDensity_sub_add_eq_of_eventuallyEq_zero hm subset_union_right
    (fun z hz => hK₀ 1 (hDT hz)) (fun z hz => hK₀ Complex.I (hDT hz)) hE hA hRi
  have h₂ := integral_floerEnergyDensity_sub_add_eq_of_eventuallyEq_zero hm subset_union_left
    (fun z hz => hK₀ 1 (hTD hz)) (fun z hz => hK₀ Complex.I (hTD hz)) hE hA hRi
  linarith

/-- **The energy bound on annuli of the positive plane, for a manifold target.** If `|H| ≤ B`,
then for every `R ≥ 1` and `ρ ≥ exp (-2π) / 2` the Floer energy over the annulus
`exp (-2πR) / 2 ≤ ‖w‖ ≤ ρ` differs from the symplectic area plus the Hamiltonian boundary term by
at most `B`, uniformly in `R` and `ρ`. -/
theorem abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0})
    {R ρ : ℝ} (hR : 1 ≤ R) (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (zero.cylindricalEndLift (R + t * Complex.I)))))| ≤
      B := by
  have hsub (a b c : ℝ) : a + b - c - a - b = -c := by ring
  rw [hω.integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball hH hHs hu hR
    hρ, hsub, abs_neg]
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (u 0))
  rw [← ENNReal.ofReal_le_ofReal_iff hB₀, ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le hH hHs hB u))

end IsNondegenerate

/-! ### The capped datum read through the plumbing chart, for a manifold target -/

section PlumbingChart

open _root_.Complex (equivRealProdCLM)
open TauCeti.Complex (equivRealProdCLM_symm_realChart realChart_injective)

/-- **The inserted plane solves its Floer equation**, for a manifold target. Let `u` solve the
Floer equation `(du - X_K)^{0,1} = 0` of the capping datum `K` of the finite end `q` with neck
length `L > 4` at the image `ψ_L(w)` of a point `w` of the inserted plane outside the circle
`s_∞ = -L/2` of its end, where `ψ_L` is the plumbing chart of the end `q`. Then `u ∘ ψ_L` solves
the Floer equation of the negative plane datum of `Hb q` at `w`, for the same almost complex
structure, because the plumbing map is holomorphic. This includes the pole `0` of the plane and
the point `1`, which the capping fills in. The vector-space case is
`SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {w : ℝ × ℝ} (hwL : inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2)
    {u : ℝ × ℝ → M} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) w))
    {J : AlmostComplexStructure (TangentSpace I (u (realChart (q.plumbingMap L) w)))}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedMFDeriv
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I)
      u (realChart (q.plumbingMap L) w)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedMFDeriv
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
      (u ∘ realChart (q.plumbingMap L)) w).toLinearMap := by
  have htgt (v : ℂ) := mdifferentiableAt_plumbedPerturbation_single_inf hq hHb hHbs hL
    (w := equivRealProdCLM.symm (realChart (q.plumbingMap L) w))
    (equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) hwL)
    v (u (realChart (q.plumbingMap L) w))
  have h' := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w) hu (htgt 1)
    (htgt Complex.I) (isComplexLinearMap_fderiv_realChart (q.hasDerivAt_plumbingMap L _)) h
  -- The pulled-back datum is the negative plane datum.
  rwa [ω.perturbedMFDeriv_congr_perturbation
    (Ks' := fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) _
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hwL,
        equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hwL,
        equivRealProdCLM_symm_stdComplexLineImag])] at h'

/-- **The energy along the plumbing chart of the capping family**, for a manifold target. On a
measurable set `B` of the inserted plane outside the circle `s_∞ = -L/2` of its end, which may
contain the pole `0` and the point `1`, the energy of a map `u` over `ψ_L(B)` for the capping
datum of the finite end `q` with neck length `L > 4` is the energy of `u ∘ ψ_L` over `B` for the
negative plane datum of `Hb q`, where `ψ_L` is the plumbing chart of the end `q`, as soon as `u` is
differentiable on `ψ_L(B)`. The vector-space case is
`SymplecticForm.integral_floerEnergyDensity_image_plumbingMap_single_inf`. -/
theorem integral_floerEnergyDensity_image_plumbingMap_single_inf (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {B : Set (ℝ × ℝ)} (hBm : MeasurableSet B)
    (hB : ∀ w ∈ B, inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2)
    {u : ℝ × ℝ → M}
    (hu : ∀ w ∈ B, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) w)) :
    ∫ z in realChart (q.plumbingMap L) '' B, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ w in B, ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.plumbingMap L)) w := by
  have htgt {w : ℝ × ℝ} (hw : w ∈ B) (v : ℂ) (x : M) :=
    mdifferentiableAt_plumbedPerturbation_single_inf hq hHb hHbs hL
      (w := equivRealProdCLM.symm (realChart (q.plumbingMap L) w))
      (equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) (hB w hw))
      v x
  rw [ω.integral_floerEnergyDensity_image hBm
    (realChart_injective (q.plumbingMap_injective _)).injOn
    (fun w _ ↦ (contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w)
    (fun w _ ↦ det_fderiv_realChart_plumbingMap_nonneg q _ w) hu (fun w hw ↦ htgt hw 1 _)
    fun w hw ↦ htgt hw Complex.I _]
  -- The pulled-back datum is the negative plane datum.
  exact setIntegral_congr_fun hBm fun w hw ↦ ω.floerEnergyDensity_congr_perturbation _
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL (hB w hw),
        equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL (hB w hw),
        equivRealProdCLM_symm_stdComplexLineImag])

end PlumbingChart

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ} {Hb : Puncture → ℝ → V → ℝ} {q : Puncture} {L : ℝ}

/-- **The integrated curvature of the negative plane.** Let `K` be the negative plane
perturbation of a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, with components
`K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`. Then for
every map `u` into the target, the integral of `|R_K(z, u(z))|` over the plane is at most `B`. -/
theorem lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB u

omit [FiniteDimensional ℝ V] in
/-- For a period-one Hamiltonian of class `C^n`, the components of the negative plane perturbation
in real coordinates are `C^n` jointly in the domain point and the target point, on the whole
plane. -/
theorem contDiff_negativePlanePerturbation_apply {n : ℕ∞} (hH : Periodic H 1)
    (hHs : ContDiff ℝ n (uncurry H)) (v : ℂ) :
    ContDiff ℝ n
      (uncurry fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v) := by
  have hHs' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) n (uncurry H) := by
    have h := hHs.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have h : ContMDiff 𝓘(ℝ, ℂ × V) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × V => negativePlanePerturbation H p.1 p.2) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_negativePlanePerturbation hH hHs'
  exact (h.contDiff.comp ((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).prodMk
    contDiff_snd)).clm_apply contDiff_const

/-- **The energy identity on discs of the negative plane.** Let `K` be the negative plane
perturbation of a period-one `C¹` Hamiltonian `H`, with components `K_s(z) = K(z)(1)` and
`K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`, and let `u` be a `C¹` map. For
`R ≥ 1`, over the disc `‖w‖ ≤ 2 exp (2πR)`, bounded by the circle `s = -R` of the end, the Floer
energy of `u` is its symplectic area, minus `β(R - 1)` times the integral of `H(t)` along the
boundary circle, minus the integrated curvature:

`∫_{D_R} E = ∫_{D_R} u^*ω - β(R - 1) ∫₀¹ H(t, u(φ(-R + i t))) dt - ∫_{D_R} R_K(u)`.

Here `φ` is the end lift `z ↦ 2 exp (-2πz)` and `β = smoothTransition`, so `β(R - 1) = 1` for
`R ≥ 2`. This is the constant-form case of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_negativePlanePerturbation_closedBall`. -/
theorem integral_floerEnergyDensity_negativePlanePerturbation_closedBall (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) -
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (inf.cylindricalEndLift (-R + t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          ω.hamiltonianCurvature
            (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  have hω := isNondegenerate_constSmooth ω
  simpa only [floerEnergyDensity_constSmooth, hamiltonianCurvature_constSmooth,
    eval₂_constSmooth_mfderiv_stdComplexLine] using
    hω.integral_floerEnergyDensity_negativePlanePerturbation_closedBall
      hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hu.contMDiff hR

/-- **The energy bound on discs of the negative plane.** If `|H| ≤ B`, then for every `R ≥ 1` the
Floer energy over the disc `‖w‖ ≤ 2 exp (2πR)` differs from the symplectic area minus the
Hamiltonian boundary term by at most `B`, uniformly in `R`. -/
theorem abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) {R : ℝ} (hR : 1 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (inf.cylindricalEndLift (-R + t * Complex.I)))))| ≤
      B := by
  have hω := isNondegenerate_constSmooth ω
  simpa only [floerEnergyDensity_constSmooth, eval₂_constSmooth_mfderiv_stdComplexLine] using
    hω.abs_integral_floerEnergyDensity_negativePlanePerturbation_closedBall_sub_le
      hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB hu.contMDiff hR

/-- **The integrated curvature of the capping family is bounded uniformly in the neck length.**
Plumb the negative plane with Hamiltonian `Hb q` into the input end `q` of the pair of pants with
period-one `C¹` Hamiltonians `Hb`, along a neck of length `L > 4`. If `|Hb r| ≤ Bb r`, then for
every map `u` into the target the integral of `|R_K(z, u(z))|` over the plane is at most
`Bb q + ∑ r, Bb r`, which does not depend on `L`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L) {Bb : Puncture → ℝ}
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal (Bb q) + ∑ r, ENNReal.ofReal (Bb r) := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    hq hHb (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hL hBb u


/-! ### The positive plane and capping the output -/

/-- **The integrated curvature of the positive plane.** Let `K` be the positive plane
perturbation of a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, with components
`K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`. Then for
every map `u` into the target, the integral of `|R_K(z, u(z))|` over the plane is at most `B`. -/
theorem lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB u

/-- **The energy identity on annuli of the positive plane.** Let `K` be the positive plane
perturbation of a period-one `C¹` Hamiltonian `H`, with components `K_s(z) = K(z)(1)` and
`K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`, and let `u` be a map which is
`C¹` on `ℂ ∖ {0}`. For `R ≥ 1` and `ρ ≥ exp (-2π) / 2`, over the closed annulus
`A = {exp (-2πR) / 2 ≤ ‖w‖ ≤ ρ}`, whose inner boundary is the circle `s = R` of the input end at
`0`, the Floer energy of `u` is its symplectic area, plus `β(R - 1)` times the integral of `H(t)`
along the inner boundary circle, minus the integrated curvature:

`∫_A E = ∫_A u^*ω + β(R - 1) ∫₀¹ H(t, u(φ(R + i t))) dt - ∫_A R_K(u)`.

Here `φ` is the end lift `z ↦ exp (-2πz) / 2` and `β = smoothTransition`, so `β(R - 1) = 1` for
`R ≥ 2`. The perturbation vanishes where `‖w‖ ≥ exp (-2π) / 2`, so the outer radius `ρ` only
changes the region where the energy is the area, and the outer circle contributes no boundary
term. This is the constant-form case of the manifold identity of the same name in
`SmoothTwoForm.IsNondegenerate`. -/
theorem integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0}) {R ρ : ℝ} (hR : 1 ≤ R)
    (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (zero.cylindricalEndLift (R + t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          ω.hamiltonianCurvature
            (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z) := by
  have hω := isNondegenerate_constSmooth ω
  simpa only [floerEnergyDensity_constSmooth, hamiltonianCurvature_constSmooth,
    eval₂_constSmooth_mfderiv_stdComplexLine] using
    hω.integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball
      hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff)
      (contMDiffOn_iff_contDiffOn.mpr hu) hR hρ

/-- **The energy bound on annuli of the positive plane.** If `|H| ≤ B`, then for every `R ≥ 1`
and `ρ ≥ exp (-2π) / 2` the Floer energy over the annulus `exp (-2πR) / 2 ≤ ‖w‖ ≤ ρ` differs from
the symplectic area plus the Hamiltonian boundary term by at most `B`, uniformly in `R` and
`ρ`. -/
theorem abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0}) {R ρ : ℝ} (hR : 1 ≤ R)
    (hρ : Real.exp (-(2 * π)) / 2 ≤ ρ) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          (Metric.closedBall 0 ρ \ Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) -
        smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM (zero.cylindricalEndLift (R + t * Complex.I)))))| ≤
      B := by
  have hω := isNondegenerate_constSmooth ω
  simpa only [floerEnergyDensity_constSmooth, eval₂_constSmooth_mfderiv_stdComplexLine] using
    hω.abs_integral_floerEnergyDensity_positivePlanePerturbation_closedBall_sdiff_ball_sub_le
      hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB
      (contMDiffOn_iff_contDiffOn.mpr hu) hR hρ

/-- **The integrated curvature of the output-capping family is bounded uniformly in the neck
length.** Plumb the output end of the pair of pants with period-one `C¹` Hamiltonians `Ha` into the
input end of the positive plane with Hamiltonian `Ha ∞`, along a neck of length `L > 4`. If
`|Ha r| ≤ Ba r`, then for every map `u` into the target the integral of `|R_K(z, u(z))|` over the
plane is at most `∑ r, Ba r + Ba ∞`, which does not depend on `L`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_zero_le
    (ω : SymplecticForm V) {Ha : Puncture → ℝ → V → ℝ} (hHa : ∀ r, Periodic (Ha r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hL : 4 < L) {Ba : Puncture → ℝ}
    (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha (Pi.single zero (Ha inf)) zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ r, ENNReal.ofReal (Ba r) + ENNReal.ofReal (Ba inf) := by
  simpa using
    ω.constSmooth.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_zero_le hHa
      (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHas r).contMDiff) hL hBa u

/-! ### The capped datum read through the plumbing chart -/

section PlumbingChart

open _root_.Complex (equivRealProdCLM I)
open TauCeti.Complex (equivRealProdCLM_symm_realChart realChart_injective)

omit [FiniteDimensional ℝ V] in
/-- At the image under `ψ_L` of a point of the inserted plane outside the circle `s_∞ = -L/2`, the
capped datum is differentiable in the target point. -/
private theorem differentiableAt_plumbedPerturbation_single_inf_realChart (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    {w : ℝ × ℝ}
    (hwL : inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2) (x : V) (v : ℂ) :
    DifferentiableAt ℝ (fun y ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
      (equivRealProdCLM.symm (realChart (q.plumbingMap L) w)) y v) x := by
  have h := (contDiffAt_uncurry_plumbedPerturbation_single_inf (n := 1) hq hHb hHbs hL
    (y := realChart (q.plumbingMap L) w)
    (equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) hwL)
    x v).differentiableAt one_ne_zero
  exact h.comp x ((differentiableAt_const _).prodMk differentiableAt_id)

/-- **The inserted plane solves its Floer equation.** Let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` of the capping datum `K` of the finite end `q` with neck length `L > 4` at
the image `ψ_L(w)` of a point `w` of the inserted plane outside the circle `s_∞ = -L/2` of its end,
where `ψ_L` is the plumbing chart of the end `q`. Then `u ∘ ψ_L` solves the Floer equation of the
negative plane datum of `Hb q` at `w`, for the same almost complex structure, because the plumbing
map is holomorphic. This includes the pole `0` of the plane and the point `1`, which the capping
fills in. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L) {w : ℝ × ℝ}
    (hwL : inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2) {u : ℝ × ℝ → V}
    (hu : DifferentiableAt ℝ u (realChart (q.plumbingMap L) w)) {J : AlmostComplexStructure V}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedFDeriv
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x I)
      u (realChart (q.plumbingMap L) w) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedFDeriv
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x I)
      (u ∘ realChart (q.plumbingMap L)) w : ℝ × ℝ →ₗ[ℝ] V) := by
  have htgt (v : ℂ) := differentiableAt_plumbedPerturbation_single_inf_realChart hq hHb hHbs hL
    hwL (u (realChart (q.plumbingMap L) w)) v
  have h' := ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback
    ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w) hu (htgt 1)
    (htgt I) (isComplexLinearMap_fderiv_realChart (q.hasDerivAt_plumbingMap L _)) h
  -- The pulled-back datum is the negative plane datum.
  rwa [ω.perturbedFDeriv_congr
    (Ks' := fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x I) _
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hwL,
        equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL hwL,
        equivRealProdCLM_symm_stdComplexLineImag])] at h'

/-- **The energy along the plumbing chart of the capping family.** On a measurable set `B` of the
inserted plane outside the circle `s_∞ = -L/2` of its end, which may contain the pole `0` and the
point `1`, the energy of a map `u` over `ψ_L(B)` for the capping datum of the finite end `q` with
neck length `L > 4` is the energy of `u ∘ ψ_L` over `B` for the negative plane datum of `Hb q`,
where `ψ_L` is the plumbing chart of the end `q`. Here `u` is differentiable on the capped plane:
at the capped puncture `c_q` and on `ℂ ∖ {0, 1}`. -/
theorem integral_floerEnergyDensity_image_plumbingMap_single_inf (ω : SymplecticForm V)
    (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hL : 4 < L) {B : Set (ℝ × ℝ)} (hBm : MeasurableSet B)
    (hB : ∀ w ∈ B, inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2)
    {u : ℝ × ℝ → V} (hu : DifferentiableOn ℝ u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) :
    ∫ z in realChart (q.plumbingMap L) '' B, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x I) u z =
      ∫ w in B, ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x I)
        (u ∘ realChart (q.plumbingMap L)) w := by
  set P : Set (ℝ × ℝ) := {z | equivRealProdCLM.symm z = q.endCenter ∨
    equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}
  have hpb (v : ℂ) {w : ℝ × ℝ} (hw : w ∈ B) (a : ℝ × ℝ) (ha : equivRealProdCLM.symm a = v) :
      perturbationPullback (realChart (q.plumbingMap L))
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x I) a w =
        fun x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) x v :=
    funext fun x ↦ by
      rw [perturbationPullback_realChart_plumbedPerturbation_single_inf hq hL (hB w hw), ha]
  have hψ {w : ℝ × ℝ} (hw : w ∈ B) : realChart (q.plumbingMap L) w ∈ P :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) (hB w hw)
  have hP : IsOpen P := isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one q
  rw [ω.integral_floerEnergyDensity_image hBm
    (realChart_injective (q.plumbingMap_injective _)).injOn
    (fun w _ ↦ (contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w)
    (fun w _ ↦ det_fderiv_realChart_plumbingMap_nonneg q _ w)
    (fun w hw ↦ (hu _ (hψ hw)).differentiableAt (hP.mem_nhds (hψ hw)))
    (fun w hw ↦
      differentiableAt_plumbedPerturbation_single_inf_realChart hq hHb hHbs hL (hB w hw) _ 1)
    fun w hw ↦
      differentiableAt_plumbedPerturbation_single_inf_realChart hq hHb hHbs hL (hB w hw) _ I]
  exact setIntegral_congr_fun hBm fun w hw ↦ ω.floerEnergyDensity_congr_perturbation _
    (hpb 1 hw _ equivRealProdCLM_symm_stdComplexLineReal)
    (hpb I hw _ equivRealProdCLM_symm_stdComplexLineImag)

end PlumbingChart

end TauCeti.SymplecticForm
