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
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback

/-!
# Perturbation data for capping with PSS planes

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
(`TauCeti.Floer.pairOfPantsPerturbation_single_inf`).
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping` uses this identification to transfer the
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
* `TauCeti.Floer.plumbedPerturbation_single_inf_eq_zero`: the capped datum vanishes on the disc of
  radius `exp (-2π(L - 1)) / 2` about the capped puncture.
* `TauCeti.Floer.plumbedPerturbation_single_inf_eq_smul_endAngularForm`: beyond the height `L` of
  each end of `ℂ ∖ {0, 1}`, the capped datum is cylindrical, with the Hamiltonian of the capped end
  set to `0`.
* `TauCeti.Floer.perturbationPullback_realChart_plumbedPerturbation_single_inf`: read in the
  inserted plane through the plumbing chart, the capped datum is the negative plane datum, outside
  the circle `s_∞ = -L/2` of the end of the plane and including its pole.
* `TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_inf_family`: for `L > 4` the capped datum
  is of class `C^n` on the cylinder obtained by capping, jointly with the neck length;
  `TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_inf` is the statement at a fixed length,
  and `TauCeti.Floer.mdifferentiableAt_plumbedPerturbation_single_inf` its consequence that the
  datum is differentiable in the target point.
* `TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_inf_one_apply`: for the capped input `1`,
  the components of the datum are of class `C^n` on the capped plane `ℂ ∖ {0}`, in real coordinates.
* `TauCeti.Floer.contDiffAt_uncurry_plumbedPerturbation_single_inf_family`,
  `TauCeti.Floer.contDiffAt_uncurry_plumbedPerturbation_single_inf`: the same for a vector space
  target, in real coordinates on the domain.
* `TauCeti.Floer.positivePlanePerturbation_eq_zero_of_le_norm`: the positive plane datum vanishes
  off the disc `‖w‖ < exp (-2π) / 2`, in particular near its pole `∞`.
* `TauCeti.Floer.positivePlanePerturbation_cylindricalEndLift`: far out on the end it is
  `H(t) dt`.
* `TauCeti.Floer.contMDiffAt_positivePlanePerturbation`: for a period-one Hamiltonian of class
  `C^n`, the positive plane datum is of class `C^n` on `(ℂ ∖ {0}) × M`.
* `TauCeti.Floer.plumbedPerturbation_single_zero_eq_zero`: the output-capped datum vanishes off the
  disc `‖w‖ < exp (-2π) / 2`.
* `TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_zero`: for `L > 4` the output-capped datum
  is of class `C^n` off the two input punctures.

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

/-- **The pole disc.** The negative plane perturbation vanishes on the disc `‖w‖ ≤ 2 exp (2π)`
about the pole, where the signed longitudinal coordinate `-s` of the end is at most `1`. -/
theorem negativePlanePerturbation_eq_zero_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 2 * Real.exp (2 * π))
    (x : M) : negativePlanePerturbation H w x = 0 := by
  rw [negativePlanePerturbation_def, smoothTransition_neg_endCoord_inf_eq_zero_of_norm_le hw,
    zero_mul, zero_smul]

/-- Near a point of the open pole disc `‖w‖ < 2 exp (2π)`, the negative plane perturbation
vanishes. -/
theorem eventually_negativePlanePerturbation_eq_zero {w : ℂ}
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
theorem eventually_positivePlanePerturbation_eq_zero {w : ℂ}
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
whole plane. The vector-space case is `contDiff_negativePlanePerturbation_apply`. -/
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

/-- For a period-one Hamiltonian of class `C^n`, the components of the negative plane perturbation
in real coordinates are `C^n` jointly in the domain point and the target point, on the whole
plane. -/
theorem contDiff_negativePlanePerturbation_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {H : ℝ → V → ℝ} {n : ℕ∞} (hH : Periodic H 1)
    (hHs : ContDiff ℝ n (uncurry H)) (v : ℂ) :
    ContDiff ℝ n
      (uncurry fun z x ↦ negativePlanePerturbation H (Complex.equivRealProdCLM.symm z) x v) :=
  (contMDiff_prod_modelWithCornersSelf_iff.1 (contMDiff_negativePlanePerturbation_apply hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) v)).contDiff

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
  · -- On the other ends the datum is that of the receiving pair of pants.
    rw [update_of_ne hrq]
    exact plumbedPerturbation_eq_smul_endAngularForm_of_ne hq (by linarith) hrq (by linarith) x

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

/-- **The capping family of the input `1` is smooth on the capped plane.** For period-one
Hamiltonians `Hb` of class `C^n` on `ℝ × M` and neck length `L > 4`, every component of the datum
obtained by plumbing the negative plane with Hamiltonian `Hb 1` into the input end `1` is `C^n`
jointly in the domain point in real coordinates and the target point, at every point of the capped
plane `ℂ ∖ {0}`. -/
theorem contMDiffAt_plumbedPerturbation_single_inf_one_apply {n : ℕ∞}
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Hb r))) (hL : 4 < L)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 0) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry fun z x ↦
      plumbedPerturbation (Pi.single inf (Hb one)) Hb one L (Complex.equivRealProdCLM.symm z) x v)
      (z, x) := by
  have hφ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, ℂ).prod I) n
      fun p : (ℝ × ℝ) × M ↦ (Complex.equivRealProdCLM.symm p.1, p.2) :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ((contMDiffAt_plumbedPerturbation_single_inf (by decide) hHb hHbs hL
    (eq_endCenter_one_or_of_ne_zero hz) x).comp (z, x) hφ.contMDiffAt).clm_apply
      contMDiffAt_const

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Hb : Puncture → ℝ → V → ℝ}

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
      (L, y, x) contMDiff_prodMap_id_prodMap_equivRealProdCLM_symm.contMDiffAt).contDiffAt.clm_apply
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
