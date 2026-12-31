/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Hamiltonian perturbation data on the planes of the PSS maps

The Piunikhin–Salamon–Schwarz (PSS) maps between Morse and Hamiltonian Floer theory count
solutions of the perturbed Cauchy–Riemann equation `(du - X_K)^{0,1} = 0` on the complex plane
`ℂ`, with a Morse incidence condition at the pole `0` and a Floer cylindrical end at `∞`. There are
two planes (`TauCeti.Floer.PSSPlane`):

* the *positive* plane, whose end at `∞` is a positive (input) end, with end coordinates
  `w = exp (2π (s + i t))`, so that `s → +∞` at `∞`;
* the *negative* plane, whose end at `∞` is a negative (output) end, with end coordinates
  `w = exp (-2π (s + i t))`, so that `s → -∞` at `∞`.

Writing `ε = ±1` for the sign of the end, the end lift is `φ(z) = exp (2π ε z)`
(`TauCeti.Floer.PSSPlane.cylindricalEndLift`), which is holomorphic and preserves the orientation
`ds ∧ dt`.
It is inverted on `ℂ ∖ {0}` by the end coordinate `ζ(w) = ε log w / (2π)`
(`TauCeti.Floer.PSSPlane.endCoord`), up to an integer shift of the angular coordinate `t`. The
signed longitudinal coordinate is `ε s = log ‖w‖ / (2π)` for both planes
(`TauCeti.Floer.PSSPlane.endSign_mul_re_endCoord`), and the angular one-form `dt` is
`v ↦ Im (v / (2π ε w))` (`TauCeti.Floer.PSSPlane.endAngularForm`). The angular coordinate and the
angular form are those of the end at `0` of the thrice-punctured sphere, up to the sign `-ε`
(`TauCeti.Floer.PSSPlane.im_endCoord_eq_neg_endSign_mul` and
`TauCeti.Floer.PSSPlane.endAngularForm_eq_neg_endSign_smul`).

Given a period-one Hamiltonian `H`, the perturbation `TauCeti.Floer.PSSPlane.perturbation` is
`β(ε s - 1) H(t) dt` in end coordinates, for the smooth transition `β` from `0` on `(-∞, 0]` to
`1` on `[1, ∞)`. The results are:

* `TauCeti.Floer.PSSPlane.perturbation_eq_zero_of_norm_le`: the perturbation vanishes on the
  closed pole disc `‖w‖ ≤ exp (2π)`, where the Morse incidence condition is imposed, and so do its
  components on a set of real coordinates inside that disc
  (`TauCeti.Floer.PSSPlane.perturbation_eq_zero_of_forall_norm_le`);
* `TauCeti.Floer.PSSPlane.contMDiff_perturbation`: it is smooth on the whole of `ℂ × M`,
  including across the pole, and its components in the real coordinates `ℝ × ℝ ≃ ℂ` are `C^n`
  for a `C^n` Hamiltonian (`TauCeti.Floer.PSSPlane.contDiff_uncurry_perturbation`, and
  `TauCeti.Floer.PSSPlane.contMDiff_uncurry_perturbation` for a manifold target), jointly in a
  parameter for a family of Hamiltonians
  (`TauCeti.Floer.PSSPlane.contDiff_uncurry_perturbation_family`);
* `TauCeti.Floer.PSSPlane.perturbation_cylindricalEndLift`: its pullback along the end lift is the
  continuation datum `β(ε s - 1) H(t) dt` at every point of the cylinder;
* `TauCeti.Floer.PSSPlane.perturbation_cylindricalEndLift_of_two_le` and
  `TauCeti.Floer.PSSPlane.perturbation_eq_smul_endAngularForm`: on the part `ε s ≥ 2` of the end
  it is `H(t) dt`, so it agrees there with the Floer datum of the end, and with every other
  perturbation which is `H(t) dt` there
  (`TauCeti.Floer.PSSPlane.eq_perturbation_of_forall_eq_smul_endAngularForm`, and
  `TauCeti.Floer.PSSPlane.eq_perturbation_of_exp_le_norm` in terms of `‖w‖`);
* `TauCeti.Floer.PSSPlane.endComponent_one` and `TauCeti.Floer.PSSPlane.endComponent_I`: its
  components in end coordinates are `K_s = 0` and `K_t = β(ε s - 1) H(t)`.
* `TauCeti.Floer.PSSPlane.perturbation_negative`: the perturbation of the negative plane given
  by `H` is that of the positive plane given by the reversed Hamiltonian `-H(-t)`; correspondingly
  the end lift of the negative plane is that of the positive plane composed with `z ↦ -z`
  (`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative`), so the loops of the negative plane are
  those of the positive plane traversed backwards
  (`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative_endSign_mul`), and its angular coordinate
  is the negative of that of the positive plane (`TauCeti.Floer.PSSPlane.im_endCoord_negative`),
  and so is its angular form (`TauCeti.Floer.PSSPlane.endAngularForm_negative`). So every
  perturbation which is `H(t) dt` on the end of the negative plane is `-H(-t) dt` on that of the
  positive plane (`TauCeti.Floer.PSSPlane.eq_smul_endAngularForm_positive_of_negative`).
  The end lift of the negative plane is also the end lift `z ↦ 2 exp (-2πz)` of the output end at
  `∞` of the thrice-punctured sphere, shifted by `log 2 / (2π)`
  (`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative_eq_inf_add`). The inversion `w ↦ 2 / w`
  carries the end lift of the positive plane onto that output end lift
  (`TauCeti.Floer.PSSPlane.coordInv_inf_cylindricalEndLift_positive`).

The angular coordinate is defined only modulo `1`, which is why `H` is required to have period
one. Smoothness across the ray where it jumps reuses the corresponding statement for the end at
`0` of the thrice-punctured sphere, whose angular coordinate is that of the plane up to sign
(`TauCeti.Floer.PSSPlane.im_endCoord_eq_neg_endSign_mul`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 12, on
  Floer homology and the PSS isomorphism.
-/

public noncomputable section

open Set Real Manifold Topology

namespace TauCeti.Floer

/-- The two planes of the Piunikhin–Salamon–Schwarz maps: each is `ℂ`, with its Morse pole at
`0` and a Floer cylindrical end at `∞`, which is a positive (input) end on the positive plane and
a negative (output) end on the negative plane. -/
inductive PSSPlane
  /-- The plane whose Floer end at `∞` is a positive (input) end. -/
  | positive
  /-- The plane whose Floer end at `∞` is a negative (output) end. -/
  | negative
  deriving DecidableEq

namespace PSSPlane

/-! ### End coordinates -/

/-- The sign of the end at `∞`: `1` on the positive plane, parameterized near `∞` by `s > 0`,
and `-1` on the negative plane, parameterized near `∞` by `s < 0`. -/
def endSign : PSSPlane → ℝ
  | positive => 1
  | negative => -1

@[simp] theorem endSign_positive : positive.endSign = 1 := (rfl)

@[simp] theorem endSign_negative : negative.endSign = -1 := (rfl)

@[simp] theorem endSign_mul_endSign (p : PSSPlane) : p.endSign * p.endSign = 1 := by
  cases p <;> norm_num

@[simp] theorem abs_endSign (p : PSSPlane) : |p.endSign| = 1 := by
  cases p <;> norm_num

theorem endSign_ne_zero (p : PSSPlane) : p.endSign ≠ 0 := by
  cases p <;> norm_num

/-- The end lift `z ↦ exp (2π ε z)`, from the cylinder coordinates `z = s + i t` of the end to the
plane. -/
def cylindricalEndLift (p : PSSPlane) (z : ℂ) : ℂ :=
  Complex.exp ((2 * π * p.endSign : ℝ) * z)

theorem cylindricalEndLift_def (p : PSSPlane) (z : ℂ) :
    p.cylindricalEndLift z = Complex.exp ((2 * π * p.endSign : ℝ) * z) :=
  (rfl)

/-- The end lift never takes the value `0`, the pole of the plane. -/
theorem cylindricalEndLift_ne_zero (p : PSSPlane) (z : ℂ) : p.cylindricalEndLift z ≠ 0 :=
  Complex.exp_ne_zero _

/-- The end lift is holomorphic, with derivative `2π ε exp (2π ε z)`. -/
theorem hasDerivAt_cylindricalEndLift (p : PSSPlane) (z : ℂ) :
    HasDerivAt p.cylindricalEndLift ((2 * π * p.endSign : ℝ) * p.cylindricalEndLift z) z := by
  have h := ((hasDerivAt_id z).const_mul ((2 * π * p.endSign : ℝ) : ℂ)).cexp
  simp only [id_eq, mul_one] at h
  rw [cylindricalEndLift_def, mul_comm]
  exact h

theorem deriv_cylindricalEndLift (p : PSSPlane) (z : ℂ) :
    deriv p.cylindricalEndLift z = (2 * π * p.endSign : ℝ) * p.cylindricalEndLift z :=
  (p.hasDerivAt_cylindricalEndLift z).deriv

theorem contDiff_cylindricalEndLift (p : PSSPlane) {n : WithTop ℕ∞} :
    ContDiff ℂ n p.cylindricalEndLift := by
  unfold cylindricalEndLift
  fun_prop

/-- The end lift is periodic with period one in the angular coordinate. -/
theorem periodic_cylindricalEndLift (p : PSSPlane) (s : ℝ) :
    Function.Periodic (fun t : ℝ ↦ p.cylindricalEndLift (s + t * Complex.I)) 1 := by
  intro t
  have h : ((2 * π * p.endSign : ℝ) : ℂ) * ((s : ℂ) + (t + 1 : ℝ) * Complex.I) =
      ((2 * π * p.endSign : ℝ) : ℂ) * ((s : ℂ) + t * Complex.I) +
        (p.endSign : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  simp only [cylindricalEndLift_def, h, Complex.exp_add]
  cases p <;> simp [Complex.exp_neg]

/-- The two end lifts are related by the reflection `z ↦ -z` of the cylinder: the negative plane
reads its end through the coordinates `(-s, -t)` of the positive plane. -/
theorem cylindricalEndLift_negative (z : ℂ) :
    negative.cylindricalEndLift z = positive.cylindricalEndLift (-z) := by
  simp only [cylindricalEndLift_def, endSign_negative, endSign_positive]
  congr 1
  push_cast
  ring

/-- The loops of the negative plane along its end are those of the positive plane traversed
backwards: the point at angle `t` on the circle `s = -R` of the negative plane is the point at
angle `-t` on the circle `s = R` of the positive plane. -/
theorem cylindricalEndLift_negative_endSign_mul (R t : ℝ) :
    negative.cylindricalEndLift (↑(negative.endSign * R) + ↑t * Complex.I) =
      positive.cylindricalEndLift (↑(positive.endSign * R) + ↑(-t) * Complex.I) := by
  rw [cylindricalEndLift_negative]
  congr 1
  simp only [endSign_negative, endSign_positive]
  push_cast
  ring

/-- **The end of the negative plane is the output end of the pair of pants, shifted.** The end
lift `z ↦ exp (-2πz)` of the negative plane is the end lift `z ↦ 2 exp (-2πz)` of the output end
at `∞` of the pair of pants shifted by `log 2 / (2π)`. -/
theorem cylindricalEndLift_negative_eq_inf_add (z : ℂ) :
    negative.cylindricalEndLift z =
      ThricePuncturedSphere.Puncture.inf.cylindricalEndLift (z + (Real.log 2 / (2 * π) : ℝ)) := by
  have h2 : Complex.exp (-((Real.log 2 : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
    push_cast
    ring
  have he : -(2 * (π : ℂ)) * (z + ((Real.log 2 / (2 * π) : ℝ) : ℂ)) =
      ((2 * π * negative.endSign : ℝ) : ℂ) * z + -((Real.log 2 : ℝ) : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast [endSign_negative]
    field_simp
    ring
  simp only [cylindricalEndLift_def, ThricePuncturedSphere.Puncture.cylindricalEndLift_inf]
  rw [he, Complex.exp_add, h2]
  ring

/-- **The end of the positive plane is the output end of the pair of pants, inverted.** The
inversion `w ↦ 2 / w` carries the end lift `z ↦ exp (2πz)` of the positive plane onto the end lift
`z ↦ 2 exp (-2πz)` of the output end at `∞` of the pair of pants. -/
theorem coordInv_inf_cylindricalEndLift_positive (z : ℂ) :
    ThricePuncturedSphere.Puncture.inf.coordInv (positive.cylindricalEndLift z) =
      ThricePuncturedSphere.Puncture.inf.cylindricalEndLift z := by
  rw [ThricePuncturedSphere.Puncture.cylindricalEndLift_inf_eq, cylindricalEndLift_def,
    endSign_positive]
  push_cast
  ring_nf

/-- The end lift sends the circle `s = ε R` of the end to the circle of radius `exp (2πR)`,
run through with angle `2π ε t`. -/
theorem cylindricalEndLift_eq_circleMap (p : PSSPlane) (R t : ℝ) :
    p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I) =
      circleMap 0 (Real.exp (2 * π * R)) (p.endSign * (2 * π * t)) := by
  rw [cylindricalEndLift_def, circleMap, zero_add, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  cases p <;> push_cast [endSign_positive, endSign_negative] <;> ring

/-- The end coordinate `ζ(w) = ε log w / (2π)`. It inverts the end lift on `ℂ ∖ {0}`
(`cylindricalEndLift_endCoord`); its real part is the longitudinal coordinate `s` and its imaginary
part an angular coordinate `t`, determined by the point only modulo `1`. -/
def endCoord (p : PSSPlane) (w : ℂ) : ℂ :=
  (p.endSign / (2 * π) : ℝ) * Complex.log w

theorem endCoord_def (p : PSSPlane) (w : ℂ) :
    p.endCoord w = (p.endSign / (2 * π) : ℝ) * Complex.log w :=
  (rfl)

/-- The longitudinal coordinate of a point of the plane. -/
theorem re_endCoord (p : PSSPlane) (w : ℂ) :
    (p.endCoord w).re = p.endSign / (2 * π) * Real.log ‖w‖ := by
  rw [endCoord_def, Complex.re_ofReal_mul, Complex.log_re]

/-- The angular coordinate of a point of the plane. -/
theorem im_endCoord (p : PSSPlane) (w : ℂ) :
    (p.endCoord w).im = p.endSign / (2 * π) * Complex.arg w := by
  rw [endCoord_def, Complex.im_ofReal_mul, Complex.log_im]

/-- **The signed longitudinal coordinate is radial.** On both planes `ε s = log ‖w‖ / (2π)`. -/
@[simp]
theorem endSign_mul_re_endCoord (p : PSSPlane) (w : ℂ) :
    p.endSign * (p.endCoord w).re = Real.log ‖w‖ / (2 * π) := by
  rw [re_endCoord, ← mul_assoc, mul_div_assoc', endSign_mul_endSign, one_div_mul_eq_div]

/-- The longitudinal coordinate of a point of the positive plane is `log ‖w‖ / 2π`. -/
theorem re_endCoord_positive (w : ℂ) : (positive.endCoord w).re = Real.log ‖w‖ / (2 * π) := by
  rw [re_endCoord, endSign_positive]
  ring

/-- A point with `‖w‖ ≤ exp (2π c)`, for `c ≥ 0`, has longitudinal coordinate at most `c` on the
positive plane. -/
theorem re_endCoord_positive_le_of_norm_le {c : ℝ} (hc : 0 ≤ c) {w : ℂ}
    (h : ‖w‖ ≤ Real.exp (2 * π * c)) : (positive.endCoord w).re ≤ c := by
  rw [re_endCoord_positive, div_le_iff₀ Real.two_pi_pos]
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp h0, mul_comm c]
    exact h

/-- A point with `‖w‖ < exp (2π c)`, for `c > 0`, has longitudinal coordinate less than `c` on the
positive plane. -/
theorem re_endCoord_positive_lt_of_norm_lt {c : ℝ} (hc : 0 < c) {w : ℂ}
    (h : ‖w‖ < Real.exp (2 * π * c)) : (positive.endCoord w).re < c := by
  rw [re_endCoord_positive, div_lt_iff₀ Real.two_pi_pos]
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    positivity
  · rw [Real.log_lt_iff_lt_exp h0, mul_comm c]
    exact h

/-- A point with `exp (2π c) ≤ ‖w‖` has longitudinal coordinate at least `c` on the positive
plane. -/
theorem le_re_endCoord_positive_of_le_norm {c : ℝ} {w : ℂ} (h : Real.exp (2 * π * c) ≤ ‖w‖) :
    c ≤ (positive.endCoord w).re := by
  rw [re_endCoord_positive, le_div_iff₀ Real.two_pi_pos,
    Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h), mul_comm c]
  exact h

/-- On both planes, a point with `exp (2π c) < ‖w‖` lies on the part `ε s > c` of the end. -/
theorem lt_endSign_mul_re_endCoord_of_exp_lt_norm (p : PSSPlane) {c : ℝ} {w : ℂ}
    (h : Real.exp (2 * π * c) < ‖w‖) : c < p.endSign * (p.endCoord w).re := by
  rw [endSign_mul_re_endCoord, lt_div_iff₀ Real.two_pi_pos,
    Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h), mul_comm c]
  exact h

/-- **The signed angular coordinate is the argument.** On both planes `ε t = arg w / (2π)`. -/
@[simp]
theorem endSign_mul_im_endCoord (p : PSSPlane) (w : ℂ) :
    p.endSign * (p.endCoord w).im = Complex.arg w / (2 * π) := by
  rw [im_endCoord, ← mul_assoc, mul_div_assoc', endSign_mul_endSign, one_div_mul_eq_div]

/-- The pole `0` has longitudinal coordinate `0`, the junk value of the logarithm of `0`. -/
@[simp]
theorem endCoord_zero (p : PSSPlane) : p.endCoord 0 = 0 := by
  simp [endCoord_def]

/-- The end coordinate is a right inverse of the end lift away from the pole. -/
theorem cylindricalEndLift_endCoord (p : PSSPlane) {w : ℂ} (hw : w ≠ 0) :
    p.cylindricalEndLift (p.endCoord w) = w := by
  rw [cylindricalEndLift_def, endCoord_def, ← mul_assoc, ← Complex.ofReal_mul,
    show 2 * π * p.endSign * (p.endSign / (2 * π)) = p.endSign * p.endSign by field_simp,
    endSign_mul_endSign, Complex.ofReal_one, one_mul, Complex.exp_log hw]

/-- The end coordinate recovers a cylinder point from its image under the end lift, up to an
integer shift of the angular coordinate. -/
theorem exists_endCoord_cylindricalEndLift (p : PSSPlane) (z : ℂ) :
    ∃ k : ℤ, p.endCoord (p.cylindricalEndLift z) = z + k * Complex.I := by
  obtain ⟨n, hn⟩ := Complex.log_exp_exists ((2 * π * p.endSign : ℝ) * z)
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [endCoord_def, cylindricalEndLift_def, hn]
  cases p
  · refine ⟨n, ?_⟩
    simp only [endSign_positive]
    push_cast
    field_simp
  · refine ⟨-n, ?_⟩
    simp only [endSign_negative]
    push_cast
    field_simp
    ring

/-- The end lift is injective on every band `t₀ ≤ t < t₀ + 1` of angular width one: two points
with the same image differ by an integer multiple of `i`. -/
theorem injOn_cylindricalEndLift (p : PSSPlane) (t₀ : ℝ) :
    InjOn p.cylindricalEndLift {z | z.im ∈ Ico t₀ (t₀ + 1)} :=
  TauCeti.Complex.injOn_of_exists_eq_add_intCast_mul_I
    (fun z _ ↦ p.exists_endCoord_cylindricalEndLift z) fun _ ha _ hb ↦ by
      simp only [mem_ofPred_eq, mem_Ico] at ha hb
      exact ⟨by linarith, by linarith⟩

/-- The longitudinal coordinate of the image of a cylinder point is its real part. -/
@[simp]
theorem re_endCoord_cylindricalEndLift (p : PSSPlane) (z : ℂ) :
    (p.endCoord (p.cylindricalEndLift z)).re = z.re := by
  obtain ⟨k, hk⟩ := p.exists_endCoord_cylindricalEndLift z
  simp [hk]

/-- A family of period one in the angular coordinate takes the same value at the angular
coordinate of the image of a cylinder point under the end lift as at the angular coordinate of the
point itself. -/
theorem apply_im_endCoord_cylindricalEndLift {α : Type*} {f : ℝ → α} (hf : Function.Periodic f 1)
    (p : PSSPlane) (z : ℂ) : f (p.endCoord (p.cylindricalEndLift z)).im = f z.im := by
  obtain ⟨k, hk⟩ := p.exists_endCoord_cylindricalEndLift z
  rw [hk]
  simpa using hf.int_mul k z.im

/-- The norm of the image of a cylinder point is `exp (2π ε s)`. -/
theorem norm_cylindricalEndLift (p : PSSPlane) (z : ℂ) :
    ‖p.cylindricalEndLift z‖ = Real.exp (2 * π * (p.endSign * z.re)) := by
  rw [cylindricalEndLift_def, Complex.norm_exp, Complex.re_ofReal_mul, mul_assoc]

/-- The longitudinal coordinate is smooth away from the pole. -/
theorem contDiffAt_re_endCoord (p : PSSPlane) {w : ℂ} (hw : w ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun w ↦ (p.endCoord w).re) w := by
  simp_rw [re_endCoord]
  have hid : ContDiffAt ℝ n (fun w : ℂ ↦ w) w := contDiffAt_id
  exact contDiffAt_const.mul ((hid.norm ℝ hw).log (norm_ne_zero_iff.2 hw))

/-- The angular coordinate of the plane is that of the end at `0` of the thrice-punctured sphere,
up to the sign `-ε`. -/
theorem im_endCoord_eq_neg_endSign_mul (p : PSSPlane) (w : ℂ) :
    (p.endCoord w).im =
      -p.endSign * (ThricePuncturedSphere.Puncture.zero.endCoord w).im := by
  simp [im_endCoord, ThricePuncturedSphere.Puncture.im_endCoord, ← Complex.ofReal_ofNat,
    Complex.arg_mul_ofReal]
  ring

/-- The angular coordinate of the negative plane is the negative of that of the positive plane. -/
theorem im_endCoord_negative (w : ℂ) :
    (negative.endCoord w).im = -(positive.endCoord w).im := by
  simp only [im_endCoord, endSign_negative, endSign_positive]
  ring

section Periodic

variable {E G M E' G' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {I' : ModelWithCorners ℝ E' G'} [TopologicalSpace F] [ChartedSpace G' F]

/-- A smooth family `f t x` of period one in `t`, evaluated at the angular coordinate of the
plane, is smooth away from the pole, jointly with the parameter `x` in a manifold. The angular
coordinate itself jumps by `1` across a ray; periodicity removes the jump. -/
theorem contMDiffAt_comp_im_endCoord (p : PSSPlane) {n : WithTop ℕ∞} {f : ℝ → M → F}
    (hf : Function.Periodic f 1)
    (hfs : ContMDiff (𝓘(ℝ, ℝ).prod I) I' n (Function.uncurry f)) {w : ℂ} (hw : w ≠ 0)
    (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) I' n (fun q : ℂ × M ↦ f (p.endCoord q.1).im q.2)
      (w, x) := by
  -- Reflecting the angular coordinate by `-ε` preserves periodicity and smoothness.
  set g : ℝ → M → F := fun τ y ↦ f (-p.endSign * τ) y
  have hg : Function.Periodic g 1 := fun τ ↦ by
    funext y
    cases p
    · simp only [g, endSign_positive]
      rw [show -1 * (τ + 1) = -1 * τ - 1 by ring, hf.sub_eq]
    · simp only [g, endSign_negative]
      rw [show -(-1 : ℝ) * (τ + 1) = -(-1) * τ + 1 by ring, hf]
  have hgs : ContMDiff (𝓘(ℝ, ℝ).prod I) I' n (Function.uncurry g) := by
    have hlin : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) n
        (fun q : ℝ × M ↦ (-p.endSign * q.1, q.2)) :=
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hfs.comp hlin
  have h := ThricePuncturedSphere.Puncture.zero.contMDiffAt_comp_im_endCoord hg hgs
    (by simpa using hw) x
  refine h.congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  simp only [g, im_endCoord_eq_neg_endSign_mul]

end Periodic

/-- The angular one-form `dt` of the end, as a covector at `w`: `v ↦ Im (v / (2π ε w))`, the
imaginary part of the differential of the end coordinate. -/
def endAngularForm (p : PSSPlane) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (((2 * π * p.endSign : ℝ) : ℂ) * w)⁻¹

theorem endAngularForm_apply (p : PSSPlane) (w v : ℂ) :
    p.endAngularForm w v = ((((2 * π * p.endSign : ℝ) : ℂ) * w)⁻¹ * v).im :=
  (rfl)

/-- The angular form pulls back to `dt` along the end lift: it sends the image `φ'(z) v` of a
tangent vector `v` of the cylinder to `Im v`. -/
@[simp]
theorem endAngularForm_cylindricalEndLift (p : PSSPlane) (z v : ℂ) :
    p.endAngularForm (p.cylindricalEndLift z) (deriv p.cylindricalEndLift z * v) = v.im := by
  have hc : ((2 * π * p.endSign : ℝ) : ℂ) * p.cylindricalEndLift z ≠ 0 :=
    mul_ne_zero (by simp [Real.pi_ne_zero, p.endSign_ne_zero]) (p.cylindricalEndLift_ne_zero z)
  rw [endAngularForm_apply, deriv_cylindricalEndLift, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The angular form of the plane is that of the end at `0` of the thrice-punctured sphere, up to
the sign `-ε`. -/
theorem endAngularForm_eq_neg_endSign_smul (p : PSSPlane) (w : ℂ) :
    p.endAngularForm w =
      (-p.endSign) • ThricePuncturedSphere.Puncture.zero.endAngularForm w := by
  ext v
  cases p <;> simp [endAngularForm_apply, mul_comm]

/-- The angular form of the negative plane is the negative of that of the positive plane. -/
theorem endAngularForm_negative (w : ℂ) :
    negative.endAngularForm w = -positive.endAngularForm w := by
  ext v
  simp [endAngularForm_apply]

/-- The angular form is smooth away from the pole. -/
theorem contDiffAt_endAngularForm (p : PSSPlane) {w : ℂ} (hw : w ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n p.endAngularForm w := by
  have h := (ThricePuncturedSphere.Puncture.zero.contDiffAt_endAngularForm (n := n)
    (by simpa using hw)).const_smul (-p.endSign)
  exact h.congr_of_eventuallyEq (.of_forall p.endAngularForm_eq_neg_endSign_smul)

/-! ### The perturbation -/

variable {M : Type*}

/-- The Hamiltonian perturbation one-form on a PSS plane given by a period-one Hamiltonian `H`.
At `w ∈ ℂ` and `x ∈ M` it is the covector `β(ε s(w) - 1) H(t(w), x) dt`, where `(s, t)` are the
end coordinates of the plane, `ε` is the sign of its end and `β` is the smooth transition from
`0` on `(-∞, 0]` to `1` on `[1, ∞)`. -/
def perturbation (p : PSSPlane) (H : ℝ → M → ℝ) (w : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (smoothTransition (p.endSign * (p.endCoord w).re - 1) * H (p.endCoord w).im x) •
    p.endAngularForm w

theorem perturbation_def (p : PSSPlane) (H : ℝ → M → ℝ) (w : ℂ) (x : M) :
    p.perturbation H w x =
      (smoothTransition (p.endSign * (p.endCoord w).re - 1) * H (p.endCoord w).im x) •
        p.endAngularForm w :=
  (rfl)

/-- **The perturbation read through a map.** Where `H t` agrees near `y` with `H' t ∘ φ` for every
`t`, the perturbation of a PSS plane given by `H`, evaluated on a tangent vector `v` of the domain,
agrees near `y` with the perturbation given by `H'` composed with `φ`. -/
theorem perturbation_eventuallyEq_comp [TopologicalSpace M] {V : Type*} (p : PSSPlane)
    {H : ℝ → M → ℝ} {H' : ℝ → V → ℝ} {φ : M → V} {y : M} (hHH' : ∀ t, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (w v : ℂ) :
    (fun x ↦ p.perturbation H w x v) =ᶠ[𝓝 y] (fun x ↦ p.perturbation H' w x v) ∘ φ :=
  (hHH' (p.endCoord w).im).mono fun x hx ↦ by
    simp only [Function.comp_apply, perturbation_def] at hx ⊢
    rw [hx]

/-- **The negative plane is the positive plane for the reversed Hamiltonian.** The perturbation
of the negative plane given by `H` is the perturbation of the positive plane given by the
Hamiltonian `-H(-t)`: the two planes have the same signed longitudinal coordinate, while their
angular coordinates, and their angular forms, differ by sign. -/
theorem perturbation_negative (H : ℝ → M → ℝ) :
    negative.perturbation H = positive.perturbation (fun t x ↦ -H (-t) x) := by
  funext w x
  have hre : negative.endSign * (negative.endCoord w).re =
      positive.endSign * (positive.endCoord w).re := by
    rw [endSign_mul_re_endCoord, endSign_mul_re_endCoord]
  rw [perturbation_def, perturbation_def, hre, im_endCoord_negative, endAngularForm_negative,
    smul_neg, ← neg_smul]
  congr 1
  ring

/-- **Perturbations on the end of the negative plane, read on the positive plane.** A perturbation
which is `H(t) dt` on the end of the negative plane is `-H(-t) dt` on the end of the positive
plane. -/
theorem eq_smul_endAngularForm_positive_of_negative {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ}
    {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (w : ℂ) (x : M) (hw : w ≠ 0) (hT : T₀ ≤ (positive.endCoord w).re) :
    K w x = -H (-(positive.endCoord w).im) x • positive.endAngularForm w := by
  have hre : (negative.endCoord w).re = -(positive.endCoord w).re := by
    simp only [re_endCoord, endSign_negative, endSign_positive]
    ring
  rw [hKH w x hw (hre ▸ neg_le_neg hT), im_endCoord_negative, endAngularForm_negative, smul_neg]
  exact (neg_smul _ _).symm

/-- **Normalizing the Hamiltonian.** Adding a function `c` of time to the Hamiltonian adds the
perturbation of the target-independent Hamiltonian `c`. -/
theorem perturbation_add_const (p : PSSPlane) (H : ℝ → M → ℝ) (c : ℝ → ℝ) (w : ℂ) (x : M) :
    p.perturbation (fun t y ↦ H t y + c t) w x =
      p.perturbation H w x + p.perturbation (fun t (_ : M) ↦ c t) w x := by
  simp only [perturbation_def, mul_add, add_smul]

/-- The perturbation of a target-independent Hamiltonian does not depend on the target point. -/
theorem perturbation_const_target (p : PSSPlane) (c : ℝ → ℝ) (w : ℂ) (x y : M) :
    p.perturbation (fun t (_ : M) ↦ c t) w x = p.perturbation (fun t (_ : M) ↦ c t) w y := by
  simp only [perturbation_def]

/-- **Every PSS plane is the positive plane for a reflected Hamiltonian.** The perturbation of a
PSS plane `p` with end sign `ε` given by `H` is the perturbation of the positive plane given by the
Hamiltonian `ε H(ε t)`: this is `H` for the positive plane, and `-H(-t)` for the negative plane
(`TauCeti.Floer.PSSPlane.perturbation_negative`). -/
theorem perturbation_eq_positive (p : PSSPlane) (H : ℝ → M → ℝ) :
    p.perturbation H = positive.perturbation (fun t x ↦ p.endSign * H (p.endSign * t) x) := by
  cases p
  · simp only [endSign_positive, one_mul]
  · simp only [endSign_negative, neg_one_mul, perturbation_negative]

/-- The reflected Hamiltonian `ε H(ε t)` of a plane with end sign `ε`, for which the perturbation
of the plane is that of the positive plane (`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), is
of period one when `H` is. -/
theorem periodic_endSign_mul (p : PSSPlane) {H : ℝ → M → ℝ} (hH : Function.Periodic H 1) :
    Function.Periodic (fun t x ↦ p.endSign * H (p.endSign * t) x) 1 := by
  intro t
  funext x
  cases p
  · simp only [endSign_positive, one_mul, hH t]
  · simp only [endSign_negative, neg_one_mul, neg_add, ← sub_eq_add_neg, hH.sub_eq]

variable {p : PSSPlane} {H : ℝ → M → ℝ}

/-- **The perturbation vanishes on the pole disc.** On the closed disc `‖w‖ ≤ exp (2π)` about the
pole, where `ε s ≤ 1`, the perturbation is zero. -/
theorem perturbation_eq_zero_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ Real.exp (2 * π)) (x : M) :
    p.perturbation H w x = 0 := by
  have hlog : Real.log ‖w‖ ≤ 2 * π := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      positivity
    · simpa using Real.log_le_log h hw
  have hs : p.endSign * (p.endCoord w).re - 1 ≤ 0 := by
    rw [endSign_mul_re_endCoord, sub_nonpos, div_le_one (by positivity)]
    exact hlog
  rw [perturbation_def, smoothTransition.zero_of_nonpos hs, zero_mul, zero_smul]

/-- Near every point of the open pole disc `‖w‖ < exp (2π)`, the perturbation vanishes
identically. -/
theorem eventually_perturbation_eq_zero {w : ℂ} (hw : ‖w‖ < Real.exp (2 * π)) :
    ∀ᶠ w' in 𝓝 w, ∀ x : M, p.perturbation H w' x = 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with w' hw' x
  exact perturbation_eq_zero_of_norm_le (le_of_lt hw') x

/-- The components of the perturbation, in the real coordinates `ℝ × ℝ ≃ ℂ`, vanish at every
point of a set `U` of the closed pole disc `‖w‖ ≤ exp (2π)`. -/
theorem perturbation_eq_zero_of_forall_norm_le {U : Set (ℝ × ℝ)}
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π)) (v : ℂ) {z : ℝ × ℝ}
    (hz : z ∈ U) : (fun x : M ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x v) = 0 := by
  funext x
  simp [perturbation_eq_zero_of_norm_le (hcore z hz) x]

/-- **The perturbation on the end.** At every point of the cylinder, the pullback of the
perturbation along the end lift `φ` is the continuation datum `β(ε s - 1) H(t) dt`: it sends a
tangent vector `v` of the cylinder to `Im v · β(ε s - 1) H(t)`. -/
theorem perturbation_cylindricalEndLift (hH : Function.Periodic H 1) (z : ℂ) (x : M) (v : ℂ) :
    p.perturbation H (p.cylindricalEndLift z) x (deriv p.cylindricalEndLift z * v) =
      v.im * (smoothTransition (p.endSign * z.re - 1) * H z.im x) := by
  obtain ⟨k, hk⟩ := p.exists_endCoord_cylindricalEndLift z
  have hp : H (z.im + k) x = H z.im x := by simpa using congrFun (hH.int_mul k z.im) x
  rw [perturbation_def, smul_apply, endAngularForm_cylindricalEndLift,
    re_endCoord_cylindricalEndLift, hk]
  simp [hp, mul_comm]

/-- **The perturbation is `H(t) dt` far out on the end.** On the part `ε s ≥ 2` of the end, the
pullback of the perturbation along the end lift `φ` sends a tangent vector `v` of the cylinder to
`Im v · H(t)`: its `ds` component vanishes and its `dt` component is `H(t)`. -/
theorem perturbation_cylindricalEndLift_of_two_le (hH : Function.Periodic H 1) {z : ℂ}
    (hz : 2 ≤ p.endSign * z.re) (x : M) (v : ℂ) :
    p.perturbation H (p.cylindricalEndLift z) x (deriv p.cylindricalEndLift z * v) =
      v.im * H z.im x := by
  rw [perturbation_cylindricalEndLift hH, smoothTransition.one_of_one_le (by linarith), one_mul]

/-- **The perturbation is `H(t) dt` far out on the end.** At a point `w` of the part `ε s ≥ 2` of
the end, the perturbation is the angular form scaled by `H` at the angular coordinate of `w`. -/
theorem perturbation_eq_smul_endAngularForm {w : ℂ} (hw : 2 ≤ p.endSign * (p.endCoord w).re)
    (x : M) : p.perturbation H w x = H (p.endCoord w).im x • p.endAngularForm w := by
  rw [perturbation_def, smoothTransition.one_of_one_le (by linarith), one_mul]

/-- A perturbation which is `H(t) dt` beyond the height `T₀` of the end agrees, at the points of the
end of height at least `T₀` and `2`, with the perturbation of the PSS plane given by `H`. -/
theorem eq_perturbation_of_forall_eq_smul_endAngularForm {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) {w : ℂ}
    (hw : max T₀ 2 ≤ p.endSign * (p.endCoord w).re) : K w = p.perturbation H w := by
  have h0 : w ≠ 0 := by
    rintro rfl
    have h2 := (le_max_right T₀ 2).trans hw
    norm_num [endCoord_def] at h2
  exact funext fun x ↦ (hKH w x h0 ((le_max_left _ _).trans hw)).trans
    (perturbation_eq_smul_endAngularForm ((le_max_right _ _).trans hw) x).symm

/-- **The negative perturbation far out on the end, in the coordinates of the positive plane.** At a
point `w` with `2 ≤ s`, for the end coordinate `s + i t` of the positive plane, the perturbation of
the negative plane given by `H` is the angular form of the positive plane scaled by `-H(-t)`. This
is `TauCeti.Floer.PSSPlane.perturbation_negative` far out on the end. -/
theorem perturbation_negative_eq_smul_endAngularForm_positive {w : ℂ}
    (hw : 2 ≤ (positive.endCoord w).re) (x : M) :
    negative.perturbation H w x = -H (-(positive.endCoord w).im) x • positive.endAngularForm w := by
  rw [perturbation_negative]
  exact positive.perturbation_eq_smul_endAngularForm (by simpa using hw) x

/-- Outside the disc `‖w‖ < exp (2πR)`, `R ≥ max T₀ 2`, a perturbation that is `H(t) dt` beyond the
height `T₀` of the end is the perturbation of the PSS plane given by `H`. -/
theorem eq_perturbation_of_exp_le_norm {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) {R : ℝ} (hR : max T₀ 2 ≤ R) {w : ℂ}
    (hw : Real.exp (2 * π * R) ≤ ‖w‖) : K w = p.perturbation H w := by
  refine p.eq_perturbation_of_forall_eq_smul_endAngularForm hKH (hR.trans ?_)
  rwa [endSign_mul_re_endCoord, le_div_iff₀ Real.two_pi_pos,
    Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hw), mul_comm R]

/-- The perturbation is supported outside the closed pole disc: where it is nonzero,
`exp (2π) < ‖w‖`. -/
theorem exp_lt_norm_of_perturbation_ne_zero {w : ℂ} {x : M} (h : p.perturbation H w x ≠ 0) :
    Real.exp (2 * π) < ‖w‖ :=
  lt_of_not_ge fun hw ↦ h (perturbation_eq_zero_of_norm_le hw x)

/-- The component of the perturbation along the tangent vector `v` of the cylinder, in the end
coordinates `z = (s, t)`: the pullback of the perturbation along the end lift `φ`, evaluated at the
point `s + i t` on `v`. The components `K_s` and `K_t` of the pulled-back datum `K_s ds + K_t dt`
are those along `v = 1` and `v = i`. -/
def endComponent (p : PSSPlane) (H : ℝ → M → ℝ) (v : ℂ) (z : ℝ × ℝ) (x : M) : ℝ :=
  p.perturbation H (p.cylindricalEndLift ⟨z.1, z.2⟩) x (deriv p.cylindricalEndLift ⟨z.1, z.2⟩ * v)

theorem endComponent_def (p : PSSPlane) (H : ℝ → M → ℝ) (v : ℂ) (z : ℝ × ℝ) (x : M) :
    p.endComponent H v z x =
      p.perturbation H (p.cylindricalEndLift ⟨z.1, z.2⟩) x
        (deriv p.cylindricalEndLift ⟨z.1, z.2⟩ * v) :=
  (rfl)

/-- The component of the perturbation along `v` in end coordinates is `Im v · β(ε s - 1) H(t)`. -/
theorem endComponent_eq (hH : Function.Periodic H 1) (v : ℂ) :
    p.endComponent H v = fun z x ↦ v.im * (smoothTransition (p.endSign * z.1 - 1) * H z.2 x) := by
  funext z x
  exact perturbation_cylindricalEndLift hH _ x v

/-- The `ds` component of the perturbation in end coordinates vanishes. -/
@[simp]
theorem endComponent_one : p.endComponent H 1 = fun _ _ ↦ 0 := by
  funext z x
  rw [endComponent_def, perturbation_def, smul_apply, endAngularForm_cylindricalEndLift]
  simp

/-- The `dt` component of the perturbation in end coordinates is `β(ε s - 1) H(t)`. -/
theorem endComponent_I (hH : Function.Periodic H 1) :
    p.endComponent H Complex.I = fun z x ↦ smoothTransition (p.endSign * z.1 - 1) * H z.2 x := by
  simp [endComponent_eq hH]

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- **The perturbation is smooth.** For a Hamiltonian of period one which is `C^n` on `ℝ × M`, the
perturbation is `C^n` on the whole of `ℂ × M`, including across the pole, near which it
vanishes. -/
theorem contMDiff_perturbation {n : ℕ∞} (hH : Function.Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (Function.uncurry H)) :
    ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun q : ℂ × M ↦ p.perturbation H q.1 q.2) := by
  rintro ⟨w, x⟩
  by_cases hw : ‖w‖ < Real.exp (2 * π)
  · -- Near the pole the perturbation vanishes identically.
    refine (contMDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    have h := (eventually_perturbation_eq_zero (p := p) (H := H) (M := M) hw).prod_inl_nhds x
    filter_upwards [h] with q hq
    exact hq q.2
  · have hw₀ : w ≠ 0 := by
      rintro rfl
      exact hw (by simpa using Real.exp_pos _)
    have hβ : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℝ) n
        (fun q : ℂ × M ↦ smoothTransition (p.endSign * (p.endCoord q.1).re - 1)) (w, x) :=
      (smoothTransition.contDiff.contDiffAt.comp w
        ((contDiffAt_const.mul (p.contDiffAt_re_endCoord hw₀)).sub
          contDiffAt_const)).contMDiffAt.comp (w, x) contMDiffAt_fst
    have hf : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
        (fun q : ℂ × M ↦ p.endAngularForm q.1) (w, x) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := p.endAngularForm) _
        (p.contDiffAt_endAngularForm hw₀).contMDiffAt contMDiffAt_fst
    exact (hβ.smul (p.contMDiffAt_comp_im_endCoord hH hHs hw₀ x)).smul hf

/-- In the real coordinates `ℝ × ℝ ≃ ℂ` of the plane, the component of the perturbation of a PSS
plane along a tangent vector `v` is `C^n` jointly in the domain point and the target point, for a
period-one `C^n` Hamiltonian. -/
theorem contDiff_uncurry_perturbation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ∞} {H : ℝ → V → ℝ} (hH : Function.Periodic H 1)
    (hHs : ContDiff ℝ n (Function.uncurry H)) (v : ℂ) :
    ContDiff ℝ n
      (Function.uncurry fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x v) :=
  ((contMDiff_prod_modelWithCornersSelf_iff.1 (contMDiff_perturbation hH
      (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff))).contDiff.comp
    ((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd)).clm_apply
    contDiff_const

/-- **The perturbations of a family of Hamiltonians.** For period-one Hamiltonians `H_a` jointly
`C^n` in the parameter `a`, the time and the point, the component of the perturbation of a PSS
plane given by `H_a` along a tangent vector `v`, in the real coordinates `ℝ × ℝ ≃ ℂ` of the plane,
is `C^n` jointly in the parameter, the domain point and the target point. -/
theorem contDiff_uncurry_perturbation_family {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {H : P → ℝ → V → ℝ}
    (hH : ∀ a, Function.Periodic (H a) 1)
    (hHs : ContDiff ℝ n fun r : P × ℝ × V ↦ H r.1 r.2.1 r.2.2) (v : ℂ) :
    ContDiff ℝ n (Function.uncurry fun (q : P × (ℝ × ℝ)) x ↦
      p.perturbation (H q.1) (Complex.equivRealProdCLM.symm q.2) x v) := by
  -- The parameter is carried along as a coordinate of the target point.
  set G : ℝ → P × V → ℝ := fun t y ↦ H y.1 t y.2
  have hG : Function.Periodic G 1 := fun t ↦ funext fun y ↦ by simp only [G, hH y.1 t]
  have hGs : ContDiff ℝ n (Function.uncurry G) :=
    hHs.comp (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd))
  have hfun : (Function.uncurry fun (q : P × (ℝ × ℝ)) x ↦
      p.perturbation (H q.1) (Complex.equivRealProdCLM.symm q.2) x v) =
      (Function.uncurry fun z y ↦ p.perturbation G (Complex.equivRealProdCLM.symm z) y v) ∘
        fun r : (P × (ℝ × ℝ)) × V ↦ (r.1.2, (r.1.1, r.2)) := by
    funext ⟨⟨a, z⟩, x⟩
    simp only [Function.comp_apply, Function.uncurry_apply_pair, perturbation_def, G]
  rw [hfun]
  exact (contDiff_uncurry_perturbation hG hGs v).comp
    (contDiff_fst.snd.prodMk (contDiff_fst.fst.prodMk contDiff_snd))

/-- In the end coordinates of the plane, the component of the perturbation of a PSS plane along a
tangent vector `v` is `C^n` jointly in the domain point and the target point, for a period-one
`C^n` Hamiltonian. -/
theorem contDiff_uncurry_endComponent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : ℝ → V → ℝ} {n : ℕ∞} (hH : Function.Periodic H 1)
    (hHs : ContDiff ℝ n (Function.uncurry H)) (v : ℂ) :
    ContDiff ℝ n (Function.uncurry (p.endComponent H v)) := by
  rw [endComponent_eq hH]
  exact contDiff_const.mul ((smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).sub contDiff_const)).mul
    (hHs.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))

/-- In the real coordinates `ℝ × ℝ ≃ ℂ` of the plane, the component of the perturbation of a PSS
plane along a tangent vector `v` is `C^n` jointly in the domain point and the point of the
manifold, for a period-one `C^n` Hamiltonian. -/
theorem contMDiff_uncurry_perturbation {n : ℕ∞} (hH : Function.Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (Function.uncurry H)) (v : ℂ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (Function.uncurry fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x v) :=
  ((contMDiff_perturbation hH hHs).comp
    ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)).clm_apply contMDiff_const

/-- In the end coordinates of the plane, the component of the perturbation of a PSS plane along a
tangent vector `v` is `C^n` jointly in the domain point and the point of the manifold, for a
period-one `C^n` Hamiltonian. -/
theorem contMDiff_uncurry_endComponent {n : ℕ∞} (hH : Function.Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (Function.uncurry H)) (v : ℂ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (Function.uncurry (p.endComponent H v)) := by
  rw [endComponent_eq hH]
  have hβ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (fun q : (ℝ × ℝ) × M ↦ smoothTransition (p.endSign * q.1.1 - 1)) :=
    (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).contMDiff.comp contMDiff_fst
  have hHq : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (fun q : (ℝ × ℝ) × M ↦ H q.1.2 q.2) :=
    hHs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  -- Products of real-valued functions are scalar multiplications.
  exact (contMDiff_const (I' := 𝓘(ℝ)) (c := v.im)).smul (hβ.smul hHq)

/-- In the real coordinates `ℝ × ℝ ≃ ℂ` of the plane, the component of the perturbation of a PSS
plane along a tangent vector `v` is differentiable in the domain point, for a period-one `C¹`
Hamiltonian. -/
theorem differentiableAt_perturbation_domain (hH : Function.Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (Function.uncurry H)) (z : ℝ × ℝ)
    (x : M) (v : ℂ) :
    DifferentiableAt ℝ (fun z' ↦ p.perturbation H (Complex.equivRealProdCLM.symm z') x v) z :=
  (((contMDiff_uncurry_perturbation hH hHs v).comp
    (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable one_ne_zero) z

/-- The component of the perturbation of a PSS plane along a tangent vector `v` is differentiable
in the point of the manifold, for a period-one `C¹` Hamiltonian. -/
theorem mdifferentiableAt_perturbation_target (hH : Function.Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (Function.uncurry H)) (w : ℂ)
    (x : M) (v : ℂ) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ p.perturbation H w y v) x :=
  ((((contMDiff_perturbation hH hHs).comp (contMDiff_const.prodMk contMDiff_id)).clm_apply
    contMDiff_const) x).mdifferentiableAt one_ne_zero

/-- The component of the perturbation of a PSS plane along a tangent vector `v` is differentiable
in the target point of a normed space, for a period-one `C¹` Hamiltonian. -/
theorem differentiableAt_perturbation_target {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : ℝ → V → ℝ} (hH : Function.Periodic H 1) (hHs : ContDiff ℝ 1 (Function.uncurry H))
    (w : ℂ) (x : V) (v : ℂ) :
    DifferentiableAt ℝ (fun y ↦ p.perturbation H w y v) x := by
  have h := ((contDiff_uncurry_perturbation (p := p) hH hHs v).comp
    ((contDiff_const (c := Complex.equivRealProdCLM w)).prodMk contDiff_id)).differentiable
      one_ne_zero x
  simpa only [Function.comp_def, Function.uncurry_apply_pair,
    ContinuousLinearEquiv.symm_apply_apply, id_eq] using h

end PSSPlane

end TauCeti.Floer
