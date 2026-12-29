/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import TauCeti.Analysis.Complex.RealChart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Plumbing two thrice-punctured spheres along a neck

Composing two pair-of-pants operations glues the negative end at `∞` of one thrice-punctured
sphere `S' = ℂ ∖ {0, 1}` to a positive end `q ∈ {0, 1}` of another copy `S`. With neck length
`L > 0` and the asymptotic markers of the two ends matched, the gluing identifies the point with
end coordinate `z` on the end at `∞` of `S'`, for `-L < Re z < 0`, with the point with end
coordinate `z + L` on the end `q` of `S`, for `0 < Re (z + L) < L`.

Since every end lift is a scaled exponential about its center
(`TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift_eq`), this identification is the
restriction of the affine map `ψ_{q,L}(w) = c_q + b_q e^{-2πL} w / 2`
(`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap`), which carries the truncated
part `Re z > -L` of `S'`, in the end coordinate at `∞`, into the part `Re z > 0` of the end `q`
of `S` (`TauCeti.ThricePuncturedSphere.Puncture.re_endCoord_plumbingMap`). The glued surface is
therefore the four-punctured sphere `ℂ ∖ {0, 1, ψ_{q,L}(1)}`: the two inputs of `S'` sit at
`ψ_{q,L}(0) = c_q` and at `ψ_{q,L}(1)`, and the remaining punctures of `S` are unchanged. For
`q = 0` the new puncture is `e^{-2πL}/4`, for `q = 1` it is `1 - e^{-2πL}/4`; as `L → ∞` it
collides with `c_q`, and the four-punctured sphere breaks into the two pairs of pants.

Cutting both spheres along the circles at the middle of the neck, `Re z = L/2` on the end `q` of
`S` and `Re z = -L/2` on the end at `∞` of `S'`, and truncating their remaining ends at `±s = R`,
gives the compact truncation `Σ_R` of the four-punctured sphere
(`TauCeti.ThricePuncturedSphere.Puncture.plumbedTruncation`), the domain over which the energy of
maps on the plumbed sphere is computed.

## Main definitions

* `TauCeti.ThricePuncturedSphere.Puncture.plumbingFactor q L`: the factor `b_q e^{-2πL} / 2`.
* `TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`: the plumbing map
  `w ↦ c_q + b_q e^{-2πL} w / 2`.
* `TauCeti.ThricePuncturedSphere.Puncture.plumbedTruncation q L R`: the truncation `Σ_R` of the
  plumbed four-punctured sphere.
* `TauCeti.ThricePuncturedSphere.Puncture.plumbedCenters q r L`,
  `TauCeti.ThricePuncturedSphere.Puncture.plumbedScales q r L`: the centers `c_q`, `ψ_{q,L}(1)`,
  `c_r` and the scales `b_q e^{-2πL} / 2`, `-b_q e^{-2πL} / 2`, `2 b_r` of the three input ends of
  the plumbed four-punctured sphere, for the other input `r` of `S`.

## Main results

* `TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift_add_ofReal`: the gluing law: the end
  lift of `q` at `z + L` is the plumbing map applied to the end lift of `∞` at `z`.
* `TauCeti.ThricePuncturedSphere.Puncture.endCoord_plumbingMap`: in end coordinates the plumbing
  map is the translation `z ↦ z + L`, exactly, including the angular coordinate.
* `TauCeti.ThricePuncturedSphere.Puncture.lt_re_endCoord_plumbingMap_one`,
  `TauCeti.ThricePuncturedSphere.Puncture.ne_plumbingMap_one_of_re_endCoord_le`: the new puncture
  `ψ_{q,L}(1)` lies beyond the height `L` of the end `q`, so it is none of the points up to that
  height.
* `TauCeti.ThricePuncturedSphere.Puncture.endAngularForm_plumbingMap`: the plumbing map pulls the
  angular form `dt` of the end `q` back to the angular form of the end at `∞`.
* `TauCeti.ThricePuncturedSphere.Puncture.plumbingMap_image_union`: the image of the part
  `Re z > -L` of `S'` and the part `Re z < L` of `S` cover exactly the four-punctured sphere
  `ℂ ∖ {0, 1, ψ_{q,L}(1)}`; `TauCeti.ThricePuncturedSphere.Puncture.mapsTo_plumbingMap` is the
  inclusion of the first piece.
* `TauCeti.ThricePuncturedSphere.Puncture.plumbingMap_image_inter`: the two pieces overlap
  exactly in the image of the neck `-L < Re z < 0`.
* `TauCeti.ThricePuncturedSphere.Puncture.disjoint_truncation_image_plumbingMap`: for
  `R + R' < L` the truncation `S_R` of `S` and the image of the truncation `S_{R'}` of `S'` are
  disjoint.
* `TauCeti.ThricePuncturedSphere.Puncture.plumbedSphere_eq_union`: in real coordinates, the
  plumbed four-punctured sphere is the part `s_q ≤ L/2` of `S` together with the image under the
  plumbing map of the part `-s_∞ ≤ L/2` of `S'`;
  `TauCeti.ThricePuncturedSphere.Puncture.aedisjoint_inter_image_plumbingMap`: these two pieces meet
  only in the null circle `s_q = L/2`.
* `TauCeti.ThricePuncturedSphere.Puncture.disjoint_truncation_image_plumbingMap_closedBall`: for
  `R + ρ < L` the truncation `S_R` of `S` and the image of the disc `‖w‖ ≤ 2 exp (2πρ)` of the
  plane are disjoint.

* `TauCeti.ThricePuncturedSphere.Puncture.contDiff_plumbingMap`,
  `TauCeti.ThricePuncturedSphere.Puncture.contDiff_realChart_plumbingMap`: the plumbing map is
  smooth, also in the real coordinates.
* `TauCeti.ThricePuncturedSphere.Puncture.ofReal_re_plumbingFactor`,
  `TauCeti.ThricePuncturedSphere.Puncture.inv_re_plumbingFactor_smul_add`: the plumbing factor is
  real, so in real coordinates the plumbing map and its inverse are homotheties;
  `TauCeti.ThricePuncturedSphere.Puncture.fderiv_realChart_plumbingMap`: the derivative of the
  plumbing map is multiplication by this factor.
* `TauCeti.ThricePuncturedSphere.Puncture.norm_plumbingMap_sub_plumbingMap`: the plumbing map
  scales distances by the norm of the plumbing factor.
* `TauCeti.ThricePuncturedSphere.Puncture.mem_plumbedTruncation_iff`: membership in the
  truncation `Σ_R`; `TauCeti.ThricePuncturedSphere.Puncture.plumbedTruncation_div_two`: for
  `R = L/2` it is `S_{L/2} ∪ ψ_{q,L}(S_{L/2})`.
* `TauCeti.ThricePuncturedSphere.Puncture.mem_plumbedSphere_of_endSign_mul_re_endCoord_le`,
  `Puncture.plumbingMap_mem_plumbedSphere_of_endSign_mul_re_endCoord_le`,
  `Puncture.realChart_plumbingMap_mem_plumbedSphere`:
  the part `s_q ≤ L/2` of `S` and the image of the part `-s_∞ ≤ L/2` of `S'` lie in the
  four-punctured sphere, also in real coordinates.
* `Puncture.plumbingMap_eq_endCenter_or_of_endSign_mul_re_endCoord_le`: for `L > 1` the plumbing
  map of a finite end `q` carries the whole part `-s_∞ ≤ L/2` of the plane, including `0` and `1`,
  to the capped puncture `c_q` or into `ℂ ∖ {0, 1}`, that is into the capped cylinder
  `ℂ ∖ {c_q'}` of the other input `q'`;
  `Puncture.plumbingMap_ne_zero_of_endSign_mul_re_endCoord_le` is the consequence `ψ_L(w) ≠ 0` for
  the end at `1`, and `Puncture.equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or` the
  statement in real coordinates. The capped cylinder is open in real coordinates
  (`Puncture.isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one`).
* `TauCeti.ThricePuncturedSphere.Puncture.plumbedTruncation_subset`,
  `TauCeti.ThricePuncturedSphere.Puncture.isCompact_plumbedTruncation`: the truncation `Σ_R` is a
  compact subset of the four-punctured sphere.
* `TauCeti.ThricePuncturedSphere.Puncture.preimage_plumbedTruncation`: in the real coordinates,
  the truncation `Σ_R` is the union of its receiving part and the image of its inserted part under
  the real chart of the plumbing map.
* `TauCeti.ThricePuncturedSphere.Puncture.isCompact_preimage_plumbedTruncation`,
  `TauCeti.ThricePuncturedSphere.Puncture.measurableSet_preimage_plumbedTruncation`: in the real
  coordinates, the truncation `Σ_R` is compact and measurable.
* `TauCeti.ThricePuncturedSphere.Puncture.plumbedTruncation_mono`,
  `TauCeti.ThricePuncturedSphere.Puncture.iUnion_plumbedTruncation`: the truncations `Σ_R` increase
  with `R` and exhaust the four-punctured sphere; in the real coordinates this is
  `TauCeti.ThricePuncturedSphere.Puncture.iUnion_preimage_plumbedTruncation`.
* `TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift_mem_plumbedTruncation`,
  `Puncture.plumbingMap_cylindricalEndLift_mem_plumbedTruncation`: the four boundary circles of
  `Σ_R` lie in it.
* `TauCeti.ThricePuncturedSphere.Puncture.tendsto_setLIntegral_plumbedTruncation`: so, for any
  measure, the lower Lebesgue integrals of a function `f : ℝ × ℝ → ℝ≥0∞` over the truncations `Σ_R`
  tend to its integral over the plumbed sphere.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 10.9, on
  gluing punctured Riemann surfaces along cylindrical ends.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 9, on gluing surfaces with
  strip-like ends with a gluing length.
-/

public noncomputable section

open Set Real
open TauCeti.Complex (realChart contDiff_realChart equivRealProdCLM_symm_realChart
  realChart_equivRealProdCLM)

namespace TauCeti.ThricePuncturedSphere.Puncture

/-- The scale factor `b_q e^{-2πL} / 2` of the plumbing map of neck length `L` at the end `q`. -/
def plumbingFactor (q : Puncture) (L : ℝ) : ℂ :=
  q.endScale * Complex.exp (-(2 * (π : ℂ)) * L) / 2

/-- The plumbing map `w ↦ c_q + b_q e^{-2πL} w / 2` of neck length `L` at the end `q`. It sends
the point with end coordinate `z` on the end at `∞` to the point with end coordinate `z + L` on
the end `q` (`cylindricalEndLift_add_ofReal`). -/
def plumbingMap (q : Puncture) (L : ℝ) (w : ℂ) : ℂ :=
  q.endCenter + q.plumbingFactor L * w

theorem plumbingFactor_def (q : Puncture) (L : ℝ) :
    q.plumbingFactor L = q.endScale * Complex.exp (-(2 * (π : ℂ)) * L) / 2 :=
  (rfl)

theorem plumbingMap_apply (q : Puncture) (L : ℝ) (w : ℂ) :
    q.plumbingMap L w = q.endCenter + q.plumbingFactor L * w :=
  (rfl)

/-- The plumbing map as a function, the affine map `w ↦ c_q + f_L w`; rewriting backwards turns
this affine map, as results along ends read through affine maps state it, into `ψ_L`. -/
theorem plumbingMap_eq_endCenter_add_mul (q : Puncture) (L : ℝ) :
    q.plumbingMap L = fun w ↦ q.endCenter + q.plumbingFactor L * w :=
  (rfl)

/-- The second input of the inserted sphere sits at offset `f` from the center of the end it is
plumbed into, where `f` is the plumbing factor. -/
theorem plumbingMap_one_sub_endCenter (q : Puncture) (L : ℝ) :
    q.plumbingMap L 1 - q.endCenter = q.plumbingFactor L := by
  rw [plumbingMap_apply, mul_one, add_sub_cancel_left]

theorem plumbingFactor_ne_zero (q : Puncture) (L : ℝ) : q.plumbingFactor L ≠ 0 :=
  div_ne_zero (mul_ne_zero q.endScale_ne_zero (Complex.exp_ne_zero _)) two_ne_zero

/-- The plumbing factors of the two input ends differ by a sign, as their end scales do. -/
theorem plumbingFactor_one (L : ℝ) : one.plumbingFactor L = -zero.plumbingFactor L := by
  simp only [plumbingFactor_def, endScale_one, endScale_zero]
  ring

/-- The plumbing factor is the end scale times the positive real number `e^{-2πL} / 2`. -/
theorem plumbingFactor_eq_mul_ofReal (q : Puncture) (L : ℝ) :
    q.plumbingFactor L = q.endScale * ((Real.exp (-(2 * π * L)) / 2 : ℝ) : ℂ) := by
  rw [plumbingFactor_def, Complex.ofReal_div, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The plumbing factor of the input end `0` is the real number `e^{-2πL} / 4`. -/
theorem plumbingFactor_zero (L : ℝ) :
    zero.plumbingFactor L = ((Real.exp (-(2 * π * L)) / 4 : ℝ) : ℂ) := by
  rw [plumbingFactor_eq_mul_ofReal, endScale_zero]
  push_cast
  ring

/-- **The plumbing factor is real.** The scales of the ends are real, so the factor of the plumbing
map `ψ_{q,L}` is its own real part. -/
@[simp]
theorem ofReal_re_plumbingFactor (q : Puncture) (L : ℝ) :
    ((q.plumbingFactor L).re : ℂ) = q.plumbingFactor L := by
  have hb : q.endScale = (q.endScale.re : ℂ) := by cases q <;> simp
  rw [plumbingFactor_eq_mul_ofReal, hb, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The real plumbing factor does not vanish. -/
theorem re_plumbingFactor_ne_zero (q : Puncture) (L : ℝ) : (q.plumbingFactor L).re ≠ 0 := fun h ↦
  q.plumbingFactor_ne_zero L (by rw [← ofReal_re_plumbingFactor, h, Complex.ofReal_zero])

/-- The absolute value of the real plumbing factor is the norm of the plumbing factor. -/
@[simp]
theorem abs_re_plumbingFactor (q : Puncture) (L : ℝ) :
    |(q.plumbingFactor L).re| = ‖q.plumbingFactor L‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_re_plumbingFactor]

/-- The plumbing scale depends smoothly on the real neck length. -/
theorem contDiff_plumbingFactor (q : Puncture) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun l : ℝ => q.plumbingFactor l) := by
  have hr : ContDiff ℝ n (fun l : ℝ => Real.exp (-(2 * π * l)) / 2) := by fun_prop
  simpa only [plumbingFactor_eq_mul_ofReal, Function.comp_apply, Complex.ofRealCLM_apply] using
    (contDiff_const (𝕜 := ℝ) (c := q.endScale)).mul (Complex.ofRealCLM.contDiff.comp hr)

/-- The inverse affine plumbing coordinate is smooth jointly in length and domain point.
The plumbing scale never vanishes at a finite length. -/
theorem contDiff_inverse_plumbingMap (q : Puncture) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℂ => (p.2 - q.endCenter) / q.plumbingFactor p.1) := by
  simpa only [div_eq_mul_inv, Function.comp_apply, Pi.inv_apply] using
    ((contDiff_snd (𝕜 := ℝ)).sub (contDiff_const (c := q.endCenter))).mul
      ((q.contDiff_plumbingFactor.comp contDiff_fst).inv
        (fun p => q.plumbingFactor_ne_zero p.1))

/-- The plumbing map scales distances by `‖b_q‖ e^{-2πL} / 2`. -/
theorem norm_plumbingFactor (q : Puncture) (L : ℝ) :
    ‖q.plumbingFactor L‖ = ‖q.endScale‖ * Real.exp (-(2 * π * L)) / 2 := by
  rw [plumbingFactor_eq_mul_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_div_assoc]

/-- At a finite puncture the plumbing factor has norm `e^{-2πL} / 4`. -/
theorem norm_plumbingFactor_of_ne_inf {q : Puncture} (hq : q ≠ inf) (L : ℝ) :
    ‖q.plumbingFactor L‖ = Real.exp (-(2 * π * L)) / 4 := by
  rw [norm_plumbingFactor, norm_endScale hq]
  ring

/-- At a finite puncture the plumbing factor has norm `u² / 4`, where `u / 2 = e^{-2π(L/2)} / 2`
is the radius of the circle `Re z = L/2` in the end. -/
theorem norm_plumbingFactor_eq_sq_div_of_ne_inf {q : Puncture} (hq : q ≠ inf) (L : ℝ) :
    ‖q.plumbingFactor L‖ = Real.exp (-(2 * π * (L / 2))) ^ 2 / 4 := by
  rw [norm_plumbingFactor_of_ne_inf hq, ← Real.exp_natCast_mul]
  ring_nf

/-- The plumbing map scales distances by the norm of the plumbing factor. -/
theorem norm_plumbingMap_sub_plumbingMap (q : Puncture) (L : ℝ) (v v' : ℂ) :
    ‖q.plumbingMap L v - q.plumbingMap L v'‖ = ‖q.plumbingFactor L‖ * ‖v - v'‖ := by
  rw [plumbingMap_apply, plumbingMap_apply, add_sub_add_left_eq_sub, ← mul_sub, norm_mul]

/-- The first input of the inserted sphere sits at the center of the end it is plumbed into. -/
@[simp]
theorem plumbingMap_zero (q : Puncture) (L : ℝ) : q.plumbingMap L 0 = q.endCenter := by
  rw [plumbingMap_apply, mul_zero, add_zero]

/-- Plumbing into the input at `0` places the second input of the inserted pair of pants at
`ε = e^{-2πL} / 4`. -/
@[simp]
theorem plumbingMap_zero_one (L : ℝ) :
    zero.plumbingMap L 1 = ((Real.exp (-(2 * π * L)) / 4 : ℝ) : ℂ) := by
  rw [plumbingMap_apply, plumbingFactor_eq_mul_ofReal, endCenter_zero, endScale_zero]
  push_cast
  ring

/-- Plumbing into the input at `1` places the second input of the inserted pair of pants at
`1 - ε`, with `ε = e^{-2πL} / 4`. -/
@[simp]
theorem plumbingMap_one_one (L : ℝ) :
    one.plumbingMap L 1 = 1 - ((Real.exp (-(2 * π * L)) / 4 : ℝ) : ℂ) := by
  rw [plumbingMap_apply, plumbingFactor_eq_mul_ofReal, endCenter_one, endScale_one]
  push_cast
  ring

theorem plumbingMap_injective (q : Puncture) (L : ℝ) : Function.Injective (q.plumbingMap L) :=
  fun _ _ h => mul_left_cancel₀ (q.plumbingFactor_ne_zero L) (add_left_cancel h)

/-- Only the first input of the inserted sphere is sent to the center of the end it is plumbed
into. -/
theorem plumbingMap_ne_endCenter (q : Puncture) (L : ℝ) {w : ℂ} (hw : w ≠ 0) :
    q.plumbingMap L w ≠ q.endCenter := fun h ↦
  hw (q.plumbingMap_injective L (h.trans (q.plumbingMap_zero L).symm))

/-- The centers `c_q`, `ψ(1)` and `c_r` of the three input ends of the plumbed sphere of neck
length `L`, for the plumbing map `ψ` of the end `q` and the other input `r`. -/
def plumbedCenters (q r : Puncture) (L : ℝ) : Fin 3 → ℂ :=
  ![q.endCenter, q.plumbingMap L 1, r.endCenter]

/-- The scales `f`, `-f` and `2 b_r` of the three input ends of the plumbed sphere of neck length
`L`, for the plumbing factor `f` of the end `q` and the scale `b_r` of the other input `r`. -/
def plumbedScales (q r : Puncture) (L : ℝ) : Fin 3 → ℂ :=
  ![q.plumbingFactor L, -q.plumbingFactor L, 2 * r.endScale]

/-- The centers of the plumbed sphere as a vector. -/
theorem plumbedCenters_def (q r : Puncture) (L : ℝ) :
    q.plumbedCenters r L = ![q.endCenter, q.plumbingMap L 1, r.endCenter] := (rfl)

/-- The scales of the plumbed sphere as a vector. -/
theorem plumbedScales_def (q r : Puncture) (L : ℝ) :
    q.plumbedScales r L = ![q.plumbingFactor L, -q.plumbingFactor L, 2 * r.endScale] :=
  (rfl)

section PlumbedEnds

variable {q r : Puncture} {L : ℝ}

@[simp] theorem plumbedCenters_zero : q.plumbedCenters r L 0 = q.endCenter := (rfl)

@[simp] theorem plumbedCenters_one : q.plumbedCenters r L 1 = q.plumbingMap L 1 := (rfl)

@[simp] theorem plumbedCenters_two : q.plumbedCenters r L 2 = r.endCenter := (rfl)

@[simp] theorem plumbedScales_zero : q.plumbedScales r L 0 = q.plumbingFactor L := (rfl)

@[simp] theorem plumbedScales_one : q.plumbedScales r L 1 = -q.plumbingFactor L := (rfl)

@[simp] theorem plumbedScales_two : q.plumbedScales r L 2 = 2 * r.endScale := (rfl)

end PlumbedEnds

/-- The plane minus the three input punctures `c_q`, `ψ(1)` and `c_r` of a plumbed sphere, listed
as the centers of its input ends, is the plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`, for the
other input `r` of the receiving pair of pants. -/
theorem setOf_forall_ne_endCenter_plumbingMap_endCenter {q r : Puncture} (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (L : ℝ) :
    {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ q.plumbedCenters r L i} =
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
  ext z
  simp only [plumbedCenters_def, mem_ofPred_eq, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [endCenter_zero, endCenter_one, IsEmpty.forall_iff, and_true] <;> tauto

/-- The plumbing map is smooth. -/
theorem contDiff_plumbingMap (q : Puncture) (L : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (q.plumbingMap L) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

/-- The plumbing map is smooth in the real coordinates. -/
theorem contDiff_realChart_plumbingMap (q : Puncture) (L : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (realChart (q.plumbingMap L)) :=
  contDiff_realChart (q.contDiff_plumbingMap L)

/-- The plumbing map is affine with derivative the plumbing factor. -/
theorem hasDerivAt_plumbingMap (q : Puncture) (L : ℝ) (w : ℂ) :
    HasDerivAt (q.plumbingMap L) (q.plumbingFactor L) w := by
  have h := ((hasDerivAt_id w).const_mul (q.plumbingFactor L)).const_add q.endCenter
  rw [mul_one] at h
  exact h

@[simp]
theorem deriv_plumbingMap (q : Puncture) (L : ℝ) (w : ℂ) :
    deriv (q.plumbingMap L) w = q.plumbingFactor L :=
  (q.hasDerivAt_plumbingMap L w).deriv

/-- **The gluing law.** The point with end coordinate `z + L` on the end `q` is the image under
the plumbing map of the point with end coordinate `z` on the end at `∞`. -/
theorem cylindricalEndLift_add_ofReal (q : Puncture) (L : ℝ) (z : ℂ) :
    q.cylindricalEndLift (z + L) = q.plumbingMap L (inf.cylindricalEndLift z) := by
  rw [cylindricalEndLift_eq, cylindricalEndLift_eq, plumbingMap_apply, plumbingFactor_def,
    endCenter_inf, endScale_inf, mul_add, Complex.exp_add]
  ring

/-- The input end `1` pushed forward by the plumbing map is the end of center `ψ(1)` and scale
`-f` read through the end lift at `0`, where `f` is the plumbing factor. -/
theorem plumbingMap_cylindricalEndLift_one (q : Puncture) (L : ℝ) (z : ℂ) :
    q.plumbingMap L (one.cylindricalEndLift z) =
      q.plumbingMap L 1 + -q.plumbingFactor L * zero.cylindricalEndLift z := by
  simp only [plumbingMap_apply, cylindricalEndLift_one, cylindricalEndLift_zero]
  ring

/-- The chain rule for the gluing law: the derivative of the end lift of `q` at `z + L` is the
plumbing factor times the derivative of the end lift of `∞` at `z`. -/
theorem deriv_cylindricalEndLift_add_ofReal (q : Puncture) (L : ℝ) (z : ℂ) :
    deriv q.cylindricalEndLift (z + L) =
      q.plumbingFactor L * deriv inf.cylindricalEndLift z := by
  rw [deriv_cylindricalEndLift, deriv_cylindricalEndLift, cylindricalEndLift_add_ofReal,
    plumbingMap_apply, endCenter_inf]
  ring

/-- The plumbing map undone: the point `(w - c_q) / ψ'` is sent to `w`. -/
theorem plumbingMap_sub_endCenter_div (q : Puncture) (L : ℝ) (w : ℂ) :
    q.plumbingMap L ((w - q.endCenter) / q.plumbingFactor L) = w := by
  rw [plumbingMap_apply, mul_div_cancel₀ _ (q.plumbingFactor_ne_zero L), add_sub_cancel]

/-- The plumbing map undone: `(ψ(w) - c_q) / ψ' = w`. -/
@[simp]
theorem plumbingMap_sub_endCenter_div_plumbingFactor (q : Puncture) (L : ℝ) (w : ℂ) :
    (q.plumbingMap L w - q.endCenter) / q.plumbingFactor L = w := by
  rw [plumbingMap_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ (q.plumbingFactor_ne_zero L)]

/-- The plumbing map displaces points from the center of the end by the plumbing factor. -/
private theorem plumbingMap_sub_endCenter_div_endScale (q : Puncture) (L : ℝ) (w : ℂ) :
    (q.plumbingMap L w - q.endCenter) / q.endScale =
      ((Real.exp (-(2 * π * L)) : ℝ) : ℂ) * ((w - inf.endCenter) / inf.endScale) := by
  rw [plumbingMap_apply, add_sub_cancel_left, plumbingFactor_eq_mul_ofReal, endCenter_inf,
    endScale_inf, sub_zero]
  field_simp [q.endScale_ne_zero]
  push_cast
  ring

/-- **The plumbing map in end coordinates.** Away from the puncture at `0`, the end coordinate of
the end `q` at the image of a point is its end coordinate on the end at `∞` plus `L`. No integer
shift of the angular coordinate occurs, since the plumbing factor is a positive multiple of the
end scale. -/
theorem endCoord_plumbingMap (q : Puncture) (L : ℝ) {w : ℂ} (hw : w ≠ 0) :
    q.endCoord (q.plumbingMap L w) = inf.endCoord w + L := by
  have h : (w - inf.endCenter) / inf.endScale ≠ 0 := by simp [hw]
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [endCoord_def, endCoord_def, plumbingMap_sub_endCenter_div_endScale,
    Complex.log_ofReal_mul (Real.exp_pos _) h, Real.log_exp]
  field_simp
  push_cast
  ring

/-- The longitudinal coordinate of the end `q` at the image of a point is its longitudinal
coordinate on the end at `∞` plus `L`. -/
theorem re_endCoord_plumbingMap (q : Puncture) (L : ℝ) {w : ℂ} (hw : w ≠ 0) :
    (q.endCoord (q.plumbingMap L w)).re = (inf.endCoord w).re + L := by
  rw [endCoord_plumbingMap q L hw, Complex.add_re, Complex.ofReal_re]

/-- The new puncture `ψ(1)` lies beyond the height `L` of the end `q`. -/
theorem lt_re_endCoord_plumbingMap_one (q : Puncture) (L : ℝ) :
    L < (q.endCoord (q.plumbingMap L 1)).re := by
  rw [re_endCoord_plumbingMap q L one_ne_zero]
  linarith [re_endCoord_inf_one_pos]

/-- A point whose longitudinal coordinate on the end `q` is at most `L` is not the new puncture
`ψ(1)`. -/
theorem ne_plumbingMap_one_of_re_endCoord_le (q : Puncture) {L : ℝ} {w : ℂ}
    (hw : (q.endCoord w).re ≤ L) : w ≠ q.plumbingMap L 1 := by
  rintro rfl
  exact (q.lt_re_endCoord_plumbingMap_one L).not_ge hw

/-- The point `(w - c_q) / ψ'` undoing the plumbing map is not the puncture `0` unless `w` is the
center of the end. -/
theorem sub_endCenter_div_plumbingFactor_ne_zero (q : Puncture) (L : ℝ) {w : ℂ}
    (hw : w ≠ q.endCenter) : (w - q.endCenter) / q.plumbingFactor L ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 hw) (q.plumbingFactor_ne_zero L)

/-- The point `(w - c_q) / ψ'` undoing the plumbing map is the puncture `1` exactly when `w` is the
image `ψ(1)` of that puncture. -/
theorem sub_endCenter_div_plumbingFactor_eq_one_iff (q : Puncture) (L : ℝ) {w : ℂ} :
    (w - q.endCenter) / q.plumbingFactor L = 1 ↔ w = q.plumbingMap L 1 := by
  constructor
  · intro h
    rw [← h, plumbingMap_sub_endCenter_div]
  · rintro rfl
    exact plumbingMap_sub_endCenter_div_plumbingFactor q L 1

/-- Away from the punctures `0`, `1` and `ψ(1)` of the four-punctured sphere, the point
`(w - c_q) / ψ'` undoing the plumbing map lies in the thrice-punctured sphere. -/
theorem sub_endCenter_div_plumbingFactor_ne_zero_and_ne_one (q : Puncture) (L : ℝ) {w : ℂ}
    (hw : (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1) :
    (w - q.endCenter) / q.plumbingFactor L ≠ 0 ∧ (w - q.endCenter) / q.plumbingFactor L ≠ 1 :=
  ⟨q.sub_endCenter_div_plumbingFactor_ne_zero L (ne_endCenter hw.1 q),
    fun h => hw.2 ((q.sub_endCenter_div_plumbingFactor_eq_one_iff L).mp h)⟩

/-- Undoing the plumbing map lowers the longitudinal coordinate by `L`: the end coordinate at `∞`
of `(w - c_q) / ψ'` is that of `w` on the end `q`, minus `L`. -/
theorem re_endCoord_inf_sub_endCenter_div (q : Puncture) (L : ℝ) {w : ℂ}
    (hw : w ≠ q.endCenter) :
    (inf.endCoord ((w - q.endCenter) / q.plumbingFactor L)).re = (q.endCoord w).re - L := by
  have h := re_endCoord_plumbingMap q L (q.sub_endCenter_div_plumbingFactor_ne_zero L hw)
  rw [plumbingMap_sub_endCenter_div] at h
  linarith

/-- **A truncation and a plumbed disc are disjoint.** For a finite end `q` and `R + ρ < L`, the
truncation `S_R` of the receiving thrice-punctured sphere and the image under the plumbing map of
the closed disc `‖w‖ ≤ 2 exp (2πρ)` of the inserted plane are disjoint. The center `0` of the disc
goes to the puncture `c_q`, which is not in `S_R`. Any other point of the disc lies outside the
circle `s = -ρ` of the end at `∞` (`lt_neg_re_endCoord_inf_iff`), so its image has longitudinal
coordinate at least `L - ρ > R` on the end `q` (`re_endCoord_plumbingMap`). -/
theorem disjoint_truncation_image_plumbingMap_closedBall {q : Puncture} (hq : q ≠ inf)
    {R ρ L : ℝ} (hRL : R + ρ < L) :
    Disjoint (truncation R) (q.plumbingMap L '' Metric.closedBall 0 (2 * exp (2 * π * ρ))) := by
  refine Set.disjoint_left.2 fun w hw ⟨w', hw', hww'⟩ ↦ ?_
  obtain ⟨hw0, hw1, hR⟩ := mem_truncation.1 hw
  rcases eq_or_ne w' 0 with rfl | hw'0
  · exact ne_endCenter ⟨hw0, hw1⟩ q (by rw [← hww', plumbingMap_zero])
  have hρ : -(inf.endCoord w').re ≤ ρ :=
    not_lt.1 fun h ↦ (not_lt.2 (mem_closedBall_zero_iff.1 hw'))
      ((lt_neg_re_endCoord_inf_iff hw'0).1 h)
  have h := hR q
  rw [endSign_eq_one hq, one_mul, ← hww', re_endCoord_plumbingMap q L hw'0] at h
  linarith

/-- **The plumbing map on discs.** At a positive end `q`, undoing the plumbing map of neck length
`L` sends `w` into the disc `‖·‖ ≤ 2 exp (2πR)` bounded by the circle `s = -R` of the end at `∞`
exactly when `w` lies in the disc `‖w - c_q‖ ≤ exp (-2π(L - R)) / 2` bounded by the circle
`s = L - R` of the end `q`. -/
theorem norm_sub_endCenter_div_plumbingFactor_le_iff {q : Puncture} (hq : q ≠ inf) (L R : ℝ)
    {w : ℂ} :
    ‖(w - q.endCenter) / q.plumbingFactor L‖ ≤ 2 * Real.exp (2 * π * R) ↔
      ‖w - q.endCenter‖ ≤ Real.exp (-(2 * π * (L - R))) / 2 := by
  have hexp : Real.exp (-(2 * π * (L - R))) =
      Real.exp (2 * π * R) * Real.exp (-(2 * π * L)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [norm_div, norm_plumbingFactor, norm_endScale hq, div_le_iff₀ (by positivity), hexp]
  constructor <;> intro h <;> linarith

/-- The image of the point `1` under the plumbing map of neck length `L` lies in the open disc
`‖· - c_q‖ < exp (-2π(L - 1)) / 2`. For a finite end `q ≠ ∞` this is the disc bounded by the circle
`s = L - 1` of the end `q`; at `∞` the same inequality holds, but that circle has a different
radius. -/
theorem norm_plumbingMap_one_sub_endCenter_lt (q : Puncture) (L : ℝ) :
    ‖q.plumbingMap L 1 - q.endCenter‖ < Real.exp (-(2 * π * (L - 1))) / 2 := by
  have hs : ‖q.endScale‖ ≤ 2 := by cases q <;> simp <;> norm_num
  have h2 : 2 < Real.exp (2 * π) := by
    linarith [Real.add_one_lt_exp (by positivity : 2 * π ≠ 0), Real.two_le_pi]
  have hexp : Real.exp (-(2 * π * (L - 1))) = Real.exp (2 * π) * Real.exp (-(2 * π * L)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [plumbingMap_apply, add_sub_cancel_left, mul_one, norm_plumbingFactor, hexp]
  have := Real.exp_pos (-(2 * π * L))
  nlinarith [mul_le_mul_of_nonneg_right hs this.le, mul_lt_mul_of_pos_right h2 this]

/-- For a neck of length `L > 2` the plumbing map carries the disc `‖w‖ ≤ 2` inside the circle
`s_q = L/2 + 1` of the finite end `q`. -/
theorem norm_plumbingMap_sub_endCenter_lt {q : Puncture} (hq : q ≠ inf) {L : ℝ} (hL : 2 < L)
    {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖q.plumbingMap L w - q.endCenter‖ < q.endRadius (L / 2 + 1) := by
  rw [plumbingMap_apply, add_sub_cancel_left, norm_mul, norm_plumbingFactor_of_ne_inf hq,
    endRadius_of_ne_inf hq]
  have : Real.exp (-(2 * π * L)) < Real.exp (-(2 * π * (L / 2 + 1))) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  nlinarith [Real.exp_pos (-(2 * π * L)), norm_nonneg w]

/-- The second input `ψ(1)` of the inserted sphere is at distance at least `1 - ‖f‖` from the
center of the other finite end `r`, where `f` is the plumbing factor. -/
theorem one_sub_norm_plumbingFactor_le {q r : Puncture} (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q)
    (L : ℝ) : 1 - ‖q.plumbingFactor L‖ ≤ ‖q.plumbingMap L 1 - r.endCenter‖ := by
  have h := one_sub_norm_sub_endCenter_le hq hr hrq (q.plumbingMap L 1)
  rwa [plumbingMap_one_sub_endCenter] at h

/-- **The receiving part is far from the center.** For `L ≥ 0`, a point `w ≠ c_q` with
`Re z ≤ L/2` in the end coordinate `z` of the end `q ≠ ∞` lies at distance at least `2 ‖f‖` from
the center `c_q`, where `f` is the plumbing factor. -/
theorem two_mul_norm_plumbingFactor_le_norm_sub_endCenter {q : Puncture} (hq : q ≠ inf)
    {L : ℝ} (hL : 0 ≤ L) {w : ℂ} (hc : w ≠ q.endCenter) (h : (q.endCoord w).re ≤ L / 2) :
    2 * ‖q.plumbingFactor L‖ ≤ ‖w - q.endCenter‖ := by
  -- `‖w - c_q‖ ≥ u / 2` and `‖f‖ = u² / 4` for `u = exp (-2π(L/2)) ∈ (0, 1]`.
  have hu₀ : 0 < Real.exp (-(2 * π * (L / 2))) := Real.exp_pos _
  have hu₁ : Real.exp (-(2 * π * (L / 2))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [pi_pos])
  have hge := (re_endCoord_le_iff hq hc).1 h
  rw [norm_plumbingFactor_eq_sq_div_of_ne_inf hq]
  nlinarith

/-- **The receiving part is far from the inserted inputs.** For `L ≥ 0`, a point `w ≠ c_q` with
`Re z ≤ L/2` in the end coordinate `z` of the end `q ≠ ∞` lies at distance at least
`‖f‖ exp (-2π) / 2` from the center `c_q`, where `f` is the plumbing factor. -/
theorem norm_plumbingFactor_mul_exp_div_two_le_norm_sub_endCenter {q : Puncture} (hq : q ≠ inf)
    {L : ℝ} (hL : 0 ≤ L) {w : ℂ} (hc : w ≠ q.endCenter) (h : (q.endCoord w).re ≤ L / 2) :
    ‖q.plumbingFactor L‖ * Real.exp (-(2 * π)) / 2 ≤ ‖w - q.endCenter‖ := by
  have he₁ : Real.exp (-(2 * π)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [pi_pos])
  nlinarith [two_mul_norm_plumbingFactor_le_norm_sub_endCenter hq hL hc h,
    norm_nonneg (q.plumbingFactor L)]

/-- **The receiving part is far from the second inserted input.** For `L ≥ 0`, a point with
`Re z ≤ L/2` in the end coordinate `z` of the end `q ≠ ∞` lies at distance at least
`‖f‖ exp (-2π) / 2` from the image `ψ(1)` of the point `1` under the plumbing map, where `f` is the
plumbing factor. -/
theorem norm_plumbingFactor_mul_exp_div_two_le_norm_sub_plumbingMap_one {q : Puncture}
    (hq : q ≠ inf) {L : ℝ} (hL : 0 ≤ L) {w : ℂ} (h : (q.endCoord w).re ≤ L / 2) :
    ‖q.plumbingFactor L‖ * Real.exp (-(2 * π)) / 2 ≤ ‖w - q.plumbingMap L 1‖ := by
  have he₁ : Real.exp (-(2 * π)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [pi_pos])
  have hψ := q.plumbingMap_one_sub_endCenter L
  rcases eq_or_ne w q.endCenter with rfl | hc
  · -- At the center the distance to `ψ(1)` is the plumbing factor itself.
    rw [norm_sub_rev, hψ]
    nlinarith [norm_nonneg (q.plumbingFactor L)]
  · -- Elsewhere `‖w - c_q‖ ≥ 2 ‖f‖`, so `‖w - ψ(1)‖ ≥ ‖w - c_q‖ - ‖f‖ ≥ ‖f‖`.
    have h₁ := norm_sub_norm_le (w - q.endCenter) (q.plumbingMap L 1 - q.endCenter)
    rw [sub_sub_sub_cancel_right, hψ] at h₁
    nlinarith [two_mul_norm_plumbingFactor_le_norm_sub_endCenter hq hL hc h,
      norm_nonneg (q.plumbingFactor L)]

/-- For an end `q`, a point of the capped cylinder `ℂ ∖ {c_q'}`, that is the capped puncture `c_q`
or a point of `ℂ ∖ {0, 1}`, which lies off the open disc `‖· - c_q‖ < exp (-2π(L - 1)) / 2` lies in
the plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`. -/
theorem mem_plumbedSphere_of_le_norm_sub_endCenter {q : Puncture} {L : ℝ} {w : ℂ}
    (hw : w = q.endCenter ∨ w ≠ 0 ∧ w ≠ 1)
    (hle : Real.exp (-(2 * π * (L - 1))) / 2 ≤ ‖w - q.endCenter‖) :
    (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1 := by
  refine ⟨hw.resolve_left fun h => ?_,
    fun h => (h ▸ norm_plumbingMap_one_sub_endCenter_lt q L).not_ge hle⟩
  rw [h, sub_self, norm_zero] at hle
  exact (by positivity : 0 < Real.exp (-(2 * π * (L - 1))) / 2).not_ge hle

/-- **The plumbing map preserves the angular forms.** It pulls the angular form `dt` of the end
`q` back to the angular form `dt` of the end at `∞`. -/
theorem endAngularForm_plumbingMap (q : Puncture) (L : ℝ) (w v : ℂ) :
    q.endAngularForm (q.plumbingMap L w) (deriv (q.plumbingMap L) w * v) =
      inf.endAngularForm w v := by
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hc := q.plumbingFactor_ne_zero L
  rw [endAngularForm_apply, endAngularForm_apply, deriv_plumbingMap, plumbingMap_apply,
    add_sub_cancel_left, endCenter_inf, sub_zero]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · congr 1
    field_simp

/-- The plumbing map sends the part `Re z > -L` of the inserted thrice-punctured sphere, measured
in the end coordinate at `∞`, into the four-punctured sphere `ℂ ∖ {0, 1, ψ_{q,L}(1)}`. -/
theorem mapsTo_plumbingMap {q : Puncture} (hq : q ≠ inf) {L : ℝ} :
    MapsTo (q.plumbingMap L) {w | (w ≠ 0 ∧ w ≠ 1) ∧ -L < (inf.endCoord w).re}
      {w | (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1} := fun w hw ↦ by
  -- The image lies on the part `Re z > 0` of the end `q`, away from both finite punctures.
  refine ⟨q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos ?_,
    (q.plumbingMap_injective L).ne hw.1.2⟩
  rw [endSign_eq_one hq, one_mul, re_endCoord_plumbingMap q L hw.1.1]
  linarith [hw.2]

/-- **The plumbed four-punctured sphere.** For a positive end `q` and a neck length `L > 0`, the
image under the plumbing map of the part `Re z > -L` of the inserted thrice-punctured sphere,
measured in the end coordinate at `∞`, together with the part `Re z < L` of the receiving one,
measured in the end coordinate of `q`, is the four-punctured sphere `ℂ ∖ {0, 1, ψ_{q,L}(1)}`. -/
theorem plumbingMap_image_union {q : Puncture} (hq : q ≠ inf) {L : ℝ} (hL : 0 < L) :
    q.plumbingMap L '' {w | (w ≠ 0 ∧ w ≠ 1) ∧ -L < (inf.endCoord w).re} ∪
        {w | (w ≠ 0 ∧ w ≠ 1) ∧ (q.endCoord w).re < L} =
      {w | (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1} := by
  ext w
  simp only [mem_union, mem_image, mem_ofPred_eq]
  constructor
  · rintro (⟨w', hw', rfl⟩ | ⟨hw, hwL⟩)
    · exact mapsTo_plumbingMap hq hw'
    · exact ⟨hw, q.ne_plumbingMap_one_of_re_endCoord_le hwL.le⟩
  · rintro ⟨hw, hw1⟩
    rcases lt_or_ge (q.endCoord w).re L with hwL | hwL
    · exact Or.inr ⟨hw, hwL⟩
    · -- Deep in the end `q`, the point is the image of `(w - c_q) / ψ'`.
      have hc : w ≠ q.endCenter :=
        q.ne_endCenter_of_re_endCoord_ne_zero (by linarith : 0 < (q.endCoord w).re).ne'
      have hw' := q.plumbingMap_sub_endCenter_div L w
      refine Or.inl ⟨_, ⟨⟨q.sub_endCenter_div_plumbingFactor_ne_zero L hc,
        fun h => hw1 (by rw [← hw', h])⟩, ?_⟩, hw'⟩
      rw [re_endCoord_inf_sub_endCenter_div q L hc]
      linarith

/-- **The neck of the plumbing.** The two pieces of `plumbingMap_image_union` overlap exactly in
the image of the neck `-L < Re z < 0` of the end at `∞` of the inserted sphere, which is the part
`0 < Re z < L` of the end `q` (`re_endCoord_plumbingMap`). -/
theorem plumbingMap_image_inter {q : Puncture} (hq : q ≠ inf) (L : ℝ) :
    q.plumbingMap L '' {w | (w ≠ 0 ∧ w ≠ 1) ∧ -L < (inf.endCoord w).re} ∩
        {w | (w ≠ 0 ∧ w ≠ 1) ∧ (q.endCoord w).re < L} =
      q.plumbingMap L '' {w | w ≠ 0 ∧ -L < (inf.endCoord w).re ∧ (inf.endCoord w).re < 0} := by
  ext w
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨w', ⟨⟨hw0, -⟩, hw'⟩, rfl⟩, -, hwL⟩
    rw [re_endCoord_plumbingMap q L hw0] at hwL
    exact ⟨w', ⟨hw0, hw', by linarith⟩, rfl⟩
  · rintro ⟨w', ⟨hw0, hw', hw'0⟩, rfl⟩
    -- On the neck `Re z < 0` of the end at `∞` the point is far from `0` and `1`.
    have hinf := inf.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (w := w')
      (by rw [endSign_inf]; linarith)
    have hre := re_endCoord_plumbingMap q L hw0
    refine ⟨⟨w', ⟨hinf, hw'⟩, rfl⟩,
      q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (by rw [endSign_eq_one hq]; linarith),
      by linarith⟩

/-- **The two truncated pieces are disjoint.** For `R + R' < L`, the truncation `S_R` of the
receiving thrice-punctured sphere and the image under the plumbing map of the truncation `S_{R'}`
of the inserted one are disjoint: on the first the longitudinal coordinate of the end `q` is at
most `R`, and on the second it is at least `L - R'` (`re_endCoord_plumbingMap`). -/
theorem disjoint_truncation_image_plumbingMap {q : Puncture} (hq : q ≠ inf) {R R' L : ℝ}
    (hRL : R + R' < L) : Disjoint (truncation R) (q.plumbingMap L '' truncation R') := by
  refine Set.disjoint_left.2 fun w hw ⟨w', hw', hww'⟩ ↦ ?_
  have h := (mem_truncation.1 hw).2.2 q
  have h' := (mem_truncation.1 hw').2.2 inf
  rw [endSign_eq_one hq, one_mul, ← hww', re_endCoord_plumbingMap q L (mem_truncation.1 hw').1]
    at h
  rw [endSign_inf, neg_one_mul] at h'
  linarith

/-- The point of the inserted pair of pants that the plumbing map sends to `w`. It lies in the
thrice-punctured sphere because `w` avoids the center of the end `q` and the image of `1`. -/
def plumbingPreimage (q : Puncture) (L : ℝ) (w : ThricePuncturedSphere)
    (hw : (w : ℂ) ≠ q.plumbingMap L 1) : ThricePuncturedSphere :=
  ⟨((w : ℂ) - q.endCenter) / q.plumbingFactor L,
    q.sub_endCenter_div_plumbingFactor_ne_zero L (ne_endCenter w.property q),
    fun h => hw ((q.plumbingMap_sub_endCenter_div L w).symm.trans (congrArg (q.plumbingMap L) h))⟩

/-- The point undoing the plumbing map is `(w - c_q) / ψ'`. -/
@[simp]
theorem coe_plumbingPreimage (q : Puncture) (L : ℝ) (w : ThricePuncturedSphere)
    (hw : (w : ℂ) ≠ q.plumbingMap L 1) :
    (q.plumbingPreimage L w hw : ℂ) = ((w : ℂ) - q.endCenter) / q.plumbingFactor L :=
  (rfl)

/-- The plumbing map sends `plumbingPreimage` back to the given point. -/
theorem plumbingMap_plumbingPreimage (q : Puncture) (L : ℝ) (w : ThricePuncturedSphere)
    (hw : (w : ℂ) ≠ q.plumbingMap L 1) :
    q.plumbingMap L (q.plumbingPreimage L w hw) = w :=
  q.plumbingMap_sub_endCenter_div L w

section RealCoordinates

open MeasureTheory
open TauCeti.Complex (realChart realChart_apply realChart_injective contDiff_realChart)

variable {q : Puncture} {L : ℝ}

/-- In real coordinates, the map `ζ ↦ (ζ - c_q) / ψ'` undoes the plumbing map `ψ`. -/
theorem leftInverse_realChart_plumbingMap (q : Puncture) (L : ℝ) :
    Function.LeftInverse (realChart fun ζ ↦ (ζ - q.endCenter) / q.plumbingFactor L)
      (realChart (q.plumbingMap L)) := fun z ↦ by
  rw [realChart_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    plumbingMap_sub_endCenter_div_plumbingFactor, ContinuousLinearEquiv.apply_symm_apply]

/-- In real coordinates, the plumbing map `ψ` undoes the map `ζ ↦ (ζ - c_q) / ψ'`. -/
theorem rightInverse_realChart_plumbingMap (q : Puncture) (L : ℝ) :
    Function.RightInverse (realChart fun ζ ↦ (ζ - q.endCenter) / q.plumbingFactor L)
      (realChart (q.plumbingMap L)) := fun z ↦ by
  rw [realChart_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    plumbingMap_sub_endCenter_div, ContinuousLinearEquiv.apply_symm_apply]

/-- **The inverse plumbing map is a homothety of the real plane.** Since the plumbing factor `ψ'` is
real, the map `ζ ↦ (ζ - c_q) / ψ'` undoing the plumbing map is `z ↦ b z + d` in real coordinates,
with `b = 1 / ψ'` and `d = -b c_q`. -/
theorem inv_re_plumbingFactor_smul_add (q : Puncture) (L : ℝ) (z : ℝ × ℝ) :
    (q.plumbingFactor L).re⁻¹ • z +
        -((q.plumbingFactor L).re⁻¹ • Complex.equivRealProdCLM q.endCenter) =
      realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z := by
  apply Complex.equivRealProdCLM.symm.injective
  rw [equivRealProdCLM_symm_realChart, map_add, map_neg, map_smul, map_smul,
    ContinuousLinearEquiv.symm_apply_apply, ← smul_neg, ← smul_add, ← sub_eq_add_neg,
    ← ofReal_re_plumbingFactor, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_re]
  exact (div_eq_inv_mul _ _).symm

/-- In real coordinates, the derivative of the plumbing map is multiplication by the real plumbing
factor. -/
theorem fderiv_realChart_plumbingMap (q : Puncture) (L : ℝ) (w : ℝ × ℝ) :
    fderiv ℝ (realChart (q.plumbingMap L)) w =
      (q.plumbingFactor L).re • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [TauCeti.Complex.fderiv_realChart_apply (q.hasDerivAt_plumbingMap L _),
    ← ofReal_re_plumbingFactor q L, ← Complex.real_smul, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, Complex.ofReal_re]
  rfl

/-- The plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`, in real coordinates, is open. -/
theorem isOpen_plumbedSphere (q : Puncture) (L : ℝ) :
    IsOpen {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} :=
  ((isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const).inter
    (isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const)).inter
    (isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const)

/-- The capped cylinder of the end `q`, the set of points which are the capped puncture `c_q` or
lie in `ℂ ∖ {0, 1}`, is open in real coordinates: it is the complement of the finite set
`{0, 1} ∖ {c_q}`. For a finite end `q` it is `ℂ ∖ {c_q'}`, where `q'` is the other input. -/
theorem isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one (q : Puncture) :
    IsOpen {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z = q.endCenter ∨
      Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1} := by
  have h : {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z = q.endCenter ∨
      Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1} =
      Complex.equivRealProdCLM.symm ⁻¹' ({0, 1} \ {q.endCenter} : Set ℂ)ᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_sdiff, mem_insert_iff,
      mem_singleton_iff]
    tauto
  rw [h]
  exact ((toFinite _).isClosed.isOpen_compl).preimage Complex.equivRealProdCLM.symm.continuous

/-- The plumbed four-punctured spheres `ℂ ∖ {0, 1, ψ(1)}` with neck lengths `L` form an open set
jointly in `L` and the point. -/
theorem isOpen_plumbedSphere_prod (q : Puncture) :
    IsOpen {p : ℝ × ℂ | (p.2 ≠ 0 ∧ p.2 ≠ 1) ∧ p.2 ≠ q.plumbingMap p.1 1} := by
  simp only [Set.ofPred_and]
  refine ((isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)).inter (isOpen_ne_fun continuous_snd ?_)
  simp only [plumbingMap_apply, mul_one]
  exact continuous_const.add ((q.contDiff_plumbingFactor (n := 0)).continuous.comp continuous_fst)

/-- The plumbing map preserves orientation in real coordinates. -/
theorem det_fderiv_realChart_plumbingMap_nonneg (q : Puncture) (L : ℝ) (w : ℝ × ℝ) :
    0 ≤ (fderiv ℝ (realChart (q.plumbingMap L)) w).det := by
  rw [(TauCeti.Complex.hasFDerivAt_realChart (q.hasDerivAt_plumbingMap L _)).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    Complex.normSq_nonneg]

/-- A point of the receiving thrice-punctured sphere inside the circle `s_q = L/2` lies in the
plumbed four-punctured sphere. -/
theorem mem_plumbedSphere_of_endSign_mul_re_endCoord_le (hq : q ≠ inf) (hL : 0 < L) {w : ℂ}
    (hw : w ≠ 0 ∧ w ≠ 1) (hwL : q.endSign * (q.endCoord w).re ≤ L / 2) :
    (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1 := by
  rw [endSign_eq_one hq, one_mul] at hwL
  exact ⟨hw, q.ne_plumbingMap_one_of_re_endCoord_le (by linarith)⟩

/-- The receiving truncation `S_{L/2}` lies in the plumbed four-punctured sphere. -/
theorem mem_plumbedSphere_of_mem_truncation (hq : q ≠ inf) (hL : 4 < L) {w : ℂ}
    (hw : w ∈ truncation (L / 2)) : (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1 :=
  mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq (by linarith)
    ⟨(mem_truncation.1 hw).1, (mem_truncation.1 hw).2.1⟩ ((mem_truncation.1 hw).2.2 q)

/-- The plumbing map carries the inserted truncation `S_{L/2}` into the part `s_q ≥ L/2` of the
end `q` of the plumbed four-punctured sphere. -/
theorem le_re_endCoord_plumbingMap {w : ℂ}
    (hw : w ∈ truncation (L / 2)) : L / 2 ≤ (q.endCoord (q.plumbingMap L w)).re := by
  rw [mem_truncation] at hw
  have h₁ := hw.2.2 inf
  rw [endSign_inf, neg_one_mul] at h₁
  rw [re_endCoord_plumbingMap q L hw.1]
  linarith

/-- The plumbing map carries a point of the inserted thrice-punctured sphere outside the circle
`s_∞ = -L/2` into the plumbed four-punctured sphere. -/
theorem plumbingMap_mem_plumbedSphere_of_endSign_mul_re_endCoord_le (hq : q ≠ inf) (hL : 0 < L)
    {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) (hwL : inf.endSign * (inf.endCoord w).re ≤ L / 2) :
    (q.plumbingMap L w ≠ 0 ∧ q.plumbingMap L w ≠ 1) ∧ q.plumbingMap L w ≠ q.plumbingMap L 1 := by
  rw [endSign_inf, neg_one_mul] at hwL
  exact mapsTo_plumbingMap hq ⟨hw, by linarith⟩

/-- The plumbing map `ψ_L` of a finite end `q`, for `L > 1`, carries every point of the inserted
plane `ℂ` outside the circle `s_∞ = -L/2` of the end at `∞` to the capped puncture `c_q` or a point
of `ℂ ∖ {0, 1}`: points of the disc `‖w‖ ≤ 2 exp (2π)` land within `exp (-2π(L - 1)) / 2 < 1` of
`c_q`, away from the other finite puncture, and the other points land in the plumbed
four-punctured sphere. -/
theorem plumbingMap_eq_endCenter_or_of_endSign_mul_re_endCoord_le (hq : q ≠ inf) (hL : 1 < L)
    {w : ℂ} (hwL : inf.endSign * (inf.endCoord w).re ≤ L / 2) :
    q.plumbingMap L w = q.endCenter ∨ q.plumbingMap L w ≠ 0 ∧ q.plumbingMap L w ≠ 1 := by
  by_cases hw : ‖w‖ ≤ 2 * Real.exp (2 * π)
  · have h := (norm_sub_endCenter_div_plumbingFactor_le_iff hq L 1).1
      (by rwa [plumbingMap_sub_endCenter_div_plumbingFactor, mul_one])
    have hexp : Real.exp (-(2 * π * (L - 1))) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    have hlt : ‖q.plumbingMap L w - q.endCenter‖ < 1 := by linarith
    exact (eq_or_ne _ _).imp id fun hc ↦ ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq hc hlt
  · have h1 : (1 : ℝ) ≤ 2 * Real.exp (2 * π) := by
      linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact Or.inr (plumbingMap_mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq (by linarith)
      ⟨fun h ↦ hw (by rw [h, norm_zero]; positivity),
        fun h ↦ hw (by rw [h, norm_one]; exact h1)⟩ hwL).1

/-- The plumbing map `ψ_L` of the end at `1`, for `L > 1`, carries every point of the inserted
plane `ℂ` outside the circle `s_∞ = -L/2` of the end at `∞` to a nonzero point. -/
theorem plumbingMap_ne_zero_of_endSign_mul_re_endCoord_le (hL : 1 < L) {w : ℂ}
    (hwL : inf.endSign * (inf.endCoord w).re ≤ L / 2) : one.plumbingMap L w ≠ 0 :=
  (plumbingMap_eq_endCenter_or_of_endSign_mul_re_endCoord_le (by simp) hL hwL).elim
    (fun h ↦ by simp [h]) And.left

/-- `plumbingMap_eq_endCenter_or_of_endSign_mul_re_endCoord_le` in real coordinates: the plumbing
map of a finite end `q` carries the part `-s_∞ ≤ L/2` of the plane into the capped cylinder
`ℂ ∖ {c_q'}` of the other input `q'`. -/
theorem equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or (hq : q ≠ inf) (hL : 1 < L)
    {w : ℝ × ℝ}
    (hwL : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L / 2) :
    Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) = q.endCenter ∨
      Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 0 ∧
        Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 1 := by
  rw [equivRealProdCLM_symm_realChart]
  exact plumbingMap_eq_endCenter_or_of_endSign_mul_re_endCoord_le hq hL hwL

/-- The plumbing map carries a point of the inserted thrice-punctured sphere outside the circle
`s_∞ = -L/2` into the plumbed four-punctured sphere, in real coordinates. -/
theorem realChart_plumbingMap_mem_plumbedSphere (hq : q ≠ inf) (hL : 0 < L)
    {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ≠ 0 ∧ Complex.equivRealProdCLM.symm w ≠ 1)
    (hwL : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L / 2) :
    (Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ q.plumbingMap L 1 := by
  rw [equivRealProdCLM_symm_realChart]
  exact plumbingMap_mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq hL hw hwL

/-- The plumbing map carries the inserted truncation `S_{L/2}` into the plumbed four-punctured
sphere. -/
theorem plumbingMap_mem_plumbedSphere_of_mem_truncation (hq : q ≠ inf) (hL : 4 < L)
    {w : ℂ} (hw : w ∈ truncation (L / 2)) :
    (q.plumbingMap L w ≠ 0 ∧ q.plumbingMap L w ≠ 1) ∧ q.plumbingMap L w ≠ q.plumbingMap L 1 :=
  plumbingMap_mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq (by linarith)
    ⟨(mem_truncation.1 hw).1, (mem_truncation.1 hw).2.1⟩ ((mem_truncation.1 hw).2.2 inf)

/-- **The plumbed sphere as its two pieces.** In real coordinates, the plumbed four-punctured
sphere `ℂ ∖ {0, 1, ψ(1)}` is the part `±s_q ≤ L/2` of the receiving thrice-punctured sphere together
with the image under the plumbing map `ψ` of the part `±s_∞ ≤ L/2` of the inserted one. -/
theorem plumbedSphere_eq_union (hq : q ≠ inf) (hL : 0 < L) :
    {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} =
      ({z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1} ∩
          {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}) ∪
        realChart (q.plumbingMap L) ''
          ({z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
              Complex.equivRealProdCLM.symm z ≠ 1} ∩
            {z | inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}) := by
  ext z
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_image]
  constructor
  · rintro ⟨hw, hψ⟩
    by_cases h : q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2
    · exact .inl ⟨hw, h⟩
    -- Deep in the end `q`, the point is the image of `(w - c_q) / ψ'`.
    have hwc := ne_endCenter hw q
    refine .inr ⟨Complex.equivRealProdCLM ((Complex.equivRealProdCLM.symm z - q.endCenter) /
      q.plumbingFactor L), ⟨?_, ?_⟩, ?_⟩
    · rw [ContinuousLinearEquiv.symm_apply_apply]
      exact sub_endCenter_div_plumbingFactor_ne_zero_and_ne_one q L ⟨hw, hψ⟩
    · rw [ContinuousLinearEquiv.symm_apply_apply, re_endCoord_inf_sub_endCenter_div q L hwc,
        endSign_inf]
      rw [endSign_eq_one hq, one_mul] at h
      linarith
    · rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply, plumbingMap_sub_endCenter_div,
        ContinuousLinearEquiv.apply_symm_apply]
  · rintro (⟨hz, h⟩ | ⟨z', ⟨hz', h⟩, rfl⟩)
    · exact mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq hL hz h
    · exact realChart_plumbingMap_mem_plumbedSphere hq hL hz' h

/-- The two pieces of the plumbed sphere meet only on the circle `s_q = L/2`, a null set: the part
`±s_q ≤ L/2` of the receiving thrice-punctured sphere and the image under the plumbing map of the
part `±s_∞ ≤ L/2` of the inserted one, in real coordinates. -/
theorem aedisjoint_inter_image_plumbingMap (hq : q ≠ inf) :
    AEDisjoint volume
      ({z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1} ∩
        {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2})
      (realChart (q.plumbingMap L) ''
        ({z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1} ∩
          {z | inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2})) := by
  set C := Metric.sphere q.endCenter (‖q.endScale‖ * Real.exp (-(π * L)))
  have hsub : ({z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
          Complex.equivRealProdCLM.symm z ≠ 1} ∩
        {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}) ∩
      realChart (q.plumbingMap L) ''
        ({z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1} ∩
          {z | inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}) ⊆
      Complex.equivRealProdCLM.symm ⁻¹' C := by
    rintro z ⟨⟨hz, hzq⟩, w, ⟨hw, hwi⟩, rfl⟩
    simp only [mem_preimage, mem_ofPred_eq, realChart_apply,
      ContinuousLinearEquiv.symm_apply_apply] at hz hzq hw hwi ⊢
    set p := q.plumbingMap L (Complex.equivRealProdCLM.symm w)
    have h₁ : L / 2 ≤ (q.endCoord p).re := by
      rw [re_endCoord_plumbingMap q L hw.1]
      rw [endSign_inf, neg_one_mul] at hwi
      linarith
    rw [endSign_eq_one hq, one_mul] at hzq
    have hpos : 0 < ‖(p - q.endCenter) / q.endScale‖ :=
      norm_pos_iff.2 (div_ne_zero (sub_ne_zero.2 (ne_endCenter hz q)) q.endScale_ne_zero)
    have hlog : Real.log ‖(p - q.endCenter) / q.endScale‖ = -(π * L) := by
      have heq := le_antisymm hzq h₁
      rw [re_endCoord] at heq
      field_simp at heq
      linarith
    have hexp := Real.exp_log hpos
    rw [hlog, norm_div, eq_div_iff (norm_ne_zero_iff.2 q.endScale_ne_zero)] at hexp
    rw [Metric.mem_sphere, dist_eq_norm, ← hexp, mul_comm]
  refine measure_mono_null hsub ?_
  have hsymm : (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) = Complex.measurableEquivRealProd.symm :=
    funext fun z ↦ by
      rw [Complex.equivRealProdCLM_symm_apply, Complex.measurableEquivRealProd_symm_apply,
        Complex.mk_eq_add_mul_I]
  rw [hsymm, (Complex.volume_preserving_equiv_real_prod.symm _).measure_preimage
    Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere volume _ _

/-- The plumbing map carries the circle `s = -L/2` of the end at `∞` of the inserted pair of pants
to the circle `s = L/2` of the end `q` of the receiving one. -/
theorem plumbingMap_cylindricalEndLift_inf (hq : q ≠ inf) (t : ℝ) :
    q.plumbingMap L (inf.cylindricalEndLift (↑(inf.endSign * (L / 2)) + ↑t * Complex.I)) =
      q.cylindricalEndLift (↑(q.endSign * (L / 2)) + ↑t * Complex.I) := by
  rw [← cylindricalEndLift_add_ofReal, endSign_inf, endSign_eq_one hq]
  congr 1
  push_cast
  ring

end RealCoordinates

/-- **The truncated plumbed four-punctured sphere.** For neck length `L` and `R ≥ L / 2`, the
part of the truncation `S_R` of the receiving thrice-punctured sphere where the longitudinal
coordinate of the end `q` is at most `L / 2` (all of `S_R` except the collar of the end `q` beyond
the middle of the neck), together with the image under the plumbing map of the part of the
truncation `S_R` of the inserted one where the longitudinal coordinate of the end at `∞` is at
least `-L / 2` (all of it except the collar of the end at `∞` beyond the middle of the neck). The
two pieces meet along the circle `Re z = L / 2` of the end `q`, the image of the circle
`Re z = -L / 2` of the end at `∞` (`re_endCoord_plumbingMap`). The four boundary circles are the
circles `±s = R` of the two remaining ends of the receiving sphere and the images of the circles
`s = R` of the two input ends of the inserted one. -/
def plumbedTruncation (q : Puncture) (L R : ℝ) : Set ℂ :=
  (truncation R ∩ {w | (q.endCoord w).re ≤ L / 2}) ∪
    q.plumbingMap L '' (truncation R ∩ {w | -(L / 2) ≤ (inf.endCoord w).re})

theorem plumbedTruncation_def (q : Puncture) (L R : ℝ) :
    q.plumbedTruncation L R =
      (truncation R ∩ {w | (q.endCoord w).re ≤ L / 2}) ∪
        q.plumbingMap L '' (truncation R ∩ {w | -(L / 2) ≤ (inf.endCoord w).re}) :=
  (rfl)

/-- A point lies in the truncated plumbed sphere if it lies in the truncation `S_R` and the
longitudinal coordinate of the end `q` there is at most `L / 2`, or it is the image under the
plumbing map of a point of `S_R` at which the longitudinal coordinate of the end at `∞` is at
least `-L / 2`. -/
@[simp]
theorem mem_plumbedTruncation_iff {q : Puncture} {L R : ℝ} {w : ℂ} :
    w ∈ q.plumbedTruncation L R ↔
      (w ∈ truncation R ∧ (q.endCoord w).re ≤ L / 2) ∨
        ∃ w' ∈ truncation R, -(L / 2) ≤ (inf.endCoord w').re ∧ q.plumbingMap L w' = w := by
  simp only [plumbedTruncation_def, mem_union, mem_inter_iff, mem_ofPred_eq, mem_image, and_assoc]

/-- The truncated plumbed sphere lies in the plumbed four-punctured sphere
`ℂ ∖ {0, 1, ψ_{q,L}(1)}`. -/
theorem plumbedTruncation_subset {q : Puncture} (hq : q ≠ inf) {L : ℝ} (hL : 0 < L) (R : ℝ) :
    q.plumbedTruncation L R ⊆ {w | (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1} := by
  rw [← plumbingMap_image_union hq hL, plumbedTruncation_def, union_comm]
  refine union_subset_union (image_mono fun w hw => ?_) fun w hw => ?_ <;>
    obtain ⟨⟨hw0, hw1, -⟩, hwL⟩ := And.imp_left mem_truncation.1 hw
  all_goals
    rw [mem_ofPred_eq] at hwL
    exact ⟨⟨hw0, hw1⟩, by linarith⟩

/-- The truncated plumbed sphere is compact. -/
theorem isCompact_plumbedTruncation (q : Puncture) (L R : ℝ) :
    IsCompact (q.plumbedTruncation L R) := by
  -- On a truncation the longitudinal coordinates are continuous, as it avoids the punctures.
  have hcont (r : Puncture) : ContinuousOn (fun w => (r.endCoord w).re) (truncation R) :=
    fun w hw => ((r.contDiffAt_re_endCoord
      (ne_endCenter (truncation_subset _ hw) r)
      (n := 0)).continuousAt).continuousWithinAt
  have hT := isCompact_truncation R
  refine (hT.of_isClosed_subset ((hcont q).preimage_isClosed_of_isClosed hT.isClosed
    isClosed_Iic) inter_subset_left).union ((hT.of_isClosed_subset
      ((hcont inf).preimage_isClosed_of_isClosed hT.isClosed isClosed_Ici)
      inter_subset_left).image (q.contDiff_plumbingMap L (n := 0)).continuous)

/-- The truncated plumbed sphere, in the real coordinates, is the part of the truncation of the
receiving pair of pants inside the circle `Re z = L/2` of the end `q`, together with the image
under the plumbing chart of the part of the truncation of the inserted pair of pants outside the
circle `Re z = -L/2` of its end at `∞`. -/
theorem preimage_plumbedTruncation {q : Puncture} (hq : q ≠ inf) (L R : ℝ) :
    Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L R =
      (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}) ∪
      realChart (q.plumbingMap L) '' (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}) := by
  ext z
  simp only [plumbedTruncation_def, mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq,
    mem_image, endSign_eq_one hq, one_mul, endSign_inf, neg_one_mul, neg_le]
  constructor
  · rintro (h | ⟨w, hw, hwz⟩)
    · exact Or.inl h
    · refine Or.inr ⟨Complex.equivRealProdCLM w, by
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact hw, ?_⟩
      rw [realChart_equivRealProdCLM, hwz, ContinuousLinearEquiv.apply_symm_apply]
  · rintro (h | ⟨w, hw, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨Complex.equivRealProdCLM.symm w, hw, ?_⟩
      rw [equivRealProdCLM_symm_realChart]

/-- At `R = L/2` the truncated plumbed sphere is the union of the truncation `S_{L/2}` of the
receiving sphere and the image under the plumbing map of the truncation `S_{L/2}` of the inserted
one: on `S_{L/2}` the longitudinal coordinates are already at most `L/2`. -/
theorem plumbedTruncation_div_two {q : Puncture} (hq : q ≠ inf) (L : ℝ) :
    q.plumbedTruncation L (L / 2) = truncation (L / 2) ∪ q.plumbingMap L '' truncation (L / 2) := by
  rw [plumbedTruncation_def]
  congr 1
  · refine inter_eq_left.2 fun w hw ↦ ?_
    have h := (mem_truncation.1 hw).2.2 q
    rw [endSign_eq_one hq, one_mul] at h
    simpa only [mem_ofPred_eq] using h
  · refine congrArg _ (inter_eq_left.2 fun w hw ↦ ?_)
    have h := (mem_truncation.1 hw).2.2 inf
    rw [endSign_inf, neg_one_mul] at h
    simp only [mem_ofPred_eq]
    linarith

/-- The truncation `Σ_R` of the plumbed sphere is compact in the real coordinates. -/
theorem isCompact_preimage_plumbedTruncation (q : Puncture) (L R : ℝ) :
    IsCompact (Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L R) :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_plumbedTruncation q L R)

/-- The truncation `Σ_R` of the plumbed sphere is measurable in the real coordinates. -/
theorem measurableSet_preimage_plumbedTruncation (q : Puncture) (L R : ℝ) :
    MeasurableSet (Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L R) :=
  (isCompact_preimage_plumbedTruncation q L R).isClosed.measurableSet

/-- The truncations `Σ_R` of the plumbed four-punctured sphere increase with `R`. -/
theorem plumbedTruncation_mono (q : Puncture) (L : ℝ) : Monotone (q.plumbedTruncation L) :=
  fun _ _ hRR' ↦ union_subset_union (inter_subset_inter_left _ (truncation_mono hRR'))
    (image_mono (inter_subset_inter_left _ (truncation_mono hRR')))

/-- **The truncations exhaust the plumbed four-punctured sphere.** Every point of
`ℂ ∖ {0, 1, ψ_{q,L}(1)}` lies in `Σ_R` for some `R`: inside the circle `s_q = L/2` of the receiving
sphere it lies in a truncation `S_R` of it, and beyond that circle it is the image under the
plumbing map of a point of the inserted sphere outside the circle `s_∞ = -L/2`. -/
theorem iUnion_plumbedTruncation {q : Puncture} (hq : q ≠ inf) {L : ℝ} (hL : 0 < L) :
    ⋃ R, q.plumbedTruncation L R = {w | (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1} := by
  refine subset_antisymm (iUnion_subset (plumbedTruncation_subset hq hL)) fun w hw ↦ ?_
  have hS {v : ℂ} (hv : v ≠ 0 ∧ v ≠ 1) : ∃ R, v ∈ truncation R :=
    mem_iUnion.1 (iUnion_truncation.symm ▸ hv)
  rcases le_or_gt (q.endCoord w).re (L / 2) with hwL | hwL
  · obtain ⟨R, hR⟩ := hS hw.1
    exact mem_iUnion.2 ⟨R, mem_plumbedTruncation_iff.2 (Or.inl ⟨hR, hwL⟩)⟩
  · -- Beyond the middle of the neck, `w` is the image of `(w - c_q) / ψ'`.
    obtain ⟨R, hR⟩ := hS (q.sub_endCenter_div_plumbingFactor_ne_zero_and_ne_one L hw)
    refine mem_iUnion.2 ⟨R, mem_plumbedTruncation_iff.2 (Or.inr ⟨_, hR, ?_,
      q.plumbingMap_sub_endCenter_div L w⟩)⟩
    rw [re_endCoord_inf_sub_endCenter_div q L (ne_endCenter hw.1 q)]
    linarith

/-- In the real coordinates, the truncations `Σ_R` exhaust the plumbed four-punctured sphere. -/
theorem iUnion_preimage_plumbedTruncation {q : Puncture} (hq : q ≠ inf) {L : ℝ} (hL : 0 < L) :
    ⋃ R, Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L R =
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
  rw [← preimage_iUnion, iUnion_plumbedTruncation hq hL]
  rfl

/-- For `R > 0` and `L ≥ 0`, the boundary circle `±s = R` of an end `r ≠ q` of the receiving
sphere lies in the truncation `Σ_R` of the plumbed sphere. -/
theorem cylindricalEndLift_mem_plumbedTruncation {q r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (t : ℝ) :
    r.cylindricalEndLift (↑(r.endSign * R) + ↑t * Complex.I) ∈ q.plumbedTruncation L R := by
  have hpos : 0 < r.endSign * (r.endCoord
      (r.cylindricalEndLift (↑(r.endSign * R) + ↑t * Complex.I))).re := by
    simpa [← mul_assoc] using hR
  have h := endSign_mul_re_endCoord_nonpos hrq hpos
  rw [endSign_eq_one hq, one_mul] at h
  exact mem_plumbedTruncation_iff.2 (Or.inl ⟨cylindricalEndLift_mem_truncation r hR t, by linarith⟩)

/-- For `R > 0` and `L ≥ 0`, the image under the plumbing map of the boundary circle `s = R` of an
input end `r ≠ ∞` of the inserted sphere lies in the truncation `Σ_R` of the plumbed sphere. -/
theorem plumbingMap_cylindricalEndLift_mem_plumbedTruncation {q r : Puncture} (hr : r ≠ inf)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (t : ℝ) :
    q.plumbingMap L (r.cylindricalEndLift (↑R + ↑t * Complex.I)) ∈ q.plumbedTruncation L R := by
  have hmem := cylindricalEndLift_mem_truncation r hR t
  rw [endSign_eq_one hr, one_mul] at hmem
  have hpos : 0 < r.endSign * (r.endCoord (r.cylindricalEndLift (↑R + ↑t * Complex.I))).re := by
    simpa [endSign_eq_one hr] using hR
  have h := endSign_mul_re_endCoord_nonpos hr hpos
  rw [endSign_inf, neg_one_mul] at h
  exact mem_plumbedTruncation_iff.2 (Or.inr ⟨_, hmem, by linarith, rfl⟩)

/-- **Integrals over the plumbed truncations.** In the real coordinates, for any measure `μ`, the
lower Lebesgue integrals of a function `f : ℝ × ℝ → ℝ≥0∞` over the truncations `Σ_R` tend to its
integral over the plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}` as `R → ∞`. -/
theorem tendsto_setLIntegral_plumbedTruncation {q : Puncture} (hq : q ≠ inf) {L : ℝ} (hL : 0 < L)
    (μ : MeasureTheory.Measure (ℝ × ℝ)) (f : ℝ × ℝ → ENNReal) :
    Filter.Tendsto
      (fun R ↦ ∫⁻ z in Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L R, f z ∂μ)
      Filter.atTop (nhds (∫⁻ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, f z ∂μ)) := by
  have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ.withDensity f)
    (s := fun R ↦ Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L R)
    fun _ _ hR ↦ preimage_mono (plumbedTruncation_mono q L hR)
  rw [iUnion_preimage_plumbedTruncation hq hL,
    MeasureTheory.withDensity_apply f (isOpen_plumbedSphere q L).measurableSet] at h
  exact h.congr fun R ↦
    MeasureTheory.withDensity_apply f (measurableSet_preimage_plumbedTruncation q L R)

end TauCeti.ThricePuncturedSphere.Puncture
