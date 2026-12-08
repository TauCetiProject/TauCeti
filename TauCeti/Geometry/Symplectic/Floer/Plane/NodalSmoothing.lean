/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Smoothing the nodal pair of PSS planes

The composite of the two Piunikhin–Salamon–Schwarz maps, from Floer to Morse theory and back,
is compared with the identity of the Floer complex through a nodal correspondence: a positive
PSS plane `u₊`, with its input end at `∞`, and a negative PSS plane `u₋`, with its output end at
`∞`, whose poles `0` are mapped to the same point. Such a nodal pair is the limit of cylinders,
obtained by gluing the two punctured pole discs along `z₊ z₋ = τ` for a gluing parameter
`τ > 0`. This file constructs the coordinates of this smoothing and the Hamiltonian perturbation
data of the resulting family of cylinders.

**Coordinates.** On the punctured planes write `z₊ = exp (2π (s₊ + i t₊))` and
`z₋ = exp (-2π (s₋ + i t₋))`: these are the end lifts of the two planes
(`TauCeti.Floer.PSSPlane.cylindricalEndLift`), here read near the poles. Their product is the end
lift of the positive plane at `(s₊ - s₋) + i (t₊ - t₋)`
(`TauCeti.Floer.PSSPlane.cylindricalEndLift_positive_mul_negative`), so for `τ > 0` the relation
`z₊ z₋ = τ` holds exactly when `t₊ ≡ t₋ (mod 1)` and `s₊ - s₋ = log τ / (2π)`
(`TauCeti.Floer.PSSPlane.cylindricalEndLift_positive_mul_negative_eq_ofReal_iff`). The smoothed
surface is the punctured plane `ℂ ∖ {0}` with the coordinate `w = z₊` of the positive plane; the
point `w` is the point `τ / w` of the negative plane
(`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative_endCoord_positive_sub`). In the cylinder
coordinates `w = exp (2π (s + i t))` it is a cylinder whose end `s → ∞` is the input end of the
positive plane and whose end `s → -∞` is the output end of the negative plane. For
`c = log τ / (2π) ≤ 2`, the pole discs `s ≤ 1` of the positive plane and `s ≥ c - 1` of the
negative plane overlap in the neck `c - 1 ≤ s ≤ 1` of length `2 - c`, where the smoothed datum
below vanishes. The neck becomes infinitely long as `τ → 0`: the nodal pair is the infinite-neck
limit.

**The perturbation data.** For a period-one Hamiltonian `H`, the perturbation of each plane is
`β(ε s - 1) H(t) dt` in its own end coordinates (`TauCeti.Floer.PSSPlane.perturbation`), for the
smooth transition `β` from `0` on `(-∞, 0]` to `1` on `[1, ∞)`. With `c = log τ / (2π)` the
smoothed datum (`TauCeti.Floer.nodalSmoothingPerturbation`) is `κ(c, s) H(t) dt`, with the
coefficient (`TauCeti.Floer.nodalSmoothingCoeff`)

`κ(c, s) = 1 - (1 - β(s - 1)) (1 - β(c - s - 1))`.

* **Smoothing the nodal pair.** Pulled back along the gluing map `w ↦ τ / w`, the datum of the
  negative plane is `β(c - s - 1) H(t) dt` in the coordinates of the positive plane
  (`TauCeti.Floer.PSSPlane.perturbation_negative_div_apply`). For `τ ≤ exp (4π)` the two cutoffs
  have disjoint supports and the smoothed datum is the sum of the datum of the positive plane and
  of this pullback (`TauCeti.Floer.nodalSmoothingPerturbation_apply_eq_add`). Where
  `τ ≤ exp (2π) ‖w‖` it is the datum of the positive plane
  (`TauCeti.Floer.nodalSmoothingPerturbation_eq_perturbation_positive`), and where
  `τ ≤ exp (2π) ‖z‖` for the point `z = τ / w` of the negative plane, it is, read in the
  coordinate `z`, the datum of the negative plane
  (`TauCeti.Floer.nodalSmoothingPerturbation_div_apply_eq_perturbation_negative`). So as `τ → 0`
  the data converge, at every point of either punctured plane, to the data of the nodal pair
  (`TauCeti.Floer.eventually_nodalSmoothingPerturbation_eq_perturbation_positive`,
  `TauCeti.Floer.eventually_nodalSmoothingPerturbation_div_apply_eq_perturbation_negative`).
* **Deformation to the identity.** For `τ ≥ exp (8π)` the datum is the `s`-independent datum
  `H(t) dt` (`TauCeti.Floer.nodalSmoothingPerturbation_of_exp_le`), whose continuation map is the
  identity of the Floer complex. So the family over the whole positive ray `τ ∈ (0, ∞)` joins the
  nodal pair at `τ → 0` to the identity continuation datum.
* **Ends.** For every `τ > 0` the datum is `H(t) dt` on both ends, for `s ≥ 2`
  (`TauCeti.Floer.nodalSmoothingPerturbation_of_two_le_re`) and for `s ≤ c - 2`
  (`TauCeti.Floer.nodalSmoothingPerturbation_of_re_le`): every member is a continuation datum from
  `H` to `H`.
* **Smoothness.** The datum is smooth jointly in `τ > 0`, the point `w ≠ 0` of the cylinder and
  the target point (`TauCeti.Floer.contMDiffAt_nodalSmoothingPerturbation`).

In the comparison of the composite of the PSS maps with the identity, the interval of gluing
parameters is oriented by decreasing `τ`, so that the nodal end `τ → 0` is its positive boundary.

## Main definitions

* `TauCeti.Floer.nodalSmoothingCoeff`: the coefficient `κ(c, s)`.
* `TauCeti.Floer.nodalSmoothingPerturbation`: the perturbation datum of the cylinder smoothing
  the nodal pair with gluing parameter `τ`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, §4,
  on the composite of the PSS maps and the identity.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 12, on
  Floer homology and the PSS isomorphism.
-/

public noncomputable section

open Set Real Manifold Topology Filter

namespace TauCeti.Floer

namespace PSSPlane

/-! ### The coordinates of the smoothing -/

/-- **The product of the two end lifts.** The end lift of the positive plane at `z` times the end
lift of the negative plane at `z'` is the end lift of the positive plane at `z - z'`. -/
theorem cylindricalEndLift_positive_mul_negative (z z' : ℂ) :
    positive.cylindricalEndLift z * negative.cylindricalEndLift z' =
      positive.cylindricalEndLift (z - z') := by
  rw [cylindricalEndLift_negative]
  simp only [cylindricalEndLift_def, ← Complex.exp_add]
  congr 1
  ring

/-- **The fibre of the end lift over a positive real.** For `τ > 0` the end lift of the positive
plane takes the value `τ` exactly at the points with `s = log τ / (2π)` and integer `t`. -/
theorem cylindricalEndLift_positive_eq_ofReal_iff {τ : ℝ} (hτ : 0 < τ) {z : ℂ} :
    positive.cylindricalEndLift z = τ ↔ z.re = Real.log τ / (2 * π) ∧ ∃ k : ℤ, z.im = k := by
  have hτ' : (τ : ℂ) = Complex.exp ((Real.log τ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hτ]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  rw [cylindricalEndLift_def, hτ', Complex.exp_eq_exp_iff_exists_int, endSign_positive, mul_one]
  constructor
  · rintro ⟨n, hn⟩
    have hre : 2 * π * z.re = Real.log τ := by simpa using congrArg Complex.re hn
    have him : 2 * π * z.im = 2 * π * n := by simpa [mul_comm] using congrArg Complex.im hn
    exact ⟨(eq_div_iff hπ).2 (by rw [← hre, mul_comm]), n, mul_left_cancel₀ hπ him⟩
  · rintro ⟨hre, n, him⟩
    refine ⟨n, Complex.ext ?_ ?_⟩
    · simp [hre, mul_div_cancel₀ _ hπ]
    · simp [him, mul_comm]

/-- **The gluing relation `z₊ z₋ = τ`.** For `τ > 0`, the points `z₊ = exp (2π (s₊ + i t₊))` of
the positive plane and `z₋ = exp (-2π (s₋ + i t₋))` of the negative plane, the end lifts of
`z = s₊ + i t₊` and `z' = s₋ + i t₋`, satisfy `z₊ z₋ = τ` exactly when `s₊ - s₋ = log τ / (2π)`
and `t₊ ≡ t₋ (mod 1)`. As `τ → 0` the shift `log τ / (2π)` tends to `-∞`: the neck in which the
two pole discs overlap becomes infinitely long. -/
theorem cylindricalEndLift_positive_mul_negative_eq_ofReal_iff {τ : ℝ} (hτ : 0 < τ)
    {z z' : ℂ} :
    positive.cylindricalEndLift z * negative.cylindricalEndLift z' = τ ↔
      z.re - z'.re = Real.log τ / (2 * π) ∧ ∃ k : ℤ, z.im - z'.im = k := by
  rw [cylindricalEndLift_positive_mul_negative, cylindricalEndLift_positive_eq_ofReal_iff hτ,
    Complex.sub_re, Complex.sub_im]

/-- **The point `w` of the smoothed cylinder is the point `τ / w` of the negative plane.** In the
end coordinates, the point `w ≠ 0` of the positive plane with coordinates `(s, t)` is glued to the
point of the negative plane with coordinates `(s - log τ / (2π), t)`, which is `τ / w`. -/
theorem cylindricalEndLift_negative_endCoord_positive_sub {τ : ℝ} (hτ : 0 < τ) {w : ℂ}
    (hw : w ≠ 0) :
    negative.cylindricalEndLift (positive.endCoord w - (Real.log τ / (2 * π) : ℝ)) = τ / w := by
  have h := cylindricalEndLift_positive_mul_negative (positive.endCoord w)
    (positive.endCoord w - (Real.log τ / (2 * π) : ℝ))
  have hc : positive.cylindricalEndLift ((Real.log τ / (2 * π) : ℝ) : ℂ) = τ :=
    (cylindricalEndLift_positive_eq_ofReal_iff hτ).2
      ⟨Complex.ofReal_re _, 0, by rw [Complex.ofReal_im, Int.cast_zero]⟩
  rw [cylindricalEndLift_endCoord _ hw, sub_sub_cancel, hc] at h
  rw [eq_div_iff hw, mul_comm]
  exact h

/-- The longitudinal coordinate of the point `τ / w` of the negative plane is the longitudinal
coordinate of `w` on the positive plane shifted by `-log τ / (2π)`. -/
theorem re_endCoord_negative_div {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : w ≠ 0) :
    (negative.endCoord (τ / w)).re = (positive.endCoord w).re - Real.log τ / (2 * π) := by
  rw [← cylindricalEndLift_negative_endCoord_positive_sub hτ hw, re_endCoord_cylindricalEndLift,
    Complex.sub_re, Complex.ofReal_re]

/-- A point `w` with `τ ≤ exp (2π) ‖w‖`, for `τ > 0`, has longitudinal coordinate at least
`log τ / (2π) - 1` on the positive plane. -/
theorem log_div_two_pi_sub_one_le_re_endCoord_positive {τ : ℝ} (hτ : 0 < τ) {w : ℂ}
    (hw : τ ≤ Real.exp (2 * π) * ‖w‖) : Real.log τ / (2 * π) - 1 ≤ (positive.endCoord w).re := by
  refine le_re_endCoord_positive_of_le_norm ?_
  rw [mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_one, Real.exp_sub, Real.exp_log hτ,
    div_le_iff₀' (Real.exp_pos _)]
  exact hw

/-- A family of period one in the angular coordinate takes the same value at the angular
coordinate of the point `τ / w` of the negative plane as at the angular coordinate of `w` on the
positive plane. -/
theorem apply_im_endCoord_negative_div {α : Type*} {f : ℝ → α} (hf : Function.Periodic f 1)
    {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : w ≠ 0) :
    f (negative.endCoord (τ / w)).im = f (positive.endCoord w).im := by
  rw [← cylindricalEndLift_negative_endCoord_positive_sub hτ hw,
    apply_im_endCoord_cylindricalEndLift hf, Complex.sub_im, Complex.ofReal_im, sub_zero]

/-- **The angular forms match under the gluing.** The pullback of the angular form `dt` of the
negative plane along `w ↦ τ / w`, whose differential is `v ↦ -τ v / w²`, is the angular form of
the positive plane. -/
theorem endAngularForm_negative_div {τ : ℝ} (hτ : τ ≠ 0) {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    negative.endAngularForm (τ / w) (-(τ / w ^ 2) * v) = positive.endAngularForm w v := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [endAngularForm_apply, endAngularForm_apply, endSign_negative, endSign_positive]
  congr 1
  push_cast
  field_simp

variable {M : Type*} {H : ℝ → M → ℝ}

/-- **The datum of the negative plane read on the positive plane.** For `τ > 0`, the pullback of
the datum of the negative plane along the gluing map `w ↦ τ / w`, whose differential is
`v ↦ -τ v / w²`, is `β(log τ / (2π) - s - 1) H(t) dt` in the end coordinates `(s, t)` of `w` on
the positive plane. -/
theorem perturbation_negative_div_apply (hH : Function.Periodic H 1) {τ : ℝ} (hτ : 0 < τ)
    {w : ℂ} (hw : w ≠ 0) (x : M) (v : ℂ) :
    negative.perturbation H (τ / w) x (-(τ / w ^ 2) * v) =
      smoothTransition (Real.log τ / (2 * π) - (positive.endCoord w).re - 1) *
        H (positive.endCoord w).im x * positive.endAngularForm w v := by
  have hs : negative.endSign * (negative.endCoord (τ / w)).re - 1 =
      Real.log τ / (2 * π) - (positive.endCoord w).re - 1 := by
    rw [re_endCoord_negative_div hτ hw, endSign_negative]
    ring
  rw [perturbation_def, smul_apply, endAngularForm_negative_div hτ.ne' hw, hs,
    congrFun (apply_im_endCoord_negative_div hH hτ hw) x, smul_eq_mul]

end PSSPlane

open PSSPlane

/-! ### The coefficient of the smoothed datum -/

/-- The coefficient `κ(c, s) = 1 - (1 - β(s - 1)) (1 - β(c - s - 1))` of the datum on the cylinder
smoothing the nodal pair of PSS planes with gluing parameter `τ = exp (2π c)`, for the smooth
transition `β` from `0` on `(-∞, 0]` to `1` on `[1, ∞)`. -/
def nodalSmoothingCoeff (c s : ℝ) : ℝ :=
  1 - (1 - smoothTransition (s - 1)) * (1 - smoothTransition (c - s - 1))

theorem nodalSmoothingCoeff_def (c s : ℝ) :
    nodalSmoothingCoeff c s =
      1 - (1 - smoothTransition (s - 1)) * (1 - smoothTransition (c - s - 1)) :=
  (rfl)

/-- **For a long neck the coefficient is the sum of the cutoffs of the two planes.** For `c ≤ 2`
the cutoffs `β(s - 1)` and `β(c - s - 1)` have disjoint supports, and the coefficient is their
sum. -/
theorem nodalSmoothingCoeff_of_le_two {c : ℝ} (hc : c ≤ 2) (s : ℝ) :
    nodalSmoothingCoeff c s = smoothTransition (s - 1) + smoothTransition (c - s - 1) := by
  rcases le_or_gt s 1 with hs | hs
  · rw [nodalSmoothingCoeff_def, smoothTransition.zero_of_nonpos (by linarith : s - 1 ≤ 0)]
    ring
  · rw [nodalSmoothingCoeff_def, smoothTransition.zero_of_nonpos (by linarith : c - s - 1 ≤ 0)]
    ring

/-- The coefficient is `1` on the end `s ≥ 2` of the positive plane. -/
theorem nodalSmoothingCoeff_of_two_le (c : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    nodalSmoothingCoeff c s = 1 := by
  rw [nodalSmoothingCoeff_def, smoothTransition.one_of_one_le (by linarith : 1 ≤ s - 1)]
  ring

/-- The coefficient is `1` on the end `s ≤ c - 2` of the negative plane. -/
theorem nodalSmoothingCoeff_of_le_sub_two {c s : ℝ} (hs : s ≤ c - 2) :
    nodalSmoothingCoeff c s = 1 := by
  rw [nodalSmoothingCoeff_def, smoothTransition.one_of_one_le (by linarith : 1 ≤ c - s - 1)]
  ring

/-- **For a short neck the coefficient is constant.** For `c ≥ 4` the two ends cover the whole
cylinder and the coefficient is `1` everywhere. -/
theorem nodalSmoothingCoeff_of_four_le {c : ℝ} (hc : 4 ≤ c) (s : ℝ) :
    nodalSmoothingCoeff c s = 1 := by
  rcases le_total 2 s with hs | hs
  · exact nodalSmoothingCoeff_of_two_le c hs
  · exact nodalSmoothingCoeff_of_le_sub_two (by linarith)

/-- The coefficient is smooth jointly in the neck parameter and the longitudinal coordinate. -/
theorem contDiff_nodalSmoothingCoeff {n : ℕ∞} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ nodalSmoothingCoeff q.1 q.2) := by
  simp only [nodalSmoothingCoeff_def]
  exact contDiff_const.sub ((contDiff_const.sub (smoothTransition.contDiff.comp
    (contDiff_snd.sub contDiff_const))).mul (contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_snd).sub contDiff_const))))

/-! ### The perturbation datum of the smoothed cylinder -/

/-- **The neck parameter is at most `c` exactly below the threshold `exp (2π c)`.** For a gluing
parameter `τ > 0`, the neck parameter `log τ / (2π)` is at most `c` exactly when
`τ ≤ exp (2π c)`. -/
private theorem log_div_two_pi_le_iff {τ : ℝ} (hτ : 0 < τ) {c : ℝ} :
    Real.log τ / (2 * π) ≤ c ↔ τ ≤ Real.exp (2 * π * c) := by
  rw [div_le_iff₀ Real.two_pi_pos, mul_comm c, Real.log_le_iff_le_exp hτ]

/-- **The neck parameter is at least `c` exactly above the threshold `exp (2π c)`.** For a
gluing parameter `τ > 0`, the neck parameter `log τ / (2π)` is at least `c` exactly when
`exp (2π c) ≤ τ`. -/
private theorem le_log_div_two_pi_iff {τ : ℝ} (hτ : 0 < τ) {c : ℝ} :
    c ≤ Real.log τ / (2 * π) ↔ Real.exp (2 * π * c) ≤ τ := by
  rw [le_div_iff₀ Real.two_pi_pos, mul_comm c, Real.le_log_iff_exp_le hτ]

variable {M : Type*}

/-- **The perturbation datum of the cylinder smoothing the nodal pair of PSS planes.** For the
gluing parameter `τ > 0` and a period-one Hamiltonian `H`, at the point `w ≠ 0` of the smoothed
cylinder, in the coordinate of the positive plane, and at `x ∈ M`, it is the covector
`κ(log τ / (2π), s) H(t, x) dt`, for the end coordinates `(s, t)` of `w` on the positive plane. -/
def nodalSmoothingPerturbation (τ : ℝ) (H : ℝ → M → ℝ) (w : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (nodalSmoothingCoeff (Real.log τ / (2 * π)) (positive.endCoord w).re *
    H (positive.endCoord w).im x) • positive.endAngularForm w

theorem nodalSmoothingPerturbation_def (τ : ℝ) (H : ℝ → M → ℝ) (w : ℂ) (x : M) :
    nodalSmoothingPerturbation τ H w x =
      (nodalSmoothingCoeff (Real.log τ / (2 * π)) (positive.endCoord w).re *
        H (positive.endCoord w).im x) • positive.endAngularForm w :=
  (rfl)

variable {H : ℝ → M → ℝ}

/-- **The smoothed datum on the cylinder.** Pulled back along the end lift
`w = exp (2π (s + i t))`, the datum is `κ(log τ / (2π), s) H(t) dt`: it sends a tangent vector `v`
of the cylinder to `Im v · κ(log τ / (2π), s) H(t)`. -/
theorem nodalSmoothingPerturbation_cylindricalEndLift (hH : Function.Periodic H 1) (τ : ℝ)
    (z : ℂ) (x : M) (v : ℂ) :
    nodalSmoothingPerturbation τ H (positive.cylindricalEndLift z) x
        (deriv positive.cylindricalEndLift z * v) =
      v.im * (nodalSmoothingCoeff (Real.log τ / (2 * π)) z.re * H z.im x) := by
  rw [nodalSmoothingPerturbation_def, smul_apply,
    endAngularForm_cylindricalEndLift, re_endCoord_cylindricalEndLift,
    apply_im_endCoord_cylindricalEndLift (f := fun t ↦ H t x) (fun t ↦ congrFun (hH t) x),
    smul_eq_mul, mul_comm]

/-- **The smoothed datum is the sum of the data of the two planes.** For `0 < τ ≤ exp (4π)`, at a
point `w ≠ 0`, the datum is the datum of the positive plane at `w` plus the pullback, along the
gluing map `w ↦ τ / w` with differential `v ↦ -τ v / w²`, of the datum of the negative plane. -/
theorem nodalSmoothingPerturbation_apply_eq_add (hH : Function.Periodic H 1) {τ : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ Real.exp (4 * π)) {w : ℂ} (hw : w ≠ 0) (x : M) (v : ℂ) :
    nodalSmoothingPerturbation τ H w x v =
      positive.perturbation H w x v + negative.perturbation H (τ / w) x (-(τ / w ^ 2) * v) := by
  have hc : Real.log τ / (2 * π) ≤ 2 := (log_div_two_pi_le_iff hτ).2 (hτ₁.trans_eq (by ring_nf))
  rw [perturbation_negative_div_apply hH hτ hw, nodalSmoothingPerturbation_def, smul_apply,
    nodalSmoothingCoeff_of_le_two hc, perturbation_def, smul_apply, endSign_positive, one_mul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **On the positive side the smoothed datum is the datum of the positive plane.** For `τ > 0`,
at every point `w` with `τ ≤ exp (2π) ‖w‖`, that is on the side `s ≥ log τ / (2π) - 1` of the
cylinder, where the pullback of the datum of the negative plane vanishes, the datum is the datum
of the positive plane. -/
theorem nodalSmoothingPerturbation_eq_perturbation_positive {τ : ℝ} (hτ : 0 < τ) {w : ℂ}
    (hw : τ ≤ Real.exp (2 * π) * ‖w‖) (x : M) :
    nodalSmoothingPerturbation τ H w x = positive.perturbation H w x := by
  have hb : Real.log τ / (2 * π) - (positive.endCoord w).re - 1 ≤ 0 := by
    linarith [log_div_two_pi_sub_one_le_re_endCoord_positive hτ hw]
  rw [nodalSmoothingPerturbation_def, nodalSmoothingCoeff_def, smoothTransition.zero_of_nonpos hb,
    perturbation_def, endSign_positive, one_mul]
  congr 1
  ring

/-- **On the negative side the smoothed datum is the datum of the negative plane.** For `τ > 0`
and a point `z` of the negative plane with `τ ≤ exp (2π) ‖z‖`, so that `τ / z` lies on the side
`s ≤ 1` of the cylinder (the pole disc of the positive plane), where the datum of the positive
plane vanishes, the pullback of the smoothed datum along the gluing map `z ↦ τ / z` is the datum
of the negative plane at `z`. -/
theorem nodalSmoothingPerturbation_div_apply_eq_perturbation_negative
    (hH : Function.Periodic H 1) {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : τ ≤ Real.exp (2 * π) * ‖z‖) (x : M) (v : ℂ) :
    nodalSmoothingPerturbation τ H (τ / z) x (-(τ / z ^ 2) * v) =
      negative.perturbation H z x v := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hz₀ : 0 < ‖z‖ := pos_of_mul_pos_right (hτ.trans_le hz) (Real.exp_pos _).le
  have hz₀' : z ≠ 0 := norm_pos_iff.1 hz₀
  have hn : ‖(τ : ℂ) / z‖ ≤ Real.exp (2 * π * 1) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le, mul_one, div_le_iff₀ hz₀]
    exact hz
  have ha : (positive.endCoord (τ / z)).re - 1 ≤ 0 :=
    sub_nonpos.2 (re_endCoord_positive_le_of_norm_le zero_le_one hn)
  have hv : -((τ : ℂ) / ((τ : ℂ) / z) ^ 2) * (-((τ : ℂ) / z ^ 2) * v) = v := by
    field_simp
  have key := perturbation_negative_div_apply hH hτ (div_ne_zero hτ' hz₀') x
    (-(τ / z ^ 2) * v)
  rw [div_div_cancel₀ hτ', hv] at key
  rw [key, nodalSmoothingPerturbation_def, smul_apply, nodalSmoothingCoeff_def,
    smoothTransition.zero_of_nonpos ha, smul_eq_mul]
  ring

/-- **The nodal pair is the limit on the positive plane.** At every point `w ≠ 0` of the positive
plane, the smoothed datum is the datum of the positive plane for every small enough `τ > 0`. -/
theorem eventually_nodalSmoothingPerturbation_eq_perturbation_positive {w : ℂ} (hw : w ≠ 0)
    (x : M) :
    ∀ᶠ τ in 𝓝[>] 0, nodalSmoothingPerturbation τ H w x = positive.perturbation H w x := by
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < Real.exp (2 * π) * ‖w‖)] with τ ⟨hτ, hτ'⟩
  exact nodalSmoothingPerturbation_eq_perturbation_positive hτ hτ' x

/-- **The nodal pair is the limit on the negative plane.** At every point `z ≠ 0` of the negative
plane, the pullback of the smoothed datum along the gluing map `z ↦ τ / z` is the datum of the
negative plane for every small enough `τ > 0`. -/
theorem eventually_nodalSmoothingPerturbation_div_apply_eq_perturbation_negative
    (hH : Function.Periodic H 1) {z : ℂ} (hz : z ≠ 0) (x : M) (v : ℂ) :
    ∀ᶠ τ in 𝓝[>] 0, nodalSmoothingPerturbation τ H (τ / z) x (-(τ / z ^ 2) * v) =
      negative.perturbation H z x v := by
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < Real.exp (2 * π) * ‖z‖)] with τ ⟨hτ, hτ'⟩
  exact nodalSmoothingPerturbation_div_apply_eq_perturbation_negative hH hτ hτ' x v

/-- **For a large gluing parameter the smoothed datum is `s`-independent.** For `τ ≥ exp (8π)`
the datum is `H(t) dt` on the whole cylinder: the datum whose continuation map is the identity of
the Floer complex. -/
theorem nodalSmoothingPerturbation_of_exp_le {τ : ℝ} (hτ : Real.exp (8 * π) ≤ τ) (w : ℂ)
    (x : M) :
    nodalSmoothingPerturbation τ H w x =
      H (positive.endCoord w).im x • positive.endAngularForm w := by
  have hc : 4 ≤ Real.log τ / (2 * π) := (le_log_div_two_pi_iff ((Real.exp_pos _).trans_le hτ)).2
    ((by ring_nf : Real.exp (2 * π * 4) = Real.exp (8 * π)).trans_le hτ)
  rw [nodalSmoothingPerturbation_def, nodalSmoothingCoeff_of_four_le hc, one_mul]

/-- **The smoothed datum is `H(t) dt` on the input end.** On the part `s ≥ 2` of the cylinder, the
datum is the angular form scaled by `H` at the angular coordinate. -/
theorem nodalSmoothingPerturbation_of_two_le_re (τ : ℝ) {w : ℂ}
    (hw : 2 ≤ (positive.endCoord w).re) (x : M) :
    nodalSmoothingPerturbation τ H w x =
      H (positive.endCoord w).im x • positive.endAngularForm w := by
  rw [nodalSmoothingPerturbation_def, nodalSmoothingCoeff_of_two_le _ hw, one_mul]

/-- **The smoothed datum is `H(t) dt` on the output end.** On the part `s ≤ log τ / (2π) - 2` of
the cylinder, the datum is the angular form scaled by `H` at the angular coordinate. -/
theorem nodalSmoothingPerturbation_of_re_le {τ : ℝ} {w : ℂ}
    (hw : (positive.endCoord w).re ≤ Real.log τ / (2 * π) - 2) (x : M) :
    nodalSmoothingPerturbation τ H w x =
      H (positive.endCoord w).im x • positive.endAngularForm w := by
  rw [nodalSmoothingPerturbation_def, nodalSmoothingCoeff_of_le_sub_two hw, one_mul]

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- **The family of smoothed data is smooth.** For a Hamiltonian of period one which is `C^n` on
`ℝ × M`, the datum is `C^n` jointly in the gluing parameter `τ > 0`, the point `w ≠ 0` of the
smoothed cylinder and the target point. -/
theorem contMDiffAt_nodalSmoothingPerturbation {n : ℕ∞} (hH : Function.Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (Function.uncurry H)) {τ : ℝ} (hτ : 0 < τ)
    {w : ℂ} (hw : w ≠ 0) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun q : (ℝ × ℂ) × M ↦ nodalSmoothingPerturbation q.1.1 H q.1.2 q.2) ((τ, w), x) := by
  have hfst : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod I) 𝓘(ℝ, ℝ × ℂ) n (fun q : (ℝ × ℂ) × M ↦ q.1) :=
    contMDiff_fst
  have hw' : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod I) 𝓘(ℝ, ℂ) n (fun q : (ℝ × ℂ) × M ↦ q.1.2) :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).contMDiff.comp hfst
  -- The coefficient, as a function of the gluing parameter and the point of the cylinder.
  have hκ : ContDiffAt ℝ n (fun q : ℝ × ℂ ↦
      nodalSmoothingCoeff (Real.log q.1 / (2 * π)) (positive.endCoord q.2).re) (τ, w) := by
    have h₁ : ContDiffAt ℝ n (fun q : ℝ × ℂ ↦ Real.log q.1 / (2 * π)) (τ, w) :=
      ((Real.contDiffAt_log.2 hτ.ne').comp (τ, w) contDiffAt_fst).div_const _
    have h₂ : ContDiffAt ℝ n (fun q : ℝ × ℂ ↦ (positive.endCoord q.2).re) (τ, w) :=
      ContDiffAt.comp (g := fun w : ℂ ↦ (positive.endCoord w).re) (τ, w)
        (positive.contDiffAt_re_endCoord hw) contDiffAt_snd
    have h₁₂ : ContDiffAt ℝ n (fun q : ℝ × ℂ ↦
        (Real.log q.1 / (2 * π), (positive.endCoord q.2).re)) (τ, w) := h₁.prodMk h₂
    have h₃ : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ nodalSmoothingCoeff q.1 q.2)
        (Real.log τ / (2 * π), (positive.endCoord w).re) :=
      contDiff_nodalSmoothingCoeff.contDiffAt
    exact ContDiffAt.comp (g := fun q : ℝ × ℝ ↦ nodalSmoothingCoeff q.1 q.2) (τ, w) h₃ h₁₂
  have hsnd : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod I) (𝓘(ℝ, ℂ).prod I) n
      (fun q : (ℝ × ℂ) × M ↦ (q.1.2, q.2)) :=
    hw'.prodMk contMDiff_snd
  have hHt : ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod I) 𝓘(ℝ, ℝ) n
      (fun q : (ℝ × ℂ) × M ↦ H (positive.endCoord q.1.2).im q.2) ((τ, w), x) :=
    (positive.contMDiffAt_comp_im_endCoord hH hHs hw x).comp ((τ, w), x) hsnd.contMDiffAt
  have hα : ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun q : (ℝ × ℂ) × M ↦ positive.endAngularForm q.1.2) ((τ, w), x) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := positive.endAngularForm) _
      (positive.contDiffAt_endAngularForm hw).contMDiffAt hw'.contMDiffAt
  have hκ' : ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod I) 𝓘(ℝ, ℝ) n
      (fun q : (ℝ × ℂ) × M ↦
        nodalSmoothingCoeff (Real.log q.1.1 / (2 * π)) (positive.endCoord q.1.2).re)
      ((τ, w), x) :=
    ContMDiffAt.comp (g := fun q : ℝ × ℂ ↦
      nodalSmoothingCoeff (Real.log q.1 / (2 * π)) (positive.endCoord q.2).re) ((τ, w), x)
      hκ.contMDiffAt hfst.contMDiffAt
  exact (hκ'.smul hHt).smul hα

end TauCeti.Floer
