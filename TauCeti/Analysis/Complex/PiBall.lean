/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Real and imaginary parts of complex vectors and polydiscs centred at real points

A ball in `ι → ℂ` for the sup norm is a polydisc: each coordinate of a point of `ball 0 r` has
modulus less than `r`. Taking real parts maps the polydisc `ball c r` into the ball of the same
radius around the real part of `c` in `ι → ℝ`. When its centre is a real point
`fun i ↦ (a i : ℂ)`, which complex conjugation fixes, the real part of a point of the polydisc,
viewed as a complex point, lies in the polydisc again.

## Main declarations

* `Filter.Tendsto.pi_nhds_of_re_im` gives convergence in the product topology on `ι → ℂ`
  from convergence of the real and imaginary parts, even for infinite `ι`.
* `Complex.pi_norm_div_lt_one_of_mem_ball`: every coordinate of a point of the polydisc
  `ball 0 r` has modulus less than `r`, so dividing it by `r` lands in the unit disc.
* `Complex.pi_star_ofReal`: complex conjugation fixes the real points of `ι → ℂ`.
* `Complex.pi_re_mem_ball`: the real part of a point of a polydisc lies in the real ball around
  the real part of its centre.
* `Complex.pi_ofReal_re_mem_ball`: for a real centre, the real part, viewed as a complex point,
  lies in the polydisc.
* `Complex.pi_ofReal_mem_iUnion_ball_iff`: the real points of a union of polydiscs centred at the
  points of `U ⊆ ι → ℝ`, whose real points lie in `U`, are exactly the points of `U`.
-/

public section

open Filter Topology in
/-- A family of complex vectors tends to `z` in the product topology if its real and imaginary
parts tend to those of `z`. -/
theorem Filter.Tendsto.pi_nhds_of_re_im {ι m : Type*} {l : Filter ι} {f : ι → m → ℂ} {z : m → ℂ}
    (hre : Tendsto (fun i j ↦ (f i j).re) l (𝓝 fun j ↦ (z j).re))
    (him : Tendsto (fun i j ↦ (f i j).im) l (𝓝 fun j ↦ (z j).im)) :
    Tendsto f l (𝓝 z) := by
  refine tendsto_pi_nhds.mpr fun j ↦ ?_
  have h := (tendsto_pi_nhds.mp hre j).ofReal.add
    ((tendsto_pi_nhds.mp him j).ofReal.mul_const Complex.I)
  simpa only [Complex.re_add_im] using h

open Metric Set

namespace Complex

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {r : ℝ} {z : ι → ℂ}

/-- Every coordinate of a point of the polydisc `ball 0 r`, divided by `r`, lies in the unit
disc. -/
theorem pi_norm_div_lt_one_of_mem_ball (hz : z ∈ ball 0 r) (i : ι) : ‖z i / r‖ < 1 := by
  have hr : 0 < r := pos_of_mem_ball hz
  rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
  exact (norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.1 hz)

omit [Fintype ι] in
/-- Complex conjugation fixes the real points of `ι → ℂ`. -/
@[simp]
theorem pi_star_ofReal (a : ι → ℝ) : star (fun i ↦ (a i : ℂ)) = fun i ↦ (a i : ℂ) :=
  funext fun i ↦ conj_ofReal (a i)

/-- The real part of a point of a polydisc centred at `c` lies in the ball of the same radius
around the real part of `c`. -/
theorem pi_re_mem_ball {c : ι → ℂ} (hz : z ∈ ball c r) :
    (fun i ↦ (z i).re) ∈ ball (fun i ↦ (c i).re) r := by
  have hr := pos_of_mem_ball hz
  rw [mem_ball, dist_pi_lt_iff hr] at hz ⊢
  intro i
  calc dist (z i).re (c i).re = |(z i - c i).re| := by simp [Real.dist_eq]
    _ ≤ ‖z i - c i‖ := abs_re_le_norm _
    _ < r := by simpa [dist_eq_norm] using hz i

/-- The real part of a point of a polydisc centred at a real point, viewed as a complex point,
lies in the polydisc. -/
theorem pi_ofReal_re_mem_ball (hz : z ∈ ball (fun i ↦ (a i : ℂ)) r) :
    (fun i ↦ ((z i).re : ℂ)) ∈ ball (fun i ↦ (a i : ℂ)) r := by
  have hre := pi_re_mem_ball hz
  rw [mem_ball, dist_pi_lt_iff (pos_of_mem_ball hz)] at hre ⊢
  simpa [isometry_ofReal.dist_eq] using hre

/-- The real points of a union of polydiscs of positive radii centred at the points of `U`, whose
real points lie in `U`, are exactly the points of `U`. -/
theorem pi_ofReal_mem_iUnion_ball_iff {U : Set (ι → ℝ)} {s : U → ℝ} (hs : ∀ x, 0 < s x)
    (hsU : ∀ x : U, ball (x : ι → ℝ) (s x) ⊆ U) {y : ι → ℝ} :
    (fun i ↦ (y i : ℂ)) ∈ ⋃ x : U, ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) (s x) ↔ y ∈ U := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hs _)⟩⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hy
  have hre := pi_re_mem_ball hx
  simp only [ofReal_re] at hre
  exact hsU x hre

end Complex
