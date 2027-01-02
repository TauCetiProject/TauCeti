/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Open sectors about a ray in the Borel plane

In the Borel–Laplace method a function `ϕ` of the Borel variable `ξ` (a minor, or a Borel
transform) is integrated along the ray of argument `θ`. The method asks that `ϕ` continue
holomorphically to an open sector about that ray, with exponential growth there. This file
defines that sector,
`rayNbhd θ δ = {ξ ≠ 0 | |arg (ξ e^{-iθ})| < δ}`,
the points of argument within `δ` of `θ`. The point `0` is excluded, so that the condition does
not depend on the junk value `arg 0 = 0`. For `δ > π` the sector is the punctured plane
(`TauCeti.rayNbhd_eq_compl_singleton_of_pi_lt`).

The sector is a cone: it is stable under multiplication by positive reals
(`TauCeti.ofReal_mul_mem_rayNbhd_iff`). So its union with a disc about `0` is star-shaped
about `0` (`TauCeti.starConvex_ball_union_rayNbhd`), which is what makes the convolution of two
functions holomorphic there a holomorphic function there.

## Main definitions

* `TauCeti.rayNbhd θ δ`: the open sector of half-opening `δ` about the ray of argument `θ`,
  without its vertex `0`.

## Main results

* `TauCeti.isOpen_rayNbhd`: the sector is open, for every `δ`.
* `TauCeti.rayNbhd_mono`, `TauCeti.mul_cexp_mem_rayNbhd_iff`: the sector grows with `δ`, and
  rotating by `φ` moves the sector about `θ` to the sector about `θ + φ`.
* `TauCeti.ofReal_mul_mem_rayNbhd_iff`: the sector is a cone.
* `TauCeti.ofReal_mul_cexp_mem_rayNbhd`, `TauCeti.ofReal_mul_cexp_mem_rayNbhd_iff`: the sector
  contains the open ray of every argument within `δ` of `θ`, and for arguments within `π` of `θ`
  no other open ray.
* `TauCeti.starConvex_ball_union_rayNbhd`: the union of a disc about `0` with the sector is
  star-shaped about `0`.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Definition 5.3.6, p. 152.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti

/-- The open sector `{ξ ≠ 0 | |arg (ξ e^{-iθ})| < δ}` of half-opening `δ` about the ray of
argument `θ` in the Borel plane. Its vertex `0` is excluded. -/
def rayNbhd (θ δ : ℝ) : Set ℂ :=
  {ξ | ξ ≠ 0 ∧ |arg (ξ * cexp (-(θ * I)))| < δ}

theorem mem_rayNbhd {θ δ : ℝ} {ξ : ℂ} :
    ξ ∈ rayNbhd θ δ ↔ ξ ≠ 0 ∧ |arg (ξ * cexp (-(θ * I)))| < δ :=
  Iff.rfl

@[simp]
theorem zero_notMem_rayNbhd (θ δ : ℝ) : (0 : ℂ) ∉ rayNbhd θ δ := fun h ↦ h.1 rfl

/-- A sector of nonpositive half-opening is empty. -/
theorem rayNbhd_eq_empty_of_nonpos {θ δ : ℝ} (hδ : δ ≤ 0) : rayNbhd θ δ = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ (abs_nonneg _).not_gt (h.2.trans_le hδ)

/-- A sector of half-opening larger than `π` is the punctured plane. -/
theorem rayNbhd_eq_compl_singleton_of_pi_lt {θ δ : ℝ} (hδ : π < δ) : rayNbhd θ δ = {0}ᶜ := by
  ext ξ
  simp only [mem_rayNbhd, mem_compl_iff, mem_singleton_iff, and_iff_left_iff_imp]
  exact fun _ ↦ (abs_arg_le_pi _).trans_lt hδ

/-- The sector `rayNbhd θ δ` is open. For `δ ≤ π` it is the preimage under the rotation by
`e^{-iθ}` of the open sector `{w ∈ slitPlane | |arg w| < δ}`; for `δ > π` it is the punctured
plane. -/
theorem isOpen_rayNbhd (θ δ : ℝ) : IsOpen (rayNbhd θ δ) := by
  rcases lt_or_ge π δ with hδ | hδ
  · rw [rayNbhd_eq_compl_singleton_of_pi_lt hδ]
    exact isOpen_compl_singleton
  have h : rayNbhd θ δ =
      (· * cexp (-(θ * I))) ⁻¹' {w : ℂ | w ∈ slitPlane ∧ |arg w| < δ} := by
    ext ξ
    simp only [mem_rayNbhd, mem_preimage, mem_ofPred_eq, mem_slitPlane_iff_arg]
    refine ⟨fun ⟨hξ, harg⟩ ↦ ⟨⟨fun h ↦ ?_, mul_ne_zero hξ (exp_ne_zero _)⟩, harg⟩,
      fun ⟨⟨_, h0⟩, harg⟩ ↦ ⟨left_ne_zero_of_mul h0, harg⟩⟩
    rw [h, abs_of_pos Real.pi_pos] at harg
    exact harg.not_ge hδ
  rw [h]
  exact (isOpen_slitPlane_inter_abs_arg_lt δ).preimage (by fun_prop)

/-- The sector `rayNbhd θ δ` grows with its half-opening `δ`. -/
theorem rayNbhd_mono (θ : ℝ) : Monotone (rayNbhd θ) :=
  fun _ _ hδ _ hξ ↦ ⟨hξ.1, hξ.2.trans_le hδ⟩

/-- Rotating by the angle `φ` maps the sector about the ray of argument `θ` onto the sector of the
same half-opening about the ray of argument `θ + φ`. -/
@[simp]
theorem mul_cexp_mem_rayNbhd_iff {θ φ δ : ℝ} {ξ : ℂ} :
    ξ * cexp (φ * I) ∈ rayNbhd (θ + φ) δ ↔ ξ ∈ rayNbhd θ δ := by
  have h : ξ * cexp (φ * I) * cexp (-((θ + φ : ℝ) * I)) = ξ * cexp (-(θ * I)) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  simp only [mem_rayNbhd, h, ne_eq, mul_eq_zero, exp_ne_zero, or_false]

/-- The sector `rayNbhd θ δ` is a cone: multiplying by a positive real keeps the argument. -/
@[simp]
theorem ofReal_mul_mem_rayNbhd_iff {θ δ r : ℝ} (hr : 0 < r) {ξ : ℂ} :
    (r : ℂ) * ξ ∈ rayNbhd θ δ ↔ ξ ∈ rayNbhd θ δ := by
  simp only [mem_rayNbhd, mul_assoc, arg_ofReal_mul hr, ne_eq, mul_eq_zero, ofReal_eq_zero,
    hr.ne', false_or]

/-- For `|α - θ| ≤ π`, the point `r e^{iα}` with `r > 0` lies in the sector `rayNbhd θ δ` exactly
when its argument `α` is within `δ` of `θ`. -/
theorem ofReal_mul_cexp_mem_rayNbhd_iff {θ α δ r : ℝ} (hr : 0 < r) (hα : |α - θ| ≤ π) :
    (r : ℂ) * cexp (α * I) ∈ rayNbhd θ δ ↔ |α - θ| < δ := by
  have h : (r : ℂ) * cexp (α * I) * cexp (-(θ * I)) = r * cexp ((α - θ : ℝ) * I) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  simp only [mem_rayNbhd, h, abs_arg_ofReal_mul_exp_mul_I hr hα, ne_eq, mul_eq_zero,
    ofReal_eq_zero, hr.ne', exp_ne_zero, or_self, not_false_eq_true, true_and]

/-- The sector `rayNbhd θ δ` contains the open ray `r e^{iα}`, `r > 0`, of every argument `α`
within `δ` of `θ`; in particular, for `δ > 0`, the open ray of argument `θ`. -/
theorem ofReal_mul_cexp_mem_rayNbhd {θ α δ r : ℝ} (hr : 0 < r) (hα : |α - θ| < δ) :
    (r : ℂ) * cexp (α * I) ∈ rayNbhd θ δ := by
  rcases le_or_gt |α - θ| π with hπ | hπ
  · exact (ofReal_mul_cexp_mem_rayNbhd_iff hr hπ).2 hα
  · rw [rayNbhd_eq_compl_singleton_of_pi_lt (hπ.trans hα)]
    exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)

/-- The union of a disc about `0` with a sector `rayNbhd θ δ` is star-shaped about `0`: the
disc is, and the sector is a cone. -/
theorem starConvex_ball_union_rayNbhd {R : ℝ} (hR : 0 < R) (θ δ : ℝ) :
    StarConvex ℝ 0 (Metric.ball (0 : ℂ) R ∪ rayNbhd θ δ) := by
  intro ξ hξ a b ha hb hab
  rcases hξ with hξ | hξ
  · exact Or.inl ((convex_ball 0 R).starConvex (Metric.mem_ball_self hR) hξ ha hb hab)
  rw [smul_zero, zero_add, real_smul]
  rcases hb.eq_or_lt with rfl | hb
  · exact Or.inl (by simpa using hR)
  · exact Or.inr ((ofReal_mul_mem_rayNbhd_iff hb).2 hξ)

end TauCeti
