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
(`TauCeti.rayNbhd_of_pi_lt`).

The sector is a cone: it is stable under multiplication by positive reals
(`TauCeti.ofReal_mul_mem_rayNbhd_iff`). So its union with a disc about `0` is star-shaped
about `0` (`TauCeti.starConvex_ball_union_rayNbhd`), which is what makes the convolution of two
functions holomorphic there a holomorphic function there.

## Main definitions

* `TauCeti.rayNbhd θ δ`: the open sector of half-opening `δ` about the ray of argument `θ`,
  without its vertex `0`.

## Main results

* `TauCeti.isOpen_rayNbhd`: the sector is open, for every `δ`.
* `TauCeti.ofReal_mul_mem_rayNbhd_iff`, `TauCeti.ofReal_mul_cexp_mem_rayNbhd`: the sector is a
  cone, and for `δ > 0` it contains the open ray of argument `θ`.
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
theorem rayNbhd_of_nonpos {θ δ : ℝ} (hδ : δ ≤ 0) : rayNbhd θ δ = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ (abs_nonneg _).not_gt (h.2.trans_le hδ)

/-- A sector of half-opening larger than `π` is the punctured plane. -/
theorem rayNbhd_of_pi_lt {θ δ : ℝ} (hδ : π < δ) : rayNbhd θ δ = {0}ᶜ := by
  ext ξ
  simp only [mem_rayNbhd, mem_compl_iff, mem_singleton_iff, and_iff_left_iff_imp]
  exact fun _ ↦ (abs_arg_le_pi _).trans_lt hδ

/-- The sector `rayNbhd θ δ` is open. For `δ ≤ π` it avoids the ray of argument `θ + π`, on
which `arg (ξ e^{-iθ})` jumps; for `δ > π` it is the punctured plane. -/
theorem isOpen_rayNbhd (θ δ : ℝ) : IsOpen (rayNbhd θ δ) := by
  rcases lt_or_ge π δ with hδ | hδ
  · rw [rayNbhd_of_pi_lt hδ]
    exact isOpen_compl_singleton
  rw [isOpen_iff_mem_nhds]
  rintro ξ ⟨hξ, harg⟩
  have hw : ξ * cexp (-(θ * I)) ∈ slitPlane := by
    refine mem_slitPlane_iff_arg.2 ⟨fun h ↦ ?_, mul_ne_zero hξ (exp_ne_zero _)⟩
    rw [h, abs_of_pos Real.pi_pos] at harg
    exact harg.not_ge hδ
  have hcont : ContinuousAt (fun ζ : ℂ ↦ |arg (ζ * cexp (-(θ * I)))|) ξ :=
    continuous_abs.continuousAt.comp
      ((continuousAt_arg hw).comp (f := fun ζ : ℂ ↦ ζ * cexp (-(θ * I))) (by fun_prop))
  exact Filter.inter_mem (isOpen_compl_singleton.mem_nhds hξ)
    (hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds harg))

/-- The sector `rayNbhd θ δ` is a cone: multiplying by a positive real keeps the argument. -/
theorem ofReal_mul_mem_rayNbhd_iff {θ δ r : ℝ} (hr : 0 < r) {ξ : ℂ} :
    (r : ℂ) * ξ ∈ rayNbhd θ δ ↔ ξ ∈ rayNbhd θ δ := by
  simp only [mem_rayNbhd, mul_assoc, arg_ofReal_mul hr, ne_eq, mul_eq_zero, ofReal_eq_zero,
    hr.ne', false_or]

/-- For `δ > 0` the sector `rayNbhd θ δ` contains the open ray `r e^{iθ}`, `r > 0`. -/
theorem ofReal_mul_cexp_mem_rayNbhd {θ δ r : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    (r : ℂ) * cexp (θ * I) ∈ rayNbhd θ δ := by
  refine (ofReal_mul_mem_rayNbhd_iff hr).2 ⟨exp_ne_zero _, ?_⟩
  rwa [← exp_add, add_neg_cancel, exp_zero, arg_one, abs_zero]

/-- The union of a disc about `0` with a sector `rayNbhd θ δ` is star-shaped about `0`: the
disc is, and the sector is a cone. -/
theorem starConvex_ball_union_rayNbhd {R : ℝ} (hR : 0 < R) (θ δ : ℝ) :
    StarConvex ℝ 0 (Metric.ball (0 : ℂ) R ∪ rayNbhd θ δ) := by
  intro ξ hξ a b _ hb hab
  rw [smul_zero, zero_add, real_smul]
  rcases hb.eq_or_lt with rfl | hb
  · exact Or.inl (by simpa using hR)
  rcases hξ with hξ | hξ
  · refine Or.inl ?_
    rw [mem_ball_zero_iff] at hξ ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hb.le]
    calc b * ‖ξ‖ ≤ 1 * ‖ξ‖ := by gcongr; linarith
      _ < R := by rwa [one_mul]
  · exact Or.inr ((ofReal_mul_mem_rayNbhd_iff hb).2 hξ)

end TauCeti
