/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Smooth dyadic cutoffs for the `T(1)` theorem

This file constructs the smooth compactly supported radial dyadic cutoffs and proves their
support, pointwise norm, and uniform scale-covariant iterated-derivative bounds used in the
David–Journé `T(1)` theorem:

* `TauCeti.dyadicCutoffAt`: smooth compactly supported radial cutoff in `𝓢(V, ℂ)` centered at
  `y` of scale `s > 0`, equal to `1` on `closedBall y (4 * s)` and with topological support in
  `closedBall y (6 * s)`.
* `TauCeti.dyadicCutoffAt_eq_one_of_mem_closedBall`, `TauCeti.dyadicCutoffAt_eq_one_of_mem_ball`,
  `TauCeti.dyadicCutoffAt_self`, `TauCeti.tsupport_dyadicCutoffAt_subset_closedBall`,
  `TauCeti.tsupport_dyadicCutoffAt_subset_ball`, `TauCeti.hasCompactSupport_dyadicCutoffAt`,
  `TauCeti.dyadicCutoffAt_eq_zero_of_notMem_closedBall`,
  `TauCeti.dyadicCutoffAt_eq_zero_of_notMem_ball`, `TauCeti.norm_dyadicCutoffAt_le_one`, and
  `TauCeti.norm_one_sub_dyadicCutoffAt_le_one`: support and pointwise bounds for
  `dyadicCutoffAt`.
* `TauCeti.exists_norm_iteratedFDeriv_dyadicCutoffAt_le`: uniform scale-covariant `m`-th
  Fréchet derivative bound `‖D^m η(u)‖ ≤ M * s ^ (-m)`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
* L. Grafakos, *Modern Fourier Analysis*, Chapter 4 (the `T(1)` theorem).
-/

public section

noncomputable section

open Metric Set SchwartzMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The fixed bump equal to `1` on `closedBall 0 4` with support `closedBall 0 6`. -/
private def dyadicBump : ContDiffBump (0 : V) := ⟨4, 6, by norm_num, by norm_num⟩

/-- Smooth radial cutoff `η ∈ 𝓢(V, ℂ)` centered at `y` of scale `s > 0`, with values in `[0, 1]`,
equal to `1` on `closedBall y (4 * s)` and with topological support in `closedBall y (6 * s)`. -/
def dyadicCutoffAt (y : V) (s : ℝ) (hs : 0 < s) : 𝓢(V, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun u : V ↦ ((dyadicBump (V := V)) (s⁻¹ • (u - y)) : ℂ))
    ((((dyadicBump (V := V)).hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))).comp_homeomorph
      (Homeomorph.subRight y)).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp
    ((dyadicBump (V := V)).contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))))

/-- Pointwise formula for `dyadicCutoffAt`. -/
private theorem dyadicCutoffAt_apply (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    dyadicCutoffAt y s hs u = ((dyadicBump (V := V)) (s⁻¹ • (u - y)) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ u

/-- `dyadicCutoffAt y s hs` equals `1` on `closedBall y (4 * s)`. -/
theorem dyadicCutoffAt_eq_one_of_mem_closedBall {y u : V} {s : ℝ} (hs : 0 < s)
    (hu : u ∈ closedBall y (4 * s)) : dyadicCutoffAt y s hs u = 1 := by
  rw [dyadicCutoffAt_apply, (dyadicBump (V := V)).one_of_mem_closedBall, Complex.ofReal_one]
  exact (inv_smul_sub_mem_closedBall_zero_iff hs).2 (by rwa [mul_comm] at hu)

/-- `dyadicCutoffAt y s hs` equals `1` on `ball y (4 * s)`. -/
theorem dyadicCutoffAt_eq_one_of_mem_ball {y u : V} {s : ℝ} (hs : 0 < s)
    (hu : u ∈ ball y (4 * s)) : dyadicCutoffAt y s hs u = 1 :=
  dyadicCutoffAt_eq_one_of_mem_closedBall hs (ball_subset_closedBall hu)

/-- `dyadicCutoffAt y s hs` equals `1` at its center `y`. -/
@[simp]
theorem dyadicCutoffAt_self (y : V) (s : ℝ) (hs : 0 < s) :
    dyadicCutoffAt y s hs y = 1 :=
  dyadicCutoffAt_eq_one_of_mem_closedBall hs (mem_closedBall_self (by positivity))

/-- The topological support of `dyadicCutoffAt y s hs` is contained in `closedBall y (6 * s)`. -/
theorem tsupport_dyadicCutoffAt_subset_closedBall (y : V) (s : ℝ) (hs : 0 < s) :
    tsupport (dyadicCutoffAt y s hs) ⊆ closedBall y (6 * s) := by
  rw [funext (dyadicCutoffAt_apply y s hs), mul_comm]
  exact (tsupport_comp_subset Complex.ofReal_zero _).trans
    (tsupport_comp_inv_smul_sub_subset_closedBall (dyadicBump (V := V)).tsupport_eq.le hs y)

/-- The topological support of `dyadicCutoffAt y s hs` is contained in `ball y (8 * s)`. -/
theorem tsupport_dyadicCutoffAt_subset_ball (y : V) (s : ℝ) (hs : 0 < s) :
    tsupport (dyadicCutoffAt y s hs) ⊆ ball y (8 * s) :=
  (tsupport_dyadicCutoffAt_subset_closedBall y s hs).trans (closedBall_subset_ball (by linarith))

/-- `dyadicCutoffAt y s hs` has compact support. -/
theorem hasCompactSupport_dyadicCutoffAt (y : V) (s : ℝ) (hs : 0 < s) :
    HasCompactSupport (dyadicCutoffAt y s hs) :=
  (isCompact_closedBall y (6 * s)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_dyadicCutoffAt_subset_closedBall y s hs)

/-- `dyadicCutoffAt y s hs` vanishes outside `closedBall y (6 * s)`. -/
theorem dyadicCutoffAt_eq_zero_of_notMem_closedBall {y u : V} {s : ℝ} (hs : 0 < s)
    (hu : u ∉ closedBall y (6 * s)) : dyadicCutoffAt y s hs u = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hu (tsupport_dyadicCutoffAt_subset_closedBall y s hs h)

/-- `dyadicCutoffAt y s hs` vanishes outside `ball y (8 * s)`. -/
theorem dyadicCutoffAt_eq_zero_of_notMem_ball {y u : V} {s : ℝ} (hs : 0 < s)
    (hu : u ∉ ball y (8 * s)) : dyadicCutoffAt y s hs u = 0 :=
  dyadicCutoffAt_eq_zero_of_notMem_closedBall hs fun h ↦
    hu (closedBall_subset_ball (by linarith) h)

/-- `‖dyadicCutoffAt y s hs u‖ ≤ 1` everywhere. -/
theorem norm_dyadicCutoffAt_le_one (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    ‖dyadicCutoffAt y s hs u‖ ≤ 1 := by
  rw [dyadicCutoffAt_apply, Complex.norm_real, Real.norm_of_nonneg (dyadicBump (V := V)).nonneg]
  exact (dyadicBump (V := V)).le_one

/-- `‖1 - dyadicCutoffAt y s hs u‖ ≤ 1` everywhere. -/
theorem norm_one_sub_dyadicCutoffAt_le_one (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    ‖(1 : ℂ) - dyadicCutoffAt y s hs u‖ ≤ 1 := by
  rw [dyadicCutoffAt_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 (dyadicBump (V := V)).le_one)]
  exact sub_le_self _ (dyadicBump (V := V)).nonneg

/-- Uniform `m`-th derivative bound for `dyadicCutoffAt y s hs`: `‖D^m η(u)‖ ≤ M * s ^ (-m)`. -/
theorem exists_norm_iteratedFDeriv_dyadicCutoffAt_le (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : V) (s : ℝ) (hs : 0 < s) (u : V),
      ‖iteratedFDeriv ℝ m (dyadicCutoffAt y s hs) u‖ ≤ M * s ^ (-(m : ℤ)) := by
  let φ₀ : 𝓢(V, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := fun z : V ↦ ((dyadicBump (V := V)) z : ℂ))
      ((dyadicBump (V := V)).hasCompactSupport.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp (dyadicBump (V := V)).contDiff)
  refine ⟨SchwartzMap.seminorm ℝ 0 m φ₀, apply_nonneg _ _, fun y s hs u ↦ ?_⟩
  have hfn : ⇑(dyadicCutoffAt y s hs) = fun z ↦ φ₀ (s⁻¹ • (z - y)) := by
    funext z
    simp only [dyadicCutoffAt_apply, φ₀]
    exact (HasCompactSupport.toSchwartzMap_toFun (f := fun z : V ↦ ((dyadicBump (V := V)) z : ℂ))
      _ _ _).symm
  rw [hfn, zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs m)]
  exact (mul_comm _ _).trans_le (pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le φ₀ hs le_rfl y
    (fun z ↦ norm_iteratedFDeriv_le_seminorm ℝ φ₀ m z) u)

end TauCeti
