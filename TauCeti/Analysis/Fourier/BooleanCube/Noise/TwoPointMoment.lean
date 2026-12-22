/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Analysis.Fourier.BooleanCube.TwoPoint
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Normed.Module.Convex

/-!
# The vector-valued two-point inequality

For vectors `x` and `y` in a real normed space and a uniform random sign `r ∈ {1, -1}`, the
two-point moment `twoPointMoment p x y = ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹` is, for `1 ≤ p`,
the `L^p` norm of the random vector `x + r y`, and for `0 < p < 1` its `L^p` quasinorm; for other
exponents it is only this formula. The noise operator with parameter `ρ` on the cube of dimension
one sends `x + r y` to `x + ρ r y`.

The norms of `x + ρ r y` are dominated by the scalar noise operator applied to the norms of
`x ± y` (`twoPointMoment_smul_le_twoPointNorm`), so the scalar two-point inequality transfers to
every normed space. Conversely, a line spanned by a unit vector carries the scalar inequality, so
the exact scalar conditions on `ρ` are also necessary on every nonzero space. This is the
one-coordinate case of hypercontractivity of vector-valued noise on the Boolean cube.

## Main definitions

* `TauCeti.twoPointMoment p x y`: the two-point moment of `x + r y` for a uniform random sign `r`,
  its `L^p` norm when `1 ≤ p`.

## Main results

* `TauCeti.cubeNorm_norm_add_walsh_singleton_smul`: the moment on the whole cube of a function
  of a single sign `x + walsh {i} • y` is `twoPointMoment p x y`.
* `TauCeti.twoPointMoment_smul_le_twoPointNorm`: pointwise domination of vector-valued noise by
  scalar noise of the norms.
* `TauCeti.twoPointMoment_smul_le_iff`: for `1 ≤ p ≤ q`, `0 ≤ ρ` and a nonzero real normed space
  (more generally, a seminormed space with a vector of nonzero norm),
  `twoPointMoment q x (ρ • y) ≤ twoPointMoment p x y` holds for all `x`, `y` exactly when `ρ ≤ 1`
  and `ρ ^ 2 * (q - 1) ≤ p - 1`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 6.2.2 and Theorem 6.2.3, pp. 18–21.
* A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Annales de
  l'Institut Fourier 20 (1970).
-/

public section

open Real

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The two-point moment `((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹` of the random vector `x + r y`
for a uniform random sign `r ∈ {1, -1}`. For `1 ≤ p` it is the `L^p` norm of `x + r y`, and for
`0 < p < 1` its `L^p` quasinorm; for other exponents it is only this formula. -/
noncomputable def twoPointMoment (p : ℝ) (x y : E) : ℝ :=
  ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹

lemma twoPointMoment_def (p : ℝ) (x y : E) :
    twoPointMoment p x y = ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹ := (rfl)

lemma twoPointMoment_nonneg (p : ℝ) (x y : E) : 0 ≤ twoPointMoment p x y := by
  rw [twoPointMoment_def]
  positivity

/-- The two-point moment is symmetric in `x` and `y`. -/
lemma twoPointMoment_comm (p : ℝ) (x y : E) : twoPointMoment p x y = twoPointMoment p y x := by
  rw [twoPointMoment_def, twoPointMoment_def, add_comm y, norm_sub_rev y]

@[simp] lemma twoPointMoment_neg_right (p : ℝ) (x y : E) :
    twoPointMoment p x (-y) = twoPointMoment p x y := by
  rw [twoPointMoment_def, twoPointMoment_def, ← sub_eq_add_neg, sub_neg_eq_add,
    add_comm (‖x - y‖ ^ p)]

@[simp] lemma twoPointMoment_neg_left (p : ℝ) (x y : E) :
    twoPointMoment p (-x) y = twoPointMoment p x y := by
  rw [twoPointMoment_comm, twoPointMoment_neg_right, twoPointMoment_comm]

/-- The two-point moment of a constant is its norm. -/
@[simp] lemma twoPointMoment_zero_right {p : ℝ} (hp : p ≠ 0) (x : E) :
    twoPointMoment p x 0 = ‖x‖ := by
  rw [twoPointMoment_def, add_zero, sub_zero, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero,
    rpow_rpow_inv (norm_nonneg _) hp]

@[simp] lemma twoPointMoment_zero_left {p : ℝ} (hp : p ≠ 0) (y : E) :
    twoPointMoment p 0 y = ‖y‖ := by
  rw [twoPointMoment_comm, twoPointMoment_zero_right hp]

/-- On the real line the two-point moment is the scalar two-point norm. -/
@[simp] lemma twoPointMoment_real (p a b : ℝ) : twoPointMoment p a b = twoPointNorm p a b := by
  simp [twoPointMoment_def, twoPointNorm_def]

/-- The two-point moment only sees the norms of `x + y` and `x - y`: it is the scalar two-point
norm of the function taking these two values. -/
lemma twoPointMoment_eq_twoPointNorm (p : ℝ) (x y : E) :
    twoPointMoment p x y =
      twoPointNorm p ((‖x + y‖ + ‖x - y‖) / 2) ((‖x + y‖ - ‖x - y‖) / 2) := by
  have hadd : (‖x + y‖ + ‖x - y‖) / 2 + (‖x + y‖ - ‖x - y‖) / 2 = ‖x + y‖ := by ring
  have hsub : (‖x + y‖ + ‖x - y‖) / 2 - (‖x + y‖ - ‖x - y‖) / 2 = ‖x - y‖ := by ring
  rw [twoPointMoment_def, twoPointNorm_def, hadd, hsub, abs_norm, abs_norm]

/-- A vector-valued function of a single sign has the same moment on the whole cube as
on the two-point probability space. -/
theorem cubeNorm_norm_add_walsh_singleton_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module ℝ E] (p : ℝ) (x y : E) (i : ι) :
    cubeNorm p (fun ε ↦ ‖x + walsh {i} ε • y‖) = twoPointMoment p x y := by
  have h (ε : ι → ZMod 2) : ‖x + walsh {i} ε • y‖ =
      (‖x + y‖ + ‖x - y‖) / 2 +
        (‖x + y‖ - ‖x - y‖) / 2 * walsh {i} ε := by
    rcases walsh_eq_one_or_eq_neg_one {i} ε with hε | hε <;>
      simp only [hε, one_smul, neg_one_smul, ← sub_eq_add_neg] <;> ring
  simp_rw [h]
  rw [cubeNorm_add_mul_walsh_singleton, twoPointMoment_eq_twoPointNorm]

/-- The two-point moment is absolutely homogeneous. -/
lemma twoPointMoment_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {p : ℝ} (hp : p ≠ 0)
    (c : 𝕜) (x y : E) : twoPointMoment p (c • x) (c • y) = ‖c‖ * twoPointMoment p x y := by
  simp only [twoPointMoment_eq_twoPointNorm, ← smul_add, ← smul_sub, norm_smul, ← mul_add,
    ← mul_sub, mul_div_assoc, twoPointNorm_mul_mul hp, abs_norm]

variable [NormedSpace ℝ E]

/-- On the line through `x`, the two-point moment of `a • x + r (b • x)` is `‖x‖` times the
scalar two-point norm of `a + r b`. -/
lemma twoPointMoment_smul_smul {p : ℝ} (hp : p ≠ 0) (x : E) (a b : ℝ) :
    twoPointMoment p (a • x) (b • x) = ‖x‖ * twoPointNorm p a b := by
  rw [← abs_norm x, ← twoPointNorm_mul_mul hp]
  simp only [twoPointMoment_def, twoPointNorm_def, ← add_smul, ← sub_smul, norm_smul,
    Real.norm_eq_abs, mul_comm ‖x‖, ← add_mul, ← sub_mul, abs_mul, abs_norm]

/-- **Domination by scalar noise.** For `|ρ| ≤ 1` and `0 ≤ p`, the two-point moment of
`x + ρ r y` is at most the scalar two-point formula of `a + ρ b r`, where `a ± b` are the norms of
`x ± y`. For `1 ≤ p` both sides are `L^p` norms. -/
theorem twoPointMoment_smul_le_twoPointNorm {p ρ : ℝ} (hp : 0 ≤ p) (hρ : |ρ| ≤ 1) (x y : E) :
    twoPointMoment p x (ρ • y) ≤
      twoPointNorm p ((‖x + y‖ + ‖x - y‖) / 2) (ρ * ((‖x + y‖ - ‖x - y‖) / 2)) := by
  -- `x ± ρ y` are convex combinations of `x + y` and `x - y`.
  have hplus := norm_add_smul_le_of_abs_le hρ x y
  have hminus := norm_add_smul_le_of_abs_le ((abs_neg ρ).trans_le hρ) x y
  rw [neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_neg_eq_add] at hminus
  rw [twoPointMoment_def, twoPointNorm_def]
  gcongr
  · exact hplus.trans (le_abs.2 (Or.inl (by linarith)))
  · exact hminus.trans (le_abs.2 (Or.inl (by linarith)))

/-- **Bonami's two-point inequality for vectors, with its converse.** Let `1 ≤ p ≤ q`, `0 ≤ ρ`,
and let `E` be a real seminormed space containing a vector of nonzero norm, for instance any
nonzero normed space. The noise operator `x + r y ↦ x + ρ r y` is a contraction from `L^p` to
`L^q` for all `x, y ∈ E` exactly when `ρ ≤ 1` and `ρ ^ 2 * (q - 1) ≤ p - 1`. -/
theorem twoPointMoment_smul_le_iff [NontrivialTopology E] {p q ρ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hρ : 0 ≤ ρ) :
    (∀ x y : E, twoPointMoment q x (ρ • y) ≤ twoPointMoment p x y) ↔
      ρ ≤ 1 ∧ ρ ^ 2 * (q - 1) ≤ p - 1 := by
  rw [← twoPointNorm_mul_le_iff hp hpq hρ]
  constructor
  · -- Restrict to the line through a unit vector.
    intro h a b
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have hp₀ : p ≠ 0 := by linarith
    have hq₀ : q ≠ 0 := by linarith
    simpa [smul_smul, twoPointMoment_smul_smul hq₀, twoPointMoment_smul_smul hp₀, he] using
      h (a • e) (b • e)
  · intro h x y
    have hρ₁ : ρ ≤ 1 := ((twoPointNorm_mul_le_iff hp hpq hρ).1 h).1
    exact (twoPointMoment_smul_le_twoPointNorm (by linarith) (abs_le.2 ⟨by linarith, hρ₁⟩) x
      y).trans ((h _ _).trans_eq (twoPointMoment_eq_twoPointNorm p x y).symm)

end TauCeti
