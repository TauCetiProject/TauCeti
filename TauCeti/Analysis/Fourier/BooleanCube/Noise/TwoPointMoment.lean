/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Analysis.Fourier.BooleanCube.TwoPoint
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The vector-valued two-point inequality

For vectors `x` and `y` in a real normed space and a uniform random sign `r ∈ {1, -1}`, the `L^p`
norm of the random vector `x + r y` is
`twoPointMoment p x y = ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹`. The noise operator with
parameter `ρ` on the cube of dimension one sends `x + r y` to `x + ρ r y`.

The norms of `x + ρ r y` are dominated by the scalar noise operator applied to the norms of
`x ± y` (`twoPointMoment_smul_le_twoPointNorm`), so the scalar two-point inequality transfers to
every normed space. Conversely, a line spanned by a unit vector carries the scalar inequality, so
the exact scalar conditions on `ρ` are also necessary on every nonzero space. This is the
one-coordinate case of hypercontractivity of vector-valued noise on the Boolean cube.

## Main definitions

* `TauCeti.twoPointMoment p x y`: the `L^p` norm of `x + r y` for a uniform random sign `r`.

## Main results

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

/-- The `L^p` norm `((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹` of the random vector `x + r y` for a
uniform random sign `r ∈ {1, -1}`. -/
noncomputable def twoPointMoment (p : ℝ) (x y : E) : ℝ :=
  ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹

lemma twoPointMoment_def (p : ℝ) (x y : E) :
    twoPointMoment p x y = ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹ := (rfl)

lemma twoPointMoment_nonneg (p : ℝ) (x y : E) : 0 ≤ twoPointMoment p x y := by
  rw [twoPointMoment_def]
  positivity

/-- On the real line the two-point moment is the scalar two-point norm. -/
@[simp] lemma twoPointMoment_real (p a b : ℝ) : twoPointMoment p a b = twoPointNorm p a b := by
  simp [twoPointMoment_def, twoPointNorm_def]

/-- The two-point moment only sees the norms of `x + y` and `x - y`: it is the scalar two-point
norm of the function taking these two values. -/
lemma twoPointMoment_eq_twoPointNorm (p : ℝ) (x y : E) :
    twoPointMoment p x y =
      twoPointNorm p ((‖x + y‖ + ‖x - y‖) / 2) ((‖x + y‖ - ‖x - y‖) / 2) := by
  rw [twoPointMoment_def, twoPointNorm_def]
  congr 3 <;> ring_nf <;> simp [abs_of_nonneg (norm_nonneg _)]

variable [NormedSpace ℝ E]

/-- On the line through `x`, the two-point moment of `a • x + r (b • x)` is `‖x‖` times the
scalar two-point norm of `a + r b`. -/
lemma twoPointMoment_smul_smul {p : ℝ} (hp : p ≠ 0) (x : E) (a b : ℝ) :
    twoPointMoment p (a • x) (b • x) = ‖x‖ * twoPointNorm p a b := by
  rw [twoPointMoment_def, ← add_smul, ← sub_smul, norm_smul, norm_smul,
    mul_rpow (norm_nonneg _) (norm_nonneg _), mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← add_mul, mul_div_right_comm, mul_rpow (by positivity) (by positivity),
    rpow_rpow_inv (norm_nonneg _) hp, mul_comm, twoPointNorm_def]
  simp only [Real.norm_eq_abs]

/-- **Domination by scalar noise.** For `|ρ| ≤ 1` and `0 ≤ p`, the `L^p` norm of `x + ρ r y` is at
most the scalar two-point norm of `a + ρ b r`, where `a ± b` are the norms of `x ± y`. -/
theorem twoPointMoment_smul_le_twoPointNorm {p ρ : ℝ} (hp : 0 ≤ p) (hρ : |ρ| ≤ 1) (x y : E) :
    twoPointMoment p x (ρ • y) ≤
      twoPointNorm p ((‖x + y‖ + ‖x - y‖) / 2) (ρ * ((‖x + y‖ - ‖x - y‖) / 2)) := by
  obtain ⟨hρ₁, hρ₂⟩ := abs_le.1 hρ
  have h₁ : 0 ≤ (1 + ρ) / 2 := by linarith
  have h₂ : 0 ≤ (1 - ρ) / 2 := by linarith
  -- `x ± ρ y` are convex combinations of `x + y` and `x - y`.
  have hplus : ‖x + ρ • y‖ ≤ (1 + ρ) / 2 * ‖x + y‖ + (1 - ρ) / 2 * ‖x - y‖ := by
    calc ‖x + ρ • y‖ = ‖((1 + ρ) / 2) • (x + y) + ((1 - ρ) / 2) • (x - y)‖ := by
          congr 1
          module
      _ ≤ _ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂])
  have hminus : ‖x - ρ • y‖ ≤ (1 - ρ) / 2 * ‖x + y‖ + (1 + ρ) / 2 * ‖x - y‖ := by
    calc ‖x - ρ • y‖ = ‖((1 - ρ) / 2) • (x + y) + ((1 + ρ) / 2) • (x - y)‖ := by
          congr 1
          module
      _ ≤ _ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂])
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
    simpa [smul_smul, twoPointMoment_smul_smul (show q ≠ 0 by linarith),
      twoPointMoment_smul_smul (show p ≠ 0 by linarith), he] using h (a • e) (b • e)
  · intro h x y
    have hρ₁ : ρ ≤ 1 := ((twoPointNorm_mul_le_iff hp hpq hρ).1 h).1
    exact (twoPointMoment_smul_le_twoPointNorm (by linarith) (abs_le.2 ⟨by linarith, hρ₁⟩) x
      y).trans ((h _ _).trans_eq (twoPointMoment_eq_twoPointNorm p x y).symm)

end TauCeti
