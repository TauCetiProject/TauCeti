/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Basic.Real.Star
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Star

/-!
# Minimal polynomials of self-adjoint elements under a positive functional

Let `E` be a real algebra with an `ℝ`-linear involution `star`, and `t : E →ₗ[ℝ] ℝ` a linear
functional with `t (x * star x) > 0` for every `x ≠ 0`. This is the shape of a real matrix algebra
with its standard adjoint and trace, and of `ℝ ⊗_ℚ End⁰(A)` for a polarized abelian variety `A`
with the Rosati involution.

The spectral theory of a self-adjoint element `a` integral over `ℝ` is then algebraic: its minimal
polynomial is squarefree and splits over `ℝ` (`IsSelfAdjoint.squarefree_minpoly`,
`IsSelfAdjoint.splits_minpoly`), so a real polynomial vanishes at `a` exactly when it vanishes at
the roots of the minimal polynomial (`IsSelfAdjoint.aeval_eq_zero_iff`). Polynomials
interpolating a function on these roots therefore act as a functional calculus
(`IsSelfAdjoint.aeval_eq_aeval_iff`, `IsSelfAdjoint.aeval_eq_self_iff`).
-/

public section

open Polynomial

variable {E : Type*} [Ring E] [Algebra ℝ E] [StarRing E] {t : E →ₗ[ℝ] ℝ}

/-- A positive functional is nonnegative on every `x * star x`. -/
private theorem trace_mul_star_nonneg (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (x : E) :
    0 ≤ t (x * star x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hpos x hx).le

namespace IsSelfAdjoint

/-- For a positive functional, a self-adjoint element whose square vanishes is zero. -/
private theorem eq_zero_of_mul_self_eq_zero (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
    {b : E} (hb : IsSelfAdjoint b) (h : b * b = 0) : b = 0 := by
  by_contra hne
  simpa [hb.star_eq, h] using hpos b hne

variable [StarModule ℝ E]

/-- For a positive functional, a self-adjoint element `c` and a real `d > 0`, the element
`c * c + d` is a left non-zero-divisor. -/
private theorem eq_zero_of_mul_self_add_algebraMap_mul_eq_zero
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {c : E} (hc : IsSelfAdjoint c) {d : ℝ}
    (hd : 0 < d) {x : E} (h : (c * c + algebraMap ℝ E d) * x = 0) : x = 0 := by
  by_contra hx
  -- Apply the functional to `star x * (c * c + d) * x`, which vanishes.
  have hw : star x * (c * c + algebraMap ℝ E d) = 0 := by
    simpa [star_mul, hc.star_eq, ← algebraMap_star_comm] using congrArg star h
  have hsplit : star x * (c * c + algebraMap ℝ E d) * star (star x) =
      (star x * c) * star (star x * c) + d • (star x * star (star x)) := by
    rw [star_mul, hc.star_eq, Algebra.smul_def, mul_add, add_mul,
      ← Algebra.commutes d (star x)]
    simp only [mul_assoc]
  have key := congrArg t hsplit
  rw [hw, zero_mul, map_zero, map_add, map_smul, smul_eq_mul] at key
  have h1 := trace_mul_star_nonneg hpos (star x * c)
  have h2 := hpos (star x) (star_ne_zero.mpr hx)
  nlinarith

/-- For a positive functional, the minimal polynomial over `ℝ` of a self-adjoint element is
squarefree. -/
theorem squarefree_minpoly (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) (hai : IsIntegral ℝ a) : Squarefree (minpoly ℝ a) := by
  rintro g ⟨h, hm⟩
  have hb : aeval a (g * h) * aeval a (g * h) = 0 := by
    rw [← map_mul, show g * h * (g * h) = minpoly ℝ a * h by rw [hm]; ring, map_mul,
      minpoly.aeval, zero_mul]
  have hdvd := minpoly.dvd ℝ a (eq_zero_of_mul_self_eq_zero hpos (ha.aeval (g * h)) hb)
  have hgh : g * h ≠ 0 := by
    rintro hgh
    exact minpoly.ne_zero hai (by rw [hm, mul_assoc, hgh, mul_zero])
  have hdvd' : g * (g * h) ∣ 1 * (g * h) := by simpa [hm, mul_assoc] using hdvd
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hgh).mp hdvd')

/-- For a positive functional, every complex root of the minimal polynomial of a self-adjoint
element is real. -/
private theorem im_eq_zero_of_aeval_minpoly_eq_zero
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E} (ha : IsSelfAdjoint a)
    (hai : IsIntegral ℝ a) {z : ℂ} (hz : aeval z (minpoly ℝ a) = 0) : z.im = 0 := by
  by_contra him
  set Q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
  obtain ⟨h, hh⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero _ hz him
  -- `Q (a) = (a - re z) ^ 2 + (im z) ^ 2` cancels on the left.
  have hQ : Q = (X - C z.re) * (X - C z.re) + C (z.im ^ 2) := by
    simp only [Q]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hQa : aeval a (Q * h) =
      (aeval a (X - C z.re) * aeval a (X - C z.re) + algebraMap ℝ E (z.im ^ 2)) * aeval a h := by
    simp [hQ]
  have hQ2 : Q.natDegree = 2 := by simp only [Q]; compute_degree!
  have hQm : Q.Monic := by simp only [Q]; monicity!
  have hh0 : h ≠ 0 := by rintro rfl; exact minpoly.ne_zero hai (by rw [hh, mul_zero])
  refine minpoly.aeval_ne_zero_of_dvdNotUnit_minpoly hai (hQm.of_mul_monic_left (hh ▸
    minpoly.monic hai)) ⟨hh0, Q, fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega,
    hh.trans (mul_comm _ _)⟩ ?_
  refine eq_zero_of_mul_self_add_algebraMap_mul_eq_zero hpos (ha.aeval (X - C z.re)) (d := z.im ^ 2)
    (by positivity) ?_
  rw [← hQa, ← hh, minpoly.aeval]

/-- For a positive functional, the minimal polynomial over `ℝ` of a self-adjoint element splits
over `ℝ`. -/
theorem splits_minpoly (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) (hai : IsIntegral ℝ a) : (minpoly ℝ a).Splits :=
  Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _) fun z hz ↦ ⟨z.re, Complex.ext
    (by simp) (by simp [ha.im_eq_zero_of_aeval_minpoly_eq_zero hpos hai (mem_rootSet.mp hz).2])⟩

/-- For a positive functional, a real polynomial vanishes at a self-adjoint element exactly when it
vanishes at every root of the element's minimal polynomial. -/
theorem aeval_eq_zero_iff (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) (hai : IsIntegral ℝ a) {f : ℝ[X]} :
    aeval a f = 0 ↔ ∀ μ ∈ (minpoly ℝ a).roots, f.eval μ = 0 := by
  refine ⟨fun hf μ hμ ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := minpoly.dvd ℝ a hf
    rw [eval_mul, (isRoot_of_mem_roots hμ).eq_zero, zero_mul]
  rw [← minpoly.dvd_iff, (ha.splits_minpoly hpos hai).eq_prod_roots_of_monic (minpoly.monic hai)]
  rcases eq_or_ne f 0 with rfl | hf0
  · exact dvd_zero _
  have hnodup :=
    nodup_roots (PerfectField.separable_iff_squarefree.mpr (ha.squarefree_minpoly hpos hai))
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hf0, Multiset.le_iff_subset hnodup]
  exact fun μ hμ ↦ (mem_roots hf0).mpr (hf μ hμ)

/-- For a positive functional, two real polynomials agree at a self-adjoint element exactly when
they agree at every root of the element's minimal polynomial. -/
theorem aeval_eq_aeval_iff (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) (hai : IsIntegral ℝ a) {f g : ℝ[X]} :
    aeval a f = aeval a g ↔ ∀ μ ∈ (minpoly ℝ a).roots, f.eval μ = g.eval μ := by
  simp only [← sub_eq_zero (b := aeval a g), ← map_sub, ha.aeval_eq_zero_iff hpos hai, eval_sub,
    sub_eq_zero]

/-- For a positive functional, a real polynomial `f` satisfies `f (a) = a` at a self-adjoint
element `a` exactly when `f μ = μ` at every root `μ` of the element's minimal polynomial. -/
theorem aeval_eq_self_iff (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) (hai : IsIntegral ℝ a) {f : ℝ[X]} :
    aeval a f = a ↔ ∀ μ ∈ (minpoly ℝ a).roots, f.eval μ = μ := by
  simpa only [aeval_X, eval_X] using ha.aeval_eq_aeval_iff hpos hai (f := f) (g := X)

end IsSelfAdjoint
