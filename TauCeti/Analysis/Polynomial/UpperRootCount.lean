/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Data.Multiset.Rel
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Roots of a complex polynomial in the upper half-plane

`Polynomial.upperRootCount p` is the number of roots of a complex polynomial `p` with positive
imaginary part, counted with multiplicity. For a polynomial without real roots, the roots in the
upper and in the lower half-plane together are all `natDegree p` roots.

This count enters the theory of elliptic boundary problems: for a properly elliptic homogeneous
symbol `P`, the number of roots `τ` of `P(ξ + τζ)` in the upper half-plane is the number of
boundary conditions the operator takes. The results here are tools for computing it.

* Reversing the variable, `p(-X)`, or conjugating the coefficients exchanges the roots in the two
  half-planes (`Polynomial.upperRootCount_comp_neg_X`, `Polynomial.upperRootCount_map_conj`). So a
  polynomial with real coefficients and no real roots has exactly half of its roots in the upper
  half-plane (`Polynomial.two_mul_upperRootCount_of_map_conj_eq`).
* Along a connected family of polynomials of fixed degree with continuous coefficients and no real
  roots, no root can cross the real axis, so the count is constant
  (`Polynomial.upperRootCount_eq_of_isPreconnected`). This is the continuity of roots with
  multiplicity, `Polynomial.eventually_rel_roots_norm_sub_lt`.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl.
  Math. 17 (1964), Section 1.
-/

public section

open Filter Metric Topology ComplexConjugate

namespace Polynomial

/-- The number of roots of a complex polynomial in the open upper half-plane, counted with
multiplicity. -/
noncomputable def upperRootCount (p : ℂ[X]) : ℕ :=
  p.roots.countP fun z ↦ 0 < z.im

/-- Unfolding `Polynomial.upperRootCount`. -/
theorem upperRootCount_def (p : ℂ[X]) :
    p.upperRootCount = p.roots.countP fun z ↦ 0 < z.im :=
  (rfl)

/-- A polynomial has at most `natDegree p` roots in the upper half-plane. -/
theorem upperRootCount_le_natDegree (p : ℂ[X]) : p.upperRootCount ≤ p.natDegree :=
  (Multiset.countP_le_card _ _).trans (card_roots' p)

/-- The zero polynomial has no roots, by the convention of `Polynomial.roots`. -/
@[simp]
theorem upperRootCount_zero : (0 : ℂ[X]).upperRootCount = 0 := by
  simp [upperRootCount_def]

/-- A constant polynomial has no roots. -/
@[simp]
theorem upperRootCount_C (a : ℂ) : (C a).upperRootCount = 0 := by
  simp [upperRootCount_def]

/-- The root `z` of `X - C z` counts exactly when it lies in the upper half-plane. -/
@[simp]
theorem upperRootCount_X_sub_C (z : ℂ) :
    (X - C z).upperRootCount = if 0 < z.im then 1 else 0 := by
  rw [upperRootCount_def, roots_X_sub_C]
  split_ifs with h <;> simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, h]

/-- The roots of a product of nonzero polynomials are those of the factors, with multiplicity. -/
theorem upperRootCount_mul {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).upperRootCount = p.upperRootCount + q.upperRootCount := by
  simp [upperRootCount_def, roots_mul (mul_ne_zero hp hq)]

/-- A nonzero constant factor does not change the roots. -/
@[simp]
theorem upperRootCount_C_mul {a : ℂ} (ha : a ≠ 0) (p : ℂ[X]) :
    (C a * p).upperRootCount = p.upperRootCount := by
  simp [upperRootCount_def, roots_C_mul p ha]

/-- The roots of `p ^ n` are those of `p`, with multiplicities multiplied by `n`. -/
@[simp]
theorem upperRootCount_pow (p : ℂ[X]) (n : ℕ) :
    (p ^ n).upperRootCount = n * p.upperRootCount := by
  simp [upperRootCount_def, roots_pow]

/-- The roots of `p(-X)` in the upper half-plane are the negatives of the roots of `p` in the lower
half-plane. -/
theorem upperRootCount_comp_neg_X (p : ℂ[X]) :
    (p.comp (-X)).upperRootCount = p.roots.countP fun z ↦ z.im < 0 := by
  simp [upperRootCount_def, roots_comp_neg_X, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]

/-- The roots of the conjugate polynomial in the upper half-plane are the conjugates of the roots
of `p` in the lower half-plane. -/
theorem upperRootCount_map_conj (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).upperRootCount = p.roots.countP fun z ↦ z.im < 0 := by
  rw [upperRootCount_def, (IsAlgClosed.splits p).roots_map_of_injective
    (starRingEnd ℂ).injective, Multiset.countP_map]
  simp [← Multiset.countP_eq_card_filter]

/-- A root of a complex polynomial without real roots is off the real axis. -/
theorem im_ne_zero_of_mem_roots {p : ℂ[X]} (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) {z : ℂ}
    (hz : z ∈ p.roots) : z.im ≠ 0 := fun h ↦ hreal z.re <| by
  rw [← (isRoot_of_mem_roots hz).eq_zero]
  congr 1
  exact Complex.ext rfl (by simp [h])

/-- A complex polynomial without real roots has all its roots in the two open half-planes. -/
theorem upperRootCount_add_countP_im_neg {p : ℂ[X]} (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) :
    p.upperRootCount + p.roots.countP (fun z ↦ z.im < 0) = p.natDegree := by
  rw [← IsAlgClosed.card_roots_eq_natDegree, upperRootCount_def,
    Multiset.card_eq_countP_add_countP (fun z : ℂ ↦ 0 < z.im)]
  congr 1
  refine Multiset.countP_congr rfl fun z hz ↦ ?_
  exact propext ⟨fun h ↦ not_lt.2 h.le,
    fun h ↦ lt_of_le_of_ne (not_lt.1 h) (im_ne_zero_of_mem_roots hreal hz)⟩

/-- **Real coefficients.** A complex polynomial with real coefficients and no real roots has
exactly half of its roots in the upper half-plane, since its roots come in conjugate pairs. -/
theorem two_mul_upperRootCount_of_map_conj_eq {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p)
    (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) : 2 * p.upperRootCount = p.natDegree := by
  conv_rhs => rw [← upperRootCount_add_countP_im_neg hreal, ← upperRootCount_map_conj, hp]
  ring

/-- **The count is constant along a connected family.** Let `F x` be complex polynomials of
degree `n`, with coefficients continuous at the points of a preconnected set `S`, and without real
roots for `x ∈ S`. Then `F x₀` and `F x₁` have equally many roots in the upper half-plane for all
`x₀ x₁ ∈ S`. -/
theorem upperRootCount_eq_of_isPreconnected {B : Type*} [TopologicalSpace B] {F : B → ℂ[X]}
    {S : Set B} (hS : IsPreconnected S) {n : ℕ}
    (hF : ∀ x ∈ S, ∀ i ≤ n, ContinuousAt (fun y ↦ (F y).coeff i) x)
    (hdeg : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (F y).degree = n)
    (hreal : ∀ x ∈ S, ∀ τ : ℝ, (F x).eval (τ : ℂ) ≠ 0) {x₀ x₁ : B} (hx₀ : x₀ ∈ S)
    (hx₁ : x₁ ∈ S) : (F x₀).upperRootCount = (F x₁).upperRootCount := by
  classical
  refine hS.constant (f := fun x ↦ (F x).upperRootCount) (fun x hx ↦ ?_) hx₀ hx₁
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  -- the roots of `F x` are off the real axis, so small discs about them stay in their half-plane
  obtain ⟨r, hr, hball, -⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := (F x).roots.toFinset) (U := fun z ↦ {w : ℂ | 0 < w.im ↔ 0 < z.im}) fun z hz ↦ by
      rcases (im_ne_zero_of_mem_roots (hreal x hx) (Multiset.mem_toFinset.1 hz)).lt_or_gt with
        h | h
      · filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)] with w hw
        exact iff_of_false hw.not_gt h.not_gt
      · filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)] with w hw
        exact iff_of_true hw h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_rel_roots_norm_sub_lt (hF x hx) (hdeg x hx) hr)] with y hy
  refine (hy.countP_eq_countP fun z hz w _ hzw ↦ ?_).symm
  have hw : w ∈ closedBall z r := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hzw.le
  exact (hball z (Multiset.mem_toFinset.2 hz) hw).symm

end Polynomial
