/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Count

/-!
# Roots of a complex polynomial in the upper half-plane

`Polynomial.upperRootCount p` is the number of roots of a complex polynomial `p` with positive
imaginary part, counted with multiplicity, and `Polynomial.lowerRootCount p` the number of those
with negative imaginary part. For a polynomial without real roots, the roots in the upper and in
the lower half-plane together are all `natDegree p` roots
(`Polynomial.upperRootCount_add_lowerRootCount`).

This count enters the theory of elliptic boundary problems: for a properly elliptic homogeneous
symbol `P`, the number of roots `τ` of `P(ξ + τζ)` in the upper half-plane is the number of
boundary conditions the operator takes. The results here are tools for computing it.

* Reversing the variable, `p(-X)`, or conjugating the coefficients exchanges the roots in the two
  half-planes (`Polynomial.upperRootCount_comp_neg_X`, `Polynomial.upperRootCount_map_conj` and
  their `lowerRootCount` counterparts). So a
  polynomial with real coefficients and no real roots has exactly half of its roots in the upper
  half-plane (`Polynomial.two_mul_upperRootCount_of_map_conj_eq`).
* Along a connected family of polynomials of fixed degree with continuous coefficients and no real
  roots, no root can cross the real axis, so the count is constant
  (`Polynomial.upperRootCount_eq_of_isPreconnected`). This is the case of the two open half-planes
  of `Polynomial.countP_roots_eq_of_isPreconnected`, which rests on the continuity of roots with
  multiplicity, `Polynomial.eventually_rel_roots_norm_sub_lt`.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl.
  Math. 17 (1964), Section 1.
-/

public section

open Topology ComplexConjugate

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

/-- The constant polynomial `1` has no roots. -/
@[simp]
theorem upperRootCount_one : (1 : ℂ[X]).upperRootCount = 0 := by
  simpa using upperRootCount_C 1

/-- The root `z` of `X - C z` counts exactly when it lies in the upper half-plane. -/
@[simp]
theorem upperRootCount_X_sub_C (z : ℂ) :
    (X - C z).upperRootCount = if 0 < z.im then 1 else 0 := by
  rw [upperRootCount_def, roots_X_sub_C]
  split_ifs with h <;> simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, h]

/-- The root `0` of `X` is on the real axis. -/
@[simp]
theorem upperRootCount_X : (X : ℂ[X]).upperRootCount = 0 := by
  simpa using upperRootCount_X_sub_C 0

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

/-- The number of roots of a complex polynomial in the open lower half-plane, counted with
multiplicity. -/
noncomputable def lowerRootCount (p : ℂ[X]) : ℕ :=
  p.roots.countP fun z ↦ z.im < 0

/-- Unfolding `Polynomial.lowerRootCount`. -/
theorem lowerRootCount_def (p : ℂ[X]) :
    p.lowerRootCount = p.roots.countP fun z ↦ z.im < 0 :=
  (rfl)

/-- A polynomial has at most `natDegree p` roots in the lower half-plane. -/
theorem lowerRootCount_le_natDegree (p : ℂ[X]) : p.lowerRootCount ≤ p.natDegree :=
  (Multiset.countP_le_card _ _).trans (card_roots' p)

/-- The zero polynomial has no roots, by the convention of `Polynomial.roots`. -/
@[simp]
theorem lowerRootCount_zero : (0 : ℂ[X]).lowerRootCount = 0 := by
  simp [lowerRootCount_def]

/-- A constant polynomial has no roots. -/
@[simp]
theorem lowerRootCount_C (a : ℂ) : (C a).lowerRootCount = 0 := by
  simp [lowerRootCount_def]

/-- The constant polynomial `1` has no roots. -/
@[simp]
theorem lowerRootCount_one : (1 : ℂ[X]).lowerRootCount = 0 := by
  simpa using lowerRootCount_C 1

/-- The root `z` of `X - C z` counts exactly when it lies in the lower half-plane. -/
@[simp]
theorem lowerRootCount_X_sub_C (z : ℂ) :
    (X - C z).lowerRootCount = if z.im < 0 then 1 else 0 := by
  rw [lowerRootCount_def, roots_X_sub_C]
  split_ifs with h <;> simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, h]

/-- The root `0` of `X` is on the real axis. -/
@[simp]
theorem lowerRootCount_X : (X : ℂ[X]).lowerRootCount = 0 := by
  simpa using lowerRootCount_X_sub_C 0

/-- The roots of a product of nonzero polynomials are those of the factors, with multiplicity. -/
theorem lowerRootCount_mul {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).lowerRootCount = p.lowerRootCount + q.lowerRootCount := by
  simp [lowerRootCount_def, roots_mul (mul_ne_zero hp hq)]

/-- A nonzero constant factor does not change the roots. -/
@[simp]
theorem lowerRootCount_C_mul {a : ℂ} (ha : a ≠ 0) (p : ℂ[X]) :
    (C a * p).lowerRootCount = p.lowerRootCount := by
  simp [lowerRootCount_def, roots_C_mul p ha]

/-- The roots of `p ^ n` are those of `p`, with multiplicities multiplied by `n`. -/
@[simp]
theorem lowerRootCount_pow (p : ℂ[X]) (n : ℕ) :
    (p ^ n).lowerRootCount = n * p.lowerRootCount := by
  simp [lowerRootCount_def, roots_pow]

/-- The roots of `p(-X)` in the upper half-plane are the negatives of the roots of `p` in the lower
half-plane. -/
@[simp]
theorem upperRootCount_comp_neg_X (p : ℂ[X]) :
    (p.comp (-X)).upperRootCount = p.lowerRootCount := by
  simp [upperRootCount_def, lowerRootCount_def, roots_comp_neg_X, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]

/-- The roots of `p(-X)` in the lower half-plane are the negatives of the roots of `p` in the upper
half-plane. -/
@[simp]
theorem lowerRootCount_comp_neg_X (p : ℂ[X]) :
    (p.comp (-X)).lowerRootCount = p.upperRootCount := by
  rw [← upperRootCount_comp_neg_X, comp_neg_X_comp_neg_X]

/-- The roots of the conjugate polynomial in the upper half-plane are the conjugates of the roots
of `p` in the lower half-plane (`Polynomial.roots_map_star`). -/
@[simp]
theorem upperRootCount_map_conj (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).upperRootCount = p.lowerRootCount := by
  have h := roots_map_star p (RingHom.id ℂ)
  rw [RingHom.star_def, RingHom.comp_id, map_id] at h
  rw [upperRootCount_def, h, Multiset.countP_map]
  simp [lowerRootCount_def, ← Multiset.countP_eq_card_filter]

/-- The roots of the conjugate polynomial in the lower half-plane are the conjugates of the roots
of `p` in the upper half-plane: apply `Polynomial.upperRootCount_map_conj` to the conjugate of
`p`. -/
@[simp]
theorem lowerRootCount_map_conj (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).lowerRootCount = p.upperRootCount := by
  rw [← upperRootCount_map_conj, map_map, RingHomCompTriple.comp_eq, map_id]

/-- A root of a complex polynomial without real roots is off the real axis. -/
theorem im_ne_zero_of_mem_roots {p : ℂ[X]} (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) {z : ℂ}
    (hz : z ∈ p.roots) : z.im ≠ 0 := fun h ↦ hreal z.re <| by
  rw [← (isRoot_of_mem_roots hz).eq_zero]
  congr 1
  exact Complex.ext rfl (by simp [h])

/-- A complex polynomial without real roots has all its roots in the two open half-planes. -/
theorem upperRootCount_add_lowerRootCount {p : ℂ[X]} (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) :
    p.upperRootCount + p.lowerRootCount = p.natDegree := by
  rw [← IsAlgClosed.card_roots_eq_natDegree, upperRootCount_def, lowerRootCount_def,
    Multiset.card_eq_countP_add_countP (fun z : ℂ ↦ 0 < z.im)]
  congr 1
  refine Multiset.countP_congr rfl fun z hz ↦ ?_
  exact propext ⟨fun h ↦ not_lt.2 h.le,
    fun h ↦ lt_of_le_of_ne (not_lt.1 h) (im_ne_zero_of_mem_roots hreal hz)⟩

/-- **Real coefficients.** A complex polynomial with real coefficients and no real roots has
exactly half of its roots in the upper half-plane, since its roots come in conjugate pairs. -/
theorem two_mul_upperRootCount_of_map_conj_eq {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p)
    (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) : 2 * p.upperRootCount = p.natDegree := by
  obtain ⟨q, rfl⟩ := exists_map_of_map_conj_eq hp
  -- `q` has no real roots, so the count `natDegree_eq_two_mul_card_filter_im_pos_add_...` reduces
  -- to its roots in the upper half-plane
  have hreal' : (q.aroots ℂ).filter (fun z ↦ z.im = 0) = 0 :=
    Multiset.filter_eq_nil.2 fun _ hz ↦ im_ne_zero_of_mem_roots hreal hz
  rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    natDegree_eq_two_mul_card_filter_im_pos_add_card_filter_im_eq_zero q, hreal',
    Multiset.card_zero, add_zero, upperRootCount_def, Multiset.countP_eq_card_filter, aroots_def]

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
  exact countP_roots_eq_of_isPreconnected hS hF hdeg (U := {z | 0 < z.im}) (V := {z | z.im < 0})
    ⟨_, _, isOpen_lt continuous_const Complex.continuous_im,
      isOpen_lt Complex.continuous_im continuous_const, subset_rfl, subset_rfl,
      Set.disjoint_left.2 fun _ h₀ h₁ ↦ lt_asymm h₀ h₁⟩
    (fun x hx z hz ↦ (im_ne_zero_of_mem_roots (hreal x hx) hz).symm.lt_or_gt) hx₀ hx₁

end Polynomial
