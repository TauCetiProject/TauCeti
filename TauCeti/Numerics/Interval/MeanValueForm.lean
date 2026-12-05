/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Order.Interval.Basic
public import TauCeti.Numerics.Interval.Expression
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic

/-!
# The mean-value form

Let `f` be a real function on a box `X = X₁ × ⋯ × Xₙ`, and let `D i` be intervals enclosing the
partial derivatives `∂ᵢf` on the box. With `m` the midpoint of the box, the mean-value form is the
set `{f(m) + ∑ aᵢ (xᵢ - mᵢ) : a ∈ D, x ∈ X}`, which interval arithmetic computes exactly as
`f(m) + ∑ Dᵢ · (Xᵢ - mᵢ)`. If `f` is differentiable at every point of the box, the form encloses
the range of `f` on the box. When every `D i` has width at most `L'` times the largest width of
the box, the width of the form exceeds that of the range by at most `2 n L' ‖w(X)‖²`; this bound
needs no differentiability, because at a point where `f` is not differentiable the junk value
`fderiv ℝ f x = 0` forces `0 ∈ D i`. The midpoint is written out as `((X i).fst + (X i).snd) / 2`.

## Main definitions

* `TauCeti.meanValueForm`: the mean-value form of `f` on the box `X` with derivative
  enclosures `D`.

## Main results

* `TauCeti.exists_mem_box_sub_eq_sum_mul`: the mean value theorem on a box with interval
  enclosures of the partial derivatives.
* `TauCeti.image_subset_meanValueForm`: the mean-value form encloses the range.
* `TauCeti.meanValueForm_excess_le`: the quadratic overestimation of the range.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, (11.10), p. 370 (the centred form).
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The mean-value form `f(m) + ∑ᵢ Dᵢ (Xᵢ - mᵢ)` of `f` on the box `X`, with `m` the midpoint of
the box, as the set that interval arithmetic computes. -/
def meanValueForm (f : (ι → ℝ) → ℝ) (X D : ι → NonemptyInterval ℝ) : Set ℝ :=
  {y | ∃ a ∈ box D, ∃ x ∈ box X,
    y = f (fun i ↦ ((X i).fst + (X i).snd) / 2) + ∑ i, a i * (x i - ((X i).fst + (X i).snd) / 2)}

/-- Membership in the mean-value form. -/
theorem mem_meanValueForm {f : (ι → ℝ) → ℝ} {X D : ι → NonemptyInterval ℝ} {y : ℝ} :
    y ∈ meanValueForm f X D ↔ ∃ a ∈ box D, ∃ x ∈ box X,
      y = f (fun i ↦ ((X i).fst + (X i).snd) / 2) +
        ∑ i, a i * (x i - ((X i).fst + (X i).snd) / 2) :=
  Iff.rfl

omit [Fintype ι] in
/-- The midpoint of a box lies in the box. -/
theorem mid_mem_box (X : ι → NonemptyInterval ℝ) :
    (fun i ↦ ((X i).fst + (X i).snd) / 2) ∈ box X :=
  mem_box.mpr fun i ↦ NonemptyInterval.mem_def.mpr
    ⟨by linarith [(X i).fst_le_snd], by linarith [(X i).fst_le_snd]⟩

/-- The value at the midpoint belongs to the mean-value form. -/
theorem apply_mid_mem_meanValueForm (f : (ι → ℝ) → ℝ) (X D : ι → NonemptyInterval ℝ) :
    f (fun i ↦ ((X i).fst + (X i).snd) / 2) ∈ meanValueForm f X D :=
  ⟨_, fst_mem_box D, _, mid_mem_box X, by simp⟩

/-- Over an empty index type the box is a point and the mean-value form is the value there. -/
@[simp] theorem meanValueForm_of_isEmpty [IsEmpty ι] (f : (ι → ℝ) → ℝ)
    (X D : ι → NonemptyInterval ℝ) :
    meanValueForm f X D = {f (fun i ↦ ((X i).fst + (X i).snd) / 2)} := by
  ext y
  simp [mem_meanValueForm]

variable [DecidableEq ι]

/-- **Mean value theorem on a box.** If `f` is differentiable at every point of the box `X` and
the partial derivatives `∂ᵢf` on the box lie in the intervals `D i`, then for `x, y` in the box,
`f x - f y = ∑ aᵢ (xᵢ - yᵢ)` for some `a` in the box `D`. -/
theorem exists_mem_box_sub_eq_sum_mul {f : (ι → ℝ) → ℝ} {X D : ι → NonemptyInterval ℝ}
    (hf : ∀ x ∈ box X, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ box X, ∀ i, fderiv ℝ f x (Pi.single i 1) ∈ D i) {x y : ι → ℝ}
    (hx : x ∈ box X) (hy : y ∈ box X) :
    ∃ a ∈ box D, f x - f y = ∑ i, a i * (x i - y i) := by
  have hconv : Convex ℝ (box X) := fun x hx y hy a b ha hb hab ↦ mem_box.mpr fun i ↦
    NonemptyInterval.mem_def.mpr (convex_Icc (X i).fst (X i).snd
      (NonemptyInterval.mem_def.mp (mem_box.mp hx i))
      (NonemptyInterval.mem_def.mp (mem_box.mp hy i)) ha hb hab)
  obtain ⟨z, hz, hzeq⟩ := domain_mvt (f := f) (f' := fun z ↦ fderiv ℝ f z)
    (fun z hz ↦ (hf z hz).hasFDerivAt.hasFDerivWithinAt) hconv hy hx
  refine ⟨fun i ↦ fderiv ℝ f z (Pi.single i 1),
    mem_box.mpr (hD z (hconv.segment_subset hy hx hz)), ?_⟩
  rw [hzeq]
  conv_lhs => rw [pi_eq_sum_univ' (x - y)]
  simp only [map_sum, map_smul, smul_eq_mul, Pi.sub_apply, mul_comm]

/-- **The mean-value form encloses the range.** If `f` is differentiable at every point of the
box `X` (for instance, differentiable on an open set containing it) and the partial derivatives
`∂ᵢf` on the box lie in the intervals `D i`, then the values of `f` on the box lie in the
mean-value form. -/
theorem image_subset_meanValueForm (f : (ι → ℝ) → ℝ) (X D : ι → NonemptyInterval ℝ)
    (hf : ∀ x ∈ box X, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ box X, ∀ i, fderiv ℝ f x (Pi.single i 1) ∈ D i) :
    f '' box X ⊆ meanValueForm f X D := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hfa⟩ := exists_mem_box_sub_eq_sum_mul hf hD hx (mid_mem_box X)
  exact ⟨a, ha, x, hx, by linarith⟩

omit [DecidableEq ι] in
/-- **Width of the mean-value form.** For every `g` in the box `D`, two values of the
mean-value form differ by at most `∑ w(Xᵢ) (|gᵢ| + w(Dᵢ))`. -/
theorem sub_le_of_mem_meanValueForm {f : (ι → ℝ) → ℝ} {X D : ι → NonemptyInterval ℝ}
    {g : ι → ℝ} (hg : g ∈ box D) {s t : ℝ} (hs : s ∈ meanValueForm f X D)
    (ht : t ∈ meanValueForm f X D) :
    s - t ≤ ∑ i, (X i).length * (|g i| + (D i).length) := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hs
  obtain ⟨b, hb, y, hy, rfl⟩ := ht
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hterm {c z : ℝ} (hc : c ∈ D i) (hz : z ∈ X i) :
      |c * (z - ((X i).fst + (X i).snd) / 2)| ≤ (|g i| + (D i).length) * ((X i).length / 2) := by
    have hgi := mem_box.mp hg i
    rw [NonemptyInterval.mem_def] at hc hz hgi
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · have h₁ := abs_sub_abs_le_abs_sub c (g i)
      have h₂ : |c - g i| ≤ (D i).snd - (D i).fst := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      rw [NonemptyInterval.length]
      linarith
    · rw [NonemptyInterval.length, abs_le]
      constructor <;> linarith
  have h₁ := (le_abs_self _).trans (hterm (mem_box.mp ha i) (mem_box.mp hx i))
  have h₂ := (neg_le_abs _).trans (hterm (mem_box.mp hb i) (mem_box.mp hy i))
  linarith

/-- **Corners of the box.** If the values `fderiv ℝ f x (Pi.single i 1)` on the box `X` lie in
the intervals `D i`, then for every `g` in the box `D` there are points `x, y` of the box with
`f x - f y ≥ ∑ w(Xᵢ) (|gᵢ| - w(Dᵢ))`. No differentiability is assumed: if `f` is not
differentiable at some point of the box, the junk value `fderiv ℝ f x = 0` puts `0` in every
`D i`, and the left side is at most `0`. -/
theorem exists_sum_le_sub {f : (ι → ℝ) → ℝ} {X D : ι → NonemptyInterval ℝ}
    (hD : ∀ x ∈ box X, ∀ i, fderiv ℝ f x (Pi.single i 1) ∈ D i) {g : ι → ℝ} (hg : g ∈ box D) :
    ∃ x ∈ box X, ∃ y ∈ box X,
      ∑ i, (X i).length * (|g i| - (D i).length) ≤ f x - f y := by
  classical
  by_cases hf : ∀ z ∈ box X, DifferentiableAt ℝ f z
  swap
  · push Not at hf
    obtain ⟨z, hz, hnd⟩ := hf
    refine ⟨_, fst_mem_box X, _, fst_mem_box X, ?_⟩
    rw [sub_self]
    refine sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (X i).length_nonneg ?_
    have h0 := hD z hz i
    have hgi := mem_box.mp hg i
    rw [fderiv_zero_of_not_differentiableAt hnd, zero_apply] at h0
    rw [NonemptyInterval.mem_def] at h0 hgi
    rw [NonemptyInterval.length, sub_nonpos, abs_le]
    constructor <;> linarith
  let x : ι → ℝ := fun i ↦ if 0 ≤ g i then (X i).snd else (X i).fst
  let y : ι → ℝ := fun i ↦ if 0 ≤ g i then (X i).fst else (X i).snd
  have hx : x ∈ box X := mem_box.mpr fun i ↦ by
    simp only [x]; split_ifs <;> simp [NonemptyInterval.mem_def, (X i).fst_le_snd]
  have hy : y ∈ box X := mem_box.mpr fun i ↦ by
    simp only [y]; split_ifs <;> simp [NonemptyInterval.mem_def, (X i).fst_le_snd]
  obtain ⟨a, ha, hfa⟩ := exists_mem_box_sub_eq_sum_mul hf hD hx hy
  refine ⟨x, hx, y, hy, hfa ▸ sum_le_sum fun i _ ↦ ?_⟩
  have hai := mem_box.mp ha i
  have hgi := mem_box.mp hg i
  have hw := (X i).fst_le_snd
  rw [NonemptyInterval.mem_def] at hai hgi
  simp only [x, y, NonemptyInterval.length]
  split_ifs with h
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_neg (not_le.mp h)]
    nlinarith

/-- **Quadratic overestimation of the mean-value form.** Let the partial derivatives `∂ᵢf` on
the box `X` lie in the intervals `D i`, of width at most `L'` times the largest width `‖w(X)‖` of
the box. Then there are points `x, y` of the box with `s - t ≤ f x - f y + 2 n L' ‖w(X)‖²` for
all `s, t` in the mean-value form, where `n` is the number of variables: the width of the form
exceeds that of the range by at most `2 n L' ‖w(X)‖²`. No differentiability is assumed (see
`exists_sum_le_sub`). -/
theorem meanValueForm_excess_le (f : (ι → ℝ) → ℝ) (X D : ι → NonemptyInterval ℝ)
    (hD : ∀ x ∈ box X, ∀ i, fderiv ℝ f x (Pi.single i 1) ∈ D i) {L' : ℝ}
    (hw : ∀ i, (D i).length ≤ L' * ‖fun j ↦ (X j).length‖) :
    ∃ x ∈ box X, ∃ y ∈ box X, ∀ s ∈ meanValueForm f X D, ∀ t ∈ meanValueForm f X D,
      s - t ≤ f x - f y + 2 * Fintype.card ι * L' * ‖fun j ↦ (X j).length‖ ^ 2 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_sum_le_sub hD (fst_mem_box D)
  refine ⟨x, hx, y, hy, fun s hs t ht ↦ ?_⟩
  set W := ‖fun j ↦ (X j).length‖
  have hsum : ∑ i, (X i).length * (D i).length ≤ Fintype.card ι * (W * (L' * W)) := by
    rw [← nsmul_eq_mul, ← card_univ]
    refine sum_le_card_nsmul _ _ _ fun i _ ↦ mul_le_mul ?_ (hw i) (D i).length_nonneg
      (norm_nonneg _)
    simpa [abs_of_nonneg (X i).length_nonneg] using norm_le_pi_norm (fun j ↦ (X j).length) i
  have hst := sub_le_of_mem_meanValueForm (fst_mem_box D) hs ht
  have hsplit : ∑ i, (X i).length * (|(D i).fst| + (D i).length) =
      ∑ i, (X i).length * (|(D i).fst| - (D i).length) +
        2 * ∑ i, (X i).length * (D i).length := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  nlinarith

end TauCeti
