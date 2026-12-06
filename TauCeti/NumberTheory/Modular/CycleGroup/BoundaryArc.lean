/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.RealPart
public import TauCeti.NumberTheory.Modular.CycleGroup.BoundaryWord
public import TauCeti.NumberTheory.Modular.CycleGroup.Polygon
import TauCeti.Algebra.Order.BigOperators.Group.List
import TauCeti.Analysis.Complex.NormSq
import TauCeti.NumberTheory.Modular.Stabilizer

/-!
# The boundary arc of a quadratic cycle group, cut along its Ford polygon

Let `n = [n₁, …, n_ℓ]` be an admissible list, with prefix sums `N_k = n₁ + ⋯ + n_k` and digit sum
`m = N_ℓ`, and let `S_k` be the half-turn about `N_k + i`. The boundary word
`γ = S₁ ⋯ S_ℓ Tᵐ` of the cycle group `Γ(n)` is hyperbolic, with repelling fixed point
`w' = hjPeriodicEvalConj n ∈ (0, 1)` and attracting fixed point `w = hjPeriodicEval n ∈
(n₁ - 1, n₁)`. Its axis, the semicircle on `[w', w]`, crosses the unit circle at exactly one point
`z` (`TauCeti.ModularGroup.boundaryAxisCrossing`). The boundary word translates its axis along
itself, so the arc `[z, γ z]` of the axis is one period of `γ`.

Duke, Imamoglu and Tóth cut this arc along the Ford polygon `P(n)` of `Γ(n)`
(`TauCeti.ModularGroup.cyclePolygon`). Moving along the cycle, the half-turns carry the axis to the
semicircles `A_k` on `[N_k + w'_k, N_k + w_k]`, where `w_k = hjPeriodicEval (n.rotate k)` and
`w'_k = hjPeriodicEvalConj (n.rotate k)`; the endpoint inequalities place `A_k` between the unit
circles about `N_k` and `N_(k+1)`. For `0 ≤ k < ℓ`:

* `A_k` enters the polygon at the point `a_k = N_k + z(n.rotate k)` of the circle about `N_k`
  (`TauCeti.ModularGroup.boundaryArcStart`) and leaves it at the point `b_k = S_(k+1) a_(k+1)` of
  the circle about `N_(k+1)` (`TauCeti.ModularGroup.boundaryArcEnd`). Each circle is met only at
  that point (`TauCeti.ModularGroup.normSq_sub_eq_one_iff_eq_boundaryArcStart`,
  `TauCeti.ModularGroup.normSq_sub_eq_one_iff_eq_boundaryArcEnd`).
* The part of `A_k` inside the polygon is exactly the retained arc `[a_k, b_k]`
  (`TauCeti.ModularGroup.range_geodesicLine_inter_cyclePolygon`).
* The side pairings glue the retained arcs end to end: `S_(k+1) b_k = a_(k+1)`
  (`TauCeti.ModularGroup.halfTurn_smul_boundaryArcEnd`), and the last end point is glued to the
  translate `a_ℓ = Tᵐ a_0` of the first start point
  (`TauCeti.ModularGroup.boundaryArcStart_length`).
* Pulled back to the axis by `S₁ ⋯ S_k`, the retained arcs are consecutive subarcs of `[z, γ z]`
  whose union is `[z, γ z]`
  (`TauCeti.ModularGroup.geodesicSegment_boundaryAxisCrossing_eq_biUnion`), and their hyperbolic
  lengths add up to the displacement `dist z (γ z)` of `γ` along its axis
  (`TauCeti.ModularGroup.sum_dist_boundaryArcStart_boundaryArcEnd`).

For `ℓ = 1` the arc `[z, γ z]` is not cut at an interior point: its end point `γ z = b_0` already
lies on the circle about `m`. A digit equal to `2` makes two consecutive circles touch on the real
axis, but the retained arc between them still joins two distinct points of `ℍ`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. (2) 184 (2016), 949–990, §3: (3.6), Figure 7 and the proof of Theorem 1
  (pp. 958–959).
-/

public section

noncomputable section

open Set UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise

namespace TauCeti.ModularGroup

open _root_.ModularGroup HirzebruchJung

variable {n : List ℕ}

/-! ### The crossing of the axis with the unit circle -/

/-- For an admissible list, the real part `(w w' + 1) / (w + w')` of the crossing of the axis of
the boundary word with the unit circle lies in `(0, 1)`. -/
private theorem crossingRe_mem_Ioo (hn : AdmissibleCycle n) :
    (hjPeriodicEval n * hjPeriodicEvalConj n + 1) / (hjPeriodicEval n + hjPeriodicEvalConj n) ∈
      Ioo (0 : ℝ) 1 := by
  have hb : ∀ a ∈ n, 2 ≤ a := fun a ha ↦ hn.two_le ha
  have h1 := one_lt_hjPeriodicEval hb hn.exists_two_lt
  have h2 := hjPeriodicEvalConj_pos hn.ne_nil hb
  have h3 := hjPeriodicEvalConj_lt_one hb hn.exists_two_lt
  exact ⟨div_pos (by positivity) (by linarith), (div_lt_one (by linarith)).2 (by nlinarith)⟩

/-- The point `z` where the axis of the boundary word of an admissible list `n` crosses the unit
circle: the semicircle on `[w', w]`, with `w' = hjPeriodicEvalConj n ∈ (0, 1)` and
`w = hjPeriodicEval n > 1`, meets the unit circle exactly at `z`
(`normSq_eq_one_iff_eq_boundaryAxisCrossing`), whose real part is `(w w' + 1) / (w + w')`. -/
def boundaryAxisCrossing (hn : AdmissibleCycle n) : ℍ :=
  UpperHalfPlane.mk
    ⟨(hjPeriodicEval n * hjPeriodicEvalConj n + 1) / (hjPeriodicEval n + hjPeriodicEvalConj n),
      √(1 - ((hjPeriodicEval n * hjPeriodicEvalConj n + 1) /
        (hjPeriodicEval n + hjPeriodicEvalConj n)) ^ 2)⟩
    (Real.sqrt_pos.2 (by nlinarith [(crossingRe_mem_Ioo hn).1, (crossingRe_mem_Ioo hn).2]))

/-- The real part of the crossing point `z` is `(w w' + 1) / (w + w')`. -/
theorem re_boundaryAxisCrossing (hn : AdmissibleCycle n) :
    (boundaryAxisCrossing hn).re =
      (hjPeriodicEval n * hjPeriodicEvalConj n + 1) / (hjPeriodicEval n + hjPeriodicEvalConj n) :=
  (rfl)

/-- The crossing point `z` lies on the unit circle above its real part. -/
theorem im_boundaryAxisCrossing (hn : AdmissibleCycle n) :
    (boundaryAxisCrossing hn).im = √(1 - (boundaryAxisCrossing hn).re ^ 2) :=
  (rfl)

/-- The crossing point `z` lies above the interval `(0, 1)`. -/
theorem re_boundaryAxisCrossing_mem_Ioo (hn : AdmissibleCycle n) :
    (boundaryAxisCrossing hn).re ∈ Ioo 0 1 :=
  crossingRe_mem_Ioo hn

/-- The crossing point `z` lies on the unit circle. -/
@[simp]
theorem normSq_boundaryAxisCrossing (hn : AdmissibleCycle n) :
    Complex.normSq (boundaryAxisCrossing hn : ℂ) = 1 := by
  have h := re_boundaryAxisCrossing_mem_Ioo hn
  rw [Complex.normSq_apply, coe_re, coe_im, im_boundaryAxisCrossing,
    Real.mul_self_sqrt (by nlinarith [h.1, h.2])]
  ring

/-- The real part `x` of the crossing point satisfies `(w + w') x - w w' = 1`, the equation of the
axis on the unit circle. -/
private theorem add_mul_re_boundaryAxisCrossing (hn : AdmissibleCycle n) :
    (hjPeriodicEvalConj n + hjPeriodicEval n) * (boundaryAxisCrossing hn).re -
      hjPeriodicEvalConj n * hjPeriodicEval n = 1 := by
  have hb : ∀ a ∈ n, 2 ≤ a := fun a ha ↦ hn.two_le ha
  have h1 := one_lt_hjPeriodicEval hb hn.exists_two_lt
  have h2 := hjPeriodicEvalConj_pos hn.ne_nil hb
  rw [re_boundaryAxisCrossing]
  field_simp
  ring

/-- Two admissible lists that are equal have equal crossing points. -/
private theorem boundaryAxisCrossing_congr {n n' : List ℕ} (h : n = n') (hn : AdmissibleCycle n)
    (hn' : AdmissibleCycle n') : boundaryAxisCrossing hn = boundaryAxisCrossing hn' := by
  subst h
  rfl

/-- The semicircle `A_k` runs from left to right: `N_k + w'(n.rotate k) < N_k + w(n.rotate k)`. -/
private theorem sum_take_add_hjPeriodicEvalConj_rotate_lt (hn : AdmissibleCycle n) (k : ℕ) :
    ((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) <
      (n.take k).sum + hjPeriodicEval (n.rotate k) := by
  have hk := (admissibleCycle_rotate_iff n k).2 hn
  have hb : ∀ a ∈ n.rotate k, 2 ≤ a := fun a ha ↦ hk.two_le ha
  have := hjPeriodicEvalConj_lt_one hb hk.exists_two_lt
  have := one_lt_hjPeriodicEval hb hk.exists_two_lt
  linarith

/-- The sum `w'(n.rotate k) + w(n.rotate k)` of the two endpoints of the normalized `A_k` is
positive. -/
private theorem hjPeriodicEvalConj_add_hjPeriodicEval_rotate_pos (hn : AdmissibleCycle n)
    (k : ℕ) : 0 < hjPeriodicEvalConj (n.rotate k) + hjPeriodicEval (n.rotate k) := by
  have hk := (admissibleCycle_rotate_iff n k).2 hn
  have hb : ∀ a ∈ n.rotate k, 2 ≤ a := fun a ha ↦ hk.two_le ha
  exact add_pos (hjPeriodicEvalConj_pos hk.ne_nil hb) (hjPeriodicEval_pos hk.ne_nil hb)

variable {g : PSL(2, ℝ)}

/-- The crossing point `z` lies on the axis of the boundary word, the geodesic line from `w'` to
`w`. -/
theorem boundaryAxisCrossing_mem_range_geodesicLine (hn : AdmissibleCycle n)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = (hjPeriodicEvalConj n : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) = (hjPeriodicEval n : OnePoint ℝ)) :
    boundaryAxisCrossing hn ∈ range (geodesicLine g) := by
  rw [mem_range_geodesicLine_iff_normSq_eq h₀ h₁, normSq_boundaryAxisCrossing,
    add_mul_re_boundaryAxisCrossing]

/-- **The axis of the boundary word meets the unit circle only at `z`.** -/
theorem normSq_eq_one_iff_eq_boundaryAxisCrossing (hn : AdmissibleCycle n)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = (hjPeriodicEvalConj n : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) = (hjPeriodicEval n : OnePoint ℝ)) {ζ : ℍ}
    (hζ : ζ ∈ range (geodesicLine g)) :
    Complex.normSq (ζ : ℂ) = 1 ↔ ζ = boundaryAxisCrossing hn := by
  refine ⟨fun h ↦ injOn_re_range_geodesicLine h₀ h₁ hζ
    (boundaryAxisCrossing_mem_range_geodesicLine hn h₀ h₁) ?_, fun h ↦ h ▸ by simp⟩
  have hb : ∀ a ∈ n, 2 ≤ a := fun a ha ↦ hn.two_le ha
  have h1 := one_lt_hjPeriodicEval hb hn.exists_two_lt
  have h2 := hjPeriodicEvalConj_pos hn.ne_nil hb
  have hζ' := (mem_range_geodesicLine_iff_normSq_eq h₀ h₁ ζ).1 hζ
  have hz := add_mul_re_boundaryAxisCrossing hn
  rw [h] at hζ'
  have hpos : 0 < hjPeriodicEvalConj n + hjPeriodicEval n := by linarith
  exact mul_left_cancel₀ hpos.ne' (by linarith)

/-! ### The retained arcs -/

/-- The start `a_k = N_k + z(n.rotate k)` of the `k`-th retained arc: the point where the semicircle
`A_k` on `[N_k + w'(n.rotate k), N_k + w(n.rotate k)]` crosses the unit circle about the prefix sum
`N_k = (n.take k).sum` (`normSq_sub_eq_one_iff_eq_boundaryArcStart`). For `k ≤ ℓ`, `A_k` is the
image of the axis of the boundary word under `S_k ⋯ S₁`. -/
def boundaryArcStart (hn : AdmissibleCycle n) (k : ℕ) : ℍ :=
  ((n.take k).sum : ℝ) +ᵥ boundaryAxisCrossing ((admissibleCycle_rotate_iff n k).2 hn)

/-- The start of the `k`-th retained arc, unfolded. -/
theorem boundaryArcStart_def (hn : AdmissibleCycle n) (k : ℕ) :
    boundaryArcStart hn k =
      ((n.take k).sum : ℝ) +ᵥ boundaryAxisCrossing ((admissibleCycle_rotate_iff n k).2 hn) :=
  (rfl)

/-- The first retained arc starts at the crossing point `z`. -/
@[simp]
theorem boundaryArcStart_zero (hn : AdmissibleCycle n) :
    boundaryArcStart hn 0 = boundaryAxisCrossing hn := by
  rw [boundaryArcStart_def, boundaryAxisCrossing_congr (List.rotate_zero n) _ hn]
  simp

/-- **The retained arcs close up modulo the cusp translation**: `a_ℓ = Tᵐ a_0`. -/
theorem boundaryArcStart_length (hn : AdmissibleCycle n) :
    boundaryArcStart hn n.length = (n.sum : ℝ) +ᵥ boundaryArcStart hn 0 := by
  rw [boundaryArcStart_def, boundaryAxisCrossing_congr (List.rotate_length n) _ hn,
    List.take_length, boundaryArcStart_zero]

/-- The start `a_k` lies above `(N_k, N_k + 1)`. -/
theorem re_boundaryArcStart_mem_Ioo (hn : AdmissibleCycle n) (k : ℕ) :
    (boundaryArcStart hn k).re ∈ Ioo ((n.take k).sum : ℝ) ((n.take k).sum + 1) := by
  have h := re_boundaryAxisCrossing_mem_Ioo ((admissibleCycle_rotate_iff n k).2 hn)
  rw [boundaryArcStart_def, vadd_re]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The start `a_k` lies on the unit circle about `N_k`. -/
theorem normSq_boundaryArcStart_sub (hn : AdmissibleCycle n) (k : ℕ) :
    Complex.normSq ((boundaryArcStart hn k : ℂ) - ((n.take k).sum : ℂ)) = 1 := by
  rw [boundaryArcStart_def, coe_vadd, ← Complex.ofReal_natCast, add_sub_cancel_left,
    normSq_boundaryAxisCrossing]

/-- The start `a_k` lies on the semicircle `A_k` on `[N_k + w'(n.rotate k), N_k + w(n.rotate k)]`,
for every `k`. -/
theorem boundaryArcStart_mem_range_geodesicLine (hn : AdmissibleCycle n) (k : ℕ)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ)) :
    boundaryArcStart hn k ∈ range (geodesicLine g) := by
  have hk := (admissibleCycle_rotate_iff n k).2 hn
  have hz := normSq_boundaryAxisCrossing hk
  have hx := add_mul_re_boundaryAxisCrossing hk
  rw [mem_range_geodesicLine_iff_normSq_eq h₀ h₁, boundaryArcStart_def, coe_vadd, vadd_re]
  rw [Complex.normSq_apply, coe_re, coe_im] at hz
  rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    coe_re, coe_im, zero_add]
  linear_combination hz - hx

/-- On the semicircle `A_k`, the squared distance to `N_k` minus `1` is a positive multiple of
`Re ζ - Re a_k`: the inside of the unit disc about `N_k` is the part of `A_k` before `a_k`. -/
private theorem normSq_sub_sub_one_eq_boundaryArcStart (hn : AdmissibleCycle n) (k : ℕ)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ))
    {ζ : ℍ} (hζ : ζ ∈ range (geodesicLine g)) :
    Complex.normSq ((ζ : ℂ) - ((n.take k).sum : ℂ)) - 1 =
      (hjPeriodicEvalConj (n.rotate k) + hjPeriodicEval (n.rotate k)) *
        (ζ.re - (boundaryArcStart hn k).re) := by
  have ha := normSq_boundaryArcStart_sub hn k
  rw [← Complex.ofReal_natCast] at ha ⊢
  rw [normSq_sub_eq_of_mem_range_geodesicLine h₀ h₁
    (boundaryArcStart_mem_range_geodesicLine hn k h₀ h₁)] at ha
  rw [normSq_sub_eq_of_mem_range_geodesicLine h₀ h₁ hζ]
  linear_combination ha

/-- **`A_k` meets the unit circle about `N_k` only at `a_k`.** -/
theorem normSq_sub_eq_one_iff_eq_boundaryArcStart (hn : AdmissibleCycle n) (k : ℕ)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ))
    {ζ : ℍ} (hζ : ζ ∈ range (geodesicLine g)) :
    Complex.normSq ((ζ : ℂ) - ((n.take k).sum : ℂ)) = 1 ↔ ζ = boundaryArcStart hn k := by
  refine ⟨fun h ↦ injOn_re_range_geodesicLine h₀ h₁ hζ
    (boundaryArcStart_mem_range_geodesicLine hn k h₀ h₁) ?_,
    fun h ↦ h ▸ normSq_boundaryArcStart_sub hn k⟩
  have := normSq_sub_sub_one_eq_boundaryArcStart hn k h₀ h₁ hζ
  rw [h, sub_self, zero_eq_mul] at this
  exact sub_eq_zero.1
    (this.resolve_left (hjPeriodicEvalConj_add_hjPeriodicEval_rotate_pos hn k).ne')

/-- The end `b_k = S_(k+1) a_(k+1)` of the `k`-th retained arc, where `S_(k+1)` is the half-turn
about `N_(k+1) + i`: for `k < ℓ` it is the point where the semicircle `A_k` crosses the unit
circle about `N_(k+1)` (`normSq_sub_eq_one_iff_eq_boundaryArcEnd`). -/
def boundaryArcEnd (hn : AdmissibleCycle n) (k : ℕ) : ℍ :=
  halfTurn (n.take (k + 1)).sum • boundaryArcStart hn (k + 1)

/-- The end of the `k`-th retained arc, unfolded. -/
theorem boundaryArcEnd_def (hn : AdmissibleCycle n) (k : ℕ) :
    boundaryArcEnd hn k = halfTurn (n.take (k + 1)).sum • boundaryArcStart hn (k + 1) :=
  (rfl)

/-- **The side pairing `S_(k+1)` glues the end of the `k`-th retained arc to the start of the
next.** -/
theorem halfTurn_smul_boundaryArcEnd (hn : AdmissibleCycle n) (k : ℕ) :
    halfTurn (n.take (k + 1)).sum • boundaryArcEnd hn k = boundaryArcStart hn (k + 1) := by
  rw [boundaryArcEnd_def, smul_smul, halfTurn_mul_self, one_smul]

/-- The end `b_k` reflects `a_(k+1)` across the vertical line through `N_(k+1)`:
`b_k - N_(k+1) = -conj (a_(k+1) - N_(k+1))`. -/
private theorem coe_boundaryArcEnd_sub (hn : AdmissibleCycle n) (k : ℕ) :
    (boundaryArcEnd hn k : ℂ) - ((n.take (k + 1)).sum : ℂ) =
      -(starRingEnd ℂ) ((boundaryArcStart hn (k + 1) : ℂ) - ((n.take (k + 1)).sum : ℂ)) := by
  have ha := normSq_boundaryArcStart_sub hn (k + 1)
  rw [boundaryArcEnd_def, coe_halfTurn_smul, Int.cast_natCast, one_div, Complex.inv_def, ha]
  simp

/-- The end `b_k` lies on the unit circle about `N_(k+1)`. -/
theorem normSq_boundaryArcEnd_sub (hn : AdmissibleCycle n) (k : ℕ) :
    Complex.normSq ((boundaryArcEnd hn k : ℂ) - ((n.take (k + 1)).sum : ℂ)) = 1 := by
  rw [coe_boundaryArcEnd_sub, Complex.normSq_neg, Complex.normSq_conj,
    normSq_boundaryArcStart_sub]

/-- The end `b_k` lies above `(N_(k+1) - 1, N_(k+1))`. -/
theorem re_boundaryArcEnd_mem_Ioo (hn : AdmissibleCycle n) (k : ℕ) :
    (boundaryArcEnd hn k).re ∈ Ioo ((n.take (k + 1)).sum - 1 : ℝ) ((n.take (k + 1)).sum) := by
  have h := congrArg Complex.re (coe_boundaryArcEnd_sub hn k)
  have ha := re_boundaryArcStart_mem_Ioo hn (k + 1)
  simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re, coe_re, Complex.natCast_re] at h
  exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

/-- The real start of the semicircle `S_k ⋯ S₁ (axis)`, for any function `f` of the cycle moved
along it by the half-turns: the step `S_(k+1) (N_k + f(n.rotate k)) = N_(k+1) + f(n.rotate (k+1))`
from the formula for `S_k ⋯ S₁`. -/
private theorem halfTurn_smul_sum_take_add {f : List ℕ → ℝ}
    (hf : ∀ k ≤ n.length,
      psl2zToPSL2R (((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).reverse.prod) •
        (f n : OnePoint ℝ) = ((((n.take k).sum : ℝ) + f (n.rotate k) : ℝ) : OnePoint ℝ))
    {k : ℕ} (hk : k < n.length) :
    psl2zToPSL2R (halfTurn (n.take (k + 1)).sum) •
        ((((n.take k).sum : ℝ) + f (n.rotate k) : ℝ) : OnePoint ℝ) =
      ((((n.take (k + 1)).sum : ℝ) + f (n.rotate (k + 1)) : ℝ) : OnePoint ℝ) := by
  rw [← hf k hk.le, ← hf (k + 1) hk, ← mul_smul, ← map_mul]
  simp [List.range_succ]

/-- The end `b_k` lies on the semicircle `A_k`, for `k < ℓ`. -/
theorem boundaryArcEnd_mem_range_geodesicLine (hn : AdmissibleCycle n) {k : ℕ}
    (hk : k < n.length)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ)) :
    boundaryArcEnd hn k ∈ range (geodesicLine g) := by
  have hb : ∀ a ∈ n, 2 ≤ a := fun a ha ↦ hn.two_le ha
  set S := psl2zToPSL2R (halfTurn (n.take (k + 1)).sum)
  -- `S_(k+1)` carries `A_k` to `A_(k+1)`
  obtain ⟨t, ht⟩ := boundaryArcStart_mem_range_geodesicLine hn (k + 1) (g := S * g)
    (by rw [mul_smul, h₀, halfTurn_smul_sum_take_add
      (fun _ hk' ↦ prod_halfTurn_smul_hjPeriodicEvalConj hb hk') hk])
    (by rw [mul_smul, h₁, halfTurn_smul_sum_take_add
      (fun _ hk' ↦ prod_halfTurn_smul_hjPeriodicEval hb hk') hk])
  refine ⟨t, ?_⟩
  have hS : S * S = 1 := by rw [← map_mul, halfTurn_mul_self, map_one]
  rw [boundaryArcEnd_def, ← ht, ← psl2zToPSL2R_smul, smul_geodesicLine, ← mul_assoc, hS, one_mul]

/-- On the semicircle `A_k`, `k < ℓ`, the squared distance to `N_(k+1)` minus `1` is a positive
multiple of `Re b_k - Re ζ`: the inside of the unit disc about `N_(k+1)` is the part of `A_k`
after `b_k`. -/
private theorem normSq_sub_sub_one_eq_boundaryArcEnd (hn : AdmissibleCycle n) {k : ℕ}
    (hk : k < n.length)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ))
    {ζ : ℍ} (hζ : ζ ∈ range (geodesicLine g)) :
    Complex.normSq ((ζ : ℂ) - ((n.take (k + 1)).sum : ℂ)) - 1 =
      (2 * (n.take (k + 1)).sum - ((n.take k).sum + hjPeriodicEvalConj (n.rotate k)) -
        ((n.take k).sum + hjPeriodicEval (n.rotate k))) *
        ((boundaryArcEnd hn k).re - ζ.re) := by
  have hb' := normSq_boundaryArcEnd_sub hn k
  rw [← Complex.ofReal_natCast] at hb' ⊢
  rw [normSq_sub_eq_of_mem_range_geodesicLine h₀ h₁
    (boundaryArcEnd_mem_range_geodesicLine hn hk h₀ h₁)] at hb'
  rw [normSq_sub_eq_of_mem_range_geodesicLine h₀ h₁ hζ]
  linear_combination hb'

/-- The slope `2 N_(k+1) - (N_k + w'_k) - (N_k + w_k)` in
`normSq_sub_sub_one_eq_boundaryArcEnd` is positive, by the endpoint inequalities. -/
private theorem boundaryArcEnd_slope_pos (hn : AdmissibleCycle n) {k : ℕ} (hk : k < n.length) :
    0 < 2 * ((n.take (k + 1)).sum : ℝ) - ((n.take k).sum + hjPeriodicEvalConj (n.rotate k)) -
      ((n.take k).sum + hjPeriodicEval (n.rotate k)) := by
  have hb : ∀ a ∈ n, 2 ≤ a := fun a ha ↦ hn.two_le ha
  have h1 := sum_take_add_hjPeriodicEval_rotate_mem_Ioo hn hk
  have h2 := sum_take_add_hjPeriodicEvalConj_rotate_mem_Ioo hn k
  have h3 : ((n.take k).sum : ℝ) + 2 ≤ (n.take (k + 1)).sum := by
    exact_mod_cast List.sum_take_add_le_sum_take hb (Nat.lt_succ_self k) hk
  linarith [h1.2, h2.2]

/-- **`A_k` meets the unit circle about `N_(k+1)` only at `b_k`**, for `k < ℓ`. -/
theorem normSq_sub_eq_one_iff_eq_boundaryArcEnd (hn : AdmissibleCycle n) {k : ℕ}
    (hk : k < n.length)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ))
    {ζ : ℍ} (hζ : ζ ∈ range (geodesicLine g)) :
    Complex.normSq ((ζ : ℂ) - ((n.take (k + 1)).sum : ℂ)) = 1 ↔ ζ = boundaryArcEnd hn k := by
  refine ⟨fun h ↦ injOn_re_range_geodesicLine h₀ h₁ hζ
    (boundaryArcEnd_mem_range_geodesicLine hn hk h₀ h₁) ?_,
    fun h ↦ h ▸ normSq_boundaryArcEnd_sub hn k⟩
  have := normSq_sub_sub_one_eq_boundaryArcEnd hn hk h₀ h₁ hζ
  rw [h, sub_self, zero_eq_mul] at this
  exact (sub_eq_zero.1 (this.resolve_left (boundaryArcEnd_slope_pos hn hk).ne')).symm

/-! ### The retained arcs lie in the Ford polygon -/

/-- A point of the strip `0 ≤ Re z ≤ m` on the unit circle about a prefix sum `N_i` lies in the
Ford polygon: the other centres are at least `2` away from `N_i`. -/
private theorem mem_cyclePolygon_of_normSq_sub_eq_one (hb : ∀ a ∈ n, 2 ≤ a) {i : ℕ}
    (hi : i ≤ n.length) {z : ℍ} (h0 : 0 ≤ z.re) (hm : z.re ≤ n.sum)
    (hz : Complex.normSq ((z : ℂ) - ((n.take i).sum : ℂ)) = 1) : z ∈ cyclePolygon n := by
  refine mem_cyclePolygon.2 ⟨h0, hm, fun j hj ↦ ?_⟩
  rw [← Complex.ofReal_natCast, Complex.normSq_sub_ofReal, coe_re, coe_im] at hz ⊢
  -- `Re z` is within `1` of `N_i`, and the other centres are at least `2` away from `N_i`
  have hlo : -1 ≤ z.re - (n.take i).sum := by nlinarith [sq_nonneg z.im]
  have hhi : z.re - (n.take i).sum ≤ 1 := by nlinarith [sq_nonneg z.im]
  rcases lt_trichotomy j i with hji | rfl | hij
  · have h : ((n.take j).sum : ℝ) + 2 ≤ (n.take i).sum := by
      exact_mod_cast List.sum_take_add_le_sum_take hb hji (hji.trans_le hi)
    nlinarith [sq_nonneg z.im]
  · exact hz.ge
  · have h : ((n.take i).sum : ℝ) + 2 ≤ (n.take j).sum := by
      exact_mod_cast List.sum_take_add_le_sum_take hb hij (hij.trans_le hj)
    nlinarith [sq_nonneg z.im]

/-- For `k < ℓ`, the prefix sums satisfy `0 ≤ N_k`, `N_k + 2 ≤ N_(k+1)` and `N_(k+1) ≤ m`. -/
private theorem sum_take_bounds (hn : AdmissibleCycle n) {k : ℕ} (hk : k < n.length) :
    ((n.take k).sum : ℝ) + 2 ≤ (n.take (k + 1)).sum ∧ ((n.take (k + 1)).sum : ℝ) ≤ n.sum := by
  have h₁ := List.sum_take_add_le_sum_take (fun a ha ↦ hn.two_le ha) (Nat.lt_succ_self k) hk
  have h₂ := (List.take_sublist (k + 1) n).sum_le_sum fun _ _ ↦ Nat.zero_le _
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- **The retained arc `[a_k, b_k]` lies in the Ford polygon**, for `k < ℓ`. -/
theorem geodesicSegment_boundaryArcStart_subset_cyclePolygon (hn : AdmissibleCycle n) {k : ℕ}
    (hk : k < n.length) :
    geodesicSegment (boundaryArcStart hn k) (boundaryArcEnd hn k) ⊆ cyclePolygon n := by
  have hb : ∀ a ∈ n, 2 ≤ a := fun a ha ↦ hn.two_le ha
  obtain ⟨h1, h2⟩ := sum_take_bounds hn hk
  have ha := re_boundaryArcStart_mem_Ioo hn k
  have hb' := re_boundaryArcEnd_mem_Ioo hn k
  have h0 : (0 : ℝ) ≤ (n.take k).sum := Nat.cast_nonneg _
  refine geodesicSegment_subset_cyclePolygon
    (mem_cyclePolygon_of_normSq_sub_eq_one hb hk.le (by linarith [ha.1, h0])
      (by linarith [ha.2, h1, h2]) (normSq_boundaryArcStart_sub hn k))
    (mem_cyclePolygon_of_normSq_sub_eq_one hb (by omega) (by linarith [hb'.1, h0, h1])
      (by linarith [hb'.2, h2]) (normSq_boundaryArcEnd_sub hn k))

/-- **The semicircle `A_k` meets the Ford polygon exactly in the retained arc `[a_k, b_k]`**, for
`k < ℓ`: the part of `A_k` before `a_k` lies inside the unit disc about `N_k`, and the part after
`b_k` inside the unit disc about `N_(k+1)`. -/
theorem range_geodesicLine_inter_cyclePolygon (hn : AdmissibleCycle n) {k : ℕ}
    (hk : k < n.length)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ)) :
    range (geodesicLine g) ∩ cyclePolygon n =
      geodesicSegment (boundaryArcStart hn k) (boundaryArcEnd hn k) := by
  have hseg := geodesicSegment_eq_setOf_re_mem_uIcc h₀ h₁
    (sum_take_add_hjPeriodicEvalConj_rotate_lt hn k)
    (boundaryArcStart_mem_range_geodesicLine hn k h₀ h₁)
    (boundaryArcEnd_mem_range_geodesicLine hn hk h₀ h₁)
  have hab : (boundaryArcStart hn k).re ≤ (boundaryArcEnd hn k).re := by
    linarith [(re_boundaryArcStart_mem_Ioo hn k).2, (re_boundaryArcEnd_mem_Ioo hn k).1,
      (sum_take_bounds hn hk).1]
  refine subset_antisymm (fun ζ ⟨hζ, hP⟩ ↦ ?_) fun ζ h ↦
    ⟨(hseg ▸ h).1, geodesicSegment_boundaryArcStart_subset_cyclePolygon hn hk h⟩
  rw [hseg, uIcc_of_le hab]
  refine ⟨hζ, ?_, ?_⟩
  · have h := normSq_sub_sub_one_eq_boundaryArcStart hn k h₀ h₁ hζ
    have hpos := hjPeriodicEvalConj_add_hjPeriodicEval_rotate_pos hn k
    have hle := one_le_normSq_sub_of_mem_cyclePolygon hP k
    nlinarith
  · have h := normSq_sub_sub_one_eq_boundaryArcEnd hn hk h₀ h₁ hζ
    have hpos := boundaryArcEnd_slope_pos hn hk
    have hle := one_le_normSq_sub_of_mem_cyclePolygon hP (k + 1)
    nlinarith

/-! ### The partition of the primitive boundary arc -/

/-- The product `S₁ ⋯ S_k` of half-turns inverts the product `S_k ⋯ S₁`. -/
private theorem prod_halfTurn_inv (k : ℕ) :
    (((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod)⁻¹ =
      ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).reverse.prod := by
  rw [List.prod_inv_reverse, List.map_map]
  simp [Function.comp_def]

/-- If `g` runs along the axis of the boundary word from `w'` to `w`, then `(S₁ ⋯ S_k)⁻¹ g` runs
along `A_k`, for `k ≤ ℓ`, with the same parameters. -/
private theorem prod_halfTurn_inv_mul_smul (hn : AdmissibleCycle n)
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = (hjPeriodicEvalConj n : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) = (hjPeriodicEval n : OnePoint ℝ)) {k : ℕ} (hk : k ≤ n.length) :
    ((psl2zToPSL2R ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod)⁻¹ * g) •
        ((0 : ℝ) : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ) ∧
    ((psl2zToPSL2R ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod)⁻¹ * g) •
        (∞ : OnePoint ℝ) =
      (((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ) := by
  have hb : ∀ a ∈ n, 2 ≤ a := fun a ha ↦ hn.two_le ha
  rw [mul_smul, mul_smul, h₀, h₁, ← map_inv, prod_halfTurn_inv]
  exact ⟨prod_halfTurn_smul_hjPeriodicEvalConj hb hk, prod_halfTurn_smul_hjPeriodicEval hb hk⟩

/-- The parametrization behind the partition: on a unit-speed parametrization of the axis of the
boundary word, the points `S₁ ⋯ S_k a_k` and `S₁ ⋯ S_k b_k = S₁ ⋯ S_(k+1) a_(k+1)` occur at
strictly increasing parameters `t k < t (k + 1)`, from `t 0` at `z` to `t ℓ` at `γ z`. -/
private theorem exists_boundaryArc_params (hn : AdmissibleCycle n) :
    ∃ (g : PSL(2, ℝ)) (t : ℕ → ℝ),
      geodesicLine g (t 0) = boundaryAxisCrossing hn ∧
      geodesicLine g (t n.length) = boundaryWord n • boundaryAxisCrossing hn ∧
      MonotoneOn t (Iic n.length) ∧
      ∀ k < n.length, t k < t (k + 1) ∧
        ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod •
          boundaryArcStart hn k = geodesicLine g (t k) ∧
        ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod •
          boundaryArcEnd hn k = geodesicLine g (t (k + 1)) := by
  have hb : ∀ a ∈ n, 2 ≤ a := fun a ha ↦ hn.two_le ha
  set P : ℕ → PSL(2, ℤ) := fun k ↦ ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod
    with hP
  have hne : (hjPeriodicEvalConj n : OnePoint ℝ) ≠ hjPeriodicEval n := by
    have := hjPeriodicEvalConj_lt_one hb hn.exists_two_lt
    have := one_lt_hjPeriodicEval hb hn.exists_two_lt
    rw [Ne, OnePoint.coe_eq_coe]
    linarith
  obtain ⟨g, hg⟩ := exists_isGeodesicFromTo (p := .inr (hjPeriodicEvalConj n : OnePoint ℝ))
    (q := .inr (hjPeriodicEval n : OnePoint ℝ)) (by simpa using hne)
  obtain ⟨h₀, h₁⟩ := isGeodesicFromTo_inr_inr.1 hg
  -- `(S₁ ⋯ S_k)⁻¹ g` parametrizes `A_k` at the same speed and with the same parameters
  have hax (k : ℕ) (hk : k ≤ n.length) := prod_halfTurn_inv_mul_smul hn h₀ h₁ hk
  have hpt {k : ℕ} {ζ : ℍ}
      (hζ : ζ ∈ range (geodesicLine ((psl2zToPSL2R (P k))⁻¹ * g))) :
      ∃ t, ζ = geodesicLine ((psl2zToPSL2R (P k))⁻¹ * g) t ∧ P k • ζ = geodesicLine g t := by
    obtain ⟨t, rfl⟩ := hζ
    exact ⟨t, rfl, by rw [← psl2zToPSL2R_smul, smul_geodesicLine, mul_inv_cancel_left]⟩
  choose! t ht using fun k (hk : k ≤ n.length) ↦
    hpt (boundaryArcStart_mem_range_geodesicLine hn k (hax k hk).1 (hax k hk).2)
  have hP1 (k : ℕ) : P (k + 1) = P k * halfTurn (n.take (k + 1)).sum := by
    simp [hP, List.range_succ]
  have hend (k : ℕ) (hk : k < n.length) :
      P k • boundaryArcEnd hn k = geodesicLine g (t (k + 1)) := by
    rw [← (ht (k + 1) hk).2, hP1, mul_smul, boundaryArcEnd_def]
  -- along `A_k` the real part increases, and `Re a_k < Re b_k`
  have hlt (k : ℕ) (hk : k < n.length) : t k < t (k + 1) := by
    obtain ⟨h₀', h₁'⟩ := hax k hk.le
    have hb_eq : boundaryArcEnd hn k =
        geodesicLine ((psl2zToPSL2R (P k))⁻¹ * g) (t (k + 1)) := by
      rw [← smul_geodesicLine, ← hend k hk, ← psl2zToPSL2R_smul, inv_smul_smul]
    refine (strictMono_re_geodesicLine h₀' h₁'
      (sum_take_add_hjPeriodicEvalConj_rotate_lt hn k)).lt_iff_lt.1 ?_
    rw [← (ht k hk.le).1, ← hb_eq]
    linarith [(re_boundaryArcStart_mem_Ioo hn k).2, (re_boundaryArcEnd_mem_Ioo hn k).1,
      (sum_take_bounds hn hk).1]
  refine ⟨g, t, ?_, ?_, monotoneOn_of_le_add_one ordConnected_Iic
    fun k _ _ hk ↦ (hlt k (mem_Iic.1 hk)).le, fun k hk ↦ ⟨hlt k hk, (ht k hk.le).2, hend k hk⟩⟩
  · simpa [hP] using ((ht 0 (Nat.zero_le _)).2).symm
  · rw [← (ht _ le_rfl).2, boundaryArcStart_length, boundaryArcStart_zero, ← Int.cast_natCast,
      ← coe_T_zpow_smul, zpow_natCast, smul_smul, hP, prod_halfTurn_mul_T_pow_sum]

/-- **The finite partition of the primitive boundary arc.** The arc `[z, γ z]` of the axis of the
boundary word `γ` is the union of the retained arcs `[a_k, b_k] ⊆ P(n)`, `k < ℓ`, pulled back by
`S₁ ⋯ S_k`: cutting `[z, γ z]` at the circle about `N₁`, keeping the piece in the Ford polygon and
moving the rest by `S₁`, then continuing at `N₂, …, N_ℓ`, exhausts it. -/
theorem geodesicSegment_boundaryAxisCrossing_eq_biUnion (hn : AdmissibleCycle n) :
    geodesicSegment (boundaryAxisCrossing hn) (boundaryWord n • boundaryAxisCrossing hn) =
      ⋃ k ∈ Finset.range n.length,
        ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod •
          geodesicSegment (boundaryArcStart hn k) (boundaryArcEnd hn k) := by
  obtain ⟨g, t, h0, hℓ, hmono, ht⟩ := exists_boundaryArc_params hn
  have hpiece (k : ℕ) (hk : k < n.length) :
      ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod •
          geodesicSegment (boundaryArcStart hn k) (boundaryArcEnd hn k) =
        geodesicLine g '' Icc (t k) (t (k + 1)) := by
    obtain ⟨hlt, ha, hb⟩ := ht k hk
    have hsmul (h : PSL(2, ℤ)) (s : Set ℍ) : h • s = psl2zToPSL2R h • s := by
      simp only [← image_smul, psl2zToPSL2R_smul]
    rw [hsmul, smul_geodesicSegment, psl2zToPSL2R_smul, psl2zToPSL2R_smul, ha, hb,
      geodesicSegment_geodesicLine, uIcc_of_le hlt.le]
  have h0le {j : ℕ} (hj : j ≤ n.length) : t 0 ≤ t j :=
    hmono (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hj) (Nat.zero_le j)
  -- the first `j` pieces make up the part of the arc from `t 0` to `t j`
  have key (j : ℕ) (hj0 : 0 < j) (hj : j ≤ n.length) :
      geodesicLine g '' Icc (t 0) (t j) =
        ⋃ k ∈ Finset.range j, ((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod •
          geodesicSegment (boundaryArcStart hn k) (boundaryArcEnd hn k) := by
    induction j, hj0 using Nat.le_induction with
    | base => rw [Finset.range_one, Finset.set_biUnion_singleton, hpiece 0 (by omega), zero_add]
    | succ j _ ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, ← ih (by omega),
        hpiece j (by omega), ← image_union,
        Icc_union_Icc_eq_Icc (h0le (by omega)) (ht j (by omega)).1.le]
  rw [← hℓ, ← h0, geodesicSegment_geodesicLine, uIcc_of_le (h0le le_rfl),
    key _ (List.length_pos_iff.2 hn.ne_nil) le_rfl]

/-- **The retained arcs add up to the displacement of the boundary word**: the hyperbolic lengths
of the retained arcs `[a_k, b_k]`, `k < ℓ`, sum to `dist z (γ z)`, the translation length of `γ`
along its axis. -/
theorem sum_dist_boundaryArcStart_boundaryArcEnd (hn : AdmissibleCycle n) :
    ∑ k ∈ Finset.range n.length, dist (boundaryArcStart hn k) (boundaryArcEnd hn k) =
      dist (boundaryAxisCrossing hn) (boundaryWord n • boundaryAxisCrossing hn) := by
  obtain ⟨g, t, h0, hℓ, hmono, ht⟩ := exists_boundaryArc_params hn
  have hpiece (k : ℕ) (hk : k ∈ Finset.range n.length) :
      dist (boundaryArcStart hn k) (boundaryArcEnd hn k) = t (k + 1) - t k := by
    obtain ⟨hlt, ha, hb⟩ := ht k (Finset.mem_range.1 hk)
    rw [← dist_smul (psl2zToPSL2R
      (((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).prod)), psl2zToPSL2R_smul,
      psl2zToPSL2R_smul, ha, hb,
      dist_geodesicLine, abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_range_sub, ← hℓ, ← h0, dist_geodesicLine,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 le_rfl)
      (Nat.zero_le _)))]

end TauCeti.ModularGroup
