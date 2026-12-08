/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Operator.Compact.ProjectionMethod
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Data.Fin.Crossing

/-!
# Piecewise linear interpolation and collocation with linear splines

On a mesh `a = t₀ < t₁ < ⋯ < t_N = b` of an interval `[a, b]`, the piecewise linear
interpolant `P φ` of a continuous function `φ` agrees with `φ` at the nodes and is affine on
every cell `[tᵢ, tᵢ₊₁]`. The predicate `TauCeti.IsPiecewiseLinearInterpolation` says that a
bounded operator `P` on `C([a, b], 𝕜)` is given by this formula on every cell.

For `a < b`, on every cell `P φ` is a convex combination of two values of `φ`. Hence `P` has
norm at most `1`, it is a projection because `P φ` and `φ` agree at the nodes, and the error
`‖P φ - φ‖` is at most the oscillation of `φ` over distances up to the mesh width. Along meshes
whose widths tend to `0` the interpolation operators therefore converge pointwise to the
identity.

For a compact operator `A` on `C([a, b], 𝕜)` with `1 - A` injective, the collocation method with
linear splines replaces `φ - A φ = f` by `φₙ - Pₙ A φₙ = Pₙ f`. For large `n` this equation is
uniquely solvable and `‖φₙ - φ‖ ≤ C ‖Pₙ φ - φ‖`.

## Main definitions

* `TauCeti.IsPiecewiseLinearInterpolation hab t P`: `P` is piecewise linear interpolation on
  the mesh `t` of `[a, b]`.

## Main results

* `TauCeti.IsPiecewiseLinearInterpolation.iccExtend_apply_castSucc`,
  `TauCeti.IsPiecewiseLinearInterpolation.iccExtend_apply_succ`: `P φ` agrees with `φ` at the
  ends of a nondegenerate cell.
* `TauCeti.IsPiecewiseLinearInterpolation.norm_apply_sub_le`: on a cell, `P φ s` is within `ε`
  of any number that the two nodal values are within `ε` of.
* `TauCeti.IsPiecewiseLinearInterpolation.norm_le_one`,
  `TauCeti.IsPiecewiseLinearInterpolation.comp_self`: the interpolation operator has norm at
  most `1` and is a projection.
* `TauCeti.IsPiecewiseLinearInterpolation.norm_apply_sub_le_of_dist`: the interpolation error is
  at most the oscillation of `φ` over the mesh width.
* `TauCeti.tendsto_apply_of_isPiecewiseLinearInterpolation`,
  `TauCeti.tendsto_pwLinearInterpolation`: pointwise convergence to the identity as the mesh
  width tends to `0`.
* `TauCeti.pwLinear_collocation_tendsto`: convergence of the collocation method with linear
  splines for compact operators.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences 82, Springer,
  2014, Theorem 13.10, p. 246, and Theorem 13.14 with the paragraph before it, p. 251.
-/

public section

open Filter Topology Set

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}

/-- **Piecewise linear interpolation** on the mesh `t` of `[a, b]`: on every cell
`[t i, t (i + 1)]` the function `P φ` is the affine function through the values of `φ` at the two
ends of the cell. Values of `φ` at the nodes are read through `Set.IccExtend`. On a strictly
increasing mesh `P φ` then agrees with `φ` at the nodes. If the mesh has no cell, or no cell
meets `[a, b]`, the condition holds for every operator. -/
def IsPiecewiseLinearInterpolation {a b : ℝ} (hab : a ≤ b) {N : ℕ} (t : Fin (N + 1) → ℝ)
    (P : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)) : Prop :=
  ∀ (φ : C(Icc a b, 𝕜)) (i : Fin N) (s : Icc a b), t i.castSucc ≤ s → (s : ℝ) ≤ t i.succ →
    P φ s = (((t i.succ - s) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) *
        Set.IccExtend hab φ (t i.castSucc) +
      (((s - t i.castSucc) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) * Set.IccExtend hab φ (t i.succ)

theorem isPiecewiseLinearInterpolation_iff {hab : a ≤ b} {N : ℕ} {t : Fin (N + 1) → ℝ}
    {P : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)} :
    IsPiecewiseLinearInterpolation hab t P ↔
      ∀ (φ : C(Icc a b, 𝕜)) (i : Fin N) (s : Icc a b), t i.castSucc ≤ s → (s : ℝ) ≤ t i.succ →
        P φ s = (((t i.succ - s) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) *
            Set.IccExtend hab φ (t i.castSucc) +
          (((s - t i.castSucc) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) *
            Set.IccExtend hab φ (t i.succ) :=
  Iff.rfl

namespace IsPiecewiseLinearInterpolation

section Cell

variable {hab : a ≤ b} {N : ℕ} {t : Fin (N + 1) → ℝ} {P : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)}

/-- The value of a piecewise linear interpolant on a cell of the mesh. -/
theorem apply_eq (h : IsPiecewiseLinearInterpolation hab t P) (φ : C(Icc a b, 𝕜)) (i : Fin N)
    {s : Icc a b} (hs : t i.castSucc ≤ s) (hs' : (s : ℝ) ≤ t i.succ) :
    P φ s = (((t i.succ - s) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) *
        Set.IccExtend hab φ (t i.castSucc) +
      (((s - t i.castSucc) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) *
        Set.IccExtend hab φ (t i.succ) :=
  h φ i s hs hs'

/-- A piecewise linear interpolant agrees with the function at the left end of a nondegenerate
cell. -/
theorem iccExtend_apply_castSucc (h : IsPiecewiseLinearInterpolation hab t P)
    (φ : C(Icc a b, 𝕜)) {i : Fin N} (hi : t i.castSucc < t i.succ)
    (hmem : t i.castSucc ∈ Icc a b) :
    Set.IccExtend hab (P φ) (t i.castSucc) = Set.IccExtend hab φ (t i.castSucc) := by
  rw [Set.IccExtend_of_mem _ _ hmem, h.apply_eq φ i (s := ⟨_, hmem⟩) le_rfl hi.le, sub_self,
    zero_div, div_self (sub_pos.2 hi).ne', RCLike.ofReal_one, RCLike.ofReal_zero, one_mul,
    zero_mul, add_zero]

/-- A piecewise linear interpolant agrees with the function at the right end of a nondegenerate
cell. -/
theorem iccExtend_apply_succ (h : IsPiecewiseLinearInterpolation hab t P)
    (φ : C(Icc a b, 𝕜)) {i : Fin N} (hi : t i.castSucc < t i.succ) (hmem : t i.succ ∈ Icc a b) :
    Set.IccExtend hab (P φ) (t i.succ) = Set.IccExtend hab φ (t i.succ) := by
  rw [Set.IccExtend_of_mem _ _ hmem, h.apply_eq φ i (s := ⟨_, hmem⟩) hi.le le_rfl, sub_self,
    zero_div, div_self (sub_pos.2 hi).ne', RCLike.ofReal_one, RCLike.ofReal_zero, one_mul,
    zero_mul, zero_add]

/-- On a nondegenerate cell the value of a piecewise linear interpolant is a convex combination
of the values of `φ` at the two ends: if both are within `ε` of a number `c`, so is `P φ s`. -/
theorem norm_apply_sub_le (h : IsPiecewiseLinearInterpolation hab t P) (φ : C(Icc a b, 𝕜))
    {i : Fin N} (hi : t i.castSucc < t i.succ) {s : Icc a b} (hs : t i.castSucc ≤ s)
    (hs' : (s : ℝ) ≤ t i.succ) {c : 𝕜} {ε : ℝ}
    (hl : ‖Set.IccExtend hab φ (t i.castSucc) - c‖ ≤ ε)
    (hr : ‖Set.IccExtend hab φ (t i.succ) - c‖ ≤ ε) : ‖P φ s - c‖ ≤ ε := by
  have hw : 0 < t i.succ - t i.castSucc := sub_pos.2 hi
  have hp : 0 ≤ (t i.succ - s) / (t i.succ - t i.castSucc) := div_nonneg (sub_nonneg.2 hs') hw.le
  have hq : 0 ≤ (s - t i.castSucc) / (t i.succ - t i.castSucc) := div_nonneg (sub_nonneg.2 hs) hw.le
  have hsum : (t i.succ - s) / (t i.succ - t i.castSucc) +
      (s - t i.castSucc) / (t i.succ - t i.castSucc) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hw.ne']
  have hsum' : (((t i.succ - s) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) +
      (((s - t i.castSucc) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) = 1 := by
    exact_mod_cast hsum
  have heq : P φ s - c = (((t i.succ - s) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) *
        (Set.IccExtend hab φ (t i.castSucc) - c) +
      (((s - t i.castSucc) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) *
        (Set.IccExtend hab φ (t i.succ) - c) := by
    rw [h.apply_eq φ i hs hs']
    linear_combination c * hsum'
  rw [heq]
  calc _ ≤ (t i.succ - s) / (t i.succ - t i.castSucc) * ε +
        (s - t i.castSucc) / (t i.succ - t i.castSucc) * ε := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left hl hp
        · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hq]
          exact mul_le_mul_of_nonneg_left hr hq
    _ = ε := by rw [← add_mul, hsum, one_mul]

end Cell

section Mesh

variable {N : ℕ} {t : Fin (N + 1) → ℝ} {P : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)}

/-- Every point of `[a, b]` lies in a cell of a strictly increasing mesh of `[a, b]`, `a < b`;
the cell is nondegenerate and its ends lie in `[a, b]`. -/
private theorem exists_cell (hab : a < b) (ht : StrictMono t) (ht0 : t 0 = a)
    (ht1 : t (Fin.last N) = b) (s : Icc a b) :
    ∃ i : Fin N, t i.castSucc < t i.succ ∧ t i.castSucc ≤ s ∧ (s : ℝ) ≤ t i.succ ∧
      t i.castSucc ∈ Icc a b ∧ t i.succ ∈ Icc a b := by
  have hN : N ≠ 0 := by
    rintro rfl
    exact hab.ne (ht0.symm.trans ht1)
  have hmem (j : Fin (N + 1)) : t j ∈ Icc a b :=
    ⟨ht0 ▸ ht.monotone (Fin.zero_le j), ht1 ▸ ht.monotone (Fin.le_last j)⟩
  obtain ⟨i, hi, hi'⟩ := Fin.exists_castSucc_le_and_le_succ t hN (ht0.le.trans s.property.1)
    (s.property.2.trans ht1.ge)
  exact ⟨i, ht Fin.castSucc_lt_succ, hi, hi', hmem _, hmem _⟩

/-- On a strictly increasing mesh of `[a, b]` with `a < b` and cells of width at most `δ`, the
piecewise linear interpolant of `φ` is within `ε` of `φ` if `φ` varies by at most `ε` over
distances at most `δ`. -/
theorem norm_apply_sub_le_of_dist (hab : a < b) (h : IsPiecewiseLinearInterpolation hab.le t P)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) {δ ε : ℝ}
    (hδ : ∀ i : Fin N, t i.succ - t i.castSucc ≤ δ) {φ : C(Icc a b, 𝕜)}
    (hφ : ∀ x y : Icc a b, dist x y ≤ δ → ‖φ x - φ y‖ ≤ ε) : ‖P φ - φ‖ ≤ ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨i, hlt, -⟩ := exists_cell hab ht ht0 ht1 ⟨a, left_mem_Icc.2 hab.le⟩
    refine (norm_nonneg _).trans (hφ ⟨a, left_mem_Icc.2 hab.le⟩ ⟨a, left_mem_Icc.2 hab.le⟩ ?_)
    rw [dist_self]
    linarith [hδ i]
  refine (ContinuousMap.norm_le _ hε).2 fun s ↦ ?_
  obtain ⟨i, hlt, hi, hi', hl, hr⟩ := exists_cell hab ht ht0 ht1 s
  rw [ContinuousMap.sub_apply]
  refine h.norm_apply_sub_le φ hlt hi hi' ?_ ?_
  · rw [Set.IccExtend_of_mem _ _ hl]
    refine hφ _ _ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hδ i]
  · rw [Set.IccExtend_of_mem _ _ hr]
    refine hφ _ _ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hδ i]

/-- Piecewise linear interpolation on a strictly increasing mesh of `[a, b]`, `a < b`, does not
increase the sup norm. -/
theorem norm_apply_le (hab : a < b) (h : IsPiecewiseLinearInterpolation hab.le t P)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (φ : C(Icc a b, 𝕜)) :
    ‖P φ‖ ≤ ‖φ‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg φ)).2 fun s ↦ ?_
  obtain ⟨i, hlt, hi, hi', hl, hr⟩ := exists_cell hab ht ht0 ht1 s
  rw [← sub_zero (P φ s)]
  refine h.norm_apply_sub_le φ hlt hi hi' ?_ ?_
  · rw [sub_zero, Set.IccExtend_of_mem _ _ hl]
    exact φ.norm_coe_le_norm _
  · rw [sub_zero, Set.IccExtend_of_mem _ _ hr]
    exact φ.norm_coe_le_norm _

/-- A piecewise linear interpolation operator on a strictly increasing mesh of `[a, b]`,
`a < b`, has norm at most `1`. -/
theorem norm_le_one (hab : a < b) (h : IsPiecewiseLinearInterpolation hab.le t P)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) : ‖P‖ ≤ 1 :=
  P.opNorm_le_bound zero_le_one fun φ ↦ by
    rw [one_mul]
    exact h.norm_apply_le hab ht ht0 ht1 φ

/-- A piecewise linear interpolation operator on a strictly increasing mesh of `[a, b]`,
`a < b`, is a projection: the interpolant of `P φ` is `P φ`, because `P φ` and `φ` agree at
the nodes. -/
theorem comp_self (hab : a < b) (h : IsPiecewiseLinearInterpolation hab.le t P)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) : P ∘L P = P := by
  ext φ s
  obtain ⟨i, hlt, hi, hi', hl, hr⟩ := exists_cell hab ht ht0 ht1 s
  rw [ContinuousLinearMap.comp_apply, h.apply_eq (P φ) i hi hi', h.apply_eq φ i hi hi',
    h.iccExtend_apply_castSucc φ hlt hl, h.iccExtend_apply_succ φ hlt hr]

end Mesh

end IsPiecewiseLinearInterpolation

/-- **Convergence of piecewise linear interpolation along a filter.** On strictly increasing
meshes of `[a, b]`, `a < b`, whose widths tend to `0` along a filter, the piecewise linear
interpolants of a continuous function converge to it uniformly. -/
theorem tendsto_apply_of_isPiecewiseLinearInterpolation {ι : Type*} {l : Filter ι} (hab : a < b)
    {N : ι → ℕ} {t : (n : ι) → Fin (N n + 1) → ℝ} (ht : ∀ n, StrictMono (t n))
    (ht0 : ∀ n, t n 0 = a) (ht1 : ∀ n, t n (Fin.last (N n)) = b)
    (hwidth : ∀ ε > 0, ∀ᶠ n in l, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε)
    {P : ι → C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)}
    (hP : ∀ n, IsPiecewiseLinearInterpolation hab.le (t n) (P n)) (φ : C(Icc a b, 𝕜)) :
    Tendsto (fun n ↦ P n φ) l (𝓝 φ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hφ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (ε / 2) (half_pos hε)
  filter_upwards [hwidth (δ / 2) (half_pos hδ)] with n hn
  rw [dist_eq_norm]
  refine ((hP n).norm_apply_sub_le_of_dist hab (ht n) (ht0 n) (ht1 n) hn
    fun x y hxy ↦ ?_).trans_lt (half_lt_self hε)
  rw [← dist_eq_norm]
  exact (hφ (hxy.trans_lt (half_lt_self hδ))).le

/-- **Convergence of piecewise linear interpolation.** On strictly increasing meshes of
`[a, b]`, `a < b`, whose widths tend to `0`, the piecewise linear interpolation operators are
projections of norm at most `1` and converge pointwise to the identity. -/
theorem tendsto_pwLinearInterpolation (hab : a < b) {N : ℕ → ℕ}
    {t : (n : ℕ) → Fin (N n + 1) → ℝ} (ht : ∀ n, StrictMono (t n)) (ht0 : ∀ n, t n 0 = a)
    (ht1 : ∀ n, t n (Fin.last (N n)) = b)
    (hwidth : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε)
    {P : ℕ → C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)}
    (hP : ∀ n, IsPiecewiseLinearInterpolation hab.le (t n) (P n)) :
    (∀ n, P n ∘L P n = P n ∧ ‖P n‖ ≤ 1) ∧ ∀ φ, Tendsto (fun n ↦ P n φ) atTop (𝓝 φ) :=
  ⟨fun n ↦ ⟨(hP n).comp_self hab (ht n) (ht0 n) (ht1 n),
      (hP n).norm_le_one hab (ht n) (ht0 n) (ht1 n)⟩,
    tendsto_apply_of_isPiecewiseLinearInterpolation hab ht ht0 ht1 hwidth hP⟩

/-- **Collocation with linear splines.** Let `A` be a compact operator on `C([a, b])`, `a < b`,
with `1 - A` injective, and let `Pₙ` be piecewise linear interpolation operators on strictly
increasing meshes of `[a, b]` whose widths tend to `0`. Then eventually `1 - Pₙ A` is
invertible, and there is a constant `C` such that for these `n` the collocation solution
`φₙ = (1 - Pₙ A)⁻¹ (Pₙ f)` of every equation `φ - A φ = f` satisfies
`‖φₙ - φ‖ ≤ C ‖Pₙ φ - φ‖`. -/
theorem pwLinear_collocation_tendsto (hab : a < b) {N : ℕ → ℕ}
    {t : (n : ℕ) → Fin (N n + 1) → ℝ} (ht : ∀ n, StrictMono (t n)) (ht0 : ∀ n, t n 0 = a)
    (ht1 : ∀ n, t n (Fin.last (N n)) = b)
    (hwidth : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε)
    {P : ℕ → C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)}
    (hP : ∀ n, IsPiecewiseLinearInterpolation hab.le (t n) (P n))
    {A : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)} (hA : IsCompactOperator A)
    (hinj : Function.Injective (1 - A : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜))) :
    ∃ C : ℝ, ∀ᶠ n in atTop, IsUnit (1 - P n ∘L A) ∧
      ∀ φ f : C(Icc a b, 𝕜), φ - A φ = f →
        ‖Ring.inverse (1 - P n ∘L A) (P n f) - φ‖ ≤ C * ‖P n φ - φ‖ := by
  have hT := tendsto_pwLinearInterpolation hab ht ht0 ht1 hwidth hP
  have hunit : IsUnit ((1 : 𝕜) • (1 : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)) - A) := by
    rw [one_smul]
    exact hA.isUnit_one_sub_iff_injective.2 hinj
  obtain ⟨C, hC⟩ := hA.exists_projection_secondKind_bounds (fun n ↦ (hT.1 n).1) hT.2 hunit
  refine ⟨C, hC.mono fun n hn ↦ ?_⟩
  simp only [one_smul, norm_one, one_mul] at hn
  obtain ⟨hu, hinv, hsol⟩ := hn
  refine ⟨hu, fun φ f hf ↦ ?_⟩
  obtain ⟨-, -, -, hle⟩ := hsol φ f hf
  rw [norm_sub_rev, norm_sub_rev (P n φ)]
  exact hle.trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))

end TauCeti
