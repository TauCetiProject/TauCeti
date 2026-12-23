/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.NumericalAnalysis.Enclosure.ProjectionConstants
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.CurveAction.Polygonal

/-!
# Cellwise affine Sobolev classes and interpolation on monotone grids

The strict meshes of `TauCeti.NumericalAnalysis.Enclosure.InterpolationProjection` admit a
projection operator on `D1p0`. Here we describe the space by its weak gradient so that nodes
may repeat, and give the explicit `linearInterpolate` formula on uniform grids.

Let `a = x 0 ≤ x 1 ≤ ⋯ ≤ x N = b` be a partition of `[a, b]`, with `a < b`. The classes of
`W^{1,p}(a, b)` whose weak gradient is almost everywhere constant on each cell `(x k, x (k + 1))`
form a subspace, `TauCeti.W1p.cellwiseAffineSubmodule a b p x N`; their continuous
representatives are the continuous functions on `[a, b]` that are affine on each cell. For every
`u ∈ W^{1,p}(a, b)` there is such a class `w` whose representative agrees with that of `u` at all
nodes: the piecewise linear interpolant of `u`. The error `e = u - w` vanishes at the nodes, so
`∫_{x k}^{x (k + 1)} e' = 0` on each cell, and therefore `∫_a^b e' v' = 0` for every `v` whose
gradient is constant on the cells: the gradient of the interpolation error is orthogonal to the
gradients of the cellwise affine classes. For `p = 2` this makes `w` the best approximation of `u`
in the seminorm `‖u'‖_{L²}` among the cellwise affine classes, that is the orthogonal projection
onto them for the inner product `⟪u', v'⟫_{L²}` of `H¹₀(a, b)`.

For the uniform partition into `N ≠ 0` cells, the interpolant is
`t ↦ linearInterpolate (fun k ↦ u(uniformNode a b N k)) ((t - a) / h)` with `h = (b - a) / N`,
and for `p < ∞` the difference `u - w` lies in `W^{1,p}_0(a, b)`, so `w ∈ W^{1,p}_0(a, b)` when
`u ∈ W^{1,p}_0(a, b)`. The statement on `u - w` fails for `p = ∞`, where `W^{1,∞}_0` is the
closure of the test functions in the `W^{1,∞}` norm: for `u = x (1 - x)` on `(0, 1)` and `N = 1`
the interpolant is `0`, while `u ∉ W^{1,∞}_0(0, 1)`
(`TauCeti.W1p.exists_intervalTraceL_eq_zero_notMem_w1p0Submodule_top`).

## Main definitions

* `TauCeti.W1p.cellwiseAffineSubmodule a b p x N`: the classes of `W^{1,p}(a, b)` with weak
  gradient almost everywhere constant on each cell `(x k, x (k + 1))`, `k < N`.

## Main results

* `TauCeti.W1p.intervalRepresentativeL_eq_of_mem_cellwiseAffineSubmodule`: on each cell inside
  `[a, b]`, the representative of a cellwise affine class is affine, through its two node values.
* `TauCeti.W1p.exists_mem_cellwiseAffineSubmodule_intervalRepresentativeL_eq`: existence of the
  piecewise linear interpolant on a partition of `[a, b]`.
* `TauCeti.W1p.integral_gradient_mul_gradient_eq_zero_of_mem_cellwiseAffineSubmodule`: a class
  vanishing at the nodes has gradient orthogonal to the gradients of the cellwise affine classes.
* `TauCeti.W1p.norm_gradient_sub_le_of_mem_cellwiseAffineSubmodule`: for `p = 2`, the interpolant
  minimises `‖(u - v)'‖_{L²}` over the cellwise affine classes `v`.
* `TauCeti.W1p.exists_interpolant_uniformNode`: on the uniform partition, the interpolant is
  `linearInterpolate` of the node values, has the boundary values of `u`, and its error is
  gradient-orthogonal to the cellwise affine classes.
* `TauCeti.W1p.exists_interpolant_uniformNode_w1p0`: the uniform interpolant of an `H¹₀` class
  is its best approximation in the piecewise linear subspace of `H¹₀`.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer Series in Computational Mathematics 53,
  Springer, 2019, p. 15.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti.W1p

variable {a b : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {x : ℕ → ℝ} {N : ℕ}

/-- The classes of `W^{1,p}(a, b)` whose weak gradient is almost everywhere constant on each cell
`(x k, x (k + 1))` with `k < N`. For a partition `a = x 0 ≤ ⋯ ≤ x N = b` these are the classes
whose continuous representative is affine on every cell. -/
def cellwiseAffineSubmodule (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ℕ → ℝ) (N : ℕ) :
    Submodule ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) where
  carrier := {v | ∀ k < N, ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b),
    t ∈ Ioo (x k) (x (k + 1)) → gradient v t = c}
  zero_mem' k _ := ⟨0, by
    filter_upwards [(Lp.coeFn_zero ℝ p (volume.restrict (Ioo a b)))] with t ht _
    rw [map_zero]
    exact ht⟩
  add_mem' {u v} hu hv k hk := by
    obtain ⟨c, hc⟩ := hu k hk
    obtain ⟨d, hd⟩ := hv k hk
    refine ⟨c + d, ?_⟩
    filter_upwards [gradient_add_ae u v, hc, hd] with t ht hct hdt hmem
    rw [ht, Pi.add_apply, hct hmem, hdt hmem]
  smul_mem' r {v} hv k hk := by
    obtain ⟨c, hc⟩ := hv k hk
    refine ⟨r * c, ?_⟩
    filter_upwards [gradient_smul_ae r v, hc] with t ht hct hmem
    rw [ht, Pi.smul_apply, hct hmem, smul_eq_mul]

/-- Membership in `cellwiseAffineSubmodule a b p x N`: on each cell `(x k, x (k + 1))` with
`k < N`, the weak gradient is almost everywhere constant. -/
theorem mem_cellwiseAffineSubmodule_iff {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} :
    v ∈ cellwiseAffineSubmodule a b p x N ↔ ∀ k < N, ∃ c : ℝ,
      ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ Ioo (x k) (x (k + 1)) → gradient v t = c :=
  Iff.rfl

/-- On each cell contained in the interval, the weak gradient of a cellwise affine class
agrees almost everywhere with the difference quotient of its nodal values. -/
theorem gradient_ae_eq_of_mem_cellwiseAffineSubmodule (hab : a < b)
    {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hv : v ∈ cellwiseAffineSubmodule a b p x N)
    {k : ℕ} (hk : k < N) (hak : a ≤ x k) (hkb : x (k + 1) ≤ b) :
    ∀ᵐ r, r ∈ Ioo (x k) (x (k + 1)) → gradient v r =
      (intervalRepresentativeL hab v (projIcc a b hab.le (x (k + 1))) -
        intervalRepresentativeL hab v (projIcc a b hab.le (x k))) / (x (k + 1) - x k) := by
  obtain ⟨c, hc⟩ := mem_cellwiseAffineSubmodule_iff.mp hv k hk
  have hc' : ∀ᵐ r, r ∈ Ioo (x k) (x (k + 1)) → gradient v r = c :=
    ((ae_restrict_iff' measurableSet_Ioo).1 hc).mono fun _ h hr ↦
      h (Ioo_subset_Ioo hak hkb hr) hr
  filter_upwards [hc'] with r h hr
  have hlt := hr.1.trans hr.2
  have hxk : x k ∈ Icc a b := ⟨hak, hlt.le.trans hkb⟩
  have hxk1 : x (k + 1) ∈ Icc a b := ⟨hak.trans hlt.le, hkb⟩
  rw [h hr, projIcc_of_mem hab.le hxk1, projIcc_of_mem hab.le hxk,
    intervalRepresentativeL_sub_eq_mul_of_gradient_eq hab v (s := ⟨_, hxk⟩) (t := ⟨_, hxk1⟩)
      hlt.le hc', mul_div_cancel_left₀ _ (sub_ne_zero.2 hlt.ne')]

/-- **Cellwise affine classes are piecewise affine.** On a cell `[x k, x (k + 1)] ⊆ [a, b]` with
`k < N`, the continuous representative of a class of `cellwiseAffineSubmodule a b p x N` is the
affine function through its values at the two nodes. On a degenerate cell `x k = x (k + 1)` the
slope is `0` by the convention `0 / 0 = 0`, and then `t = x k`. -/
theorem intervalRepresentativeL_eq_of_mem_cellwiseAffineSubmodule (hab : a < b)
    {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hv : v ∈ cellwiseAffineSubmodule a b p x N)
    {k : ℕ} (hk : k < N) (hak : a ≤ x k) (hkb : x (k + 1) ≤ b) {t : ℝ}
    (ht : t ∈ Icc (x k) (x (k + 1))) :
    intervalRepresentativeL hab v (projIcc a b hab.le t) =
      intervalRepresentativeL hab v (projIcc a b hab.le (x k)) + (t - x k) *
        ((intervalRepresentativeL hab v (projIcc a b hab.le (x (k + 1))) -
          intervalRepresentativeL hab v (projIcc a b hab.le (x k))) / (x (k + 1) - x k)) := by
  have hxk : x k ∈ Icc a b := ⟨hak, ht.1.trans (ht.2.trans hkb)⟩
  have htI : t ∈ Icc a b := ⟨hak.trans ht.1, ht.2.trans hkb⟩
  have hc := gradient_ae_eq_of_mem_cellwiseAffineSubmodule hab hv hk hak hkb
  have h := intervalRepresentativeL_sub_eq_mul_of_gradient_eq hab v (s := ⟨_, hxk⟩)
    (t := ⟨_, htI⟩) ht.1 (hc.mono fun _ h hr ↦ h ⟨hr.1, hr.2.trans_le ht.2⟩)
  rw [projIcc_of_mem hab.le htI, projIcc_of_mem hab.le hxk]
  rw [projIcc_of_mem hab.le hxk] at h
  exact sub_eq_iff_eq_add'.mp h

/-- **The piecewise linear interpolant.** For nodes `x 0 ≤ ⋯ ≤ x N` and `u ∈ W^{1,p}(a, b)`, some
class with weak gradient constant on each cell has the same representative values as `u` at all
nodes. By `intervalRepresentativeL_eq_of_mem_cellwiseAffineSubmodule` it is the continuous
piecewise linear interpolant of `u` at the nodes; nodes outside `[a, b]` act through their
projections onto `[a, b]`. -/
theorem exists_mem_cellwiseAffineSubmodule_intervalRepresentativeL_eq (hab : a < b)
    (hx : MonotoneOn x (Iic N)) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ∃ w ∈ cellwiseAffineSubmodule a b p x N, ∀ k ≤ N,
      intervalRepresentativeL hab w (projIcc a b hab.le (x k)) =
        intervalRepresentativeL hab u (projIcc a b hab.le (x k)) := by
  -- Work with the projections `y k ∈ [a, b]` of the nodes.
  set y : ℕ → Icc a b := fun k ↦ projIcc a b hab.le (x k)
  have hymono : ∀ {i j}, j ≤ N → i ≤ j → (y i : ℝ) ≤ y j := fun hj hij ↦
    monotone_projIcc hab.le (hx (mem_Iic.2 (hij.trans hj)) (mem_Iic.2 hj) hij)
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, ∀ k, m k =
      (intervalRepresentativeL hab u (y (k + 1)) - intervalRepresentativeL hab u (y k)) /
        ((y (k + 1) : ℝ) - y k) :=
    ⟨_, fun _ ↦ rfl⟩
  -- The gradient of the interpolant: the slope `m k` on the cell `[y k, y (k + 1))`.
  set g : ℝ → ℝ := fun s ↦
    ∑ k ∈ Finset.range N, (Ico (y k : ℝ) (y (k + 1))).indicator (fun _ ↦ m k) s
  have hg : MemLp g p (volume.restrict (Ioo a b)) :=
    memLp_finsetSum _ fun k _ ↦ (memLp_const (m k)).indicator measurableSet_Ico.nullMeasurableSet
  have hgcell : ∀ k < N, ∀ s ∈ Ioo (y k : ℝ) (y (k + 1)), g s = m k := by
    intro k hk s hs
    refine (Finset.sum_eq_single k (fun j hj hjk ↦ indicator_of_notMem (fun hjs ↦ ?_) _)
      (fun h ↦ absurd (Finset.mem_range.2 hk) h)).trans
        (indicator_of_mem (Ioo_subset_Ico_self hs) _)
    have hjN : j < N := Finset.mem_range.1 hj
    rcases hjk.lt_or_gt with h | h
    · exact lt_asymm (hjs.2.trans_le (hymono hk.le h)) hs.1
    · exact (hs.2.trans_le (hymono hjN.le h)).not_ge hjs.1
  obtain ⟨w, hw, hgw⟩ := exists_intervalRepresentativeL_eq_and_gradient_ae_eq hab (y 0).property
    (intervalRepresentativeL hab u (y 0)) hg
  refine ⟨w, mem_cellwiseAffineSubmodule_iff.mpr fun k hk ↦ ⟨m k, ?_⟩, fun k hk ↦ ?_⟩
  · filter_upwards [hgw, ae_restrict_mem measurableSet_Ioo] with s hs hsab hmem
    -- A point of `(a, b)` in `(x k, x (k + 1))` lies in `(y k, y (k + 1))`.
    have hsy : s ∈ Ioo (y k : ℝ) (y (k + 1)) := by
      simp only [y, Set.coe_projIcc, mem_Ioo]
      exact ⟨max_lt hsab.1 (min_lt_of_right_lt hmem.1),
        lt_max_of_lt_right (lt_min hsab.2 hmem.2)⟩
    exact hs.trans (hgcell k hk s hsy)
  induction k with
  | zero => rw [hw, intervalIntegral.integral_same, add_zero]
  | succ k ih =>
    have hk' : k < N := hk
    have h := intervalRepresentativeL_sub_eq_mul_of_gradient_eq hab w (s := y k) (t := y (k + 1))
      (hymono hk k.le_succ) (σ := m k) (by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hgw] with s hs hsk
        rw [hs (Ioo_subset_Ioo (y k).property.1 (y (k + 1)).property.2 hsk), hgcell k hk' s hsk])
    rw [ih hk'.le, sub_eq_iff_eq_add, hm] at h
    rw [h, mul_div_cancel_of_imp' fun h0 ↦
      sub_eq_zero.2 (congrArg _ (Subtype.ext (sub_eq_zero.1 h0))), sub_add_cancel]

/-- **Orthogonality of the interpolation error.** Let `a = x 0 ≤ ⋯ ≤ x N = b` be a partition of
`[a, b]`. If the representative of `e ∈ W^{1,p}(a, b)` vanishes at all nodes, then
`∫_a^b e' v' = 0` for every class `v ∈ W^{1,q}(a, b)` whose weak gradient is constant on each
cell. -/
theorem integral_gradient_mul_gradient_eq_zero_of_mem_cellwiseAffineSubmodule (hab : a < b)
    (hx : MonotoneOn x (Iic N)) (hx0 : x 0 = a) (hxN : x N = b)
    {e : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (he : ∀ k ≤ N, intervalRepresentativeL hab e (projIcc a b hab.le (x k)) = 0)
    {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ q} (hv : v ∈ cellwiseAffineSubmodule a b q x N) :
    ∫ t in Ioo a b, gradient e t * gradient v t = 0 := by
  have hxIcc : ∀ k ≤ N, x k ∈ Icc a b := fun k hk ↦
    ⟨hx0 ▸ hx (mem_Iic.2 N.zero_le) (mem_Iic.2 hk) k.zero_le,
      hxN ▸ hx (mem_Iic.2 hk) (mem_Iic.2 le_rfl) hk⟩
  have he' : ∀ k (hk : k ≤ N), intervalRepresentativeL hab e ⟨x k, hxIcc k hk⟩ = 0 :=
    fun k hk ↦ projIcc_of_mem hab.le (hxIcc k hk) ▸ he k hk
  -- On each cell the integrand is `e' c`, and `∫ e' = 0` over the cell.
  have hcell : ∀ k < N,
      IntervalIntegrable (fun t ↦ gradient e t * gradient v t) volume (x k) (x (k + 1)) ∧
        ∫ t in x k..x (k + 1), gradient e t * gradient v t = 0 := by
    intro k hk
    have hle : x k ≤ x (k + 1) := hx (mem_Iic.2 hk.le) (mem_Iic.2 hk) k.le_succ
    obtain ⟨c, hc⟩ := mem_cellwiseAffineSubmodule_iff.mp hv k hk
    have hcongr : (fun t ↦ gradient e t * gradient v t)
        =ᵐ[volume.restrict (uIoc (x k) (x (k + 1)))] fun t ↦ gradient e t * c := by
      rw [uIoc_of_le hle, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hc),
        ae_restrict_mem measurableSet_Ioo] with t ht htk
      rw [ht (Ioo_subset_Ioo (hxIcc k hk.le).1 (hxIcc (k + 1) hk).2 htk) htk]
    have hint := intervalIntegrable_gradient e (hxIcc k hk.le) (hxIcc (k + 1) hk)
    refine ⟨(hint.mul_const c).congr_ae hcongr.symm, ?_⟩
    rw [intervalIntegral.integral_congr_ae_restrict hcongr, intervalIntegral.integral_mul_const,
      integral_gradient_eq_intervalRepresentativeL_sub hab e ⟨_, hxIcc k hk.le⟩
        ⟨_, hxIcc (k + 1) hk⟩, he' k hk.le, he' (k + 1) hk, sub_self, zero_mul]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ (hcell k hk).1
  rw [hx0, hxN, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hsum
  rw [← hsum]
  exact Finset.sum_eq_zero fun k hk ↦ (hcell k (Finset.mem_range.1 hk)).2

private theorem intervalRepresentativeL_sub_eq_zero_at_nodes (hab : a < b)
    {u w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hwu : ∀ k ≤ N, intervalRepresentativeL hab w (projIcc a b hab.le (x k)) =
      intervalRepresentativeL hab u (projIcc a b hab.le (x k))) :
    ∀ k ≤ N, intervalRepresentativeL hab (u - w) (projIcc a b hab.le (x k)) = 0 :=
  fun k hk ↦ by rw [map_sub, sub_apply, hwu k hk, sub_self]

/-- **The interpolant is the best approximation in the gradient seminorm.** Let
`a = x 0 ≤ ⋯ ≤ x N = b` be a partition of `[a, b]` and `u ∈ H¹(a, b)`. If `w` has weak gradient
constant on each cell and the same representative values as `u` at all nodes, then
`‖u' - w'‖_{L²} ≤ ‖u' - v'‖_{L²}` for every class `v` with weak gradient constant on each cell: `w'`
is the orthogonal projection of `u'` onto the gradients of these classes. -/
theorem norm_gradient_sub_le_of_mem_cellwiseAffineSubmodule (hab : a < b)
    (hx : MonotoneOn x (Iic N)) (hx0 : x 0 = a) (hxN : x N = b)
    {u w v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hw : w ∈ cellwiseAffineSubmodule a b 2 x N)
    (hwu : ∀ k ≤ N, intervalRepresentativeL hab w (projIcc a b hab.le (x k)) =
      intervalRepresentativeL hab u (projIcc a b hab.le (x k)))
    (hv : v ∈ cellwiseAffineSubmodule a b 2 x N) :
    ‖gradient u - gradient w‖ ≤ ‖gradient u - gradient v‖ := by
  have horth : ⟪gradient (u - w), gradient (w - v)⟫_ℝ = 0 := by
    rw [← setIntegral_gradient_mul_gradient_eq_inner]
    exact integral_gradient_mul_gradient_eq_zero_of_mem_cellwiseAffineSubmodule hab hx hx0 hxN
      (intervalRepresentativeL_sub_eq_zero_at_nodes hab hwu) (sub_mem hw hv)
  simpa only [one_smul, map_sub, sub_add_sub_cancel] using
    norm_le_norm_add_smul_of_inner_nonneg horth.ge zero_le_one

/-- **Piecewise linear interpolation on the uniform partition.** Let `a < b`, `N ≠ 0` and
`u ∈ W^{1,p}(a, b)`, and write `h = (b - a) / N`. There is a class `w` with weak gradient constant
on each cell of the uniform partition such that
* the representatives of `w` and `u` agree at the nodes `uniformNode a b N k`, `k ≤ N`;
* the representative of `w` on `[a, b]` is `t ↦ linearInterpolate (fun k ↦ u(uniformNode a b N k))
  ((t - a) / h)`, the piecewise linear interpolant of the representative of `u`;
* for `p < ∞`, `u - w ∈ W^{1,p}_0(a, b)`, so `w ∈ W^{1,p}_0(a, b)` exactly when
  `u ∈ W^{1,p}_0(a, b)`;
* `∫_a^b (u - w)' v' = 0` for every `v ∈ W^{1,q}(a, b)` with weak gradient constant on each cell.

For `p = 2`, `norm_gradient_sub_le_of_mem_cellwiseAffineSubmodule` then makes `w` the
`H¹₀`-orthogonal projection of `u ∈ H¹₀(a, b)` onto the continuous piecewise linear functions
vanishing at `a` and `b`. -/
theorem exists_interpolant_uniformNode (hab : a < b) (hN : N ≠ 0)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ∃ w ∈ cellwiseAffineSubmodule a b p (uniformNode a b N) N,
      (∀ k ≤ N, intervalRepresentativeL hab w (projIcc a b hab.le (uniformNode a b N k)) =
        intervalRepresentativeL hab u (projIcc a b hab.le (uniformNode a b N k))) ∧
      (∀ t ∈ Icc a b, intervalRepresentativeL hab w (projIcc a b hab.le t) =
        linearInterpolate
          (fun k ↦ intervalRepresentativeL hab u (projIcc a b hab.le (uniformNode a b N k)))
          ((t - a) / ((b - a) / N))) ∧
      (p ≠ ⊤ → u - w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p) ∧
      ∀ v ∈ cellwiseAffineSubmodule a b q (uniformNode a b N) N,
        ∫ t in Ioo a b, gradient (u - w) t * gradient v t = 0 := by
  have hmono := (uniformNode_monotone hab.le N).monotoneOn (Iic N)
  obtain ⟨w, hw, hwu⟩ := exists_mem_cellwiseAffineSubmodule_intervalRepresentativeL_eq hab hmono u
  refine ⟨w, hw, hwu, fun t ht ↦ ?_, fun hp ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨k, hk, htk⟩ := exists_lt_mem_Icc_add_natCast_mul (a := a) (t := t)
      (h := (b - a) / N) hN (by rwa [← uniformNode_def, uniformNode_self a b hN])
    have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
    have hkt : (t - a) / ((b - a) / N) ∈ Icc (k : ℝ) (k + 1) := by
      refine ⟨(le_div_iff₀ hh).2 (by linarith [htk.1]), (div_le_iff₀ hh).2 (by linarith [htk.2])⟩
    have hcell : t ∈ Icc (uniformNode a b N k) (uniformNode a b N (k + 1)) := by
      simpa only [uniformNode_def, Nat.cast_succ] using htk
    rw [intervalRepresentativeL_eq_of_mem_cellwiseAffineSubmodule hab hw hk
        (le_uniformNode hab.le N k) (uniformNode_le hab.le hk) hcell, hwu k hk.le, hwu (k + 1) hk,
      uniformNode_succ_sub, linearInterpolate_of_mem_Icc _ hkt, uniformNode_def]
    field_simp
    ring
  · refine (intervalTraceL_eq_iff_sub_mem_w1p0Submodule hp hab u w).1 ?_
    have h0 := hwu 0 N.zero_le
    have hN' := hwu N le_rfl
    rw [uniformNode_zero, projIcc_left] at h0
    rw [uniformNode_self a b hN, projIcc_right] at hN'
    rw [intervalTraceL_apply, intervalTraceL_apply, h0, hN']
  · exact integral_gradient_mul_gradient_eq_zero_of_mem_cellwiseAffineSubmodule hab hmono
      (uniformNode_zero a b N) (uniformNode_self a b hN)
      (intervalRepresentativeL_sub_eq_zero_at_nodes hab hwu) hv

/-- **Interpolation is the `H¹₀`-projection.** On a uniform partition the interpolant of
`u ∈ H¹₀(a, b)` belongs to the piecewise linear subspace of `H¹₀(a, b)` and minimises the
`L²` norm of the gradient error there. -/
theorem exists_interpolant_uniformNode_w1p0 (hab : a < b) (hN : N ≠ 0)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∃ w ∈ cellwiseAffineSubmodule a b 2 (uniformNode a b N) N ⊓
        w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ k ≤ N, intervalRepresentativeL hab w (projIcc a b hab.le (uniformNode a b N k)) =
        intervalRepresentativeL hab u (projIcc a b hab.le (uniformNode a b N k))) ∧
      ∀ v ∈ cellwiseAffineSubmodule a b 2 (uniformNode a b N) N ⊓
          w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        ‖gradient u - gradient w‖ ≤ ‖gradient u - gradient v‖ := by
  obtain ⟨w, hw, hwu, -, herr, -⟩ := exists_interpolant_uniformNode (q := 2) hab hN u
  have hw₀ := ((w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule.sub_mem_iff_right
    hu).mp (herr (by norm_num))
  refine ⟨w, ⟨hw, hw₀⟩, hwu, fun v hv ↦ ?_⟩
  exact norm_gradient_sub_le_of_mem_cellwiseAffineSubmodule hab
    ((uniformNode_monotone hab.le N).monotoneOn (Iic N)) (uniformNode_zero a b N)
    (uniformNode_self a b hN) hw hwu hv.1

end TauCeti.W1p
