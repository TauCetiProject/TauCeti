/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

import TauCeti.Algebra.Order.Ring.Basic

/-!
# The metric projection onto products, intervals and coordinate boxes

The squared norm of the Euclidean product `PiLp 2 β` of real inner product spaces is the sum of
the squared norms of the coordinates, so the nearest point of a product set
`WithLp.ofLp ⁻¹' Set.univ.pi C` is found one coordinate at a time: when every `C i` is nonempty,
complete and convex,

`metricProj (WithLp.ofLp ⁻¹' Set.univ.pi C) x = WithLp.toLp 2 fun i ↦ metricProj (C i) (x i)`.

On the real line the metric projection onto a closed interval clips to it:
`metricProj (Set.Icc a b) x = min b (max a x)` for `a ≤ b` (this is `Set.projIcc a b`), and the
projections onto the half-lines `Set.Ici a` and `Set.Iic b` are `max a x` and `min b x`. Together
these compute the metric projection of `EuclideanSpace ℝ ι` onto a coordinate box
`WithLp.ofLp ⁻¹' Set.Icc a b` and onto the translated orthants `WithLp.ofLp ⁻¹' Set.Ici a` and
`WithLp.ofLp ⁻¹' Set.Iic b`, coordinate by coordinate. The nonnegative orthant, `a = 0`, is the
feasible set of nonnegativity constraints, on which projected gradient descent replaces each
negative coordinate by `0`. The box formula identifies the projected and lazily projected steps of
online gradient descent and of follow the regularized leader on a box.

## Main results

* `TauCeti.metricProj_preimage_ofLp_univ_pi`: the metric projection onto a product of nonempty
  complete convex sets in `PiLp 2 β` is the product of the metric projections.
* `TauCeti.metricProj_Icc`, `TauCeti.metricProj_Ici`, `TauCeti.metricProj_Iic`: the metric
  projections of `ℝ` onto a closed interval and onto closed half-lines.
* `TauCeti.nonempty_preimage_ofLp_Icc`, `TauCeti.isComplete_preimage_ofLp_Icc`,
  `TauCeti.convex_preimage_ofLp_Icc`: the coordinate box is nonempty, complete and convex.
* `TauCeti.metricProj_preimage_ofLp_Icc`: the metric projection onto a coordinate box is
  coordinatewise clipping.
* `TauCeti.metricProj_preimage_ofLp_Ici`, `TauCeti.metricProj_preimage_ofLp_Iic`: the metric
  projections onto the orthants `{y | a ≤ y}` and `{y | y ≤ b}` are the coordinatewise maximum
  with `a` and minimum with `b`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex analysis and monotone operator theory in Hilbert
  spaces*, 2nd ed., Springer, 2017, Chapter 29.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

section Pi

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
  [∀ i, InnerProductSpace ℝ (β i)] {C : ∀ i, Set (β i)}

/-- **The metric projection onto a product set** of the Euclidean product `PiLp 2 β` is
computed coordinatewise: if every `C i` is nonempty, complete and convex, the metric projection
onto `WithLp.ofLp ⁻¹' Set.univ.pi C` sends `x` to the point whose `i`-th coordinate is the
metric projection of `x i` onto `C i`. -/
theorem metricProj_preimage_ofLp_univ_pi (hne : ∀ i, (C i).Nonempty)
    (hc : ∀ i, IsComplete (C i)) (hC : ∀ i, Convex ℝ (C i)) (x : PiLp 2 β) :
    metricProj (WithLp.ofLp ⁻¹' univ.pi C) x = WithLp.toLp 2 fun i ↦ metricProj (C i) (x i) := by
  refine metricProj_eq_of_forall_inner_sub_sub_nonpos
    (fun i _ ↦ metricProj_mem (hne i) (hc i) (hC i) (x i)) fun z hz ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, PiLp.toLp_apply] using
    inner_sub_metricProj_sub_metricProj_nonpos (hc i) (hC i) (x i) (hz i (mem_univ i))

end Pi

section Real

/-- **The metric projection onto a closed interval** of `ℝ` clips to it: for `a ≤ b`,
`metricProj (Set.Icc a b) x = min b (max a x)`, the value of `Set.projIcc a b`. -/
theorem metricProj_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    metricProj (Icc a b) x = min b (max a x) :=
  metricProj_eq_of_forall_inner_sub_sub_nonpos ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
    fun _ hz ↦ by
      simpa only [Real.inner_apply, mul_comm] using sub_min_max_mul_sub_min_max_nonpos hz.1 hz.2 x

/-- The metric projection of `ℝ` onto the half-line `Set.Ici a` is `max a x`. -/
@[simp]
theorem metricProj_Ici (a x : ℝ) : metricProj (Ici a) x = max a x := by
  refine metricProj_eq_of_forall_inner_sub_sub_nonpos (le_max_left a x) fun z hz ↦ ?_
  rw [Real.inner_apply]
  rcases le_total x a with h | h
  · rw [max_eq_left h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 hz)
  · rw [max_eq_right h, sub_self, zero_mul]

/-- The metric projection of `ℝ` onto the half-line `Set.Iic b` is `min b x`. -/
@[simp]
theorem metricProj_Iic (b x : ℝ) : metricProj (Iic b) x = min b x := by
  refine metricProj_eq_of_forall_inner_sub_sub_nonpos (min_le_left b x) fun z hz ↦ ?_
  rw [Real.inner_apply]
  rcases le_total b x with h | h
  · rw [min_eq_left h]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 hz)
  · rw [min_eq_right h, sub_self, zero_mul]

end Real

variable {ι : Type*} {a b : ι → ℝ}

/-- For `a ≤ b`, the coordinate box `WithLp.ofLp ⁻¹' Set.Icc a b` of `EuclideanSpace ℝ ι` is
nonempty: it contains `a`. -/
theorem nonempty_preimage_ofLp_Icc (hab : a ≤ b) :
    (WithLp.ofLp ⁻¹' Icc a b : Set (EuclideanSpace ℝ ι)).Nonempty :=
  ⟨WithLp.toLp 2 a, left_mem_Icc.2 hab⟩

/-- The coordinate box `WithLp.ofLp ⁻¹' Set.Icc a b` of `EuclideanSpace ℝ ι` is complete. -/
theorem isComplete_preimage_ofLp_Icc (a b : ι → ℝ) :
    IsComplete (WithLp.ofLp ⁻¹' Icc a b : Set (EuclideanSpace ℝ ι)) :=
  (isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)).isComplete

/-- The coordinate box `WithLp.ofLp ⁻¹' Set.Icc a b` of `EuclideanSpace ℝ ι` is convex. -/
theorem convex_preimage_ofLp_Icc (a b : ι → ℝ) :
    Convex ℝ (WithLp.ofLp ⁻¹' Icc a b : Set (EuclideanSpace ℝ ι)) :=
  (convex_Icc a b).linear_preimage (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

variable [Fintype ι]

/-- **The metric projection onto a coordinate box.** For `a ≤ b`, the metric projection of `x`
onto the box `WithLp.ofLp ⁻¹' Set.Icc a b` of `EuclideanSpace ℝ ι`, the points whose coordinates
satisfy `a i ≤ y i ≤ b i`, clips each coordinate `x i` to `[a i, b i]`. -/
theorem metricProj_preimage_ofLp_Icc (hab : a ≤ b) (x : EuclideanSpace ℝ ι) :
    metricProj (WithLp.ofLp ⁻¹' Icc a b) x = WithLp.toLp 2 fun i ↦ min (b i) (max (a i) (x i)) := by
  rw [← pi_univ_Icc, metricProj_preimage_ofLp_univ_pi (fun i ↦ nonempty_Icc.2 (hab i))
    (fun _ ↦ isClosed_Icc.isComplete) (fun _ ↦ convex_Icc _ _)]
  simp only [metricProj_Icc (hab _)]

/-- **The metric projection onto an orthant.** The metric projection of `x` onto
`WithLp.ofLp ⁻¹' Set.Ici a` in `EuclideanSpace ℝ ι`, the points whose coordinates satisfy
`a i ≤ y i`, replaces each coordinate `x i` by `max (a i) (x i)`. For `a = 0` this is the
projection onto the nonnegative orthant, the positive part taken coordinatewise. -/
@[simp]
theorem metricProj_preimage_ofLp_Ici (a : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    metricProj (WithLp.ofLp ⁻¹' Ici a) x = WithLp.toLp 2 fun i ↦ max (a i) (x i) := by
  rw [← pi_univ_Ici, metricProj_preimage_ofLp_univ_pi (fun i ↦ nonempty_Ici)
    (fun _ ↦ isClosed_Ici.isComplete) (fun _ ↦ convex_Ici _)]
  simp only [metricProj_Ici]

/-- The metric projection of `x` onto `WithLp.ofLp ⁻¹' Set.Iic b` in `EuclideanSpace ℝ ι`, the
points whose coordinates satisfy `y i ≤ b i`, replaces each coordinate `x i` by
`min (b i) (x i)`. -/
@[simp]
theorem metricProj_preimage_ofLp_Iic (b : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    metricProj (WithLp.ofLp ⁻¹' Iic b) x = WithLp.toLp 2 fun i ↦ min (b i) (x i) := by
  rw [← pi_univ_Iic, metricProj_preimage_ofLp_univ_pi (fun i ↦ nonempty_Iic)
    (fun _ ↦ isClosed_Iic.isComplete) (fun _ ↦ convex_Iic _)]
  simp only [metricProj_Iic]

end TauCeti
