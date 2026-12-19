/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TauCeti.Analysis.Convex.StdSimplex.Faces
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The probability simplex

The probability simplex `TauCeti.simplex ι` is the set of weight vectors of
`Convexity.StdSimplex ℝ ι` in `ι → ℝ`, the nonnegative vectors of sum `1`. Its points are the
probability distributions, or mixed strategies, over `ι`.

## Main results

* `TauCeti.mem_simplex_iff`: the simplex consists of the nonnegative vectors of sum `1`.
* `TauCeti.convex_simplex`, `TauCeti.isCompact_simplex`: the simplex is convex, and compact over
  a finite type.
* `TauCeti.single_mem_simplex` and `TauCeti.const_inv_card_mem_simplex`: the pure strategies
  and the uniform strategy lie in the simplex.
* `TauCeti.prod_mem_simplex`: the product of mixed strategies is a distribution on the action
  profiles.
* `TauCeti.simplex_nonempty`, `TauCeti.nonempty_of_mem_simplex`: the simplex is nonempty exactly
  when there is an action.
* `TauCeti.normalizeWeights_mem_simplex`: dividing nonnegative weights by their nonzero
  total puts them in the simplex; `TauCeti.normalizeWeights_mem_simplex_of_pos` is the case of
  positive weights on a nonempty type.
* `TauCeti.normalizeWeights_eq_zero_of_sum_eq_zero` handles zero totals,
  `TauCeti.normalizeWeights_const_mul` gives scaling invariance, and
  `TauCeti.continuousAt_normalizeWeights` gives continuity at nonzero totals.
* `TauCeti.normalizeWeights_indicator_compl_mem_simplex`: deleting the actions of `S` from a
  mixed strategy and renormalising gives a mixed strategy when less than all mass is deleted;
  `TauCeti.ne_zero_of_normalizeWeights_ne_zero` shows that normalization creates no new support.
-/

public section

open Finset Convexity

namespace TauCeti

variable {ι : Type*}

variable (ι) in
/-- The probability simplex in `ι → ℝ`, the weight vectors of `Convexity.StdSimplex ℝ ι`. Its
points are the mixed strategies over the actions `ι`. -/
def simplex : Set (ι → ℝ) :=
  Set.range fun p : StdSimplex ℝ ι ↦ ⇑p.weights

variable (ι) in
/-- The probability simplex is the set of weight vectors of `Convexity.StdSimplex ℝ ι`. -/
theorem simplex_def : simplex ι = Set.range fun p : StdSimplex ℝ ι ↦ ⇑p.weights := (rfl)

/-- A vector is a mixed strategy exactly when its coordinates are nonnegative and sum to `1`. -/
@[simp]
theorem mem_simplex_iff [Fintype ι] {p : ι → ℝ} :
    p ∈ simplex ι ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  StdSimplex.mem_range_toFun_comp_weights_iff

/-- The uniform vector is a mixed strategy on a finite nonempty action type. -/
theorem const_inv_card_mem_simplex [Fintype ι] [Nonempty ι] :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ simplex ι :=
  ⟨StdSimplex.barycenter, funext StdSimplex.weights_barycenter_apply⟩

/-- Divide each weight by the total, returning zero weights when the total is zero. -/
noncomputable def normalizeWeights [Fintype ι] (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ x i / ∑ j, x j

/-- Each normalized weight is the original weight divided by the total. -/
@[simp]
theorem normalizeWeights_apply [Fintype ι] (x : ι → ℝ) (i : ι) :
    normalizeWeights x i = x i / ∑ j, x j := by
  rfl

/-- Normalizing weights with zero total gives the zero vector. -/
theorem normalizeWeights_eq_zero_of_sum_eq_zero [Fintype ι] {x : ι → ℝ}
    (hx : ∑ i, x i = 0) : normalizeWeights x = 0 := by
  funext i
  simp only [normalizeWeights_apply, hx, div_zero, Pi.zero_apply]

/-- Multiplying all weights by the same nonzero real scalar preserves normalized weights. -/
@[simp]
theorem normalizeWeights_const_mul [Fintype ι] {c : ℝ} (hc : c ≠ 0) (x : ι → ℝ) :
    normalizeWeights (fun i ↦ c * x i) = normalizeWeights x := by
  funext i
  simp only [normalizeWeights_apply, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- Weight normalization is continuous at vectors with nonzero total. -/
@[fun_prop]
theorem continuousAt_normalizeWeights [Fintype ι] {x : ι → ℝ} (hx : ∑ i, x i ≠ 0) :
    ContinuousAt normalizeWeights x := by
  refine continuousAt_pi.mpr fun i ↦ ?_
  simp only [normalizeWeights_apply]
  exact (continuous_apply i).continuousAt.div
    (continuous_finsetSum _ fun j _ ↦ continuous_apply j).continuousAt hx

/-- Weights with nonzero total sum to one after normalization. -/
theorem sum_normalizeWeights [Fintype ι] {x : ι → ℝ} (hsum : ∑ i, x i ≠ 0) :
    ∑ i, normalizeWeights x i = 1 := by
  simp only [normalizeWeights_apply, ← Finset.sum_div, div_self hsum]

/-- Normalizing positive weights gives positive weights. -/
theorem normalizeWeights_pos [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (i : ι) :
    0 < normalizeWeights x i := by
  rw [normalizeWeights_apply]
  exact div_pos (hx i) (Finset.sum_pos (fun j _ ↦ hx j) ⟨i, Finset.mem_univ i⟩)

/-- Normalizing nonnegative weights with nonzero total gives a point of the simplex. -/
theorem normalizeWeights_mem_simplex [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i ≠ 0) : normalizeWeights x ∈ simplex ι := by
  have htotal : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ hx i
  have hnonneg (i : ι) : 0 ≤ normalizeWeights x i := by
    rw [normalizeWeights_apply]
    exact div_nonneg (hx i) htotal
  exact mem_simplex_iff.mpr ⟨hnonneg, sum_normalizeWeights hsum⟩

/-- Normalizing positive weights on a nonempty finite type gives a point of the simplex. -/
theorem normalizeWeights_mem_simplex_of_pos [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) : normalizeWeights x ∈ simplex ι :=
  normalizeWeights_mem_simplex (fun i ↦ (hx i).le)
    (Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty).ne'

/-- The mass retained outside `S` is one minus the mass deleted from a simplex point. -/
theorem sum_indicator_compl_of_mem_simplex [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : p ∈ simplex ι) (S : Finset ι) :
    ∑ i, (↑(Sᶜ) : Set ι).indicator p i = 1 - ∑ i ∈ S, p i := by
  rw [sum_indicator_subset p (subset_univ _), compl_eq_univ_sdiff,
    sum_sdiff_eq_sub (subset_univ _), (mem_simplex_iff.1 hp).2]

/-- Deleting `S` and renormalising gives a simplex point if the deleted mass is less than one. -/
theorem normalizeWeights_indicator_compl_mem_simplex [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : p ∈ simplex ι) {S : Finset ι} (hS : ∑ i ∈ S, p i < 1) :
    normalizeWeights ((↑(Sᶜ) : Set ι).indicator p) ∈ simplex ι := by
  refine normalizeWeights_mem_simplex (Set.indicator_nonneg fun i _ ↦
    (mem_simplex_iff.1 hp).1 i) ?_
  rw [sum_indicator_compl_of_mem_simplex hp]
  exact (sub_pos.mpr hS).ne'

/-- A weight that is nonzero after normalization was nonzero before. -/
theorem ne_zero_of_normalizeWeights_ne_zero [Fintype ι] {x : ι → ℝ} {i : ι}
    (h : normalizeWeights x i ≠ 0) : x i ≠ 0 := by
  rw [normalizeWeights_apply] at h
  exact (div_ne_zero_iff.mp h).1

/-- A nonzero weight after deletion and renormalisation was nonzero and outside `S`. -/
theorem notMem_and_ne_zero_of_normalizeWeights_indicator_compl_ne_zero
    [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {S : Finset ι} {i : ι}
    (h : normalizeWeights ((↑(Sᶜ) : Set ι).indicator p) i ≠ 0) : i ∉ S ∧ p i ≠ 0 := by
  obtain ⟨hi, hpi⟩ := Set.indicator_apply_ne_zero.mp (ne_zero_of_normalizeWeights_ne_zero h)
  exact ⟨mem_compl.mp hi, hpi⟩

variable (ι) in
/-- The probability simplex is convex. -/
theorem convex_simplex : Convex ℝ (simplex ι) :=
  StdSimplex.convex_range_toFun_comp_weights ℝ ι

variable (ι) in
/-- The probability simplex over finitely many actions is compact. -/
theorem isCompact_simplex [Finite ι] : IsCompact (simplex ι) :=
  isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

/-- The pure strategy playing `i` is a mixed strategy. -/
theorem single_mem_simplex [DecidableEq ι] (i : ι) : Pi.single i 1 ∈ simplex ι :=
  StdSimplex.pi_single_mem_range_toFun_comp_weights i

/-- The product of mixed strategies is a distribution on the action profiles. -/
theorem prod_mem_simplex {N : Type*} {A : N → Type*} [Fintype N] [∀ i, Finite (A i)]
    {σ : ∀ i, A i → ℝ} (hσ : ∀ i, σ i ∈ simplex (A i)) :
    (fun a : ∀ i, A i ↦ ∏ j, σ j (a j)) ∈ simplex (∀ i, A i) := by
  classical
  have : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  refine mem_simplex_iff.2 ⟨fun a ↦ prod_nonneg fun j _ ↦ (mem_simplex_iff.1 (hσ j)).1 _, ?_⟩
  rw [← Fintype.prod_sum σ]
  exact prod_eq_one fun j _ ↦ (mem_simplex_iff.1 (hσ j)).2

variable (ι) in
/-- There is a mixed strategy as soon as there is an action. -/
theorem simplex_nonempty [Nonempty ι] : (simplex ι).Nonempty :=
  Set.range_nonempty _

/-- There is an action as soon as there is a mixed strategy. -/
theorem nonempty_of_mem_simplex {p : ι → ℝ} (hp : p ∈ simplex ι) : Nonempty ι := by
  rw [simplex_def] at hp
  exact (Set.mem_range.1 hp).choose.nonempty

/-- There is no mixed strategy without actions. -/
instance isEmpty_simplex [IsEmpty ι] : IsEmpty (simplex ι) :=
  ⟨fun p ↦ (nonempty_of_mem_simplex p.property).elim IsEmpty.false⟩

end TauCeti
