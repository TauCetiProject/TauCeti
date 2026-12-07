/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix
import TauCeti.Data.Matrix.DotProduct

/-!
# Hicksian demand and the expenditure function

A consumer with utility `u : (ι → ℝ) → ℝ` on the nonnegative orthant of `ι → ℝ` faces prices
`p : ι → ℝ` and wants to reach a utility level `ū` as cheaply as possible. The bundles that can do
so form the upper contour set `{x | 0 ≤ x ∧ ū ≤ u x}`.

* `TauCeti.ConsumerTheoryDuality.expenditure u p ū` is `sInf` of the cost `p ⬝ᵥ x` over the
  upper contour set. At nonnegative prices this is the true infimum of the costs when some bundle
  reaches `ū`. Mathlib's `Real.sInf` takes the junk value `0` both when no bundle reaches `ū` and
  when the costs are unbounded below, which can happen at prices with a negative coordinate.
* `TauCeti.ConsumerTheoryDuality.hicksianDemand u p ū` is the set of bundles in the upper contour
  set of least cost.

## Main results

* `isCompact_setOf_nonneg_and_le_and_dotProduct_le`: for `u` upper semicontinuous on the orthant
  and prices with positive coordinates, the bundles of the upper contour set of cost at most `c`
  form a compact set.
* `nonempty_hicksianDemand`: for `u` upper semicontinuous on the orthant, prices with positive
  coordinates and a level reached by some nonnegative bundle, the Hicksian demand is nonempty.
* `expenditure_eq_dotProduct_of_mem_hicksianDemand`: the expenditure is the cost of any bundle in
  the Hicksian demand; conversely `mem_hicksianDemand_iff_dotProduct_eq` characterizes the
  Hicksian demand at nonnegative prices as the bundles of the upper contour set costing exactly
  the expenditure.
* `expenditure_lt_dotProduct`: for prices with positive coordinates, a nonzero nonnegative bundle
  whose utility exceeds `ū`, and at which `u` is lower semicontinuous, costs strictly more than
  the expenditure, since shrinking it slightly towards `0` keeps its utility above `ū`.
* `concaveOn_expenditure`, `expenditure_smul`, `expenditure_mono`: for every `u` and `ū`, the
  expenditure function is concave on the closed orthant of prices, positively homogeneous of
  degree one, and monotone in the prices.
* `hicksianDemand_smul`: scaling the prices by a positive factor does not change the Hicksian
  demand.
* `eventually_forall_pos_nhds`: prices near prices with positive coordinates have positive
  coordinates.
* `sub_dotProduct_sub_nonpos_of_mem_hicksianDemand`: the compensated law of demand. For every
  utility, a change of prices `q - p` and the change `y - x` of a bundle in the Hicksian demand
  have `(q - p) ⬝ᵥ (y - x) ≤ 0`.

No continuity, monotonicity or convexity of `u` is used except where stated. These are the
inputs of Shephard's lemma and of the duality between utility maximization and expenditure
minimization.

## References

* Kim C. Border, *Convex analysis and profit/cost/support functions*, Caltech lecture notes
  (2016), Proposition on the cost function.
* Kim C. Border, *Crib Sheet on Demand Theory*, Caltech lecture notes (2016).
-/

public section

open Set Filter Topology

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*} [Fintype ι]

/-- The Hicksian demand at prices `p` and utility level `ū`: the nonnegative bundles of utility at
least `ū` whose cost is least among all such bundles. -/
def hicksianDemand (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (ū : ℝ) : Set (ι → ℝ) :=
  {x | 0 ≤ x ∧ ū ≤ u x ∧ ∀ y, 0 ≤ y → ū ≤ u y → p ⬝ᵥ x ≤ p ⬝ᵥ y}

/-- The expenditure function at prices `p` and utility level `ū`: `sInf` of the cost of the
nonnegative bundles of utility at least `ū`. At nonnegative prices, when some bundle reaches `ū`,
this is the infimum of these costs. Otherwise it may be the junk value `0` of `Real.sInf`: it is
`0` when no bundle reaches `ū`, and when the costs are unbounded below, which can happen at prices
with a negative coordinate. -/
noncomputable def expenditure (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (ū : ℝ) : ℝ :=
  sInf ((fun x => p ⬝ᵥ x) '' {x | 0 ≤ x ∧ ū ≤ u x})

variable {u : (ι → ℝ) → ℝ} {p q x : ι → ℝ} {ū : ℝ}

omit [Fintype ι] in
/-- Prices near prices with positive coordinates have positive coordinates. -/
theorem eventually_forall_pos_nhds [Finite ι] (hp : ∀ i, 0 < p i) : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q i :=
  eventually_all.2 fun i =>
    (continuous_apply i).continuousAt.eventually (eventually_gt_nhds (hp i))

/-- A bundle is in the Hicksian demand when it is nonnegative, reaches the level, and costs at most
every nonnegative bundle reaching the level. -/
@[simp] theorem mem_hicksianDemand_iff :
    x ∈ hicksianDemand u p ū ↔ 0 ≤ x ∧ ū ≤ u x ∧ ∀ y, 0 ≤ y → ū ≤ u y → p ⬝ᵥ x ≤ p ⬝ᵥ y :=
  Iff.rfl

/-- The expenditure is the infimum of the costs of the nonnegative bundles reaching the level. -/
theorem expenditure_def (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (ū : ℝ) :
    expenditure u p ū = sInf ((fun x => p ⬝ᵥ x) '' {x | 0 ≤ x ∧ ū ≤ u x}) :=
  (rfl)

/-- At nonnegative prices the costs of the nonnegative bundles are bounded below by `0`. -/
private theorem bddBelow_image_dotProduct (hp : 0 ≤ p) (u : (ι → ℝ) → ℝ) (ū : ℝ) :
    BddBelow ((fun x => p ⬝ᵥ x) '' {x | 0 ≤ x ∧ ū ≤ u x}) :=
  ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact dotProduct_nonneg_of_nonneg hp hx.1⟩

/-- At nonnegative prices the expenditure is at most the cost of any nonnegative bundle reaching
the level. -/
theorem expenditure_le_dotProduct (hp : 0 ≤ p) {y : ι → ℝ} (hy : 0 ≤ y) (hyu : ū ≤ u y) :
    expenditure u p ū ≤ p ⬝ᵥ y :=
  csInf_le (bddBelow_image_dotProduct hp u ū) ⟨y, ⟨hy, hyu⟩, rfl⟩

/-- If some nonnegative bundle reaches the level, a lower bound for the cost of every nonnegative
bundle reaching it is a lower bound for the expenditure. -/
theorem le_expenditure (hū : ∃ y, 0 ≤ y ∧ ū ≤ u y) {c : ℝ}
    (h : ∀ y, 0 ≤ y → ū ≤ u y → c ≤ p ⬝ᵥ y) : c ≤ expenditure u p ū := by
  obtain ⟨y, hy⟩ := hū
  exact le_csInf ⟨_, y, hy, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact h z hz.1 hz.2)

/-- At nonnegative prices the expenditure is nonnegative. -/
theorem expenditure_nonneg (hp : 0 ≤ p) : 0 ≤ expenditure u p ū :=
  Real.sInf_nonneg (by rintro _ ⟨x, hx, rfl⟩; exact dotProduct_nonneg_of_nonneg hp hx.1)

/-- If no nonnegative bundle reaches the level, the expenditure is `0`. -/
theorem expenditure_of_forall_lt (h : ∀ y, 0 ≤ y → u y < ū) : expenditure u p ū = 0 := by
  have hS : {x | 0 ≤ x ∧ ū ≤ u x} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun y hy => (h y hy.1).not_ge hy.2
  rw [expenditure_def, hS, image_empty, Real.sInf_empty]

/-- At nonnegative prices, if the zero bundle reaches the level, the expenditure is `0`. -/
theorem expenditure_of_le_apply_zero (hp : 0 ≤ p) (h : ū ≤ u 0) : expenditure u p ū = 0 :=
  ((expenditure_le_dotProduct hp le_rfl h).trans_eq (dotProduct_zero p)).antisymm
    (expenditure_nonneg hp)

/-- For prices with positive coordinates, a nonzero nonnegative bundle whose utility exceeds the
level `ū`, and at which `u` is lower semicontinuous within the orthant, costs strictly more than
the expenditure. -/
theorem expenditure_lt_dotProduct (hp : ∀ i, 0 < p i) {y : ι → ℝ} (hy : 0 ≤ y) (hy₀ : y ≠ 0)
    (hcont : LowerSemicontinuousWithinAt u (Ici 0) y) (hyu : ū < u y) :
    expenditure u p ū < p ⬝ᵥ y := by
  have hpy : 0 < p ⬝ᵥ y := dotProduct_pos hp hy hy₀
  -- For `t < 1` close to `1`, the bundle `t • y` still exceeds `ū` and costs `t (p ⬝ᵥ y)`.
  rw [← one_smul ℝ y] at hcont
  have hc : LowerSemicontinuousWithinAt (fun t : ℝ => u (t • y)) (Ioo 0 1) 1 :=
    hcont.comp (g := fun t : ℝ => t • y)
      (continuous_id.smul continuous_const).continuousWithinAt fun t ht => smul_nonneg ht.1.le hy
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 ∧ ū < u (t • y) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT one_pos]
    exact Filter.Eventually.and self_mem_nhdsWithin (hc ū (by simpa using hyu))
  obtain ⟨t, ht, htu⟩ := hev.exists
  calc expenditure u p ū ≤ p ⬝ᵥ (t • y) :=
        expenditure_le_dotProduct (fun i => (hp i).le) (smul_nonneg ht.1.le hy) htu.le
    _ = t * (p ⬝ᵥ y) := by rw [dotProduct_smul, smul_eq_mul]
    _ < p ⬝ᵥ y := mul_lt_of_lt_one_left hpy ht.2

/-- If no nonnegative bundle reaches the level, the Hicksian demand is empty. -/
theorem hicksianDemand_eq_empty (h : ∀ y, 0 ≤ y → u y < ū) : hicksianDemand u p ū = ∅ :=
  eq_empty_iff_forall_notMem.2 fun y hy => (h y hy.1).not_ge hy.2.1

/-- For every utility and all prices, the expenditure is the cost of any bundle in the Hicksian
demand. -/
theorem expenditure_eq_dotProduct_of_mem_hicksianDemand (hx : x ∈ hicksianDemand u p ū) :
    expenditure u p ū = p ⬝ᵥ x :=
  IsLeast.csInf_eq ⟨⟨x, ⟨hx.1, hx.2.1⟩, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2.2 y hy.1 hy.2⟩

/-- At nonnegative prices the Hicksian demand consists of the nonnegative bundles reaching the
level whose cost is the expenditure. -/
theorem mem_hicksianDemand_iff_dotProduct_eq (hp : 0 ≤ p) :
    x ∈ hicksianDemand u p ū ↔ 0 ≤ x ∧ ū ≤ u x ∧ p ⬝ᵥ x = expenditure u p ū := by
  refine ⟨fun hx => ⟨hx.1, hx.2.1, (expenditure_eq_dotProduct_of_mem_hicksianDemand hx).symm⟩,
    fun ⟨hx, hxu, hcost⟩ => ⟨hx, hxu, fun y hy hyu => ?_⟩⟩
  rw [hcost]
  exact expenditure_le_dotProduct hp hy hyu

/-- For a utility upper semicontinuous on the orthant and prices with positive coordinates, the
nonnegative bundles of utility at least `ū` and cost at most `c` form a compact set. -/
theorem isCompact_setOf_nonneg_and_le_and_dotProduct_le (hu : UpperSemicontinuousOn u (Ici 0))
    (hp : ∀ i, 0 < p i) (ū c : ℝ) : IsCompact {x | 0 ≤ x ∧ ū ≤ u x ∧ p ⬝ᵥ x ≤ c} := by
  -- A nonnegative bundle of cost at most `c` lies in the box `Icc 0 b`.
  let b : ι → ℝ := fun i => c / p i
  have hset : {x | 0 ≤ x ∧ ū ≤ u x ∧ p ⬝ᵥ x ≤ c} =
      (Icc 0 b ∩ u ⁻¹' Ici ū) ∩ {x | p ⬝ᵥ x ≤ c} := by
    ext x
    refine ⟨fun ⟨hx, hxu, hxc⟩ => ⟨⟨⟨hx, fun i => ?_⟩, hxu⟩, hxc⟩,
      fun ⟨⟨⟨hx, _⟩, hxu⟩, hxc⟩ => ⟨hx, hxu, hxc⟩⟩
    rw [dotProduct] at hxc
    exact (le_div_iff₀' (hp i)).2 <| (Finset.single_le_sum (f := fun j => p j * x j)
      (fun j _ => mul_nonneg (hp j).le (hx j)) (Finset.mem_univ i)).trans hxc
  rw [hset]
  exact ((hu.mono Icc_subset_Ici_self).isCompact_inter_preimage_Ici isCompact_Icc ū).inter_right
    (isClosed_le (continuous_const.dotProduct continuous_id) continuous_const)

/-- For a utility upper semicontinuous on the orthant, prices with positive coordinates and a level
reached by some nonnegative bundle, the Hicksian demand is nonempty. -/
theorem nonempty_hicksianDemand (hu : UpperSemicontinuousOn u (Ici 0)) (hp : ∀ i, 0 < p i)
    (hū : ∃ y, 0 ≤ y ∧ ū ≤ u y) : (hicksianDemand u p ū).Nonempty := by
  obtain ⟨y, hy, hyu⟩ := hū
  -- The cost attains its minimum on the compact set of bundles reaching `ū` and costing at most
  -- `p ⬝ᵥ y`; a bundle costing more than `p ⬝ᵥ y` costs more than that minimum.
  obtain ⟨x, ⟨hx, hxu, -⟩, hmin⟩ :=
    (isCompact_setOf_nonneg_and_le_and_dotProduct_le hu hp ū (p ⬝ᵥ y)).exists_isMinOn
      ⟨y, hy, hyu, le_rfl⟩ (continuous_const.dotProduct continuous_id).continuousOn
  refine ⟨x, hx, hxu, fun z hz hzu => ?_⟩
  by_cases hzy : p ⬝ᵥ z ≤ p ⬝ᵥ y
  · exact isMinOn_iff.1 hmin z ⟨hz, hzu, hzy⟩
  · exact (isMinOn_iff.1 hmin y ⟨hy, hyu, le_rfl⟩).trans (not_le.1 hzy).le

/-- For every utility and level, the expenditure function is positively homogeneous of degree one
in the prices. -/
theorem expenditure_smul (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (ū : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expenditure u (t • p) ū = t * expenditure u p ū := by
  rw [expenditure_def, expenditure_def, ← smul_eq_mul t, ← Real.sInf_smul_of_nonneg ht,
    ← image_smul, image_image]
  simp only [smul_dotProduct, smul_eq_mul]

/-- For every utility and level, scaling the prices by a positive factor does not change the
Hicksian demand. -/
theorem hicksianDemand_smul (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (ū : ℝ) {t : ℝ} (ht : 0 < t) :
    hicksianDemand u (t • p) ū = hicksianDemand u p ū := by
  ext x
  simp only [mem_hicksianDemand_iff, smul_dotProduct, smul_eq_mul, mul_le_mul_iff_right₀ ht]

/-- **The compensated law of demand**, for every utility and all prices: if `x` is in the Hicksian
demand at `(p, ū)` and `y` in the Hicksian demand at `(q, ū)`, then
`(q - p) ⬝ᵥ (y - x) ≤ 0`: the price change and the change between the two compensated demand
bundles have nonpositive dot product. -/
theorem sub_dotProduct_sub_nonpos_of_mem_hicksianDemand {y : ι → ℝ}
    (hx : x ∈ hicksianDemand u p ū) (hy : y ∈ hicksianDemand u q ū) :
    (q - p) ⬝ᵥ (y - x) ≤ 0 := by
  have hpx := hx.2.2 y hy.1 hy.2.1
  have hqy := hy.2.2 x hx.1 hx.2.1
  simp only [sub_dotProduct, dotProduct_sub]
  linarith

/-- For every utility and level, the expenditure function is monotone in the prices on the closed
orthant of prices. -/
theorem expenditure_mono (hp : 0 ≤ p) (hpq : p ≤ q) : expenditure u p ū ≤ expenditure u q ū := by
  by_cases hū : ∃ y, 0 ≤ y ∧ ū ≤ u y
  · exact le_expenditure hū fun y hy hyu =>
      (expenditure_le_dotProduct hp hy hyu).trans (dotProduct_le_dotProduct_of_nonneg_right hpq hy)
  · push Not at hū
    rw [expenditure_of_forall_lt hū, expenditure_of_forall_lt hū]

/-- For every utility and level, the expenditure function is concave on the closed orthant of
prices: an infimum of linear functions of the prices. -/
theorem concaveOn_expenditure (u : (ι → ℝ) → ℝ) (ū : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun p => expenditure u p ū) := by
  refine ⟨convex_Ici 0, fun p hp q hq a b ha hb _ => ?_⟩
  by_cases hū : ∃ y, 0 ≤ y ∧ ū ≤ u y
  · refine le_expenditure hū fun y hy hyu => ?_
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (expenditure_le_dotProduct hp hy hyu) ha)
      (mul_le_mul_of_nonneg_left (expenditure_le_dotProduct hq hy hyu) hb)
  · push Not at hū
    simp only [expenditure_of_forall_lt hū, smul_zero, add_zero, le_refl]

end TauCeti.ConsumerTheoryDuality
