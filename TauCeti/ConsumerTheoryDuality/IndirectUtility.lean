/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Project
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import TauCeti.ConsumerTheoryDuality.Marshallian

/-!
# The indirect utility function

The indirect utility `indirectUtility u p m` is the supremum of the utility `u` over
`budgetSet p m`, the value of the consumer's utility maximization problem. As an `sSup` of
reals it takes the value `0` on an empty budget set and when `u` is unbounded above on the
budget set.

At every price and income, `v(p, m)` is the utility of any bundle in `marshallianDemand u p m`
(`indirectUtility_eq_of_mem_marshallianDemand`). For `u` upper semicontinuous on the orthant
and prices with positive coordinates, `u` is bounded above on each budget set, so `v(p, m)`
bounds the utility of every affordable bundle (`le_indirectUtility`).

For such `u`, the indirect utility is unchanged by a common positive scaling of prices and
income (`indirectUtility_smul`, for every `u`), weakly decreasing in prices
(`indirectUtility_antitone_left`), weakly increasing in nonnegative income
(`indirectUtility_mono_right`), strictly so when `u` is locally nonsatiated
(`indirectUtility_strictMono_right`), and quasiconvex jointly in prices and income
(`quasiconvexOn_indirectUtility`).

## References

* Kim C. Border, *A Crib Sheet on Demand Theory*, Caltech notes (2016), p. 1 (homogeneity and
  monotonicity) and p. 3 (quasiconvexity of the indirect utility).
-/

public section

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ℝ} {p q x : ι → ℝ} {m m' : ℝ}

/-- The indirect utility `v(p, m)`: the supremum of the utility `u` over `budgetSet p m`.
It is `0` when the budget set is empty or `u` is unbounded above on it. -/
noncomputable def indirectUtility (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (m : ℝ) : ℝ :=
  sSup (u '' budgetSet p m)

/-- The indirect utility is the supremum of the utilities of the affordable bundles. -/
theorem indirectUtility_def (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (m : ℝ) :
    indirectUtility u p m = sSup (u '' budgetSet p m) :=
  (rfl)

/-- If `u` is bounded above on `budgetSet p m`, every affordable bundle has utility at most
`v(p, m)`. -/
theorem le_indirectUtility_of_bddAbove (hb : BddAbove (u '' budgetSet p m))
    (hx : x ∈ budgetSet p m) : u x ≤ indirectUtility u p m := by
  rw [indirectUtility_def]
  exact le_csSup hb (Set.mem_image_of_mem u hx)

/-- Every affordable bundle has utility at most `v(p, m)`, unless `v(p, m)` is the value `0`
that `sSup` takes on a set unbounded above. -/
theorem le_indirectUtility_or_eq_zero (hx : x ∈ budgetSet p m) :
    u x ≤ indirectUtility u p m ∨ indirectUtility u p m = 0 := by
  by_cases hb : BddAbove (u '' budgetSet p m)
  · exact Or.inl (le_indirectUtility_of_bddAbove hb hx)
  · exact Or.inr (by rw [indirectUtility_def, Real.sSup_of_not_bddAbove hb])

/-- On a nonempty budget set, an upper bound for the utility of every affordable bundle bounds
`v(p, m)`. -/
theorem indirectUtility_le (hne : (budgetSet p m).Nonempty) {c : ℝ}
    (h : ∀ y ∈ budgetSet p m, u y ≤ c) : indirectUtility u p m ≤ c := by
  rw [indirectUtility_def]
  exact csSup_le (hne.image u) (Set.forall_mem_image.2 h)

/-- At nonnegative prices and negative income the budget set is empty, so `v(p, m) = 0`. -/
theorem indirectUtility_of_neg (u : (ι → ℝ) → ℝ) (hp : 0 ≤ p) (hm : m < 0) :
    indirectUtility u p m = 0 := by
  rw [indirectUtility_def, budgetSet_eq_empty_of_neg hp hm, Set.image_empty, Real.sSup_empty]

/-- An upper semicontinuous utility is bounded above on the budget set at prices with positive
coordinates. -/
theorem bddAbove_image_budgetSet (hu : UpperSemicontinuousOn u (Set.Ici 0)) (hp : ∀ i, 0 < p i)
    (m : ℝ) : BddAbove (u '' budgetSet p m) :=
  (hu.mono (budgetSet_subset_Ici p m)).bddAbove_of_isCompact (isCompact_budgetSet hp m)

/-- For `u` upper semicontinuous on the orthant and prices with positive coordinates, every
affordable bundle has utility at most `v(p, m)`. -/
theorem le_indirectUtility (hu : UpperSemicontinuousOn u (Set.Ici 0)) (hp : ∀ i, 0 < p i)
    (hx : x ∈ budgetSet p m) : u x ≤ indirectUtility u p m :=
  le_indirectUtility_of_bddAbove (bddAbove_image_budgetSet hu hp m) hx

/-- The indirect utility is the utility of any demanded bundle. -/
theorem indirectUtility_eq_of_mem_marshallianDemand (hx : x ∈ marshallianDemand u p m) :
    indirectUtility u p m = u x := by
  obtain ⟨hxBudget, hxMax⟩ := mem_marshallianDemand_iff.mp hx
  rw [indirectUtility_def]
  exact IsGreatest.csSup_eq
    ⟨Set.mem_image_of_mem u hxBudget, Set.forall_mem_image.2 (isMaxOn_iff.mp hxMax)⟩

/-- If `u` is bounded above on `budgetSet p m`, an affordable bundle whose utility reaches
`v(p, m)` is demanded. -/
theorem mem_marshallianDemand_of_indirectUtility_le (hb : BddAbove (u '' budgetSet p m))
    (hx : x ∈ budgetSet p m) (h : indirectUtility u p m ≤ u x) :
    x ∈ marshallianDemand u p m :=
  mem_marshallianDemand_iff.mpr
    ⟨hx, isMaxOn_iff.mpr fun _ hy => (le_indirectUtility_of_bddAbove hb hy).trans h⟩

/-- Scaling prices and income by the same positive factor leaves the indirect utility
unchanged. -/
@[simp] theorem indirectUtility_smul (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (m : ℝ) {t : ℝ} (ht : 0 < t) :
    indirectUtility u (t • p) (t * m) = indirectUtility u p m := by
  rw [indirectUtility_def, budgetSet_smul p m ht, indirectUtility_def]

/-- For `u` upper semicontinuous on the orthant, raising prices with positive coordinates
coordinatewise weakly lowers the indirect utility. -/
theorem indirectUtility_antitone_left (hu : UpperSemicontinuousOn u (Set.Ici 0))
    (hp : ∀ i, 0 < p i) (hpq : p ≤ q) (m : ℝ) :
    indirectUtility u q m ≤ indirectUtility u p m := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [indirectUtility_of_neg u (fun i => (hp i).le.trans (hpq i)) hm,
      indirectUtility_of_neg u (fun i => (hp i).le) hm]
  · rw [indirectUtility_def, indirectUtility_def]
    exact csSup_le_csSup (bddAbove_image_budgetSet hu hp m) ((nonempty_budgetSet q hm).image u)
      (Set.image_mono (budgetSet_antitone_left hpq m))

/-- For `u` upper semicontinuous on the orthant and prices with positive coordinates, raising a
nonnegative income weakly raises the indirect utility. -/
theorem indirectUtility_mono_right (hu : UpperSemicontinuousOn u (Set.Ici 0))
    (hp : ∀ i, 0 < p i) (hm : 0 ≤ m) (hmm' : m ≤ m') :
    indirectUtility u p m ≤ indirectUtility u p m' := by
  rw [indirectUtility_def, indirectUtility_def]
  exact csSup_le_csSup (bddAbove_image_budgetSet hu hp m') ((nonempty_budgetSet p hm).image u)
    (Set.image_mono (budgetSet_mono_right p hmm'))

/-- For `u` upper semicontinuous on the orthant and locally nonsatiated, and prices with
positive coordinates, raising a nonnegative income strictly raises the indirect utility. -/
theorem indirectUtility_strictMono_right (hu : UpperSemicontinuousOn u (Set.Ici 0))
    (hlns : LocallyNonsatiated u) (hp : ∀ i, 0 < p i) (hm : 0 ≤ m) (hmm' : m < m') :
    indirectUtility u p m < indirectUtility u p m' := by
  obtain ⟨x, hx⟩ := nonempty_marshallianDemand hu hp hm
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.mp (mem_marshallianDemand_iff.mp hx).1
  obtain ⟨z, hz, hxz⟩ := hlns.exists_mem_budgetSet_lt hx₀ (hxcost.trans_lt hmm')
  rw [indirectUtility_eq_of_mem_marshallianDemand hx]
  exact hxz.trans_le (le_indirectUtility hu hp hz)

/-- For `u` upper semicontinuous on the orthant, the indirect utility is quasiconvex in
`(p, m)` on the pairs whose prices have positive coordinates. At negative income it takes the
value `0` of an empty budget set. -/
theorem quasiconvexOn_indirectUtility (hu : UpperSemicontinuousOn u (Set.Ici 0)) :
    QuasiconvexOn ℝ ((Set.univ.pi fun _ : ι => Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set ℝ))
      (Function.uncurry (indirectUtility u)) := by
  refine quasiconvexOn_iff_le_max.2
    ⟨(convex_pi fun _ _ => convex_Ioi 0).prod convex_univ, ?_⟩
  rintro ⟨p, m⟩ ⟨hp, -⟩ ⟨q, n⟩ ⟨hq, -⟩ a b ha hb hab
  simp only [Set.mem_univ_pi, Set.mem_Ioi] at hp hq
  simp only [Prod.smul_mk, Prod.mk_add_mk, Function.uncurry_apply_pair, smul_eq_mul]
  rcases lt_or_ge (a * m + b * n) 0 with hmn | hmn
  · -- At negative income the indirect utility is `0`, as it is at one of the two endpoints.
    have hpq : 0 ≤ a • p + b • q := fun i => by
      simpa using add_nonneg (mul_nonneg ha (hp i).le) (mul_nonneg hb (hq i).le)
    rw [indirectUtility_of_neg u hpq hmn]
    rcases lt_or_ge m 0 with hm | hm
    · exact (indirectUtility_of_neg u (fun i => (hp i).le) hm).ge.trans (le_max_left _ _)
    · have hn : n < 0 := by nlinarith
      exact (indirectUtility_of_neg u (fun i => (hq i).le) hn).ge.trans (le_max_right _ _)
  · refine indirectUtility_le (nonempty_budgetSet _ hmn) fun y hy => ?_
    rcases budgetSet_smul_add_smul_subset_union p q m n ha hb hab hy with hy | hy
    · exact (le_indirectUtility hu hp hy).trans (le_max_left _ _)
    · exact (le_indirectUtility hu hq hy).trans (le_max_right _ _)

end TauCeti.ConsumerTheoryDuality
