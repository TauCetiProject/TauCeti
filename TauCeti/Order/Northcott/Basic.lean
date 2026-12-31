/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Northcott
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Finite real-cutoff carriers for Northcott functions

This file packages the finite carrier selected by a real cutoff for a natural-valued Northcott
function, together with generic summatory functions over that carrier. The carrier depends only
on the integer part of the cutoff, and for a nonnegative cutoff it agrees with the one selected by
its natural floor. It also provides the `Northcott` instance for the identity on any locally finite
order bounded below (identifying `summatory (fun n : ℕ ↦ n)` for zero-vanishing weights with the
partial sum over `Finset.Icc 1 ⌊x⌋₊`), the conversion between a norm-truncated `finprod` and a
finite product over `normLE`, the convergence of `summatory` to the sum of the series as the cutoff
grows (`HasSum.tendsto_summatory`), and the `HasSum` equivalence identifying the tail of a series
above a cutoff with the total sum minus `summatory`. In addition, unshifted natural cutoffs
`(N i : R) ≤ x` select finitely many indices in any ordered archimedean additive commutative monoid
with one that has `0 ≤ 1` and characteristic zero (`finite_setOf_natCast_le`), and shifted cutoffs
`(N i : R) + c ≤ x` do so in any ordered archimedean additive commutative group with one that has
`0 ≤ 1` and `1 ≠ 0` (`finite_setOf_natCast_add_le`). No multiplication on `R` is needed. For any
Northcott function `f` into a linearly ordered topological space with closed upper rays
(`ClosedIciTopology`), the sublevel sets `{i | f i ≤ t}` are eventually constant as `t → r⁺`
(`Northcott.eventuallyEq_setOf_le_nhdsGE`), and the values of a Northcott function into a linear
order without maximum leave a gap above every point (`Northcott.exists_gt_forall_lt_imp_le`).
-/

public section

namespace TauCeti

open Filter
open scoped Topology

/-! ### Identity instances -/

/-- The identity map on a locally finite order bounded below is Northcott. -/
instance instNorthcottId {α : Type*} [Preorder α] [LocallyFiniteOrderBot α] :
    Northcott (id : α → α) where
  finite_le := Set.finite_Iic

/-- Lambda-form spelling of `TauCeti.instNorthcottId`, so typeclass synthesis finds `Northcott` for
both `id` and `fun a ↦ a` at `.instances` transparency. -/
instance instNorthcottId' {α : Type*} [Preorder α] [LocallyFiniteOrderBot α] :
    Northcott (fun a : α ↦ a) :=
  instNorthcottId

/-! ### Finite real-cutoff carriers -/

variable {ι : Type*} (N : ι → ℕ) [Northcott N]

/-- Only finitely many indices have `N`-value at most a fixed bound in an ordered archimedean
additive commutative monoid with one that has `0 ≤ 1` and characteristic zero, for instance in an
ordered archimedean semiring of characteristic zero. -/
theorem finite_setOf_natCast_le {R : Type*} [AddCommMonoidWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [CharZero R] [Archimedean R] (x : R) :
    {i : ι | (N i : R) ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := Archimedean.arch x (zero_lt_one (α := R))
  rw [nsmul_one] at hn
  exact (Northcott.finite_le (h := N) n).subset fun _ hi ↦ Nat.cast_le.1 (hi.trans hn)

/-- Only finitely many indices have shifted `N`-value `(N i : R) + c` at most a fixed bound `x` in
an ordered archimedean additive commutative group with one that has `0 ≤ 1` and `1 ≠ 0`, for
instance in a nontrivial ordered archimedean ring. -/
theorem finite_setOf_natCast_add_le {R : Type*} [AddCommGroupWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] [Archimedean R] (c x : R) :
    {i : ι | (N i : R) + c ≤ x}.Finite :=
  have : CharZero R := AddMonoidWithOne.toCharZero
  (finite_setOf_natCast_le N (x - c)).subset fun _ hi ↦ le_sub_iff_add_le.2 hi

/-- The finite set of indices whose `N`-value is at most the real cutoff `x`. The cutoff is
inclusive: an index with `N i = x` belongs to `normLE N x`. -/
noncomputable def normLE (x : ℝ) : Finset ι :=
  (finite_setOf_natCast_le N x).toFinset

/-- An index belongs to `normLE N x` exactly when its `N`-value is at most the inclusive
real cutoff `x`. -/
@[simp, grind =]
theorem mem_normLE {i : ι} {x : ℝ} : i ∈ normLE N x ↔ (N i : ℝ) ≤ x := by
  simp [normLE]

@[simp]
theorem coe_normLE (x : ℝ) : (normLE N x : Set ι) = {i : ι | (N i : ℝ) ≤ x} := by
  ext i
  simp

/-- The cardinality of the cutoff subtype agrees with that of its finite carrier. -/
theorem Nat.card_coe_normLE (x : ℝ) :
    Nat.card {i : ι // (N i : ℝ) ≤ x} = (normLE N x).card := by
  rw [← Set.coe_ofPred, ← coe_normLE N x, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Increasing the real cutoff can only enlarge the finite carrier. -/
theorem normLE_mono : Monotone (normLE N) := fun _ _ hxy _ hi ↦
  mem_normLE N |>.mpr <| (mem_normLE N |>.mp hi).trans hxy

/-- The finite carriers exhaust the index type as the cutoff grows: every finite set of indices
is eventually contained in `normLE N x`. -/
theorem tendsto_normLE_atTop : Filter.Tendsto (normLE N) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_finset_of_monotone (normLE_mono N) fun i ↦
    ⟨N i, (mem_normLE N).mpr le_rfl⟩

/-- Membership in a carrier with natural cutoff is the plain inequality of natural numbers. -/
theorem mem_normLE_natCast {i : ι} {n : ℕ} : i ∈ normLE N (n : ℝ) ↔ N i ≤ n := by
  simp

/-- A nonnegative real cutoff and its natural floor select the same indices. Nonnegativity is
needed: for `x < 0` the floor is `0`, which still admits an index of `N`-value `0`. -/
theorem normLE_eq_normLE_natFloor {x : ℝ} (hx : 0 ≤ x) :
    normLE N x = normLE N (⌊x⌋₊ : ℝ) := by
  ext i
  simp [Nat.le_floor_iff hx]

/-- The inclusive carrier cut off at `x` depends only on the integer part of `x`. -/
theorem normLE_eq_normLE_of_floor_eq {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : normLE N x = normLE N y := by
  have key (z : ℝ) (i : ι) : (N i : ℝ) ≤ z ↔ ((N i : ℤ)) ≤ ⌊z⌋ := by
    rw [Int.le_floor, Int.cast_natCast]
  ext i
  rw [mem_normLE, mem_normLE, key, key, h]

/-- Below a uniform lower bound for the `N`-values the carrier is empty. -/
theorem normLE_eq_empty_of_lt {b x : ℝ} (hb : ∀ i, b ≤ (N i : ℝ)) (hx : x < b) :
    normLE N x = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi ↦
    not_le_of_gt hx ((hb i).trans ((mem_normLE N).mp hi))

/-! ### Generic summatory functions -/

/-- The inclusive summatory function of a weight `w`: the sum of `w` over all indices of
`N`-value at most `x`. -/
noncomputable def summatory {M : Type*} [AddCommMonoid M]
    (w : ι → M) (x : ℝ) : M :=
  ∑ i ∈ normLE N x, w i

/-- Evaluating `summatory N w` at `x` gives the finite sum of `w` over `normLE N x`. -/
theorem summatory_apply {M : Type*} [AddCommMonoid M] (w : ι → M) (x : ℝ) :
    summatory N w x = ∑ i ∈ normLE N x, w i := by
  rw [summatory]

@[simp]
theorem summatory_zero {M : Type*} [AddCommMonoid M] (x : ℝ) :
    summatory N (0 : ι → M) x = 0 := by
  simp [summatory_apply]

/-- Summation distributes over pointwise addition of weights. -/
theorem summatory_add {M : Type*} [AddCommMonoid M] (w₁ w₂ : ι → M) (x : ℝ) :
    summatory N (w₁ + w₂) x = summatory N w₁ x + summatory N w₂ x := by
  simp [summatory_apply, Finset.sum_add_distrib]

/-- An indicator-weighted summatory function is additive along a finite pairwise disjoint family
of supports. -/
theorem summatory_indicator_biUnion_finset {κ M : Type*} [AddCommMonoid M]
    (s : Finset κ) (f : κ → Set ι) (hdisj : (s : Set κ).PairwiseDisjoint f)
    (w : ι → M) (x : ℝ) :
    summatory N ((⋃ i ∈ s, f i).indicator w) x =
      ∑ i ∈ s, summatory N ((f i).indicator w) x := by
  simp_rw [summatory_apply, Finset.indicator_biUnion_apply s f hdisj]
  exact Finset.sum_comm

/-- Summation distributes over pointwise subtraction of weights. -/
theorem summatory_sub {M : Type*} [SubtractionCommMonoid M] (w₁ w₂ : ι → M) (x : ℝ) :
    summatory N (w₁ - w₂) x = summatory N w₁ x - summatory N w₂ x := by
  simp [summatory_apply, Finset.sum_sub_distrib]

/-- Left multiplication by a constant can be pulled out of a summatory function. -/
theorem summatory_const_mul {R : Type*} [NonUnitalNonAssocSemiring R] (c : R) (w : ι → R)
    (x : ℝ) :
    summatory N (fun i ↦ c * w i) x = c * summatory N w x := by
  simp [summatory_apply, Finset.mul_sum]

/-- At a uniform lower-bound cutoff, twisting a weight by a function of its `N`-value multiplies
the summatory function by the value of the twist at that cutoff. -/
theorem summatory_mul_eq_mul_summatory_of_le {R : Type*} [NonUnitalNonAssocCommSemiring R]
    {a : ℝ} (ha : ∀ i, a ≤ N i) (w : ι → R) (g : ℝ → R) :
    summatory N (fun i ↦ w i * g (N i)) a = g a * summatory N w a := by
  rw [summatory_apply, summatory_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [le_antisymm ((mem_normLE N).mp hi) (ha i), mul_comm]

/-- Below a uniform lower bound for the `N`-values every summatory function vanishes. -/
theorem summatory_eq_zero_of_lt {M : Type*} [AddCommMonoid M] {b x : ℝ}
    (hb : ∀ i, b ≤ (N i : ℝ)) (hx : x < b) (w : ι → M) : summatory N w x = 0 := by
  simp [summatory_apply, normLE_eq_empty_of_lt N hb hx]

/-- A summatory function vanishes below the cutoff `0`, since `N` takes natural values. -/
theorem summatory_eq_zero_of_neg {M : Type*} [AddCommMonoid M] {x : ℝ} (hx : x < 0) (w : ι → M) :
    summatory N w x = 0 :=
  summatory_eq_zero_of_lt N (b := 0) (fun _ ↦ Nat.cast_nonneg _) hx w

/-- For a nonnegative cutoff, a summatory function has the same value at the cutoff and at its
natural floor. -/
theorem summatory_eq_summatory_natFloor {M : Type*} [AddCommMonoid M] (w : ι → M) {x : ℝ}
    (hx : 0 ≤ x) : summatory N w x = summatory N w (⌊x⌋₊ : ℝ) := by
  rw [summatory_apply, summatory_apply, normLE_eq_normLE_natFloor N hx]

/-- Between two cutoffs `a ≤ b`, the difference of the values of a summatory function is the total
weight of the indices of `N`-value in `(a, b]`. -/
theorem summatory_sub_summatory_eq_sum_filter {M : Type*} [AddCommGroup M] (w : ι → M) {a b : ℝ}
    (hab : a ≤ b) :
    summatory N w b - summatory N w a = ∑ i ∈ normLE N b with a < N i, w i := by
  have h : {i ∈ normLE N b | ¬ a < N i} = normLE N a := by
    ext i
    simp only [Finset.mem_filter, mem_normLE, not_lt]
    exact ⟨And.right, fun hi ↦ ⟨hi.trans hab, hi⟩⟩
  rw [summatory_apply, summatory_apply, ← Finset.sum_filter_add_sum_filter_not (normLE N b)
    (fun i ↦ a < (N i : ℝ)), h, add_sub_cancel_right]

/-- The summatory function at `x` of a weight that is nonnegative on the indices in the cutoff
`normLE N x` is nonnegative. -/
theorem summatory_nonneg {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {w : ι → M} {x : ℝ} (hw : ∀ i ∈ normLE N x, 0 ≤ w i) : 0 ≤ summatory N w x := by
  rw [summatory_apply]
  exact Finset.sum_nonneg hw

/-- Pointwise comparison of two weights on the indices in the cutoff `normLE N x` gives the same
comparison of their summatory functions at `x`. -/
@[gcongr]
theorem summatory_le_summatory {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {w₁ w₂ : ι → M} {x : ℝ} (h : ∀ i ∈ normLE N x, w₁ i ≤ w₂ i) :
    summatory N w₁ x ≤ summatory N w₂ x := by
  rw [summatory_apply, summatory_apply]
  exact Finset.sum_le_sum h

/-- A coefficientwise majorant on the indices in the cutoff `normLE N X` bounds the difference of
the corresponding summatory functions at `X`. The majorant is real-valued; the two weights may take
values in any seminormed additive commutative group. -/
theorem norm_summatory_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {c d : ι → E} {b : ι → ℝ} {X : ℝ} (h : ∀ i ∈ normLE N X, ‖d i - c i‖ ≤ b i) :
    ‖summatory N d X - summatory N c X‖ ≤ summatory N b X := by
  rw [← summatory_sub, summatory_apply, summatory_apply]
  exact norm_sum_le_of_le _ h

/-- A summatory function with nonnegative weight is monotone in the cutoff. -/
theorem summatory_mono {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {w : ι → M} (hw : ∀ i, 0 ≤ w i) : Monotone (summatory N w) := by
  intro _ _ hxy
  rw [summatory_apply, summatory_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (normLE_mono N hxy) fun i _ _ ↦ hw i

/-- A summatory function is continuous from the right: it is constant on each interval
`[n, n + 1)` with `n` an integer, because the cutoff is inclusive. -/
theorem continuousWithinAt_summatory_Ici {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (w : ι → M) (x : ℝ) : ContinuousWithinAt (summatory N w) (Set.Ici x) x := by
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [tendsto_pure.mp (tendsto_floor_right_pure_floor x)] with y hy
  rw [summatory_apply, summatory_apply, normLE_eq_normLE_of_floor_eq N hy]

/-- A weight vanishing outside a finite set has eventually constant summatory function, equal to
its total sum. -/
theorem eventually_summatory_eq_sum {M : Type*} [AddCommMonoid M] (w : ι → M) (u : Finset ι)
    (h : ∀ i ∉ u, w i = 0) : ∀ᶠ x in Filter.atTop, summatory N w x = ∑ i ∈ u, w i := by
  filter_upwards [(tendsto_normLE_atTop N).eventually (Filter.eventually_ge_atTop u)] with x hsub
  rw [summatory_apply]
  exact (Finset.sum_subset hsub fun i _ hi ↦ h i hi).symm

/-- Changing a weight on a finite set of indices changes the summatory function, for all large
cutoffs, by the constant total discrepancy over that set. -/
theorem eventually_summatory_sub_eq {M : Type*} [AddCommGroup M] (w₁ w₂ : ι → M) (u : Finset ι)
    (h : ∀ i ∉ u, w₁ i = w₂ i) :
    ∀ᶠ x in Filter.atTop,
      summatory N w₁ x - summatory N w₂ x = ∑ i ∈ u, (w₁ i - w₂ i) := by
  simpa only [summatory_sub, Pi.sub_apply] using
    eventually_summatory_eq_sum N (w₁ - w₂) u fun i hi ↦ sub_eq_zero.mpr (h i hi)

/-- Finitely many weight changes preserve the normalized summatory limit whenever the reciprocal
of the denominator tends to zero. -/
theorem tendsto_summatory_div_of_eventuallyEq {𝕜 : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] {c d : ι → 𝕜} {D : ℝ → 𝕜} {C : 𝕜}
    (hD : Tendsto (fun X ↦ (D X)⁻¹) atTop (𝓝 0)) (hcd : c =ᶠ[cofinite] d)
    (hc : Tendsto (fun X ↦ summatory N c X / D X) atTop (𝓝 C)) :
    Tendsto (fun X ↦ summatory N d X / D X) atTop (𝓝 C) := by
  classical
  have hfinite : {i | c i ≠ d i}.Finite := mem_cofinite.mp hcd
  let u := hfinite.toFinset
  let K := ∑ i ∈ u, (d i - c i)
  have he : ∀ᶠ X in atTop, summatory N d X - summatory N c X = K :=
    eventually_summatory_sub_eq N d c u fun i hi ↦
      (not_not.mp fun h ↦ hi (hfinite.mem_toFinset.mpr h)).symm
  have hK : Tendsto (fun X ↦ K / D X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_zero] using hD.const_smul K
  have hlim : Tendsto (fun X ↦ summatory N c X / D X + K / D X) atTop (𝓝 C) := by
    simpa only [add_zero] using hc.add hK
  apply hlim.congr'
  filter_upwards [he] with X hX
  rw [← add_div, ← hX, add_comm, sub_add_cancel]

/-- If two sets have finite symmetric difference, their indicator-weighted summatory functions
have eventually constant difference. -/
theorem eventually_summatory_indicator_sub_eq {M : Type*} [AddCommGroup M] (w : ι → M)
    {S T : Set ι} (hST : (symmDiff S T).Finite) :
    ∀ᶠ x in Filter.atTop, summatory N (S.indicator w) x - summatory N (T.indicator w) x
      = ∑ i ∈ hST.toFinset, (S.indicator w i - T.indicator w i) := by
  refine eventually_summatory_sub_eq N _ _ hST.toFinset fun i hi ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_symmDiff] at hi
  by_cases hS : i ∈ S
  · rw [Set.indicator_of_mem hS, Set.indicator_of_mem (by tauto)]
  · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem (by tauto)]

/-- A `finprod` truncated at a Northcott cutoff `x` equals the finite product over `normLE N x`. -/
@[to_additive /-- A `finsum` truncated at a Northcott cutoff `x` equals the finite sum over
`normLE N x`. -/]
theorem finprod_ite_le_eq_prod_normLE {M : Type*} [CommMonoid M] (w : ι → M) (x : ℝ) :
    (∏ᶠ i : ι, if (N i : ℝ) ≤ x then w i else 1) = ∏ i ∈ normLE N x, w i := by
  rw [finprod_congr (g := fun i ↦ ∏ᶠ (_ : i ∈ normLE N x), w i) fun i ↦ by
    simp only [finprod_eq_if, mem_normLE], finprod_mem_finset_eq_prod _ (normLE N x)]

/-- If a weight `w` has sum `a`, then its summatory function tends to `a` as the cutoff grows. -/
theorem _root_.HasSum.tendsto_summatory {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {w : ι → M} {a : M} (h : HasSum w a) : Tendsto (summatory N w) atTop (𝓝 a) :=
  (h.comp (tendsto_normLE_atTop N)).congr fun x ↦ (summatory_apply N w x).symm

/-- A weight `w` has sum `a` if and only if zeroing out the terms of `N`-value at most `x` leaves
a series with sum `a - summatory N w x`. -/
theorem hasSum_iff_ite_le_zero_sub_summatory {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {w : ι → G} {a : G} (x : ℝ) :
    HasSum w a ↔
      HasSum (fun i : ι ↦ if (N i : ℝ) ≤ x then 0 else w i) (a - summatory N w x) := by
  rw [summatory_apply, ((normLE N x).hasSum w).hasSum_iff_compl, hasSum_subtype_iff_indicator]
  have hfun : (normLE N x : Set ι)ᶜ.indicator w = fun i : ι ↦ if (N i : ℝ) ≤ x then 0 else w i := by
    ext i
    by_cases hi : (N i : ℝ) ≤ x <;> simp [hi]
  rw [hfun]

/-! ### Identity height on natural numbers -/

/-- For a nonnegative real cutoff, the carrier of the identity on `ℕ` is `Finset.Iic ⌊x⌋₊`. -/
theorem normLE_id_eq_Iic {x : ℝ} (hx : 0 ≤ x) :
    normLE (fun n : ℕ ↦ n) x = Finset.Iic ⌊x⌋₊ := by
  ext n
  rw [mem_normLE, Finset.mem_Iic, Nat.le_floor_iff hx]

/-- For a weight on `ℕ` vanishing at `0`, the summatory function along the identity height is the
partial sum over `Finset.Icc 1 ⌊x⌋₊` at every real cutoff `x` (both sides vanish when `x < 1`). -/
theorem summatory_id_eq_sum_Icc {M : Type*} [AddCommMonoid M] {w : ℕ → M} (hw0 : w 0 = 0)
    (x : ℝ) :
    summatory (fun n : ℕ ↦ n) w x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [summatory_eq_zero_of_neg _ hx, Nat.floor_of_nonpos hx.le]
    simp
  · rw [summatory_apply, normLE_id_eq_Iic hx]
    refine (Finset.sum_subset (fun n hn ↦ ?_) fun n hn hnot ↦ ?_).symm
    · simp only [Finset.mem_Icc, Finset.mem_Iic] at hn ⊢
      exact hn.2
    · simp only [Finset.mem_Icc, Finset.mem_Iic] at hn hnot
      obtain rfl : n = 0 := by omega
      exact hw0

end TauCeti

/-! ### Right-constancy of sublevel sets -/

namespace Northcott

open Filter
open scoped Topology

/-- For a Northcott function into a linearly ordered topological space with closed upper rays, the
sublevel sets `{i | f i ≤ t}` are eventually equal to `{i | f i ≤ r}` as `t → r⁺`. -/
theorem eventuallyEq_setOf_le_nhdsGE {ι α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIciTopology α] (f : ι → α) [Northcott f] (r : α) :
    (fun t ↦ {i : ι | f i ≤ t}) =ᶠ[𝓝[≥] r] fun _ ↦ {i : ι | f i ≤ r} := by
  by_cases hs : {i : ι | r < f i}.Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image f _ hs
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hi₀)] with t hrt ht
    ext i
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ le_of_not_gt fun hi ↦ (ht.trans_le (hmin i hi)).not_ge h,
      fun h ↦ h.trans hrt⟩
  · filter_upwards [self_mem_nhdsWithin] with t hrt
    ext i
    have hi : f i ≤ r := not_lt.1 fun h ↦ hs ⟨i, h⟩
    simp [hi, hi.trans hrt]

/-- **A gap above every value.** The values of a Northcott function `f` into a linear order with no
maximum are discrete from above: above every `r` there is `r' > r` such that no value `f i` lies in
the open interval `(r, r')`. -/
theorem exists_gt_forall_lt_imp_le {ι α : Type*} [LinearOrder α] [NoMaxOrder α] (f : ι → α)
    [Northcott f] (r : α) : ∃ r' > r, ∀ i, r < f i → r' ≤ f i := by
  rcases ({i | r < f i} : Set ι).eq_empty_or_nonempty with hs | hs
  · obtain ⟨r', hr'⟩ := exists_gt r
    exact ⟨r', hr', fun i hi ↦ absurd (hs ▸ hi : i ∈ (∅ : Set ι)) (Set.notMem_empty i)⟩
  · obtain ⟨a, ha, hmin⟩ := exists_min_image f _ hs
    exact ⟨f a, ha, hmin⟩

end Northcott
