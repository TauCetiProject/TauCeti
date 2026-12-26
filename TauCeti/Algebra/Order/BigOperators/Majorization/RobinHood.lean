/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.Monotone.Monovary
public import TauCeti.Algebra.Order.BigOperators.Majorization.AddSingle
import Mathlib.Order.Monotone.MonovaryOrder
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Data.Fintype.Sort
import TauCeti.LinearAlgebra.Pi.Swap

/-!
# Robin Hood transfers and sums of majorized vectors

Let `M` be a linearly ordered additive commutative group, for example `ℤ` or `ℝ`. A *Robin Hood
transfer* moves an amount `δ` with `0 ≤ δ ≤ x i - x j` from the coordinate `i` of a vector `x` to
the coordinate `j`. The result is majorized by `x`. Conversely, a set of tuples that is closed under
transfers and contains `x` contains every antitone tuple with the same total whose prefix sums are
bounded by those of `x` (the *transfer closure*). For antitone `x` these are the antitone tuples
majorized by `x`. The transfer closure applies to sets that are not known to be convex, and to
integer vectors. It comes with a count: the number of transfers needed is less than the number of
coordinates at which the two tuples differ (none when they are equal). For vectors on an arbitrary
finite index type, the same holds when `x ≺ y` and the two vectors are similarly ordered.

A transfer of a positive amount `δ > x i - x j` between two distinct coordinates `i ≠ j` goes the
other way and strictly raises `x` in the majorization order.
If `x ≺ y` are integer vectors that are not permutations of each other, then some transfer of a
single unit raises `x` strictly and keeps it below `y`.

As an application, a vector `c` majorized by a sum `a + b` is itself a sum `x + y` with `x`
majorized by `a` and `y` majorized by `b`. For integer vectors this says that every integer point
of the permutohedron of `a + b` is a sum of integer points of the permutohedra of `a` and `b`. The
permutohedron of `a + b` is the sum of these two permutohedra when `a` and `b` are ordered in the
same way, and in general it is smaller. The vectors `x` and `y` cannot be taken to be rearrangements
of `a` and `b` in general: take `a = (2, 0)`, `b = (0, 0)` and `c = (1, 1)`.

## Main definitions

* `TauCeti.robinHood x i j δ`: the transfer of `δ` from coordinate `i` to coordinate `j`.
* `TauCeti.IsTTransform x y`: `y` is a Robin Hood transfer of `x` followed by a permutation of
  the coordinates.

## Main results

* `TauCeti.mem_of_prefixSum_le_of_sum_eq`: transfer closure for antitone tuples, in terms of
  prefix sums; `TauCeti.exists_mem_of_prefixSum_le_of_sum_eq` also counts the transfers.
* `TauCeti.Majorizes.exists_mem_of_monovary`: the counted transfer closure for similarly ordered
  vectors on an arbitrary finite index type.
* `TauCeti.Majorizes.mem_of_forall_robinHood_mem`: transfer closure for arbitrary finite tuples.
* `TauCeti.majorizes_robinHood`: a transfer from a coordinate to one with no larger value gives a
  majorized vector, and so does a T-transform (`TauCeti.IsTTransform.majorizes`).
* `TauCeti.majorizes_robinHood_right`, `TauCeti.not_majorizes_robinHood_left`: a transfer of
  a nonnegative amount that is at least `x i - x j` gives a vector majorizing `x`, strictly if
  `i ≠ j` and the amount is positive and larger than `x i - x j`.
* `TauCeti.Majorizes.exists_majorizes_robinHood_one`: strictly below an integer vector `y`, one
  unit can be transferred to a different coordinate with no smaller value without leaving the
  vectors majorized by `y`.
* `TauCeti.robinHood_mem_segment`: over a linearly ordered field, such a transfer lies in the
  segment between the vector and its swap of the two coordinates.
* `TauCeti.Majorizes.exists_eq_add`, `TauCeti.Majorizes.exists_eq_sum`: a vector majorized by a
  sum is a sum of vectors majorized by the summands.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Some simple inequalities satisfied by convex
  functions*, Messenger Math. **58** (1929), 145–152, for the reduction of majorization to
  transfers.
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), §2.B.
-/

public section

open Finset Function

namespace TauCeti

variable {M : Type*} [AddCommGroup M] {n : ℕ}

/-! ### Robin Hood transfers -/

section RobinHood

variable {ι : Type*} [DecidableEq ι]

/-- The *Robin Hood transfer* of `δ` from coordinate `i` to coordinate `j` of `x`: the tuple
obtained by subtracting `δ` from `x i` and adding it to `x j`. It is an elementary step of
majorization when `0 ≤ δ ≤ x i - x j`, that is, when mass moves from a larger coordinate to a
smaller one so that both new values lie between `x j` and `x i`; the two coordinates may swap
order. -/
def robinHood (x : ι → M) (i j : ι) (δ : M) : ι → M :=
  x - Pi.single (M := fun _ ↦ M) i δ + Pi.single (M := fun _ ↦ M) j δ

/-- The defining formula of `TauCeti.robinHood`. -/
theorem robinHood_def (x : ι → M) (i j : ι) (δ : M) :
    robinHood x i j δ = x - Pi.single i δ + Pi.single j δ :=
  (rfl)

/-- A Robin Hood transfer moves along the line through `x` in the direction
`Pi.single j 1 - Pi.single i 1`. -/
theorem robinHood_eq_add_smul {R : Type*} [Ring R] (x : ι → R) (i j : ι) (δ : R) :
    robinHood x i j δ = x + δ • (Pi.single j 1 - Pi.single i 1) := by
  simp only [robinHood_def, smul_sub, ← Pi.single_smul', smul_eq_mul, mul_one]
  abel

@[simp]
theorem robinHood_self (x : ι → M) (i : ι) (δ : M) : robinHood x i i δ = x := by
  simp [robinHood_def]

/-- Transferring nothing does not change the tuple. -/
@[simp]
theorem robinHood_zero (x : ι → M) (i j : ι) : robinHood x i j 0 = x := by
  simp [robinHood_def]

@[simp]
theorem robinHood_apply_left (x : ι → M) {i j : ι} (hij : i ≠ j) (δ : M) :
    robinHood x i j δ i = x i - δ := by
  simp [robinHood_def, hij]

@[simp]
theorem robinHood_apply_right (x : ι → M) {i j : ι} (hij : i ≠ j) (δ : M) :
    robinHood x i j δ j = x j + δ := by
  simp [robinHood_def, hij.symm]

@[simp]
theorem robinHood_apply_of_ne (x : ι → M) {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (δ : M) :
    robinHood x i j δ k = x k := by
  simp [robinHood_def, hi, hj]

/-- A transfer is undone by the transfer of the same amount in the other direction. -/
@[simp]
theorem robinHood_robinHood_symm (x : ι → M) (i j : ι) (δ : M) :
    robinHood (robinHood x i j δ) j i δ = x := by
  simp only [robinHood_def]
  abel

/-- A Robin Hood transfer preserves the total sum. -/
@[simp]
theorem sum_robinHood [Fintype ι] (x : ι → M) (i j : ι) (δ : M) :
    ∑ k, robinHood x i j δ k = ∑ k, x k := by
  simp [robinHood_def, sum_add_distrib, sum_sub_distrib]

/-- Prefix sums of a Robin Hood transfer: the transferred amount leaves the prefix sum when the
source coordinate lies below the cut, and enters it when the target coordinate does. -/
@[simp]
theorem prefixSum_robinHood (k : ℕ) (x : Fin n → M) (i j : Fin n) (δ : M) :
    prefixSum k (robinHood x i j δ) =
      prefixSum k x - (if (i : ℕ) < k then δ else 0) + (if (j : ℕ) < k then δ else 0) := by
  simp [robinHood_def, prefixSum_def, sum_add_distrib, sum_sub_distrib, sum_pi_single']

/-- Relabelling the coordinates carries a Robin Hood transfer to a Robin Hood transfer. -/
theorem robinHood_comp_equiv {κ : Type*} [DecidableEq κ] (x : ι → M) (i j : ι) (δ : M)
    (e : κ ≃ ι) : robinHood x i j δ ∘ e = robinHood (x ∘ e) (e.symm i) (e.symm j) δ := by
  ext k
  simp [robinHood_def, Pi.single_apply, Equiv.eq_symm_apply]

/-- A convex combination `a • x + b • (x ∘ Equiv.swap i j)` of a vector and the vector with two
coordinates swapped is a Robin Hood transfer: it moves the fraction `b` of the difference
`x i - x j` from the coordinate `i` to the coordinate `j`. Only `a + b = 1` is needed. -/
theorem smul_add_smul_comp_swap {R : Type*} [Ring R] [Module R M] {a b : R} (hab : a + b = 1)
    (x : ι → M) (i j : ι) :
    a • x + b • (x ∘ Equiv.swap i j) = robinHood x i j (b • (x i - x j)) := by
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  rw [sub_smul, one_smul, sub_add, ← smul_sub, sub_comp_swap_eq_single_sub_single, smul_sub,
    ← Pi.single_smul, ← Pi.single_smul, ← sub_add, robinHood_def]

/-- Over a linearly ordered field, every Robin Hood transfer of `x` from the coordinate `i` to a
coordinate `j` with no larger value lies in the segment between `x` and the vector with the
coordinates `i` and `j` swapped. -/
theorem robinHood_mem_segment {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : ι → R} {i j : ι} {δ : R} (hδ : 0 ≤ δ) (hδ' : δ ≤ x i - x j) :
    robinHood x i j δ ∈ segment R x (x ∘ Equiv.swap i j) := by
  have hd : 0 ≤ x i - x j := hδ.trans hδ'
  have hab : 1 - δ / (x i - x j) + δ / (x i - x j) = 1 := sub_add_cancel _ _
  refine ⟨_, _, sub_nonneg.2 (div_le_one_of_le₀ hδ' hd), div_nonneg hδ hd, hab, ?_⟩
  rw [smul_add_smul_comp_swap hab, smul_eq_mul,
    div_mul_cancel_of_imp fun h ↦ hδ.antisymm' (h ▸ hδ')]

/-- Transfers between the same two coordinates add up. -/
theorem robinHood_add_add (x y : ι → M) (i j : ι) (δ ε : M) :
    robinHood (x + y) i j (δ + ε) = robinHood x i j δ + robinHood y i j ε := by
  simp only [robinHood_def, Pi.single_add]
  abel

/-- The transfer of `δ` from `i` to `j` is the transfer of `x i - x j - δ` followed by swapping
the two coordinates. -/
theorem robinHood_eq_robinHood_sub_comp_swap (x : ι → M) (i j : ι) (δ : M) :
    robinHood x i j δ = robinHood x i j (x i - x j - δ) ∘ Equiv.swap i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  ext k
  rcases eq_or_ne k i with rfl | hki
  · simp only [comp_apply, Equiv.swap_apply_left, robinHood_apply_left x hij,
      robinHood_apply_right x hij]
    abel
  rcases eq_or_ne k j with rfl | hkj
  · simp only [comp_apply, Equiv.swap_apply_right, robinHood_apply_right x hij,
      robinHood_apply_left x hij]
    abel
  · simp [robinHood_apply_of_ne x hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- The transfer of the whole difference `x i - x j` from `i` to `j` swaps the two
coordinates. -/
theorem robinHood_sub_eq_comp_swap (x : ι → M) (i j : ι) :
    robinHood x i j (x i - x j) = x ∘ Equiv.swap i j := by
  rw [robinHood_eq_robinHood_sub_comp_swap, sub_self, robinHood_zero]

section LinearOrder

variable [LinearOrder M]

/-- `y` is a *T-transform* of `x`: it is obtained from `x` by one Robin Hood transfer from a
coordinate to a coordinate with no larger value, followed by a permutation of the
coordinates. -/
def IsTTransform (x y : ι → M) : Prop :=
  ∃ (i j : ι) (δ : M) (σ : Equiv.Perm ι),
    0 ≤ δ ∧ δ ≤ x i - x j ∧ y = robinHood x i j δ ∘ σ

/-- The defining formula of `TauCeti.IsTTransform`. -/
theorem isTTransform_iff {x y : ι → M} :
    IsTTransform x y ↔ ∃ (i j : ι) (δ : M) (σ : Equiv.Perm ι),
      0 ≤ δ ∧ δ ≤ x i - x j ∧ y = robinHood x i j δ ∘ σ :=
  Iff.rfl

/-- A T-transform preserves the total sum. -/
theorem IsTTransform.sum_eq [Fintype ι] {x y : ι → M} (h : IsTTransform x y) :
    ∑ k, y k = ∑ k, x k := by
  obtain ⟨i, j, δ, σ, -, -, rfl⟩ := h
  rw [← sum_robinHood x i j δ]
  exact Equiv.sum_comp σ (robinHood x i j δ)

/-- A Robin Hood transfer from a coordinate to one with no larger value gives a majorized
vector. -/
theorem majorizes_robinHood [Fintype ι] [IsOrderedAddMonoid M] {x : ι → M} {i j : ι} {δ : M}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ x i - x j) : Majorizes (robinHood x i j δ) x := by
  have hu : (x - Pi.single i δ : ι → M) j ≤ (x - Pi.single i δ : ι → M) i := by
    rcases eq_or_ne i j with rfl | hij
    · exact le_rfl
    · simpa [hij.symm] using le_sub_comm.1 hδ'
  simpa [robinHood_def] using majorizes_add_single_of_le hu hδ

/-- A T-transform of `x` is majorized by `x`. -/
theorem IsTTransform.majorizes [Fintype ι] [IsOrderedAddMonoid M] {x y : ι → M}
    (h : IsTTransform x y) : Majorizes y x := by
  obtain ⟨i, j, δ, σ, hδ, hδ', rfl⟩ := h
  exact (majorizes_comp_perm_left_iff σ).2 (majorizes_robinHood hδ hδ')

/-- A transfer of a nonnegative amount that is at least the difference `x i - x j` from the
coordinate `i` to the coordinate `j` gives a vector majorizing `x`. -/
theorem majorizes_robinHood_right [Fintype ι] [IsOrderedAddMonoid M] {x : ι → M} {i j : ι} {δ : M}
    (hδ : 0 ≤ δ) (hδ' : x i - x j ≤ δ) : Majorizes x (robinHood x i j δ) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  -- The reverse transfer is a Robin Hood transfer.
  suffices δ ≤ robinHood x i j δ j - robinHood x i j δ i by
    simpa using majorizes_robinHood hδ this
  rw [robinHood_apply_left x hij, robinHood_apply_right x hij]
  grind

/-- A transfer of a positive amount larger than the difference `x i - x j` from the coordinate `i`
to a different coordinate `j` gives a vector that is not majorized by `x`. -/
theorem not_majorizes_robinHood_left [Fintype ι] [IsOrderedAddMonoid M] {x : ι → M} {i j : ι}
    {δ : M} (hij : i ≠ j) (hδ : 0 < δ) (hδ' : x i - x j < δ) :
    ¬ Majorizes (robinHood x i j δ) x := by
  intro h
  -- Truncate at the larger of the two coordinates; only the summands at `i` and `j` differ.
  have hle := (majorizes_iff_forall_sum_min_le.1 h).2 (max (x i) (x j))
  rw [← sub_nonneg, ← sum_sub_distrib, Fintype.sum_eq_add i j hij fun k hk ↦ by
      rw [robinHood_apply_of_ne x hk.1 hk.2, sub_self],
    robinHood_apply_left x hij, robinHood_apply_right x hij] at hle
  grind

end LinearOrder

/-- Transferring one unit from a coordinate of an integer vector to a different one with no smaller
value lowers the truncated sums `∑ k, min c (x k)` by one at the levels `c` between the two
coordinates, and does not change the others. -/
private theorem sum_min_robinHood_one [Fintype ι] (x : ι → ℤ) {i j : ι} (hij : i ≠ j)
    (hle : x i ≤ x j) (c : ℤ) : ∑ k, min c (robinHood x i j 1 k) =
      ∑ k, min c (x k) - if x i ≤ c ∧ c ≤ x j then 1 else 0 := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← sum_sub_distrib,
    Fintype.sum_eq_add i j hij fun k hk ↦ by rw [robinHood_apply_of_ne x hk.1 hk.2, sub_self],
    robinHood_apply_left x hij, robinHood_apply_right x hij]
  split_ifs <;> omega

/-- **Raising an integer vector in the majorization order by one unit.** If `x ≺ y` are integer
vectors and `x` does not majorize `y`, then one unit can be transferred from some coordinate of `x`
to another one with no smaller value so that the result is still majorized by `y`. The result
strictly majorizes `x`, by `TauCeti.majorizes_robinHood_right` and
`TauCeti.not_majorizes_robinHood_left`. -/
theorem Majorizes.exists_majorizes_robinHood_one [Fintype ι] {x y : ι → ℤ} (hxy : Majorizes x y)
    (hyx : ¬ Majorizes y x) : ∃ i j, i ≠ j ∧ x i ≤ x j ∧ Majorizes (robinHood x i j 1) y := by
  -- Add a constant to both vectors, so that they have natural coordinates.
  obtain ⟨c, a, b, ha, hb⟩ : ∃ (c : ℤ) (a b : ι → ℕ),
      (∀ i, x i + c = a i) ∧ ∀ i, y i + c = b i := by
    let c : ℤ := ∑ i, (|x i| + |y i|)
    have hc (i) : |x i| + |y i| ≤ c :=
      single_le_sum (f := fun i ↦ |x i| + |y i|) (fun _ _ ↦ by positivity) (mem_univ i)
    exact ⟨c, fun i ↦ (x i + c).toNat, fun i ↦ (y i + c).toNat, by grind, by grind⟩
  have hx : (fun i ↦ x i + c) = fun i ↦ (a i : ℤ) := funext ha
  have hy : (fun i ↦ y i + c) = fun i ↦ (b i : ℤ) := funext hb
  have h := (majorizes_add_const_iff c).2 hxy
  have h' := (majorizes_add_const_iff c).not.2 hyx
  rw [hx, hy, majorizes_natCast_iff_forall_sum_min_le] at h h'
  obtain ⟨j, -, i, -, hij, hle, hlt⟩ := exists_ne_forall_sum_min_lt (s := univ) (t := univ)
    h.1.le (by simpa [h.1] using h')
  have hle' : x i ≤ x j := by grind
  refine ⟨i, j, hij.symm, hle', majorizes_iff_forall_sum_min_le.2 ⟨?_, fun k ↦ ?_⟩⟩
  · rw [sum_robinHood]
    exact hxy.sum
  · rw [sum_min_robinHood_one x hij.symm hle' k]
    split_ifs with hk
    · -- At the levels between the two coordinates the inequality for `x` and `y` is strict.
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k + c = m := Int.eq_ofNat_of_zero_le (by grind)
      have := hlt m (by grind) (by grind)
      rw [← Nat.cast_lt (α := ℤ)] at this
      push_cast at this
      simp only [← hm, ← ha, ← hb, min_add_add_right, sum_add_distrib] at this
      omega
    · simpa using (majorizes_iff_forall_sum_min_le.1 hxy).2 k

end RobinHood

/-! ### Transfer closure -/

section TransferClosure

variable [LinearOrder M] [IsOrderedAddMonoid M]

/-- The prefix-sum bookkeeping for a Robin Hood transfer of at most `y j - d j` from the first
coordinate `j` where `y` exceeds `d` to a later coordinate `k`: given that `y` agrees with `d` below
`j` and is at least `d` strictly between `j` and `k`, the prefix sums of `d` stay below those of the
transferred tuple. -/
private theorem prefixSum_le_prefixSum_robinHood {y d : Fin n → M} {j k : Fin n} {δ : M}
    (hle : ∀ k, prefixSum k d ≤ prefixSum k y) (hj : d j < y j)
    (hbelow : ∀ i, i < j → y i = d i) (hmid : ∀ i, j < i → i < k → d i ≤ y i) (hjk : j < k)
    (hδj : δ ≤ y j - d j) (l : ℕ) : prefixSum l d ≤ prefixSum l (robinHood y j k δ) := by
  rw [prefixSum_robinHood]
  by_cases hkl : (k : ℕ) < l
  · simpa [hkl, (Fin.lt_def.1 hjk).trans hkl] using hle l
  by_cases hjl : (j : ℕ) < l
  · -- Between `j` and `k`, the prefix sums of `y` exceed those of `d` by at least `y j - d j`.
    have hgap : y j - d j ≤ prefixSum l y - prefixSum l d := by
      rw [prefixSum_def, prefixSum_def, ← sum_sub_distrib]
      refine single_le_sum (f := fun i ↦ y i - d i) (fun i hi ↦ ?_) (by simpa using hjl)
      rcases lt_trichotomy i j with h | rfl | h
      · simp [hbelow i h]
      · exact sub_nonneg.2 hj.le
      · exact sub_nonneg.2 (hmid i h (Fin.lt_def.2 (by simp at hi; omega)))
    simp only [hjl, hkl, ite_true, ite_false, add_zero]
    exact le_sub_comm.1 (hδj.trans hgap)
  · simpa [hjl, hkl] using hle l

/-- If `y ≠ d` have the same total and the prefix sums of `d` are bounded by those of `y`, then
`y` exceeds `d` at the first coordinate `j` where they differ, and `k` is the first later coordinate
at which `y` falls below `d`. -/
private theorem exists_lt_and_lt_of_prefixSum_le {y d : Fin n → M}
    (hle : ∀ k, prefixSum k d ≤ prefixSum k y) (hsum : ∑ i, d i = ∑ i, y i) (hne : y ≠ d) :
    ∃ j k : Fin n, j < k ∧ d j < y j ∧ y k < d k ∧ (∀ i < j, y i = d i) ∧
      ∀ i, j < i → i < k → d i ≤ y i := by
  set D : Finset (Fin n) := {i | y i ≠ d i}
  have hDne : D.Nonempty := let ⟨i, hi⟩ := Function.ne_iff.1 hne; ⟨i, by simpa [D] using hi⟩
  set j := D.min' hDne
  have hjD : y j ≠ d j := (mem_filter.1 (D.min'_mem hDne)).2
  have hbelow : ∀ i < j, y i = d i := fun i hi ↦ by
    by_contra h
    exact not_le.2 hi (D.min'_le i (by simp [D, h]))
  have hj : d j < y j := by
    have h1 := hle (j + 1)
    rw [prefixSum_succ j.isLt, prefixSum_succ j.isLt,
      prefixSum_congr fun i hi ↦ (hbelow i (Fin.lt_def.2 hi)).symm] at h1
    exact lt_of_le_of_ne (by simpa using h1) hjD.symm
  -- Since the totals agree, `y` falls below `d` at some later coordinate; let `k` be the first.
  set P : Finset (Fin n) := {i | j < i ∧ y i < d i}
  have hP : P.Nonempty := by
    by_contra hPe
    have hge : ∀ i, d i ≤ y i := fun i ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hbelow i h).ge
      · exact hj.le
      · by_contra h'
        exact hPe ⟨i, by simp [P, h, not_le.1 h']⟩
    have : ∑ i, d i < ∑ i, y i := sum_lt_sum (fun i _ ↦ hge i) ⟨j, mem_univ _, hj⟩
    exact this.ne hsum
  have hk : j < P.min' hP ∧ y (P.min' hP) < d (P.min' hP) := (mem_filter.1 (P.min'_mem hP)).2
  refine ⟨j, P.min' hP, hk.1, hj, hk.2, hbelow, fun i hji hik ↦ ?_⟩
  by_contra h
  exact not_le.2 hik (P.min'_le i (by simp [P, hji, not_le.1 h]))

/-- The inductive step of transfer closure: if `y ≠ d`, one Robin Hood transfer from a coordinate
of `y` to one with no larger value makes it agree with `d` at more coordinates, while keeping the
prefix bounds. -/
private theorem exists_robinHood_card_lt {y d : Fin n → M} (hd : Antitone d)
    (hle : ∀ k, prefixSum k d ≤ prefixSum k y) (hsum : ∑ i, d i = ∑ i, y i) (hne : y ≠ d) :
    ∃ (j k : Fin n) (δ : M), 0 ≤ δ ∧ δ ≤ y j - y k ∧
      #{i | robinHood y j k δ i ≠ d i} < #{i | y i ≠ d i} ∧
      ∀ l, prefixSum l d ≤ prefixSum l (robinHood y j k δ) := by
  obtain ⟨j, k, hjk, hj, hk, hbelow, hmid⟩ := exists_lt_and_lt_of_prefixSum_le hle hsum hne
  -- Transfer `δ` from `j` to `k`; this makes `y` agree with `d` at `j` or at `k`.
  set δ := min (y j - d j) (d k - y k)
  have hδ : 0 < δ := lt_min (sub_pos.2 hj) (sub_pos.2 hk)
  have hδj : δ ≤ y j - d j := min_le_left _ _
  refine ⟨j, k, δ, hδ.le, ?_, card_lt_card ((ssubset_iff_of_subset fun i ↦ ?_).2 ?_),
    fun l ↦ prefixSum_le_prefixSum_robinHood hle hj hbelow hmid hjk hδj l⟩
  · -- `δ ≤ y j - d j`, while `y k < d k ≤ d j`.
    exact hδj.trans (sub_le_sub_left (hk.le.trans (hd hjk.le)) _)
  · simp only [mem_filter, mem_univ, true_and]
    intro hi
    by_cases hij : i = j
    · exact hij ▸ hj.ne'
    by_cases hik : i = k
    · exact hik ▸ hk.ne
    rwa [robinHood_apply_of_ne y hij hik] at hi
  · rcases min_choice (y j - d j) (d k - y k) with h | h
    · exact ⟨j, by simpa using hj.ne', by simp [robinHood_apply_left y hjk.ne, δ, h]⟩
    · exact ⟨k, by simpa using hk.ne, by simp [robinHood_apply_right y hjk.ne, δ, h]⟩

/-- **Transfer closure, with a count.** Let `K 0, K 1, …` be sets of tuples such that every Robin
Hood transfer from a coordinate of a member of `K m` to one with no larger value lies in
`K (m + 1)`. If `K 0` contains `y`, and `d` is an antitone tuple with the same total sum as `y`
whose prefix sums are bounded by those of `y`, then `d ∈ K m` for some `m` smaller than the number
of coordinates at which `y` and `d` differ (`m = 0` when `y = d`). In other words, `d` is reached
from `y` by `m` transfers. -/
theorem exists_mem_of_prefixSum_le_of_sum_eq {K : ℕ → Set (Fin n → M)}
    (hK : ∀ m, ∀ x ∈ K m, ∀ (i j : Fin n) (δ : M), 0 ≤ δ → δ ≤ x i - x j →
      robinHood x i j δ ∈ K (m + 1))
    {y d : Fin n → M} (hy : y ∈ K 0) (hd : Antitone d) (hle : ∀ k, prefixSum k d ≤ prefixSum k y)
    (hsum : ∑ i, d i = ∑ i, y i) : ∃ m ≤ #{i | y i ≠ d i} - 1, d ∈ K m := by
  -- Induct on the number of coordinates at which `y` differs from `d`, shifting `K`.
  induction hc : #{i | y i ≠ d i} using Nat.strong_induction_on generalizing y K with
  | _ c ih =>
  rcases eq_or_ne y d with rfl | hne
  · exact ⟨0, Nat.zero_le _, hy⟩
  obtain ⟨j, k, hjk, hj, hk, -, -⟩ := exists_lt_and_lt_of_prefixSum_le hle hsum hne
  -- Two tuples with the same total cannot differ at exactly one coordinate.
  have htwo : 1 < #{i | y i ≠ d i} :=
    one_lt_card.2 ⟨j, by simpa using hj.ne', k, by simpa using hk.ne, hjk.ne⟩
  obtain ⟨j, k, δ, hδ, hδ', hcard, hle'⟩ := exists_robinHood_card_lt hd hle hsum hne
  obtain ⟨m, hm, hdm⟩ := ih _ (hc ▸ hcard) (K := fun m ↦ K (m + 1)) (fun m ↦ hK (m + 1))
    (hK 0 y hy j k δ hδ hδ') hle' (by simp [hsum]) rfl
  exact ⟨m + 1, by omega, hdm⟩

/-- **Transfer closure.** Let `K` be a set of tuples that is closed under every Robin Hood
transfer from a coordinate to one with no larger value. If `K` contains `y`, then it contains
every antitone tuple `d` with the same total sum as `y` whose prefix sums are bounded by those
of `y`. No order condition on `y` is needed.

When `y` is antitone too, the hypotheses on `d` say that `d` is majorized by `y`. -/
theorem mem_of_prefixSum_le_of_sum_eq {K : Set (Fin n → M)}
    (hK : ∀ x ∈ K, ∀ (i j : Fin n) (δ : M), 0 ≤ δ → δ ≤ x i - x j → robinHood x i j δ ∈ K)
    {y d : Fin n → M} (hy : y ∈ K) (hd : Antitone d) (hle : ∀ k, prefixSum k d ≤ prefixSum k y)
    (hsum : ∑ i, d i = ∑ i, y i) : d ∈ K :=
  let ⟨_, _, hdK⟩ :=
    exists_mem_of_prefixSum_le_of_sum_eq (K := fun _ ↦ K) (fun _ ↦ hK) hy hd hle hsum
  hdK

/-- **Majorization by counted transfers.** Let `x ≺ y` be similarly ordered vectors on a finite
index type, and let `K 0, K 1, …` be sets of vectors such that every Robin Hood transfer from a
coordinate of a member of `K m` to one with no larger value lies in `K (m + 1)`. If `y ∈ K 0`, then
`x ∈ K m` for some `m` smaller than the number of coordinates at which `x` and `y` differ (`m = 0`
when `x = y`). -/
theorem Majorizes.exists_mem_of_monovary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ → Set (ι → M)}
    (hK : ∀ m, ∀ z ∈ K m, ∀ (i j : ι) (δ : M), 0 ≤ δ → δ ≤ z i - z j →
      robinHood z i j δ ∈ K (m + 1))
    {x y : ι → M} (h : Majorizes x y) (hxy : Monovary x y) (hy : y ∈ K 0) :
    ∃ m ≤ #{i | x i ≠ y i} - 1, x ∈ K m := by
  -- Enumerate `ι` so that `x` and `y` are both decreasing.
  obtain ⟨e, hx', hy'⟩ : ∃ e : Fin (Fintype.card ι) ≃ ι, Antitone (x ∘ e) ∧ Antitone (y ∘ e) := by
    obtain ⟨_, hx', hy'⟩ := hxy.exists_antitone
    have e := Fintype.orderIsoFinOfCardEq ι rfl
    exact ⟨e.toEquiv, hx'.comp_monotone e.monotone, hy'.comp_monotone e.monotone⟩
  obtain ⟨hle, hsum⟩ :=
    (majorizes_iff_prefixSum_of_antitone hx' hy').1 ((majorizes_comp_equiv_iff e).2 h)
  obtain ⟨m, hm, hxm⟩ := exists_mem_of_prefixSum_le_of_sum_eq
    (K := fun m ↦ {z | z ∘ e.symm ∈ K m}) (y := y ∘ e) (d := x ∘ e)
    (fun m z hz i j δ hδ hδ' ↦ by
      simpa [robinHood_comp_equiv] using hK m _ hz (e i) (e j) δ hδ (by simpa using hδ'))
    (by simpa [comp_assoc] using hy) hx' hle hsum
  refine ⟨m, hm.trans_eq ?_, by simpa [comp_assoc] using hxm⟩
  congr 1
  exact card_equiv e (by simp [ne_comm])

/-- A set of tuples that is closed under Robin Hood transfers from a coordinate to one with
no larger value is closed under permutations of the coordinates, since swapping two coordinates
is the transfer of their whole difference. -/
theorem comp_perm_mem_of_forall_robinHood_mem {ι : Type*} [Finite ι] [DecidableEq ι]
    {K : Set (ι → M)}
    (hK : ∀ x ∈ K, ∀ (i j : ι) (δ : M), 0 ≤ δ → δ ≤ x i - x j → robinHood x i j δ ∈ K)
    (σ : Equiv.Perm ι) {x : ι → M} (hx : x ∈ K) : x ∘ σ ∈ K := by
  have hswap (z : ι → M) (hz : z ∈ K) (i j : ι) : z ∘ Equiv.swap i j ∈ K := by
    rcases le_total (z j) (z i) with h | h
    · rw [← robinHood_sub_eq_comp_swap]
      exact hK z hz i j _ (sub_nonneg.2 h) le_rfl
    · rw [Equiv.swap_comm, ← robinHood_sub_eq_comp_swap]
      exact hK z hz j i _ (sub_nonneg.2 h) le_rfl
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => simpa using hx
  | swap_mul f a b _ ih =>
    rw [Equiv.Perm.coe_mul, ← comp_assoc]
    exact ih (hswap x hx a b)

/-- **Majorization through Robin Hood transfers** (Hardy–Littlewood–Pólya, Muirhead). Let `K`
be a set of tuples on a finite index type that is closed under every Robin Hood transfer from
a coordinate to one with no larger value. If `K` contains `y`, then it contains every `x` that is
majorized by `y`. -/
theorem Majorizes.mem_of_forall_robinHood_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (ι → M)}
    (hK : ∀ x ∈ K, ∀ (i j : ι) (δ : M), 0 ≤ δ → δ ≤ x i - x j → robinHood x i j δ ∈ K)
    {x y : ι → M} (hxy : Majorizes x y) (hy : y ∈ K) : x ∈ K := by
  obtain ⟨s, hs⟩ := Fintype.exists_equiv_fin_antitone_comp_symm x
  obtain ⟨t, ht⟩ := Fintype.exists_equiv_fin_antitone_comp_symm y
  have hmv : Monovary x (y ∘ s.trans t.symm) := by
    simpa [Function.comp_def] using (hs.monovary ht).comp_right s
  obtain ⟨_, _, hx⟩ := ((majorizes_comp_perm_right_iff _).2 hxy).exists_mem_of_monovary
    (K := fun _ ↦ K) (fun _ ↦ hK) hmv (comp_perm_mem_of_forall_robinHood_mem hK _ hy)
  exact hx

/-! ### Vectors majorized by a sum -/

/-- An admissible transfer on `x + y` splits into admissible transfers on `x` and on `y`. -/
private theorem exists_robinHood_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ι → M}
    {i j : ι} {δ : M} (hδ : 0 ≤ δ) (hδ' : δ ≤ (x + y) i - (x + y) j) :
    ∃ x' y', robinHood (x + y) i j δ = x' + y' ∧ Majorizes x' x ∧ Majorizes y' y := by
  have hsplit : δ ≤ (x i - x j) + (y i - y j) := by simpa [add_sub_add_comm] using hδ'
  rcases le_total δ (x i - x j) with hδx | hδx
  · -- The whole transfer fits into `x`.
    exact ⟨_, y, by simpa using robinHood_add_add x y i j δ 0,
      majorizes_robinHood hδ hδx, .refl y⟩
  rcases le_total 0 (x i - x j) with hx0 | hx0
  · -- Swap the two coordinates of `x` and transfer the rest in `y`.
    refine ⟨_, _, ?_, majorizes_robinHood hx0 le_rfl,
      majorizes_robinHood (sub_nonneg.2 hδx) (sub_le_iff_le_add'.2 hsplit)⟩
    simpa using robinHood_add_add x y i j (x i - x j) (δ - (x i - x j))
  · -- The transfer goes the wrong way for `x`, so it fits into `y`.
    exact ⟨x, _, by simpa using robinHood_add_add x y i j 0 δ, .refl x,
      majorizes_robinHood hδ (hsplit.trans (add_le_of_nonpos_left hx0))⟩

/-- **Decomposition of a vector majorized by a sum.** If `c` is majorized by `a + b`, then
`c = x + y` with `x` majorized by `a` and `y` majorized by `b`. -/
theorem Majorizes.exists_eq_add {ι : Type*} [Fintype ι] {a b c : ι → M}
    (h : Majorizes c (a + b)) : ∃ x y, c = x + y ∧ Majorizes x a ∧ Majorizes y b := by
  classical
  refine h.mem_of_forall_robinHood_mem
    (K := {d | ∃ x y, d = x + y ∧ Majorizes x a ∧ Majorizes y b}) ?_ ⟨a, b, rfl, .refl _, .refl _⟩
  rintro _ ⟨x, y, rfl, hx, hy⟩ i j δ hδ hδ'
  obtain ⟨x', y', he, hx', hy'⟩ := exists_robinHood_add_eq hδ hδ'
  exact ⟨x', y', he, hx'.trans hx, hy'.trans hy⟩

/-- If `c` is majorized by a finite sum `∑ k ∈ s, a k`, then `c = ∑ k ∈ s, x k` with each `x k`
majorized by `a k`. -/
theorem Majorizes.exists_eq_sum {ι κ : Type*} [Fintype ι] {s : Finset κ} {a : κ → ι → M}
    {c : ι → M} (h : Majorizes c (∑ k ∈ s, a k)) :
    ∃ x : κ → ι → M, c = ∑ k ∈ s, x k ∧ ∀ k ∈ s, Majorizes (x k) (a k) := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => exact ⟨0, by simpa using h, by simp⟩
  | insert k s hk ih =>
    rw [sum_insert hk] at h
    obtain ⟨y, z, rfl, hy, hz⟩ := h.exists_eq_add
    obtain ⟨x, rfl, hx⟩ := ih hz
    have hne (l) (hl : l ∈ s) : update x k y l = x l :=
      update_of_ne (ne_of_mem_of_not_mem hl hk) ..
    refine ⟨update x k y, ?_, forall_mem_insert .. |>.2 ⟨by simpa using hy, fun l hl ↦ ?_⟩⟩
    · rw [sum_insert hk, update_self, sum_congr rfl hne]
    · rw [hne l hl]
      exact hx l hl

end TransferClosure

end TauCeti
