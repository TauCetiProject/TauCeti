/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import TauCeti.Algebra.Order.BigOperators.Majorization

import Mathlib.Algebra.Order.Pi
import Mathlib.GroupTheory.Perm.Sign

/-!
# Weak majorization and transfer descent

For real tuples `x y : Fin n → ℝ`, the prefix sum `prefixSum k x` is the sum of the first `k`
coordinates of `x`. For antitone nonnegative tuples, `x` is *weakly majorized* by `y`
(often written `x ≺w y`) when every prefix sum of `x` is at most the corresponding prefix sum
of `y`. The bound `prefixSum_le_of_sum_max_sub_le` compares prefixes using sums above
nonnegative thresholds.

A set of real tuples is *symmetric convex* when it is convex, invariant under permutations of
the coordinates, and invariant under changing the sign of one coordinate. Such a set is solid
(it contains every tuple dominated coordinatewise in absolute value by one of its members) and
closed under Robin Hood transfers, which move mass from a larger coordinate to a smaller one.
The main theorem is the *transfer descent*: a symmetric convex set containing `y` contains every
antitone nonnegative `z` whose prefix sums are bounded by those of `y`. No ordering or sign
condition is needed on `y`; in particular, it applies to every pair `z ≺w y`.

Without sign invariance, transfers alone reach every antitone tuple `d` with the total sum of `y`
and prefix sums bounded by those of `y` (the *transfer closure*): for antitone `y` this is the
statement that every tuple majorized by `y` arises from `y` by finitely many Robin Hood transfers.
It applies to sets that are not known to be convex, such as the diagonals of a symmetric operator
in all orthonormal bases. Applied to the sublevel sets of `d ↦ ∑ ψ (d i)` for a convex `ψ`, it
gives the *convex transfer* (Karamata's inequality), and, after appending one coordinate to
equalize the totals, its form for monotone convex `ψ` under prefix-sum bounds alone; here the
tuples may take negative values.

Applied to the sublevel sets of a symmetric gauge (a seminorm invariant under permutations and
sign changes of the coordinates), the descent shows that symmetric gauges are monotone for weak
majorization. This is the convex engine behind Ky Fan dominance: once singular values are
compared by their Ky Fan sums, every symmetric gauge of them is compared at once.

## Main definitions

* `TauCeti.IsWeaklyMajorizedBy x y`: weak majorization of antitone nonnegative tuples.
* `TauCeti.robinHood x i j δ`: the transfer of `δ` from coordinate `i` to coordinate `j`.
* `TauCeti.IsTTransform x y`: `y` is a Robin Hood transfer of `x` followed by a permutation of
  the coordinates.
* `TauCeti.IsSymmetricConvex K`: `K` is convex, permutation invariant, and sign invariant.
* `Seminorm.IsSymmetricGauge p`: the seminorm `p` is a symmetric gauge; the sup norm is one,
  `Seminorm.isSymmetricGauge_normSeminorm`, and so is every `ℓᵖ` norm with `1 ≤ p`,
  `Seminorm.isSymmetricGauge_piLp`.

## Main results

* `TauCeti.mem_of_prefixSum_le_of_sum_eq`: transfer closure.
* `TauCeti.Majorizes.mem_of_forall_robinHood_mem`: a set closed under Robin Hood transfers
  contains everything majorized by its members.
* `TauCeti.sum_comp_le_of_prefixSum_le_of_sum_eq`: convex transfer (Karamata's inequality for an
  antitone tuple whose prefix sums are bounded by those of a tuple with the same total).
* `TauCeti.sum_comp_le_of_prefixSum_le`, `TauCeti.prefixSum_comp_le_of_prefixSum_le`: monotone
  convex transfer, the same with bounded total and a monotone convex function, for sums and for
  prefix sums. The tuples may have negative coordinates.
* `Convex.robinHood_mem`: a convex set containing a tuple and its swap contains the Robin Hood
  transfers between the swapped coordinates.
* `TauCeti.IsSymmetricConvex.isSolid`: symmetric convex sets are solid.
* `TauCeti.IsSymmetricConvex.robinHood_mem`: symmetric convex sets are closed under Robin Hood
  transfers.
* `TauCeti.IsSymmetricConvex.mem_of_prefixSum_le`: transfer descent.
* `Seminorm.IsSymmetricGauge.apply_le_of_prefixSum_le`, `TauCeti.IsWeaklyMajorizedBy.apply_le`:
  symmetric gauges are monotone for weak majorization.
* `Seminorm.IsSymmetricGauge.apply_le_of_abs_le`: symmetric gauges are monotone in the absolute
  values of the coordinates.
* `Seminorm.IsSymmetricGauge.ext_of_antitone`: symmetric gauges are determined by their values
  on nonincreasing nonnegative tuples.
* `TauCeti.IsWeaklyMajorizedBy.weaklyMajorizes`: `IsWeaklyMajorizedBy` implies the weak
  majorization `TauCeti.WeaklyMajorizes` by largest subset sums;
  `TauCeti.weaklyMajorizes_iff_isWeaklyMajorizedBy`: on antitone nonnegative tuples, the two
  agree.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), §II.1
  and §IV.1.
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), §1.A and §2.B.
* G. H. Hardy, J. E. Littlewood, G. Pólya, *Some simple inequalities satisfied by convex
  functions*, Messenger Math. **58** (1929), 145–152, for the reduction of majorization to
  transfers.
-/

public section

open Finset Function

namespace TauCeti

variable {n : ℕ}

/-- Bounds on the sums above every nonnegative threshold bound the prefix sums of a tuple by
those of an antitone nonnegative tuple. -/
theorem prefixSum_le_of_sum_max_sub_le {A : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] {x y : Fin n → A} (hy : Antitone y) (hy₀ : 0 ≤ y)
    (h : ∀ t : A, 0 ≤ t → ∑ i, max (x i - t) 0 ≤ ∑ i, max (y i - t) 0) (k : ℕ) :
    prefixSum k x ≤ prefixSum k y := by
  obtain ⟨t, ht, hhead, htail⟩ :
      ∃ t : A, 0 ≤ t ∧ (∀ i : Fin n, i.val < k → t ≤ y i) ∧
        (∀ i : Fin n, k ≤ i.val → y i ≤ t) := by
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      exact ⟨y j, hy₀ j, fun _ hi ↦ hy (Fin.le_def.mpr hi.le),
        fun _ hi ↦ hy (Fin.le_def.mpr hi)⟩
    · exact ⟨0, le_rfl, fun i _ ↦ hy₀ i, fun i hi ↦ (hk (hi.trans_lt i.isLt)).elim⟩
  have hprefix : prefixSum k (fun i ↦ max (x i - t) 0) ≤
      prefixSum k (fun i ↦ max (y i - t) 0) :=
    prefixSum_le_of_sum_le (h t ht) fun i hi ↦ by
      rw [max_eq_right (sub_nonpos.mpr (htail i hi))]
      exact le_max_right _ _
  have hx : prefixSum k (x - (fun _ ↦ t)) ≤ prefixSum k (fun i ↦ max (x i - t) 0) :=
    prefixSum_mono k fun i ↦ le_max_left (x i - t) 0
  have heq : prefixSum k (fun i ↦ max (y i - t) 0) = prefixSum k (y - (fun _ ↦ t)) :=
    prefixSum_congr fun i hi ↦ max_eq_left (sub_nonneg.mpr (hhead i hi))
  simpa only [prefixSum_sub, sub_le_sub_iff_right] using hx.trans (hprefix.trans_eq heq)

/-! ### Weak majorization -/

/-- The antitone nonnegative tuple `x` is *weakly majorized* by the antitone nonnegative tuple
`y` (often written `x ≺w y`) when `prefixSum k x ≤ prefixSum k y` for every `k`. -/
structure IsWeaklyMajorizedBy (x y : Fin n → ℝ) : Prop where
  antitone_left : Antitone x
  antitone_right : Antitone y
  nonneg_left : 0 ≤ x
  nonneg_right : 0 ≤ y
  prefixSum_le : ∀ k, prefixSum k x ≤ prefixSum k y

namespace IsWeaklyMajorizedBy

variable {x y z x₁ x₂ y₁ y₂ : Fin n → ℝ}

/-- Every antitone nonnegative tuple weakly majorizes itself. -/
theorem refl (hx : Antitone x) (hx0 : 0 ≤ x) : IsWeaklyMajorizedBy x x :=
  ⟨hx, hx, hx0, hx0, fun _ ↦ le_rfl⟩

/-- Weak majorization is transitive. -/
@[trans]
theorem trans (hxy : IsWeaklyMajorizedBy x y) (hyz : IsWeaklyMajorizedBy y z) :
    IsWeaklyMajorizedBy x z :=
  ⟨hxy.antitone_left, hyz.antitone_right, hxy.nonneg_left, hyz.nonneg_right,
    fun k ↦ (hxy.prefixSum_le k).trans (hyz.prefixSum_le k)⟩

/-- Weak majorization is preserved by adding two weakly majorized pairs. -/
theorem add (h₁ : IsWeaklyMajorizedBy x₁ y₁) (h₂ : IsWeaklyMajorizedBy x₂ y₂) :
    IsWeaklyMajorizedBy (x₁ + x₂) (y₁ + y₂) :=
  ⟨h₁.antitone_left.add h₂.antitone_left, h₁.antitone_right.add h₂.antitone_right,
    fun i ↦ add_nonneg (h₁.nonneg_left i) (h₂.nonneg_left i),
    fun i ↦ add_nonneg (h₁.nonneg_right i) (h₂.nonneg_right i),
    fun k ↦ by simpa using add_le_add (h₁.prefixSum_le k) (h₂.prefixSum_le k)⟩

/-- Weak majorization is preserved by scaling both tuples by a nonnegative real. -/
theorem smul (h : IsWeaklyMajorizedBy x y) {c : ℝ} (hc : 0 ≤ c) :
    IsWeaklyMajorizedBy (c • x) (c • y) :=
  ⟨h.antitone_left.const_smul hc, h.antitone_right.const_smul hc,
    fun i ↦ mul_nonneg hc (h.nonneg_left i), fun i ↦ mul_nonneg hc (h.nonneg_right i),
    fun k ↦ by simpa using mul_le_mul_of_nonneg_left (h.prefixSum_le k) hc⟩

/-- Appending the same number of zeros to two tuples preserves weak majorization. -/
theorem append_zero (h : IsWeaklyMajorizedBy x y) (m : ℕ) :
    IsWeaklyMajorizedBy (Fin.append x (0 : Fin m → ℝ)) (Fin.append y (0 : Fin m → ℝ)) := by
  -- Padding an antitone nonnegative tuple with zeros keeps it antitone and nonnegative.
  have hpad : ∀ v : Fin n → ℝ, Antitone v → 0 ≤ v →
      Antitone (Fin.append v (0 : Fin m → ℝ)) ∧ 0 ≤ Fin.append v (0 : Fin m → ℝ) := by
    intro v hv hv0
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.le_def, Fin.val_castAdd] at hij
          simpa using hv (Fin.le_def.2 hij)
        | right j => simpa using hv0 i
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij
          omega
        | right j => simp
    · induction i using Fin.addCases with
      | left i => simpa using hv0 i
      | right i => simp
  obtain ⟨hx, hx0⟩ := hpad x h.antitone_left h.nonneg_left
  obtain ⟨hy, hy0⟩ := hpad y h.antitone_right h.nonneg_right
  exact ⟨hx, hy, hx0, hy0, fun k ↦ by simpa using h.prefixSum_le k⟩

end IsWeaklyMajorizedBy

/-! ### Robin Hood transfers -/

section RobinHood

variable {ι : Type*} [DecidableEq ι]

/-- The *Robin Hood transfer* of `δ` from coordinate `i` to coordinate `j` of `x`: the tuple
obtained by subtracting `δ` from `x i` and adding it to `x j`. It is an elementary step of
majorization when `0 ≤ δ ≤ x i - x j`, that is, when mass moves from a larger coordinate to a
smaller one so that both new values lie between `x j` and `x i`; the two coordinates may swap
order. -/
def robinHood (x : ι → ℝ) (i j : ι) (δ : ℝ) : ι → ℝ :=
  x - Pi.single (M := fun _ ↦ ℝ) i δ + Pi.single (M := fun _ ↦ ℝ) j δ

@[simp]
theorem robinHood_self (x : ι → ℝ) (i : ι) (δ : ℝ) : robinHood x i i δ = x := by
  simp [robinHood]

@[simp]
theorem robinHood_zero (x : ι → ℝ) (i j : ι) : robinHood x i j 0 = x := by
  simp [robinHood]

@[simp]
theorem robinHood_apply_left (x : ι → ℝ) {i j : ι} (hij : i ≠ j) (δ : ℝ) :
    robinHood x i j δ i = x i - δ := by
  simp [robinHood, hij]

@[simp]
theorem robinHood_apply_right (x : ι → ℝ) {i j : ι} (hij : i ≠ j) (δ : ℝ) :
    robinHood x i j δ j = x j + δ := by
  simp [robinHood, hij.symm]

@[simp]
theorem robinHood_apply_of_ne (x : ι → ℝ) {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (δ : ℝ) :
    robinHood x i j δ k = x k := by
  simp [robinHood, hi, hj]

/-- A Robin Hood transfer preserves the total sum. -/
@[simp]
theorem sum_robinHood [Fintype ι] (x : ι → ℝ) (i j : ι) (δ : ℝ) :
    ∑ k, robinHood x i j δ k = ∑ k, x k := by
  simp [robinHood, sum_add_distrib, sum_sub_distrib]

/-- Prefix sums of a Robin Hood transfer: the transferred amount leaves the prefix sum when the
source coordinate lies below the cut, and enters it when the target coordinate does. -/
@[simp]
theorem prefixSum_robinHood (k : ℕ) (x : Fin n → ℝ) (i j : Fin n) (δ : ℝ) :
    prefixSum k (robinHood x i j δ) =
      prefixSum k x - (if (i : ℕ) < k then δ else 0) + (if (j : ℕ) < k then δ else 0) := by
  simp [robinHood, prefixSum_def, sum_add_distrib, sum_sub_distrib, sum_pi_single']

/-- **Convex sets are closed under Robin Hood transfers.** If a convex set contains `x` and the
tuple obtained from `x` by swapping the coordinates `i` and `j`, then it contains every Robin Hood
transfer of `δ` from `i` to `j` with `0 ≤ δ ≤ x i - x j`. -/
theorem _root_.Convex.robinHood_mem {K : Set (ι → ℝ)} (hK : Convex ℝ K) {x : ι → ℝ} {i j : ι}
    {δ : ℝ} (hx : x ∈ K) (hswap : x ∘ Equiv.swap i j ∈ K) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ x i - x j) : robinHood x i j δ ∈ K := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using hx
  rcases (sub_nonneg.1 (hδ.trans hδ')).eq_or_lt with heq | hlt
  · obtain rfl : δ = 0 := le_antisymm (by linarith) hδ
    simpa [robinHood] using hx
  -- `robinHood x i j δ` is a convex combination of `x` and of `x` with `x i` and `x j` swapped.
  have hpos : 0 < x i - x j := sub_pos.2 hlt
  have hmem := hK hx hswap
    (a := 1 - δ / (x i - x j)) (b := δ / (x i - x j))
    (by rw [sub_nonneg]; exact div_le_one_of_le₀ hδ' hpos.le) (div_nonneg hδ hpos.le)
    (by ring)
  convert hmem using 1
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, comp_apply]
  rcases eq_or_ne k i with rfl | hki
  · rw [robinHood_apply_left x hij, Equiv.swap_apply_left]
    field_simp
    ring
  rcases eq_or_ne k j with rfl | hkj
  · rw [robinHood_apply_right x hij, Equiv.swap_apply_right]
    field_simp
    ring
  · rw [robinHood_apply_of_ne x hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
    ring

/-- `y` is a *T-transform* of `x`: it is obtained from `x` by one Robin Hood transfer from a
coordinate to a coordinate with no larger value, followed by a permutation of the
coordinates. -/
def IsTTransform (x y : ι → ℝ) : Prop :=
  ∃ (i j : ι) (δ : ℝ) (σ : Equiv.Perm ι),
    0 ≤ δ ∧ δ ≤ x i - x j ∧ y = robinHood x i j δ ∘ σ

/-- A T-transform preserves the total sum. -/
theorem IsTTransform.sum_eq [Fintype ι] {x y : ι → ℝ} (h : IsTTransform x y) :
    ∑ k, y k = ∑ k, x k := by
  obtain ⟨i, j, δ, σ, -, -, rfl⟩ := h
  rw [← sum_robinHood x i j δ]
  exact Equiv.sum_comp σ (robinHood x i j δ)

/-- A Robin Hood transfer moves along the line through `x` in the direction
`Pi.single j 1 - Pi.single i 1`. -/
theorem robinHood_eq_add_smul (x : ι → ℝ) (i j : ι) (δ : ℝ) :
    robinHood x i j δ = x + δ • (Pi.single j 1 - Pi.single i 1) := by
  ext k
  simp only [robinHood, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The transfer of `δ` from `i` to `j` is the transfer of `x i - x j - δ` followed by swapping
the two coordinates. -/
theorem robinHood_eq_robinHood_sub_comp_swap (x : ι → ℝ) (i j : ι) (δ : ℝ) :
    robinHood x i j δ = robinHood x i j (x i - x j - δ) ∘ Equiv.swap i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  ext k
  rcases eq_or_ne k i with rfl | hki
  · simp only [comp_apply, Equiv.swap_apply_left, robinHood_apply_left x hij,
      robinHood_apply_right x hij]
    ring
  rcases eq_or_ne k j with rfl | hkj
  · simp only [comp_apply, Equiv.swap_apply_right, robinHood_apply_right x hij,
      robinHood_apply_left x hij]
    ring
  · simp [robinHood_apply_of_ne x hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- The transfer of the whole difference `x i - x j` from `i` to `j` swaps the two
coordinates. -/
theorem robinHood_sub_eq_comp_swap (x : ι → ℝ) (i j : ι) :
    robinHood x i j (x i - x j) = x ∘ Equiv.swap i j := by
  rw [robinHood_eq_robinHood_sub_comp_swap, sub_self, robinHood_zero]

/-- For an order-connected `I ⊆ ℝ`, a Robin Hood transfer from a coordinate to one with no larger
value keeps a tuple with coordinates in `I` inside `Iⁿ`: the two new values lie between the two
old ones. -/
theorem robinHood_mem_pi {I : Set ℝ} (hI : I.OrdConnected) {x : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun _ ↦ I) {i j : ι} {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ x i - x j) :
    robinHood x i j δ ∈ Set.univ.pi fun _ ↦ I := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using hx
  rw [Set.mem_univ_pi] at hx ⊢
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (x j) (x i)) : t ∈ I := hI.out (hx j) (hx i) ht
  intro k
  rcases eq_or_ne k i with rfl | hki
  · rw [robinHood_apply_left x hij]
    exact hmem _ ⟨by linarith, by linarith⟩
  rcases eq_or_ne k j with rfl | hkj
  · rw [robinHood_apply_right x hij]
    exact hmem _ ⟨by linarith, by linarith⟩
  · rw [robinHood_apply_of_ne x hki hkj]
    exact hx k

end RobinHood

/-! ### Transfer closure -/

/-- The prefix-sum bookkeeping for a Robin Hood transfer of at most `y j - d j` from the first
coordinate `j` where `y` exceeds `d` to a later coordinate `k`: given that `y` agrees with `d` below
`j` and is at least `d` strictly between `j` and `k`, the prefix sums of `d` stay below those of the
transferred tuple. -/
private theorem prefixSum_le_prefixSum_robinHood {y d : Fin n → ℝ} {j k : Fin n} {δ : ℝ}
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
    linarith
  · simpa [hjl, hkl] using hle l

/-- The inductive step of transfer closure: if `y ≠ d`, one Robin Hood transfer from a coordinate
of `y` to one with no larger value makes it agree with `d` at more coordinates, while keeping the
prefix bounds. -/
private theorem exists_robinHood_card_lt {y d : Fin n → ℝ} (hd : Antitone d)
    (hle : ∀ k, prefixSum k d ≤ prefixSum k y) (hsum : ∑ i, d i = ∑ i, y i) (hne : y ≠ d) :
    ∃ (j k : Fin n) (δ : ℝ), 0 ≤ δ ∧ δ ≤ y j - y k ∧
      #{i | robinHood y j k δ i ≠ d i} < #{i | y i ≠ d i} ∧
      ∀ l, prefixSum l d ≤ prefixSum l (robinHood y j k δ) := by
  set D : Finset (Fin n) := {i | y i ≠ d i}
  have hDne : D.Nonempty := let ⟨i, hi⟩ := Function.ne_iff.1 hne; ⟨i, by simpa [D] using hi⟩
  -- `y` exceeds `d` at the first coordinate `j` where they differ.
  set j := D.min' hDne
  have hjD : y j ≠ d j := (mem_filter.1 (D.min'_mem hDne)).2
  have hbelow : ∀ i, i < j → y i = d i := fun i hi ↦ by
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
    linarith
  set k := P.min' hP
  have hk : j < k ∧ y k < d k := (mem_filter.1 (P.min'_mem hP)).2
  have hmid : ∀ i, j < i → i < k → d i ≤ y i := fun i hji hik ↦ by
    by_contra h
    exact not_le.2 hik (P.min'_le i (by simp [P, hji, not_le.1 h]))
  have hjk : j ≠ k := hk.1.ne
  -- Transfer `δ` from `j` to `k`; this makes `y` agree with `d` at `j` or at `k`.
  set δ := min (y j - d j) (d k - y k)
  have hδ : 0 < δ := lt_min (sub_pos.2 hj) (sub_pos.2 hk.2)
  have hδj : δ ≤ y j - d j := min_le_left _ _
  refine ⟨j, k, δ, hδ.le, by linarith [hd hk.1.le, min_le_right (y j - d j) (d k - y k)],
    card_lt_card ((ssubset_iff_of_subset fun i ↦ ?_).2 ?_),
    fun l ↦ prefixSum_le_prefixSum_robinHood hle hj hbelow hmid hk.1 hδj l⟩
  · simp only [mem_filter, mem_univ, true_and, D]
    intro hi
    by_cases hij : i = j
    · exact hij ▸ hjD
    by_cases hik : i = k
    · exact hik ▸ hk.2.ne
    rwa [robinHood_apply_of_ne y hij hik] at hi
  · rcases min_choice (y j - d j) (d k - y k) with h | h
    · refine ⟨j, D.min'_mem hDne, ?_⟩
      simp [robinHood_apply_left y hjk, δ, h]
    · refine ⟨k, by simpa [D] using hk.2.ne, ?_⟩
      simp only [mem_filter, mem_univ, true_and, not_not, robinHood_apply_right y hjk, δ, h]
      ring

/-- **Transfer closure.** Let `K` be a set of real tuples that is closed under every Robin Hood
transfer from a coordinate to one with no larger value. If `K` contains `y`, then it contains
every antitone tuple `d` with the same total sum as `y` whose prefix sums are bounded by those
of `y`. No order condition on `y` is needed.

When `y` is antitone too, the hypotheses on `d` say that `d` is majorized by `y`. -/
theorem mem_of_prefixSum_le_of_sum_eq {K : Set (Fin n → ℝ)}
    (hK : ∀ x ∈ K, ∀ (i j : Fin n) (δ : ℝ), 0 ≤ δ → δ ≤ x i - x j → robinHood x i j δ ∈ K)
    {y d : Fin n → ℝ} (hy : y ∈ K) (hd : Antitone d) (hle : ∀ k, prefixSum k d ≤ prefixSum k y)
    (hsum : ∑ i, d i = ∑ i, y i) : d ∈ K := by
  -- Induct on the number of coordinates at which `y` differs from `d`.
  induction hm : #{i | y i ≠ d i} using Nat.strong_induction_on generalizing y with
  | _ m ih =>
  rcases eq_or_ne y d with rfl | hne
  · exact hy
  obtain ⟨j, k, δ, hδ, hδ', hcard, hle'⟩ := exists_robinHood_card_lt hd hle hsum hne
  exact ih _ (hm ▸ hcard) (hK y hy j k δ hδ hδ') hle' (by simp [hsum]) rfl

/-- A set of real tuples that is closed under Robin Hood transfers from a coordinate to one with
no larger value is closed under permutations of the coordinates, since swapping two coordinates
is the transfer of their whole difference. -/
theorem comp_perm_mem_of_forall_robinHood_mem {ι : Type*} [Finite ι] [DecidableEq ι]
    {K : Set (ι → ℝ)}
    (hK : ∀ x ∈ K, ∀ (i j : ι) (δ : ℝ), 0 ≤ δ → δ ≤ x i - x j → robinHood x i j δ ∈ K)
    (σ : Equiv.Perm ι) {x : ι → ℝ} (hx : x ∈ K) : x ∘ σ ∈ K := by
  have hswap (z : ι → ℝ) (hz : z ∈ K) (i j : ι) : z ∘ Equiv.swap i j ∈ K := by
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
be a set of real tuples on a finite index type that is closed under every Robin Hood transfer from
a coordinate to one with no larger value. If `K` contains `y`, then it contains every `x` that is
majorized by `y`. -/
theorem Majorizes.mem_of_forall_robinHood_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)}
    (hK : ∀ x ∈ K, ∀ (i j : ι) (δ : ℝ), 0 ≤ δ → δ ≤ x i - x j → robinHood x i j δ ∈ K)
    {x y : ι → ℝ} (hxy : Majorizes x y) (hy : y ∈ K) : x ∈ K := by
  -- Relabel the coordinates by `Fin n` and sort both tuples decreasingly.
  set e := (Fintype.equivFin ι).symm
  set K' : Set (Fin (Fintype.card ι) → ℝ) := {u | u ∘ e.symm ∈ K}
  have hK' : ∀ u ∈ K', ∀ (i j : Fin (Fintype.card ι)) (δ : ℝ), 0 ≤ δ → δ ≤ u i - u j →
      robinHood u i j δ ∈ K' := fun u hu i j δ h₁ h₂ ↦ by
    simp only [K', Set.mem_ofPred_eq]
    convert hK _ hu (e i) (e j) δ h₁ (by simpa using h₂) using 2
    ext k
    simp [robinHood, Pi.single_apply, Equiv.symm_apply_eq]
  set σ := Tuple.sortDesc (x ∘ e)
  set τ := Tuple.sortDesc (y ∘ e)
  obtain ⟨hle, hsum⟩ := (majorizes_iff_prefixSum (x ∘ e) (y ∘ e)).1
    ((majorizes_comp_equiv_iff e).2 hxy)
  have hy' : (y ∘ e) ∘ τ ∈ K' := by
    simp only [K', Set.mem_ofPred_eq]
    convert comp_perm_mem_of_forall_robinHood_mem hK (e.symm.trans (τ.trans e)) hy using 2
    ext k
    simp
  have hx' := mem_of_prefixSum_le_of_sum_eq hK' hy' (Tuple.antitone_sortDesc _) hle
    ((Equiv.sum_comp σ (x ∘ e)).trans (hsum.trans (Equiv.sum_comp τ (y ∘ e)).symm))
  convert comp_perm_mem_of_forall_robinHood_mem hK (e.symm.trans (σ.symm.trans e)) hx' using 1
  ext k
  simp [σ]

/-! ### Convex transfer -/

/-- **Convex transfer** for majorization (Karamata's inequality in prefix-sum form). Let `a` be
an antitone real tuple with the same total sum as `b` whose prefix sums are bounded by those of
`b`, and let `ψ` be convex on a set `s` containing the coordinates of `b`. Then the sum of the
`ψ`-values of `a` is at most that of `b`. No order condition on `b` is needed. -/
theorem sum_comp_le_of_prefixSum_le_of_sum_eq {a b : Fin n → ℝ} (ha : Antitone a)
    (hab : ∀ k, prefixSum k a ≤ prefixSum k b) (hsum : ∑ i, a i = ∑ i, b i) {ψ : ℝ → ℝ}
    {s : Set ℝ} (hψ : ConvexOn ℝ s ψ) (hb : ∀ i, b i ∈ s) : ∑ i, ψ (a i) ≤ ∑ i, ψ (b i) := by
  -- The tuples with coordinates in `s` whose sum of `ψ`-values is at most that of `b` form a
  -- convex set, invariant under swapping two coordinates, hence closed under Robin Hood
  -- transfers.
  set K : Set (Fin n → ℝ) := {d | (∀ i, d i ∈ s) ∧ ∑ i, ψ (d i) ≤ ∑ i, ψ (b i)}
  have hKc : Convex ℝ K := by
    intro d₁ hd₁ d₂ hd₂ μ ν hμ hν hμν
    refine ⟨fun i ↦ by simpa using hψ.1 (hd₁.1 i) (hd₂.1 i) hμ hν hμν, ?_⟩
    calc ∑ i, ψ ((μ • d₁ + ν • d₂) i) ≤ ∑ i, (μ * ψ (d₁ i) + ν * ψ (d₂ i)) :=
          sum_le_sum fun i _ ↦ by simpa using hψ.2 (hd₁.1 i) (hd₂.1 i) hμ hν hμν
      _ = μ * ∑ i, ψ (d₁ i) + ν * ∑ i, ψ (d₂ i) := by rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ μ * ∑ i, ψ (b i) + ν * ∑ i, ψ (b i) :=
        add_le_add (mul_le_mul_of_nonneg_left hd₁.2 hμ) (mul_le_mul_of_nonneg_left hd₂.2 hν)
      _ = ∑ i, ψ (b i) := by rw [← add_mul, hμν, one_mul]
  have hK : ∀ d ∈ K, ∀ (i j : Fin n) (δ : ℝ), 0 ≤ δ → δ ≤ d i - d j →
      robinHood d i j δ ∈ K := fun d hd i j δ hδ hδ' ↦
    hKc.robinHood_mem hd ⟨fun k ↦ hd.1 _,
      (Equiv.sum_comp (Equiv.swap i j) (fun k ↦ ψ (d k))).trans_le hd.2⟩ hδ hδ'
  exact (mem_of_prefixSum_le_of_sum_eq hK ⟨hb, le_rfl⟩ ha hab hsum).2

/-- **Monotone convex transfer** for weak majorization. Let `a` be an antitone real tuple whose
prefix sums are bounded by those of `b`, and let `ψ` be monotone and convex. Then the sum of the
`ψ`-values of `a` is at most that of `b`. No sign condition, and no order condition on `b`, is
needed. -/
theorem sum_comp_le_of_prefixSum_le {a b : Fin n → ℝ} (ha : Antitone a)
    (hab : ∀ k, prefixSum k a ≤ prefixSum k b) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψc : ConvexOn ℝ Set.univ ψ) : ∑ i, ψ (a i) ≤ ∑ i, ψ (b i) := by
  -- Append `t + s` to `a` and `t` to `b`, where `s` is the gap between the totals and `t` is
  -- small enough to keep `a` antitone; the extended `a` then has the total of the extended `b`.
  set s := ∑ i, b i - ∑ i, a i
  have hs : 0 ≤ s := by
    have := hab n
    rw [prefixSum_of_le le_rfl, prefixSum_of_le le_rfl] at this
    exact sub_nonneg.2 this
  set t := -∑ i, |a i| - s
  set a' : Fin (n + 1) → ℝ := Fin.snoc a (t + s)
  set b' : Fin (n + 1) → ℝ := Fin.snoc b t
  have hsum : ∑ i, a' i = ∑ i, b' i := by
    simp only [a', b', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, s]
    ring
  have ha' : Antitone a' := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_rfl
      | cast i =>
        simp only [a', Fin.snoc_castSucc, Fin.snoc_last, t, sub_add_cancel]
        exact (neg_le_neg (single_le_sum (fun j _ ↦ abs_nonneg (a j)) (mem_univ i))).trans
          (neg_abs_le _)
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (Fin.castSucc_lt_last j).not_ge
      | cast i =>
        simpa only [a', Fin.snoc_castSucc] using ha (Fin.castSucc_le_castSucc_iff.1 hij)
  have hle : ∀ k, prefixSum k a' ≤ prefixSum k b' := by
    intro k
    rcases le_or_gt k n with hk | hk
    · rw [← prefixSum_init hk a', ← prefixSum_init hk b']
      simpa only [a', b', Fin.init_snoc] using hab k
    · rw [prefixSum_of_le hk, prefixSum_of_le hk, hsum]
  have hmem := sum_comp_le_of_prefixSum_le_of_sum_eq ha' hle hsum hψc fun _ ↦ Set.mem_univ _
  simp only [a', b', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hmem
  linarith [hψ (le_add_of_nonneg_right hs : t ≤ t + s)]

/-- **Monotone convex transfer**, prefix form. Let `a` be an antitone real tuple whose prefix sums
are bounded by those of `b`, and let `ψ` be monotone and convex. Then every prefix sum of `ψ ∘ a`
is at most the corresponding prefix sum of `ψ ∘ b`. -/
theorem prefixSum_comp_le_of_prefixSum_le {a b : Fin n → ℝ} (ha : Antitone a)
    (hab : ∀ k, prefixSum k a ≤ prefixSum k b) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψc : ConvexOn ℝ Set.univ ψ) (k : ℕ) : prefixSum k (ψ ∘ a) ≤ prefixSum k (ψ ∘ b) := by
  -- Apply the full-sum statement to the first `min k n` coordinates.
  have hk : min k n ≤ n := min_le_right k n
  rw [← prefixSum_min k (ψ ∘ a), ← prefixSum_min k (ψ ∘ b), prefixSum_eq_sum_castLE hk,
    prefixSum_eq_sum_castLE hk]
  exact sum_comp_le_of_prefixSum_le (a := a ∘ Fin.castLE hk) (b := b ∘ Fin.castLE hk)
    (ha.comp_monotone (Fin.strictMono_castLE hk).monotone)
    (fun j ↦ by simpa only [prefixSum_comp_castLE] using hab _) hψ hψc

/-! ### Symmetric convex sets -/

section SymmetricConvex

variable {ι : Type*} [DecidableEq ι]

/-- A set of real tuples is *symmetric convex* when it is convex, invariant under permutations
of the coordinates, and invariant under changing the sign of one coordinate. Sublevel sets of
symmetric gauges are the motivating examples. -/
structure IsSymmetricConvex (K : Set (ι → ℝ)) : Prop where
  convex : Convex ℝ K
  comp_perm_mem : ∀ (σ : Equiv.Perm ι), ∀ x ∈ K, x ∘ σ ∈ K
  update_neg_mem : ∀ x ∈ K, ∀ i, update x i (-x i) ∈ K

namespace IsSymmetricConvex

variable {K : Set (ι → ℝ)} {x : ι → ℝ}

/-- A coordinate of a member of a symmetric convex set may be replaced by any value of no larger
absolute value. -/
theorem update_mem (hK : IsSymmetricConvex K) (hx : x ∈ K) (i : ι) {t : ℝ}
    (ht : |t| ≤ |x i|) : update x i t ∈ K := by
  rcases eq_or_ne (x i) 0 with h0 | h0
  · rw [h0, abs_zero, abs_nonpos_iff] at ht
    rwa [ht, ← h0, update_eq_self]
  -- `update x i t` is a convex combination of `x` and of `x` with the sign of `x i` changed.
  have hr : |t / x i| ≤ 1 := by
    rw [abs_div]
    exact div_le_one_of_le₀ ht (abs_nonneg _)
  have hmem := hK.convex hx (hK.update_neg_mem x hx i)
    (a := (1 + t / x i) / 2) (b := (1 - t / x i) / 2)
    (by linarith [neg_abs_le (t / x i)]) (by linarith [le_abs_self (t / x i)]) (by ring)
  convert hmem using 1
  ext k
  rcases eq_or_ne k i with rfl | hk
  · simp only [update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · simp only [update_of_ne hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Symmetric convex sets are solid.** A symmetric convex set containing `x` contains every
tuple whose coordinates are bounded in absolute value by those of `x`. -/
theorem isSolid [Finite ι] (hK : IsSymmetricConvex K) :
    LatticeOrderedAddCommGroup.IsSolid K := by
  cases nonempty_fintype ι
  intro x hx w hw
  have h (i : ι) : |w i| ≤ |x i| := by simpa using hw i
  suffices ∀ s : Finset ι, s.piecewise w x ∈ K by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    rw [piecewise_insert]
    exact hK.update_mem ih a (by rw [piecewise_eq_of_notMem _ _ _ ha]; exact h a)

/-- **Symmetric convex sets are closed under Robin Hood transfers.** -/
theorem robinHood_mem (hK : IsSymmetricConvex K) (hx : x ∈ K) {i j : ι} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ x i - x j) : robinHood x i j δ ∈ K :=
  hK.convex.robinHood_mem hx (hK.comp_perm_mem _ x hx) hδ hδ'

/-- Symmetric convex sets are closed under T-transforms. -/
theorem mem_of_isTTransform (hK : IsSymmetricConvex K) (hx : x ∈ K) {y : ι → ℝ}
    (h : IsTTransform x y) : y ∈ K := by
  obtain ⟨i, j, δ, σ, hδ, hδ', rfl⟩ := h
  exact hK.comp_perm_mem σ _ (hK.robinHood_mem hx hδ hδ')

/-- The section of a symmetric convex set of `(n + 1)`-tuples at a fixed value of the last
coordinate is a symmetric convex set of `n`-tuples. -/
theorem preimage_snoc {K : Set (Fin (n + 1) → ℝ)} (hK : IsSymmetricConvex K) (c : ℝ) :
    IsSymmetricConvex ((fun x : Fin n → ℝ ↦ (Fin.snoc x c : Fin (n + 1) → ℝ)) ⁻¹' K) where
  convex := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_preimage] at hx hy ⊢
    convert hK.convex hx hy ha hb hab using 1
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
    | cast i => simp
  comp_perm_mem σ := by
    induction σ using Equiv.Perm.swap_induction_on' with
    | one => simp
    | mul_swap σ a b _ ih =>
      intro x hx
      have hswap := hK.comp_perm_mem (Equiv.swap a.castSucc b.castSucc) _ (ih x hx)
      rw [Set.mem_preimage]
      convert hswap using 1
      ext i
      induction i using Fin.lastCases with
      | last =>
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
          (Fin.castSucc_ne_last b).symm]
      | cast i =>
        simp only [comp_apply, Fin.snoc_castSucc, Equiv.Perm.coe_mul]
        rw [← Fin.coe_castSuccEmb, Function.Embedding.swap_apply, Fin.coe_castSuccEmb,
          Fin.snoc_castSucc, comp_apply]
  update_neg_mem x hx i := by
    have := hK.update_neg_mem _ hx i.castSucc
    simp only [Fin.snoc_castSucc] at this
    rwa [Set.mem_preimage, Fin.snoc_update]

/-- The inductive step of transfer descent: a single coordinate shrink or a single Robin Hood
transfer turns a member `y` of `K` into a member whose last coordinate is that of `z`, while
keeping the prefix bounds of length at most `n`. -/
private theorem exists_mem_apply_last_eq {K : Set (Fin (n + 1) → ℝ)} (hK : IsSymmetricConvex K)
    {y z : Fin (n + 1) → ℝ} (hy : y ∈ K) (hz : Antitone z) (hz0 : 0 ≤ z)
    (h : ∀ k, prefixSum k z ≤ prefixSum k y) :
    ∃ r ∈ K, r (Fin.last n) = z (Fin.last n) ∧ ∀ k ≤ n, prefixSum k z ≤ prefixSum k r := by
  set c := z (Fin.last n)
  have hc : ∀ i, c ≤ z i := fun i ↦ hz (Fin.le_last i)
  rcases le_or_gt c (y (Fin.last n)) with hcy | hcy
  · -- Shrink the last coordinate of `y` to `c`.
    refine ⟨update y (Fin.last n) c, hK.update_mem hy _ ?_, by simp, fun k hk ↦ ?_⟩
    · rw [abs_of_nonneg (hz0 _), abs_of_nonneg ((hz0 _).trans hcy)]
      exact hcy
    · refine (h k).trans_eq (prefixSum_congr fun i hi ↦ ?_)
      rw [update_of_ne (Fin.ne_of_lt (Fin.lt_last_iff_ne_last.2 ?_))]
      exact Fin.ne_of_lt (Fin.lt_def.2 (by simpa using hi.trans_le hk))
  -- Some coordinate of `y` other than the last is at least `c`; transfer from the last such
  -- coordinate `j` to the last coordinate.
  have hex : ∃ j : Fin n, c ≤ y j.castSucc := by
    by_contra! hlt
    have htot := h (n + 1)
    rw [prefixSum_of_le le_rfl, prefixSum_of_le le_rfl, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc] at htot
    have hsum : ∑ i : Fin n, y i.castSucc ≤ ∑ i : Fin n, z i.castSucc :=
      sum_le_sum fun i _ ↦ (hlt i).le.trans (hc _)
    linarith
  classical
  let S : Finset (Fin n) := {j | c ≤ y j.castSucc}
  have hS : S.Nonempty := let ⟨j, hj⟩ := hex; ⟨j, by simpa [S] using hj⟩
  let j := S.max' hS
  have hj : c ≤ y j.castSucc := by simpa [S] using S.max'_mem hS
  have hjmax : ∀ i : Fin n, j < i → y i.castSucc < c := fun i hi ↦ by
    by_contra! hci
    exact not_le.2 hi (S.le_max' i (by simpa [S] using hci))
  have hjl : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
  refine ⟨robinHood y j.castSucc (Fin.last n) (c - y (Fin.last n)),
    hK.robinHood_mem hy (by linarith) (by linarith), by simp [hjl], fun k hk ↦ ?_⟩
  rcases le_or_gt k j with hkj | hkj
  · -- Below `j` the transfer changes nothing.
    refine (h k).trans_eq (prefixSum_congr fun i hi ↦ (robinHood_apply_of_ne _ ?_ ?_ _).symm)
    · exact Fin.ne_of_lt (Fin.lt_def.2 (by simpa using hi.trans_le hkj))
    · exact Fin.ne_of_lt (Fin.lt_def.2 (by simpa using hi.trans_le (by omega)))
  · -- From `k > j` on, the transferred tuple lies below `z`, and the total sum is unchanged.
    refine prefixSum_le_of_sum_le (by simpa [prefixSum_of_le] using h (n + 1)) fun i hi ↦ ?_
    induction i using Fin.lastCases with
    | last => simpa [hjl] using hc (Fin.last n)
    | cast i =>
      have hji : j < i := Fin.lt_def.2 (by simpa using hkj.trans_le hi)
      rw [robinHood_apply_of_ne _ (Fin.castSucc_injective n |>.ne hji.ne')
        (Fin.castSucc_ne_last i)]
      exact (hjmax i hji).le.trans (hc _)

/-- **Transfer descent.** A symmetric convex set containing a tuple `y` contains every antitone
nonnegative tuple `z` whose prefix sums are bounded by those of `y`. No order or sign condition
on `y` is needed. -/
theorem mem_of_prefixSum_le {K : Set (Fin n → ℝ)} (hK : IsSymmetricConvex K) {y z : Fin n → ℝ}
    (hy : y ∈ K) (hz : Antitone z) (hz0 : 0 ≤ z) (h : ∀ k, prefixSum k z ≤ prefixSum k y) :
    z ∈ K := by
  induction n with
  | zero => rwa [Subsingleton.elim z y]
  | succ n ih =>
    obtain ⟨r, hrK, hrl, hr⟩ := exists_mem_apply_last_eq hK hy hz hz0 h
    have hinit : Fin.init z ∈
        (fun x : Fin n → ℝ ↦ (Fin.snoc x (z (Fin.last n)) : Fin (n + 1) → ℝ)) ⁻¹' K := by
      refine ih (hK.preimage_snoc _) (y := Fin.init r) ?_
        (fun a b hab ↦ hz (Fin.castSucc_le_castSucc_iff.2 hab)) (fun i ↦ hz0 _) fun k ↦ ?_
      · rwa [Set.mem_preimage, ← hrl, Fin.snoc_init_self]
      · have hk := hr (min k n) (min_le_right k n)
        rwa [← prefixSum_init (min_le_right k n) z, ← prefixSum_init (min_le_right k n) r,
          prefixSum_min, prefixSum_min] at hk
    rwa [Set.mem_preimage, Fin.snoc_init_self] at hinit

end IsSymmetricConvex

end SymmetricConvex

/-- Weak majorization descends into symmetric convex sets. -/
theorem IsWeaklyMajorizedBy.mem {K : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : IsWeaklyMajorizedBy x y) (hK : IsSymmetricConvex K) (hy : y ∈ K) : x ∈ K :=
  hK.mem_of_prefixSum_le hy h.antitone_left h.nonneg_left h.prefixSum_le

end TauCeti

/-! ### Symmetric gauges -/

namespace Seminorm

open TauCeti

variable {ι : Type*} [DecidableEq ι]

/-- A seminorm `p` on real tuples is a *symmetric gauge* when it is invariant under permutations
of the coordinates and under changing the sign of one coordinate. -/
structure IsSymmetricGauge (p : Seminorm ℝ (ι → ℝ)) : Prop where
  map_comp_perm : ∀ (σ : Equiv.Perm ι) (x : ι → ℝ), p (x ∘ σ) = p x
  map_update_neg : ∀ (x : ι → ℝ) (i : ι), p (update x i (-x i)) = p x

namespace IsSymmetricGauge

variable {p : Seminorm ℝ (ι → ℝ)}

/-- The sublevel sets of a symmetric gauge are symmetric convex. -/
theorem isSymmetricConvex_setOf_le (hp : p.IsSymmetricGauge) (c : ℝ) :
    IsSymmetricConvex {x : ι → ℝ | p x ≤ c} where
  convex := by simpa using p.convexOn.convex_le c
  comp_perm_mem σ x hx := by simpa [Set.mem_ofPred_eq, hp.map_comp_perm] using hx
  update_neg_mem x hx i := by simpa [Set.mem_ofPred_eq, hp.map_update_neg] using hx

/-- A symmetric gauge is bounded on the convex hull of the permutations of `y` by its value at
`y`. -/
theorem apply_le_of_mem_convexHull
    (hp : p.IsSymmetricGauge) {x y : ι → ℝ}
    (h : x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ y ∘ σ)) : p x ≤ p y :=
  convexHull_min (Set.range_subset_iff.2 fun σ ↦ (hp.map_comp_perm σ y).le)
    (hp.isSymmetricConvex_setOf_le (p y)).convex h

end IsSymmetricGauge

/-- The sup norm on real tuples is a symmetric gauge. -/
theorem isSymmetricGauge_normSeminorm [Fintype ι] :
    (normSeminorm ℝ (ι → ℝ)).IsSymmetricGauge where
  map_comp_perm σ x := σ.surjective.pi_norm_comp x
  map_update_neg x i := by
    simp only [coe_normSeminorm, Pi.norm_def]
    congr 2
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [update_of_ne hj]

open scoped ENNReal in
/-- For `1 ≤ p ≤ ∞`, the `ℓᵖ` norm `x ↦ (∑ᵢ |xᵢ|ᵖ)^(1/p)` on real tuples (the sup norm for
`p = ∞`), read through `WithLp.toLp`, is a symmetric gauge. -/
theorem isSymmetricGauge_piLp [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ((normSeminorm ℝ (PiLp p fun _ : ι ↦ ℝ)).comp
      (WithLp.linearEquiv p ℝ (ι → ℝ)).symm.toLinearMap).IsSymmetricGauge where
  map_comp_perm σ x := by
    simp only [comp_apply, coe_normSeminorm, LinearEquiv.coe_toLinearMap,
        WithLp.coe_symm_linearEquiv]
    rw [← (LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ σ).norm_map]
    congr 1
    ext i
    simp [Equiv.piCongrLeft']
  map_update_neg x i := by
    simp only [comp_apply, coe_normSeminorm, LinearEquiv.coe_toLinearMap,
        WithLp.coe_symm_linearEquiv]
    -- Changing the sign of the `i`-th coordinate is an isometry of `ℓᵖ`.
    rw [← (LinearIsometryEquiv.piLpCongrRight p <| Function.update
      (fun _ ↦ LinearIsometryEquiv.refl ℝ ℝ) i (LinearIsometryEquiv.neg ℝ)).norm_map]
    congr 1
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]

/-- A symmetric gauge is monotone in the absolute values of the coordinates: if `|x i| ≤ |y i|`
for every `i`, then `p x ≤ p y`. -/
theorem IsSymmetricGauge.apply_le_of_abs_le [Finite ι] {p : Seminorm ℝ (ι → ℝ)}
    (hp : p.IsSymmetricGauge) {x y : ι → ℝ} (h : |x| ≤ |y|) : p x ≤ p y := by
  simpa using (hp.isSymmetricConvex_setOf_le (p y)).isSolid (x := y) (by simp) h

/-- A symmetric gauge takes the same value at a tuple and at its coordinatewise absolute value. -/
theorem IsSymmetricGauge.map_abs [Finite ι] {p : Seminorm ℝ (ι → ℝ)} (hp : p.IsSymmetricGauge)
    (x : ι → ℝ) : p |x| = p x :=
  le_antisymm (hp.apply_le_of_abs_le (abs_abs x).le) (hp.apply_le_of_abs_le (abs_abs x).ge)

/-- Reindexing the coordinates along an equivalence preserves symmetric gauges. -/
theorem IsSymmetricGauge.comp_funLeft {κ : Type*} [DecidableEq κ]
    {p : Seminorm ℝ (ι → ℝ)} (hp : p.IsSymmetricGauge) (e : ι ≃ κ) :
    (p.comp (LinearMap.funLeft ℝ ℝ e)).IsSymmetricGauge := by
  have hf (y : κ → ℝ) : LinearMap.funLeft ℝ ℝ e y = y ∘ e := by
    ext
    simp
  refine ⟨fun σ x ↦ ?_, fun x k ↦ ?_⟩
  · rw [comp_apply, comp_apply, hf, hf]
    have h : (x ∘ σ) ∘ e = (x ∘ e) ∘ (e.trans (σ.trans e.symm)) := by
      ext
      simp
    rw [h, hp.map_comp_perm]
  · rw [comp_apply, comp_apply, hf, hf, update_comp_equiv]
    have h : -x k = -(x ∘ e) (e.symm k) := by simp
    rw [h, hp.map_update_neg]

/-- Two symmetric gauges on `n`-tuples agree as soon as they agree on the nonincreasing
nonnegative tuples: every tuple is carried to one of these by changing signs and permuting its
coordinates. -/
theorem IsSymmetricGauge.ext_of_antitone {n : ℕ} {p q : Seminorm ℝ (Fin n → ℝ)}
    (hp : p.IsSymmetricGauge) (hq : q.IsSymmetricGauge)
    (h : ∀ x : Fin n → ℝ, Antitone x → 0 ≤ x → p x = q x) : p = q := by
  ext x
  -- Sort `|x|` into nonincreasing order.
  set σ := Tuple.sort (OrderDual.toDual ∘ |x|)
  have hmono := Tuple.monotone_sort (OrderDual.toDual ∘ |x|)
  have hanti : Antitone (|x| ∘ σ) := fun _ _ hij ↦ OrderDual.toDual_le_toDual.mp (hmono hij)
  rw [← hp.map_abs, ← hq.map_abs, ← hp.map_comp_perm σ, ← hq.map_comp_perm σ]
  exact h _ hanti fun i ↦ by simp

/-- **Symmetric gauges are monotone for prefix-sum domination.** If `z` is antitone and
nonnegative and its prefix sums are bounded by those of `y`, then `p z ≤ p y`. -/
theorem IsSymmetricGauge.apply_le_of_prefixSum_le {n : ℕ} {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : p.IsSymmetricGauge) {y z : Fin n → ℝ} (hz : Antitone z) (hz0 : 0 ≤ z)
    (h : ∀ k, prefixSum k z ≤ prefixSum k y) : p z ≤ p y :=
  (hp.isSymmetricConvex_setOf_le (p y)).mem_of_prefixSum_le (y := y) (by simp) hz hz0 h

end Seminorm

namespace TauCeti

/-- **Symmetric gauges are monotone for weak majorization.** -/
theorem IsWeaklyMajorizedBy.apply_le {n : ℕ} {x y : Fin n → ℝ} (h : IsWeaklyMajorizedBy x y)
    {p : Seminorm ℝ (Fin n → ℝ)} (hp : p.IsSymmetricGauge) : p x ≤ p y :=
  hp.apply_le_of_prefixSum_le h.antitone_left h.nonneg_left h.prefixSum_le

/-- `IsWeaklyMajorizedBy` implies weak majorization by largest subset sums
(`TauCeti.WeaklyMajorizes`). -/
theorem IsWeaklyMajorizedBy.weaklyMajorizes {n : ℕ} {x y : Fin n → ℝ}
    (h : IsWeaklyMajorizedBy x y) : WeaklyMajorizes x y :=
  (weaklyMajorizes_iff_prefixSum_of_antitone h.antitone_left h.antitone_right).mpr h.prefixSum_le

/-- On antitone nonnegative tuples, weak majorization by largest subset sums
(`TauCeti.WeaklyMajorizes`) is `IsWeaklyMajorizedBy`. -/
theorem weaklyMajorizes_iff_isWeaklyMajorizedBy {n : ℕ} {x y : Fin n → ℝ} (hx : Antitone x)
    (hy : Antitone y) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    WeaklyMajorizes x y ↔ IsWeaklyMajorizedBy x y :=
  ⟨fun h ↦ ⟨hx, hy, hx0, hy0, (weaklyMajorizes_iff_prefixSum_of_antitone hx hy).mp h⟩,
    IsWeaklyMajorizedBy.weaklyMajorizes⟩

end TauCeti
