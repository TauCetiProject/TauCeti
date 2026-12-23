/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization.AddSingle
import Mathlib.Tactic.Abel

/-!
# Robin Hood transfers and sums of majorized vectors

Let `M` be a linearly ordered additive commutative group, for example `ℤ` or `ℝ`. A *Robin Hood
transfer* moves an amount `δ` with `0 ≤ δ ≤ x i - x j` from the coordinate `i` of a vector `x` to
the coordinate `j`. The result is majorized by `x`. Conversely, a set of tuples that is closed under
transfers and contains `x` contains every antitone tuple with the same total whose prefix sums are
bounded by those of `x` (the *transfer closure*). For antitone `x` these are the antitone tuples
majorized by `x`. The transfer closure applies to sets that are not known to be convex, and to
integer vectors.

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
  prefix sums.
* `TauCeti.majorizes_robinHood`: a transfer from a coordinate to one with no larger value gives a
  majorized vector, and so does a T-transform (`TauCeti.IsTTransform.majorizes`).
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

/-- Transfers between the same two coordinates add up. -/
theorem robinHood_add_add (x y : ι → M) (i j : ι) (δ ε : M) :
    robinHood (x + y) i j (δ + ε) = robinHood x i j δ + robinHood y i j ε := by
  simp only [robinHood_def, Pi.single_add]
  abel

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

end LinearOrder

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

/-- **Transfer closure.** Let `K` be a set of tuples that is closed under every Robin Hood
transfer from a coordinate to one with no larger value. If `K` contains `y`, then it contains
every antitone tuple `d` with the same total sum as `y` whose prefix sums are bounded by those
of `y`. No order condition on `y` is needed.

When `y` is antitone too, the hypotheses on `d` say that `d` is majorized by `y`. -/
theorem mem_of_prefixSum_le_of_sum_eq {K : Set (Fin n → M)}
    (hK : ∀ x ∈ K, ∀ (i j : Fin n) (δ : M), 0 ≤ δ → δ ≤ x i - x j → robinHood x i j δ ∈ K)
    {y d : Fin n → M} (hy : y ∈ K) (hd : Antitone d) (hle : ∀ k, prefixSum k d ≤ prefixSum k y)
    (hsum : ∑ i, d i = ∑ i, y i) : d ∈ K := by
  -- Induct on the number of coordinates at which `y` differs from `d`.
  induction hm : #{i | y i ≠ d i} using Nat.strong_induction_on generalizing y with
  | _ m ih =>
  rcases eq_or_ne y d with rfl | hne
  · exact hy
  obtain ⟨j, k, δ, hδ, hδ', hcard, hle'⟩ := exists_robinHood_card_lt hd hle hsum hne
  exact ih _ (hm ▸ hcard) (hK y hy j k δ hδ hδ') hle' (by simp [hsum]) rfl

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
  -- Enumerate `ι` by `Fin n`, and sort `c` and `a + b` decreasingly by `σ` and `τ`.
  let e := (Fintype.equivFin ι).symm
  let σ := Tuple.sortDesc (c ∘ e)
  let τ := Tuple.sortDesc ((a + b) ∘ e)
  obtain ⟨hle, hsum⟩ := (majorizes_iff_prefixSum (c ∘ e) ((a + b) ∘ e)).1
    ((majorizes_comp_equiv_iff e).2 h)
  -- The sums `x + y` with `x ≺ a` and `y ≺ b` are closed under transfers.
  obtain ⟨x, y, hc, hx, hy⟩ := mem_of_prefixSum_le_of_sum_eq
    (K := {d | ∃ x y, d = x + y ∧ Majorizes x (a ∘ e) ∧ Majorizes y (b ∘ e)})
    (y := ((a + b) ∘ e) ∘ τ) (d := (c ∘ e) ∘ σ)
    (by
      rintro _ ⟨x, y, rfl, hx, hy⟩ i j δ hδ hδ'
      obtain ⟨x', y', he, hx', hy'⟩ := exists_robinHood_add_eq hδ hδ'
      exact ⟨x', y', he, hx'.trans hx, hy'.trans hy⟩)
    ⟨(a ∘ e) ∘ τ, (b ∘ e) ∘ τ, by simp only [Pi.add_comp],
      (majorizes_comp_perm_left_iff τ).2 (.refl _), (majorizes_comp_perm_left_iff τ).2 (.refl _)⟩
    (Tuple.antitone_sortDesc _) hle
    ((Equiv.sum_comp σ (c ∘ e)).trans (hsum.trans (Equiv.sum_comp τ ((a + b) ∘ e)).symm))
  have hback {z : Fin (Fintype.card ι) → M} {w : ι → M} (hz : Majorizes z (w ∘ e)) :
      Majorizes ((z ∘ σ.symm) ∘ e.symm) w := by
    rw [← majorizes_comp_equiv_iff e, comp_assoc, e.symm_comp_self, comp_id]
    exact (majorizes_comp_perm_left_iff σ.symm).2 hz
  refine ⟨_, _, ?_, hback hx, hback hy⟩
  ext k
  simpa using congrFun hc (σ.symm (e.symm k))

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
