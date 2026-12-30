/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

/-!
# Weight multiplicities of exterior powers

For an integer weight list, the multiplicity of a weight in an exterior power
counts subsets of the basis indices having that size and weight sum. Complementing
the indices and adding a common integer to all weights give the two symmetries
used in Lawrence and Sawin, *The Shafarevich conjecture for hypersurfaces in
abelian varieties*, Lemma 3.14, equation (3) and Appendix B, equation (10).
Negating all weights negates every weight of the exterior power, which exchanges the
lightest and the heaviest subsets.
-/

public section

namespace TauCeti

variable {m : ℕ}

/-- Number of size-`k` subsets of the weight list `w` whose weights sum to `t`. -/
def wedgeMultiplicity (w : Fin m → ℤ) (k : ℕ) (t : ℤ) : ℕ :=
  ((Finset.univ.powersetCard k).filter (fun s => ∑ i ∈ s, w i = t)).card

/-- The defining filtered subset count for the multiplicity of weight `t`. -/
theorem wedgeMultiplicity_def (w : Fin m → ℤ) (k : ℕ) (t : ℤ) :
    wedgeMultiplicity w k t =
      ((Finset.univ.powersetCard k).filter (fun s => ∑ i ∈ s, w i = t)).card := (rfl)

/-- A positive multiplicity is witnessed by a set of `k` indices of total weight `t`. -/
theorem wedgeMultiplicity_pos_iff (w : Fin m → ℤ) (k : ℕ) (t : ℤ) :
    0 < wedgeMultiplicity w k t ↔ ∃ s : Finset (Fin m), s.card = k ∧ ∑ i ∈ s, w i = t := by
  simp [wedgeMultiplicity, Finset.card_pos, Finset.Nonempty, Finset.mem_powersetCard]

/-- The finite set of weights in degree `k`. -/
def wedgeWeightSupport (w : Fin m → ℤ) (k : ℕ) : Finset ℤ :=
  (Finset.univ.powersetCard k).image (fun s => ∑ i ∈ s, w i)

/-- The support is the image of all size-`k` subsets under the weight-sum map. -/
theorem wedgeWeightSupport_def (w : Fin m → ℤ) (k : ℕ) :
    wedgeWeightSupport w k = (Finset.univ.powersetCard k).image (fun s => ∑ i ∈ s, w i) := (rfl)

/-- The weight support consists exactly of weights with positive multiplicity. -/
@[simp] theorem mem_wedgeWeightSupport (w : Fin m → ℤ) (k : ℕ) (t : ℤ) :
    t ∈ wedgeWeightSupport w k ↔ 0 < wedgeMultiplicity w k t := by
  simp [wedgeWeightSupport, wedgeMultiplicity_pos_iff, Finset.mem_powersetCard]

/-- The finite support, viewed as a set, is the support of the multiplicity function. -/
theorem coe_wedgeWeightSupport (w : Fin m → ℤ) (k : ℕ) :
    (wedgeWeightSupport w k : Set ℤ) = Function.support (wedgeMultiplicity w k) := by
  ext t
  simp [Function.mem_support, Nat.pos_iff_ne_zero]

/-- As a function of the total weight, the exterior-power multiplicity has finite support. -/
theorem finite_support_wedgeMultiplicity (w : Fin m → ℤ) (k : ℕ) :
    (Function.support (wedgeMultiplicity w k)).Finite := by
  rw [← coe_wedgeWeightSupport]
  exact Finset.finite_toSet _

/-- Some weight occurs in exterior degree `k` exactly when there are at least `k` indices. -/
@[simp] theorem wedgeWeightSupport_nonempty_iff (w : Fin m → ℤ) (k : ℕ) :
    (wedgeWeightSupport w k).Nonempty ↔ k ≤ m := by
  simp [wedgeWeightSupport_def, Finset.powersetCard_nonempty]

/-- The support is empty exactly above the top exterior degree. -/
@[simp] theorem wedgeWeightSupport_eq_empty_iff (w : Fin m → ℤ) (k : ℕ) :
    wedgeWeightSupport w k = ∅ ↔ m < k := by
  rw [← Finset.not_nonempty_iff_eq_empty, wedgeWeightSupport_nonempty_iff, not_le]

/-- The empty set of indices contributes the sole weight in degree zero. -/
@[simp] theorem wedgeWeightSupport_zero (w : Fin m → ℤ) :
    wedgeWeightSupport w 0 = {0} := by
  simp [wedgeWeightSupport_def, Finset.powersetCard_zero]

/-- The full set of indices contributes the sole weight in top degree. -/
@[simp] theorem wedgeWeightSupport_self (w : Fin m → ℤ) :
    wedgeWeightSupport w m = {∑ i, w i} := by
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  simp [wedgeWeightSupport_def, h]

/-- The sum of the weight multiplicities in degree `k` is the dimension of the exterior power. -/
theorem sum_wedgeMultiplicity (w : Fin m → ℤ) (k : ℕ) :
    ∑ t ∈ wedgeWeightSupport w k, wedgeMultiplicity w k t = m.choose k := by
  rw [wedgeWeightSupport]
  simp only [wedgeMultiplicity, ← Finset.card_eq_sum_card_image, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Adding a constant to every weight translates each degree-`k` sum by `k * b`. -/
theorem wedgeMultiplicity_add (w : Fin m → ℤ) (k : ℕ) (t b : ℤ) :
    wedgeMultiplicity (fun i => w i + b) k (t + (k : ℤ) * b) = wedgeMultiplicity w k t := by
  unfold wedgeMultiplicity
  congr 1
  apply Finset.filter_congr
  intro s hs
  simp [Finset.sum_add_distrib, (Finset.mem_powersetCard.mp hs).2]

/-- Negating every weight negates each degree-`k` sum. -/
@[simp] theorem wedgeMultiplicity_neg (w : Fin m → ℤ) (k : ℕ) (t : ℤ) :
    wedgeMultiplicity (fun i => -w i) k t = wedgeMultiplicity w k (-t) := by
  unfold wedgeMultiplicity
  congr 1
  exact Finset.filter_congr fun s _ => by rw [Finset.sum_neg_distrib, neg_eq_iff_eq_neg]

/-- Taking complements identifies degree `m-k`, weight `t`, with degree `k` and
weight equal to the total weight minus `t`. -/
theorem wedgeMultiplicity_compl (w : Fin m → ℤ) {k : ℕ} (hk : k ≤ m) (t : ℤ) :
    wedgeMultiplicity w (m - k) t = wedgeMultiplicity w k ((∑ i, w i) - t) := by
  unfold wedgeMultiplicity
  have h (s : Finset (Fin m)) :
      s ∈ (Finset.univ.powersetCard (m - k)).filter (fun s => ∑ i ∈ s, w i = t) ↔
      sᶜ ∈ (Finset.univ.powersetCard k).filter (fun s => ∑ i ∈ s, w i = (∑ i, w i) - t) := by
    have hcard : s.card ≤ m := by simpa using s.card_le_univ
    have hsum := s.sum_add_sum_compl w
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.card_compl, Fintype.card_fin]
    omega
  refine Finset.card_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_ ?_ ?_
  · exact fun s hs => (h s).mp hs
  · exact fun s hs => (h sᶜ).mpr (by simpa using hs)
  · exact fun s _ => compl_compl s
  · exact fun s _ => compl_compl s

/-- Translating the weights by `b` translates the entire degree-`k` support by `k * b`. -/
theorem wedgeWeightSupport_add (w : Fin m → ℤ) (k : ℕ) (b : ℤ) :
    wedgeWeightSupport (fun i ↦ w i + b) k =
      (wedgeWeightSupport w k).image (fun t ↦ t + (k : ℤ) * b) := by
  ext t
  simp only [Finset.mem_image, mem_wedgeWeightSupport]
  constructor
  · intro ht
    refine ⟨t - (k : ℤ) * b, ?_, sub_add_cancel _ _⟩
    rwa [← wedgeMultiplicity_add w k _ b, sub_add_cancel]
  · rintro ⟨s, hs, rfl⟩
    rwa [wedgeMultiplicity_add]

/-- Negating the weights negates the entire degree-`k` support. -/
theorem wedgeWeightSupport_neg (w : Fin m → ℤ) (k : ℕ) :
    wedgeWeightSupport (fun i ↦ -w i) k = (wedgeWeightSupport w k).image (fun t ↦ -t) := by
  ext t
  simp only [Finset.mem_image, mem_wedgeWeightSupport]
  constructor
  · intro ht
    refine ⟨-t, ?_, neg_neg t⟩
    rwa [← wedgeMultiplicity_neg]
  · rintro ⟨s, hs, rfl⟩
    rwa [wedgeMultiplicity_neg, neg_neg]

/-- Reflection about half the total weight sends the degree-`k` support to the complementary
degree support. -/
theorem wedgeWeightSupport_compl (w : Fin m → ℤ) {k : ℕ} (hk : k ≤ m) :
    wedgeWeightSupport w (m - k) =
      (wedgeWeightSupport w k).image (fun t ↦ (∑ i, w i) - t) := by
  ext t
  simp only [Finset.mem_image, mem_wedgeWeightSupport, wedgeMultiplicity_compl w hk]
  constructor
  · exact fun ht ↦ ⟨_, ht, sub_sub_cancel _ _⟩
  · rintro ⟨s, hs, rfl⟩
    simpa only [sub_sub_cancel] using hs

/-- In degree zero only the empty subset contributes, with weight zero. -/
@[simp] theorem wedgeMultiplicity_zero (w : Fin m → ℤ) (t : ℤ) :
    wedgeMultiplicity w 0 t = if t = 0 then 1 else 0 := by
  by_cases h : t = 0 <;>
    simp [wedgeMultiplicity, Finset.powersetCard_zero, Finset.filter_singleton, h, eq_comm]

/-- In top degree the only weight is the sum of all weights. -/
@[simp] theorem wedgeMultiplicity_self (w : Fin m → ℤ) (t : ℤ) :
    wedgeMultiplicity w m t = if t = ∑ i, w i then 1 else 0 := by
  have h : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  by_cases ht : t = ∑ i, w i <;> simp [wedgeMultiplicity, h, Finset.filter_singleton, ht, eq_comm]

/-- Above top degree no subset contributes. -/
@[simp] theorem wedgeMultiplicity_eq_zero_of_lt (w : Fin m → ℤ) {k : ℕ} (hk : m < k) (t : ℤ) :
    wedgeMultiplicity w k t = 0 := by
  have h : (Finset.univ : Finset (Fin m)).powersetCard k = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hk)
  simp [wedgeMultiplicity, h]

/-- For a zero weight list, only the zero weight can occur in any exterior degree. -/
@[simp] theorem wedgeMultiplicity_zero_weights_apply (m k : ℕ) (t : ℤ) :
    wedgeMultiplicity (fun _ : Fin m => 0) k t = if t = 0 then m.choose k else 0 := by
  by_cases ht : t = 0 <;> simp [wedgeMultiplicity_def, Finset.card_powersetCard, ht, eq_comm]

end TauCeti
