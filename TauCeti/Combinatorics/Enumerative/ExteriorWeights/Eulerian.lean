/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Basic
public import TauCeti.Combinatorics.Enumerative.Eulerian
import Mathlib.Tactic.IntervalCases

/-!
# Eulerian rows of exterior weights

An exterior power has Eulerian weights if its entire integer-indexed multiplicity
function is a shifted multiple of a descent-indexed Eulerian row. The
condition includes vanishing outside the row. Translation and negation of the standard weights
and complementation of subsets preserve it, with the corresponding changes of shift.

For `n > 0` and `d > 0`, the support is exactly an interval of length `n`, the endpoint
multiplicities are `d`, and the total dimension is `n! * d`. These facts give the extremal weights
used in the classification of exterior powers with Eulerian multiplicities.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in
  abelian varieties*, Lemma 3.14, equation (3), and Appendix B, equation (10).
-/

public section

namespace TauCeti

variable {m n k d : ℕ} {w : Fin m → ℤ} {s : ℤ}

/-- Every integer weight multiplicity is the shifted Eulerian row, including its
vanishing outside `0 ≤ q < n`. Applications use `n ≥ 2` and `d > 0`. -/
def hasEulerianExteriorWeights (w : Fin m → ℤ) (k n d : ℕ) (s : ℤ) : Prop :=
  ∀ q : ℤ, wedgeMultiplicity w k (s + q) =
    if 0 ≤ q ∧ q < (n : ℤ) then d * eulerianNumber n q.toNat else 0

/-- The Eulerian exterior-weight condition is the all-integer row equation. -/
theorem hasEulerianExteriorWeights_iff :
    hasEulerianExteriorWeights w k n d s ↔
      ∀ q : ℤ, wedgeMultiplicity w k (s + q) =
        if 0 ≤ q ∧ q < (n : ℤ) then d * eulerianNumber n q.toNat else 0 := Iff.rfl

namespace hasEulerianExteriorWeights

/-- The multiplicity at any integer weight, without choosing a row index. -/
theorem multiplicity (h : hasEulerianExteriorWeights w k n d s) (t : ℤ) :
    wedgeMultiplicity w k t =
      if s ≤ t ∧ t < s + (n : ℤ) then d * eulerianNumber n (t - s).toNat else 0 := by
  have ht := hasEulerianExteriorWeights_iff.mp h (t - s)
  have hsum : s + (t - s) = t := by omega
  rw [hsum] at ht
  simpa only [sub_nonneg, sub_lt_iff_lt_add, add_comm (n : ℤ) s] using ht

/-- Within the row the multiplicity is `d` times the Eulerian number. -/
theorem multiplicity_nat (h : hasEulerianExteriorWeights w k n d s) {q : ℕ} (hq : q < n) :
    wedgeMultiplicity w k (s + q) = d * eulerianNumber n q := by
  simpa [hq] using hasEulerianExteriorWeights_iff.mp h (q : ℤ)

/-- Above the left endpoint, the multiplicity at `s + q` is `d` times the Eulerian number
`A(n, q)`, including the zero multiplicities beyond the row. -/
theorem multiplicity_add_natCast (h : hasEulerianExteriorWeights w k n d s) {q : ℕ} (hq : 0 < q) :
    wedgeMultiplicity w k (s + q) = d * eulerianNumber n q := by
  rcases lt_or_ge q n with hqn | hqn
  · exact h.multiplicity_nat hqn
  · rw [eulerianNumber_eq_zero_of_sub_one_lt (q := q) (by omega), Nat.mul_zero, h.multiplicity,
      ite_eq_right_iff]
    intro hrow
    omega

/-- The left endpoint of a nonempty Eulerian row has multiplicity `d`. -/
theorem multiplicity_left (h : hasEulerianExteriorWeights w k n d s) (hn : 0 < n) :
    wedgeMultiplicity w k s = d := by
  simpa using h.multiplicity_nat hn

/-- The right endpoint of a nonempty Eulerian row has multiplicity `d`. -/
theorem multiplicity_right (h : hasEulerianExteriorWeights w k n d s) (hn : 0 < n) :
    wedgeMultiplicity w k (s + (n : ℤ) - 1) = d := by
  have he := eulerianNumber_symm (n := n) (q := 0) hn
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  simp only [Nat.sub_zero, eulerianNumber_zero_right] at he
  simpa [he, hcast, sub_eq_add_neg, add_assoc] using
    h.multiplicity_nat (q := n - 1) (by omega)

/-- A positive Eulerian row has no gaps in its weight support. -/
theorem multiplicity_pos_iff (h : hasEulerianExteriorWeights w k n d s) (hd : 0 < d)
    (t : ℤ) : 0 < wedgeMultiplicity w k t ↔ s ≤ t ∧ t < s + (n : ℤ) := by
  rw [h.multiplicity]
  split_ifs with ht
  · have hq : (t - s).toNat < n := by omega
    simp [ht, Nat.mul_pos hd (eulerianNumber_pos_of_lt hq)]
  · simp [ht]

/-- The complete support is the translated image of the row indices. -/
theorem support_eq (h : hasEulerianExteriorWeights w k n d s) (hd : 0 < d) :
    wedgeWeightSupport w k = (Finset.range n).image (fun q : ℕ => s + (q : ℤ)) := by
  ext t
  rw [mem_wedgeWeightSupport, h.multiplicity_pos_iff hd]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · intro ht
    exact ⟨(t - s).toNat, by omega, by omega⟩
  · rintro ⟨q, hq, rfl⟩
    omega

/-- Summing the whole row gives the exterior-power dimension equation. -/
theorem choose_eq (h : hasEulerianExteriorWeights w k n d s) (hn : 0 < n) :
    m.choose k = Nat.factorial n * d := by
  by_cases hd : 0 < d
  swap
  · have hd0 : d = 0 := by omega
    rw [← sum_wedgeMultiplicity w k]
    simp [h.multiplicity, hd0]
  rw [← sum_wedgeMultiplicity w k, h.support_eq hd]
  calc
    _ = ∑ q ∈ Finset.range n, wedgeMultiplicity w k (s + (q : ℤ)) :=
      Finset.sum_image (g := fun q : ℕ => s + (q : ℤ))
        (by intro a _ b _ hab; exact_mod_cast (add_left_cancel hab : (a : ℤ) = b))
    _ = ∑ q ∈ Finset.range n, d * eulerianNumber n q :=
      Finset.sum_congr rfl fun q hq => h.multiplicity_nat (Finset.mem_range.mp hq)
    _ = _ := by rw [← Finset.mul_sum, sum_range_eulerianNumber_of_pos hn, Nat.mul_comm]

/-- Adding `b` to each standard weight adds `k * b` to the Eulerian shift. -/
theorem add (h : hasEulerianExteriorWeights w k n d s) (b : ℤ) :
    hasEulerianExteriorWeights (fun i => w i + b) k n d (s + (k : ℤ) * b) := by
  rw [hasEulerianExteriorWeights_iff] at h ⊢
  intro q
  have hshift : s + (k : ℤ) * b + q = (s + q) + (k : ℤ) * b := by omega
  rw [hshift, wedgeMultiplicity_add]
  exact h q

/-- Complementation reverses the row; the new shift is the total standard weight
minus the old right endpoint `s + n - 1`. -/
theorem compl (h : hasEulerianExteriorWeights w k n d s) (hk : k ≤ m) :
    hasEulerianExteriorWeights w (m - k) n d ((∑ i, w i) - s - (n : ℤ) + 1) := by
  rw [hasEulerianExteriorWeights_iff]
  intro q
  rw [wedgeMultiplicity_compl w hk, h.multiplicity]
  have hrange : s ≤ (∑ i, w i) - ((∑ i, w i) - s - (n : ℤ) + 1 + q) ∧
      (∑ i, w i) - ((∑ i, w i) - s - (n : ℤ) + 1 + q) < s + (n : ℤ) ↔
      0 ≤ q ∧ q < (n : ℤ) := by omega
  simp only [hrange]
  split_ifs with hq
  · have hnat : ((∑ i, w i) - ((∑ i, w i) - s - (n : ℤ) + 1 + q) - s).toNat =
        n - 1 - q.toNat := by omega
    rw [hnat, eulerianNumber_symm (by omega : q.toNat < n)]
  · rfl

/-- Negating the standard weights reverses the row; the new shift is minus the old right
endpoint `s + n - 1`. -/
theorem neg (h : hasEulerianExteriorWeights w k n d s) :
    hasEulerianExteriorWeights (fun i => -w i) k n d (-s - (n : ℤ) + 1) := by
  rw [hasEulerianExteriorWeights_iff]
  intro q
  rw [wedgeMultiplicity_neg, show -(-s - (n : ℤ) + 1 + q) = s + (n : ℤ) - 1 - q by omega,
    h.multiplicity]
  have hrange : s ≤ s + (n : ℤ) - 1 - q ∧ s + (n : ℤ) - 1 - q < s + (n : ℤ) ↔
      0 ≤ q ∧ q < (n : ℤ) := by omega
  simp only [hrange]
  split_ifs with hq
  · have hnat : (s + (n : ℤ) - 1 - q - s).toNat = n - 1 - q.toNat := by omega
    rw [hnat, eulerianNumber_symm (by omega : q.toNat < n)]
  · rfl

end hasEulerianExteriorWeights

/-- Translating all standard weights, with the corresponding shift, preserves the condition
in both directions. -/
@[simp] theorem hasEulerianExteriorWeights_add_iff (b : ℤ) :
    hasEulerianExteriorWeights (fun i => w i + b) k n d (s + (k : ℤ) * b) ↔
      hasEulerianExteriorWeights w k n d s := by
  constructor
  · intro h
    simpa using h.add (-b)
  · exact fun h => h.add b

/-- Complementing an admissible exterior degree preserves the condition in both directions. -/
theorem hasEulerianExteriorWeights_compl_iff (hk : k ≤ m) :
    hasEulerianExteriorWeights w (m - k) n d ((∑ i, w i) - s - (n : ℤ) + 1) ↔
      hasEulerianExteriorWeights w k n d s := by
  constructor
  · intro h
    have h' := h.compl (Nat.sub_le m k)
    have hdegree : m - (m - k) = k := by omega
    have hshift : (∑ i, w i) - ((∑ i, w i) - s - (n : ℤ) + 1) - (n : ℤ) + 1 = s := by
      omega
    simpa only [hdegree, hshift] using h'
  · exact fun h => h.compl hk

/-- Negating the standard weights, with the corresponding shift, preserves the condition in both
directions. -/
@[simp] theorem hasEulerianExteriorWeights_neg_iff :
    hasEulerianExteriorWeights (fun i => -w i) k n d (-s - (n : ℤ) + 1) ↔
      hasEulerianExteriorWeights w k n d s := by
  constructor
  · intro h
    have hshift : -(-s - (n : ℤ) + 1) - (n : ℤ) + 1 = s := by omega
    simpa only [neg_neg, hshift] using h.neg
  · exact fun h => h.neg

/-- The exterior square of weights `0, 0, 1, 1` realizes the threefold row `1, 4, 1`. -/
theorem hasEulerianExteriorWeights_threefold :
    hasEulerianExteriorWeights ![0, 0, 1, 1] 2 3 1 0 := by
  rw [hasEulerianExteriorWeights_iff]
  intro q
  have hs : wedgeWeightSupport ![0, 0, 1, 1] 2 = {0, 1, 2} := by
    rw [wedgeWeightSupport_def]
    decide
  by_cases hq : 0 ≤ q ∧ q < (3 : ℤ)
  · have hbounds : 0 ≤ q := hq.1
    have hupper : q ≤ 2 := by omega
    interval_cases q <;>
      norm_num [wedgeMultiplicity_def, ← getD_eulerianRow, eulerianRow] <;> decide
  · have hz : wedgeMultiplicity ![0, 0, 1, 1] 2 q = 0 := by
      have hmem : q ∉ wedgeWeightSupport ![0, 0, 1, 1] 2 := by
        simp only [hs, Finset.mem_insert, Finset.mem_singleton]
        omega
      simpa only [mem_wedgeWeightSupport, not_lt, Nat.le_zero] using hmem
    simp [hq, hz]

end TauCeti
