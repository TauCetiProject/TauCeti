/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.BranchingNumber
public import TauCeti.Probability.Percolation.Tree.Basic

import TauCeti.Probability.Percolation.Tree.SecondMoment

/-!
# Lyons's theorem on percolation on trees

The critical probability `p_c(T)` of a locally finite plane tree `T` is the supremum of the
parameters `p` at which the open cluster of the root is almost surely finite in Bernoulli(`p`) bond
percolation. Lyons's theorem computes it from the branching number `br T`: the root almost surely
does not percolate when `p * br T < 1`, it percolates with positive probability when
`1 < p * br T`, and so `p_c(T) = 1 / br T` on an infinite tree, with `1 / ∞ = 0`. The tree need not
have bounded degrees. The behaviour at `p * br T = 1` depends on the tree and is not treated here.

Below the threshold the cutset sums `∑_{x ∈ C} p ^ |x|` have infimum `0`, and each of them bounds
`θ_T(p)`. Above it `T` carries a flow of positive strength bounded by `(t ^ |x|)⁻¹` for some
`t > 1 / p`, and the weighted second-moment bound applies.

## Main definitions

* `TauCeti.LocallyFiniteTree.criticalProb T`: the critical probability `p_c(T)`.

## Main statements

* `TauCeti.LocallyFiniteTree.percolationProb_eq_zero_of_mul_branchingNumber_lt_one`: `θ_T(p) = 0`
  when `p * br T < 1`.
* `TauCeti.LocallyFiniteTree.percolationProb_pos_of_one_lt_mul_branchingNumber`: `0 < θ_T(p)` when
  `1 < p * br T`.
* `TauCeti.LocallyFiniteTree.ofReal_criticalProb_eq_inv_branchingNumber`: `p_c(T) = (br T)⁻¹` on
  an infinite tree.

## References

* R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990), 931–958.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 5.15.
-/

public section

open unitInterval
open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree)

/-! ### The critical probability -/

/-- The critical probability `p_c(T)`: the supremum of the parameters `p ∈ [0, 1]` with
`θ_T(p) = 0`. -/
noncomputable def criticalProb : ℝ :=
  sSup (Subtype.val '' {p : I | T.percolationProb p = 0})

theorem criticalProb_def :
    T.criticalProb = sSup (Subtype.val '' {p : I | T.percolationProb p = 0}) :=
  (rfl)

variable {T}

/-- Every parameter with `θ_T(p) = 0` is at most `p_c(T)`. -/
theorem le_criticalProb {p : I} (hp : T.percolationProb p = 0) : (p : ℝ) ≤ T.criticalProb :=
  le_csSup ⟨1, by rintro _ ⟨q, -, rfl⟩; exact unitInterval.le_one q⟩ ⟨p, hp, rfl⟩

/-- `p_c(T)` is at most every bound on the parameters with `θ_T(p) = 0`. -/
theorem criticalProb_le {a : ℝ} (h : ∀ p : I, T.percolationProb p = 0 → (p : ℝ) ≤ a) :
    T.criticalProb ≤ a :=
  csSup_le ⟨0, 0, T.percolationProb_zero, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

variable (T) in
/-- The critical probability is nonnegative. -/
theorem criticalProb_nonneg : 0 ≤ T.criticalProb :=
  le_criticalProb (p := 0) T.percolationProb_zero

variable (T) in
/-- The critical probability is at most one. -/
theorem criticalProb_le_one : T.criticalProb ≤ 1 :=
  criticalProb_le fun p _ ↦ unitInterval.le_one p

/-- Below the critical probability the open cluster of the root is almost surely finite: if
`p < p_c(T)` then `θ_T(p) = 0`. -/
theorem percolationProb_eq_zero_of_lt_criticalProb {p : I} (hp : (p : ℝ) < T.criticalProb) :
    T.percolationProb p = 0 := by
  rw [criticalProb_def] at hp
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ :=
    exists_lt_of_lt_csSup (.image _ ⟨0, T.percolationProb_zero⟩) hp
  exact le_antisymm (hq ▸ T.percolationProb_mono hpq.le) (T.percolationProb_nonneg p)

/-- Above the critical probability the open cluster of the root is infinite with positive
probability: if `p_c(T) < p` then `0 < θ_T(p)`. -/
theorem percolationProb_pos_of_criticalProb_lt {p : I} (hp : T.criticalProb < p) :
    0 < T.percolationProb p :=
  (T.percolationProb_nonneg p).lt_of_ne' fun h ↦ (le_criticalProb h).not_gt hp

/-- On a finite tree `θ_T` vanishes identically, so `p_c(T) = 1`. -/
theorem criticalProb_eq_one_of_isFinite (hT : T.IsFinite) : T.criticalProb = 1 :=
  T.criticalProb_le_one.antisymm <| by
    simpa using le_criticalProb (percolationProb_eq_zero_of_isFinite hT 1)

/-! ### Lyons's theorem -/

/-- **Lyons's theorem, the subcritical phase** (Lyons–Peres, Theorem 5.15): if `p * br T < 1`, then
the open cluster of the root is almost surely finite. -/
theorem percolationProb_eq_zero_of_mul_branchingNumber_lt_one {p : I}
    (hp : ENNReal.ofReal p * T.branchingNumber < 1) : T.percolationProb p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact T.percolationProb_zero
  have hp0' : ENNReal.ofReal p ≠ 0 := by
    simpa using unitInterval.pos_iff_ne_zero.2 hp0
  -- `p⁻¹` lies above the branching number, so the cutset sums of `p ^ |x|` have infimum `0`
  have hbr : T.branchingNumber < (ENNReal.ofReal p)⁻¹ := by
    rwa [← one_div, ENNReal.lt_div_iff_mul_lt (.inl hp0') (.inl ENNReal.ofReal_ne_top), mul_comm]
  have hinf : (⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
      ∑' x : C, ENNReal.ofReal p ^ (x : List ℕ).length) = 0 := by
    by_contra h
    rw [branchingNumber_def] at hbr
    refine hbr.not_ge (le_sSup ?_)
    simpa only [Set.mem_ofPred_eq, inv_inv] using pos_iff_ne_zero.2 h
  refine le_antisymm (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 ?_))
    (T.percolationProb_nonneg p)
  rw [← hinf, ← unitInterval.coe_toNNReal, ENNReal.ofReal_coe_nnreal]
  exact le_iInf₂ fun C hC ↦ ofReal_percolationProb_le_tsum p hC

/-- **Lyons's theorem, the supercritical phase** (Lyons–Peres, Theorem 5.15): if `1 < p * br T`,
then the open cluster of the root is infinite with positive probability. -/
theorem percolationProb_pos_of_one_lt_mul_branchingNumber {p : I}
    (hp : 1 < ENNReal.ofReal p * T.branchingNumber) : 0 < T.percolationProb p := by
  have hp0 : 0 < (p : ℝ) := by
    refine ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 fun h ↦ ?_)
    simp [h] at hp
  have hbr : (ENNReal.ofReal p)⁻¹ < T.branchingNumber := by
    rwa [← one_div, ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.2 hp0).ne')
      (.inl ENNReal.ofReal_ne_top), mul_comm]
  -- a flow of positive strength bounded by `(t ^ |x|)⁻¹` with `p⁻¹ < t < br T`
  obtain ⟨t, hpt, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbr
  have htp : 1 < (t : ℝ) * p := by
    rw [← ENNReal.ofReal_inv_of_pos hp0, ENNReal.ofReal_lt_coe_iff (by positivity)] at hpt
    exact (inv_lt_iff_one_lt_mul₀ hp0).1 hpt
  obtain ⟨θ, hθ, hpos, hcap⟩ :=
    exists_isFlow_of_lt_branchingNumber (ENNReal.coe_pos.1 (pos_of_gt hpt)) ht
  have hr : 0 < (T.strength θ : ℝ) * (t * p - 1) :=
    mul_pos (NNReal.coe_pos.2 hpos) (sub_pos.2 htp)
  exact (div_pos hr (add_pos hr one_pos)).trans_le
    (hθ.le_percolationProb htp fun x hx hx0 ↦ mod_cast hcap x hx hx0)

variable (T) in
/-- **Lyons's theorem** for a locally finite tree, finite or infinite: the critical probability is
the smaller of `1` and `(br T)⁻¹`. The minimum is only needed for finite trees, whose branching
number is `0`. -/
theorem ofReal_criticalProb : ENNReal.ofReal T.criticalProb = min 1 T.branchingNumber⁻¹ := by
  refine le_antisymm (le_min (ENNReal.ofReal_le_one.2 T.criticalProb_le_one) ?_)
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  · -- a parameter with `θ_T(p) = 0` is not supercritical
    rcases eq_or_ne T.branchingNumber⁻¹ ⊤ with h | h
    · simp [h]
    refine ENNReal.ofReal_le_of_le_toReal (criticalProb_le fun p hp ↦ ?_)
    rw [← ENNReal.ofReal_le_iff_le_toReal h, ENNReal.le_inv_iff_mul_le]
    by_contra! hlt
    exact (percolationProb_pos_of_one_lt_mul_branchingNumber hlt).ne' hp
  · -- a parameter below `1` and `(br T)⁻¹` is subcritical
    obtain ⟨ha1, hbr⟩ := lt_min_iff.1 ha
    have ha' : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha1.ne_top
    rw [← ha']
    refine ENNReal.ofReal_le_ofReal (le_criticalProb
      (p := ⟨a.toReal, ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using ha1.le)⟩) (percolationProb_eq_zero_of_mul_branchingNumber_lt_one ?_))
    rw [ha']
    exact ENNReal.mul_lt_of_lt_div (by rwa [one_div])

/-- **Lyons's theorem** (Lyons–Peres, Theorem 5.15): the critical probability of an infinite
locally finite tree is the inverse of its branching number, and `0` if the latter is infinite. -/
theorem ofReal_criticalProb_eq_inv_branchingNumber (hT : ¬T.IsFinite) :
    ENNReal.ofReal T.criticalProb = T.branchingNumber⁻¹ := by
  rw [ofReal_criticalProb, min_eq_right (ENNReal.inv_le_one.2 (one_le_branchingNumber hT))]

/-- **Lyons's theorem** (Lyons–Peres, Theorem 5.15), in the real numbers: the critical probability
of an infinite locally finite tree is the inverse of its branching number. -/
theorem criticalProb_eq_toReal_inv_branchingNumber (hT : ¬T.IsFinite) :
    T.criticalProb = (T.branchingNumber⁻¹).toReal := by
  rw [← ofReal_criticalProb_eq_inv_branchingNumber hT, ENNReal.toReal_ofReal T.criticalProb_nonneg]

end TauCeti.LocallyFiniteTree
