/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Core
public import TauCeti.GameTheory.Cooperative.Balanced
import TauCeti.Geometry.Convex.Cone.Farkas
import Mathlib.Algebra.BigOperators.Field

/-!
# The Bondareva–Shapley theorem

A coalition worth function has a nonempty core exactly when every balanced weighted sum
of coalition worths is at most the grand coalition's worth. The empty coalition is included
in both the core inequalities and the balanced weights, so the theorem requires no
normalization and also covers an empty player set.

The converse uses the Farkas infeasibility certificate from
`Matrix.not_exists_mulVec_le_and_mulVec_eq_iff` on the coalition inequalities and the
reversed grand-coalition inequality. Normalizing
nonnegative covering weights after adding one unit at the grand coalition avoids any
assumption that the covering multiplicity is positive.

## References

* L. S. Shapley, *On balanced sets and cores*, RAND RM-4601-PR (1965), Theorem 1.
* K. Jain and M. Mahdian, *Cost sharing*, in *Algorithmic game theory* (2007), Theorem 15.6
  (with the cost convention reversed).
-/

public section

open Finset
open scoped Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A balanced weighted sum of coalition worths is bounded by the total of any core payoff. -/
theorem IsBalanced.sum_mul_le_of_mem_core {w v : Finset ι → ℝ} (hw : IsBalanced w)
    {x : ι → ℝ} (hx : x ∈ core v) : ∑ S, w S * v S ≤ v univ := by
  calc
    ∑ S, w S * v S ≤ ∑ S, w S * ∑ i ∈ S, x i :=
      sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (le_sum_of_mem_core hx S) (hw.nonneg S)
    _ = ∑ i, x i := hw.sum_mul_sum x
    _ = v univ := sum_eq_of_mem_core hx

private theorem sum_mul_le_of_cover {v : Finset ι → ℝ}
    (h : ∀ w, IsBalanced w → ∑ S, w S * v S ≤ v univ)
    (a : Finset ι → ℝ) (ha : ∀ S, 0 ≤ a S) (c : ℝ) (hc : 0 ≤ c)
    (hcover : ∀ i, ∑ S : Finset ι with i ∈ S, a S = c) :
    ∑ S, a S * v S ≤ c * v univ := by
  let w : Finset ι → ℝ := fun S ↦ (a S + if S = univ then 1 else 0) / (c + 1)
  have hcpos : 0 < c + 1 := by linarith
  have hw : IsBalanced w := by
    refine ⟨fun S ↦ div_nonneg (add_nonneg (ha S) (by positivity)) hcpos.le, fun i ↦ ?_⟩
    simp [w, ← Finset.sum_div, sum_add_distrib, hcover, hcpos.ne']
  have hh := h w hw
  have heq : ∑ S, w S * v S = ((∑ S, a S * v S) + v univ) / (c + 1) := by
    simp [w, add_mul, div_mul_eq_mul_div, ← Finset.sum_div, sum_add_distrib, ite_mul]
  rw [heq, div_le_iff₀ hcpos] at hh
  nlinarith

/-- **The Bondareva–Shapley theorem.** The core is nonempty exactly when every balanced
weighted sum of coalition worths is at most the worth of the grand coalition. No assumption
on the empty coalition's worth or on the existence of players is required. -/
theorem core_nonempty_iff_forall_isBalanced (v : Finset ι → ℝ) :
    (core v).Nonempty ↔ ∀ w, IsBalanced w → ∑ S, w S * v S ≤ v univ := by
  constructor
  · rintro ⟨x, hx⟩ w hw
    exact hw.sum_mul_le_of_mem_core hx
  · intro h
    classical
    let A : Matrix (Option (Finset ι)) ι ℝ := fun S i ↦
      S.elim 1 (fun S ↦ if i ∈ S then -1 else 0)
    let b : Option (Finset ι) → ℝ := fun S ↦ S.elim (v univ) (fun S ↦ -v S)
    by_contra hcore
    have hne : ¬∃ x, A *ᵥ x ≤ b ∧ (0 : Matrix (Fin 0) ι ℝ) *ᵥ x = 0 := by
      rintro ⟨x, hx, -⟩
      apply hcore
      refine ⟨x, mem_core.mpr ⟨?_, fun S ↦ ?_⟩⟩
      · have hu := hx (some univ)
        have hn := hx none
        simp [Matrix.mulVec, dotProduct, A, b] at hu hn
        linarith
      · have hs := hx (some S)
        simp [Matrix.mulVec, dotProduct, A, b] at hs
        linarith
    obtain ⟨y, hy, z, hzero, hlt⟩ :=
      (Matrix.not_exists_mulVec_le_and_mulVec_eq_iff A b (0 : Matrix (Fin 0) ι ℝ) 0).mp hne
    have hcover (i : ι) : ∑ S : Finset ι with i ∈ S, y (some S) = y none := by
      have hi := congrFun hzero i
      simp [Matrix.vecMul, dotProduct, Fintype.sum_option, A, mul_ite, ← sum_filter] at hi
      linarith
    have hbound := sum_mul_le_of_cover h (fun S ↦ y (some S)) (fun S ↦ hy (some S))
      (y none) (hy none) hcover
    simp [dotProduct, Fintype.sum_option, b, Finset.sum_neg_distrib] at hlt
    linarith

/-! The majority game violates the balanced inequality, whereas unanimity on two players
satisfies it. The final example checks the empty-player boundary of the theorem. -/

example :
    ¬ (core (fun S : Finset (Fin 3) ↦ if 2 ≤ S.card then (1 : ℝ) else 0)).Nonempty := by
  intro hcore
  have h := (core_nonempty_iff_forall_isBalanced _).mp hcore _
    (isBalanced_card (ι := Fin 3) (k := 2) (by decide) (by decide))
  have hsets : (univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  simp +decide [hsets, Finset.sum_insert] at h
  norm_num at h

example : (core (fun S : Finset (Fin 2) ↦ if S = univ then (1 : ℝ) else 0)).Nonempty := by
  apply (core_nonempty_iff_forall_isBalanced _).mpr
  intro w hw
  simpa [mul_ite] using hw.le_one (Finset.univ_nonempty : (univ : Finset (Fin 2)).Nonempty)

example (v : Finset Empty → ℝ) : (core v).Nonempty ↔ v ∅ = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h
    simpa using (sum_eq_of_mem_core hx).symm
  · intro h
    apply (core_nonempty_iff_forall_isBalanced v).mpr
    intro w _
    have hv : ∀ S : Finset Empty, v S = 0 :=
      fun S ↦ (congrArg v (Subsingleton.elim S ∅)).trans h
    simp [hv]

end TauCeti
