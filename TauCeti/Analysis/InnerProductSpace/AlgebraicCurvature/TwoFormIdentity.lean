/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The identity on skew two-form arrays

The alternating Kronecker product divided by two is the identity on skew arrays
when summing over all ordered pairs. In orthonormal coordinates it is half the
unit constant-curvature tensor.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators

namespace TauCeti.FourTensor

variable {I : Type*} [DecidableEq I]

/-- The identity on skew two-form arrays, with the full ordered-pair sum. -/
noncomputable def twoFormIdentity (a b c d : I) : ℝ :=
  ((if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0)) / 2

/-- The coefficient formula for the identity on ordered skew pairs. -/
theorem twoFormIdentity_def (a b c d : I) :
    twoFormIdentity a b c d =
      ((if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0)) / 2 := (rfl)

/-- The ordered-pair identity is skew in its first two indices. -/
lemma twoFormIdentity_antisymm_first (a b c d : I) :
    twoFormIdentity a b c d = -twoFormIdentity b a c d := by
  simp only [twoFormIdentity, and_comm]
  ring

/-- The ordered-pair identity is skew in its last two indices. -/
lemma twoFormIdentity_antisymm_last (a b c d : I) :
    twoFormIdentity a b c d = -twoFormIdentity a b d c := by
  dsimp only [twoFormIdentity]
  ring

/-- A repeated index in the first pair makes the two-form identity vanish. -/
@[simp] lemma twoFormIdentity_self_first (a c d : I) : twoFormIdentity a a c d = 0 := by
  simp [twoFormIdentity, and_comm]

/-- A repeated index in the last pair makes the two-form identity vanish. -/
@[simp] lemma twoFormIdentity_self_last (a b c : I) : twoFormIdentity a b c c = 0 := by
  simp [twoFormIdentity]

/-- Swapping the two ordered index pairs preserves the identity. -/
lemma twoFormIdentity_swap_pairs (a b c d : I) :
    twoFormIdentity a b c d = twoFormIdentity c d a b := by
  simp only [twoFormIdentity, eq_comm, and_comm]

/-- The ordered-pair identity satisfies the cyclic first Bianchi relation. -/
lemma twoFormIdentity_cyclic_eq_zero (a b c d : I) :
    twoFormIdentity a b c d + twoFormIdentity b c a d + twoFormIdentity c a b d = 0 := by
  simp only [twoFormIdentity, eq_comm, and_comm]
  ring

/-- Every coefficient of the ordered-pair identity has absolute value at most one. -/
lemma abs_twoFormIdentity_le_one (a b c d : I) :
    |twoFormIdentity a b c d| ≤ 1 := by
  unfold twoFormIdentity
  split_ifs <;> norm_num

/-- On an orthonormal family, the ordered-pair identity is half the unit
constant-curvature tensor. The factor compensates for summing both pair orientations. -/
theorem _root_.Orthonormal.twoFormIdentity_eq_constantCurvature_div_two
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {b : I → V} (hb : Orthonormal ℝ b) (a c d e : I) :
    twoFormIdentity a c d e = constantCurvature V ![b a, b c, b d, b e] / 2 := by
  rw [constantCurvature_apply]
  simp only [twoFormIdentity, orthonormal_iff_ite.mp hb, ite_and]
  split_ifs <;> ring

variable [Fintype I]

/-- Contracting the ordered-pair identity against a skew array returns that array. -/
lemma sum_twoFormIdentity_mul_eq_self (U : I → I → ℝ)
    (hU : ∀ a b, U a b = -U b a) (a b : I) :
    (∑ c, ∑ d, twoFormIdentity a b c d * U c d) = U a b := by
  simp only [twoFormIdentity, sub_div, sub_mul, Finset.sum_sub_distrib]
  simp only [ite_and, ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [hU b a]
  ring

/-- The identity quadratic on skew arrays is their ordered-pair sum of squares. -/
lemma sum_twoFormIdentity_mul_mul_eq_sum_sq (U : I → I → ℝ)
    (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d, twoFormIdentity a b c d * U a b * U c d) =
      ∑ a, ∑ b, (U a b) ^ 2 := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = U a b * ∑ c, ∑ d, twoFormIdentity a b c d * U c d := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [sum_twoFormIdentity_mul_eq_self U hU]; ring

end TauCeti.FourTensor
