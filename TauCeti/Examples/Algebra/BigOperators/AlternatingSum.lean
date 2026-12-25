/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.EventuallyConst
public import TauCeti.Algebra.BigOperators.AlternatingSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int

/-!
# Signed sums of small graded families, and a family without a signed sum

These examples test `TauCeti.finiteEulerSum`, the signed sum `∑_{n ∈ s} (-1)ⁿ aₙ` of a `ℤ`-graded
family over an explicit finite set `s` of degrees.

* The sign is attached to the degree. The family with values `a`, `b` in degrees `0`, `1` has
  signed sum `a - b`, and the same family moved to degrees `1`, `2` has signed sum `b - a`. The
  unsigned sum is `a + b` for both.
* The value depends on the family and not on the declared support: the two values above are found
  over every finite set of degrees containing the support.
* A family with infinite support has no signed sum. For `a ≠ 0`, the signed sums of the constant
  family `a` over the intervals `[0, n]` alternate between `a` and `0`, and no value is taken by
  the signed sums over all sufficiently large finite sets of degrees
  (`TauCeti.AlternatingSumExamples.not_eventuallyConst_finiteEulerSum_const`). Mathlib's `finsum`
  of the signed family is nevertheless `0`, and so is the value of Mathlib's
  `GradedObject.eulerChar` on the graded module equal to `V` in every degree, whatever the rank of
  `V`. For `V` of nonzero rank that value is a default, not an Euler characteristic.
-/

public section

open Filter

namespace TauCeti.AlternatingSumExamples

variable {G : Type*} [AddCommGroup G]

/-! ### A family supported in two consecutive degrees -/

/-- The family with value `a` in degree `0` and `b` in degree `1` has signed sum `a - b`, over
every finite set of degrees containing `0` and `1`. -/
theorem finiteEulerSum_single_zero_add_single_one (a b : G) {s : Finset ℤ} (hs : {0, 1} ⊆ s) :
    finiteEulerSum (Pi.single 0 a + Pi.single 1 b) s = a - b := by
  rw [← finiteEulerSum_eq_of_eq_zero (s := {0, 1}) _ (fun n _ hn ↦ by simp_all)
    fun n hn hns ↦ absurd (hs hn) hns]
  simp [finiteEulerSum_def, sub_eq_add_neg]

/-- The family with value `a` in degree `1` and `b` in degree `2` has signed sum `b - a`, over
every finite set of degrees containing `1` and `2`: moving a family by one degree changes the sign
of its signed sum. -/
theorem finiteEulerSum_single_one_add_single_two (a b : G) {s : Finset ℤ} (hs : {1, 2} ⊆ s) :
    finiteEulerSum (Pi.single 1 a + Pi.single 2 b) s = b - a := by
  rw [← finiteEulerSum_eq_of_eq_zero (s := {1, 2}) _ (fun n _ hn ↦ by simp_all)
    fun n hn hns ↦ absurd (hs hn) hns]
  simp [finiteEulerSum_def, Int.negOnePow_even 2 even_two, neg_add_eq_sub]

/-- Without the signs, the two families have the same sum `a + b`. -/
example (a b : G) :
    ∑ n ∈ {0, 1}, (Pi.single 0 a + Pi.single 1 b : ℤ → G) n = a + b ∧
      ∑ n ∈ {1, 2}, (Pi.single 1 a + Pi.single 2 b : ℤ → G) n = a + b := by
  simp

/-! ### The constant family -/

/-- The signed sum of the constant family `a` over the degrees `0, …, n` is `a` for even `n` and
`0` for odd `n`. -/
theorem finiteEulerSum_const_Icc (a : G) (n : ℕ) :
    finiteEulerSum (fun _ ↦ a) (Finset.Icc 0 (n : ℤ)) = if Even n then a else 0 := by
  induction n with
  | zero => simp [finiteEulerSum_def]
  | succ n ih =>
    rw [Nat.cast_succ, ← Order.succ_eq_add_one,
      ← Finset.insert_Icc_right_eq_Icc_succ ((Int.natCast_nonneg n).trans (Order.le_succ _)),
      finiteEulerSum_insert _ (by simp), ih]
    rcases Nat.even_or_odd n with hn | hn
    · simp [Int.negOnePow_odd _ hn.natCast.add_one, Nat.even_add_one, hn]
    · simp [Int.negOnePow_even _ hn.natCast.add_one, hn]

/-- **The constant family has no signed sum.** If `a ≠ 0`, the signed sums of the constant family
`a` do not have a common value over all sufficiently large finite sets of degrees. -/
theorem not_eventuallyConst_finiteEulerSum_const {a : G} (ha : a ≠ 0) :
    ¬ EventuallyConst (finiteEulerSum fun _ ↦ a) atTop := by
  rw [(atTop_basis (α := Finset ℤ)).eventuallyConst_iff]
  rintro ⟨s, -, hs⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  have h := hs _ (Set.mem_Ici.2 (Finset.subset_insert n s)) s Set.self_mem_Ici
  rw [finiteEulerSum_insert _ hn, add_eq_right] at h
  rcases Int.units_eq_one_or n.negOnePow with hu | hu <;> simp [hu, ha] at h

/-- Mathlib's `finsum` of the signed constant family is `0` for every `a`, although for `a ≠ 0` the
family has no signed sum (`not_eventuallyConst_finiteEulerSum_const`). -/
theorem finsum_negOnePow_smul_const (a : G) : ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • a = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hsupp : (Function.support fun n : ℤ ↦ (n.negOnePow : ℤ) • a) = Set.univ := by
      ext n
      simp [ha]
    exact finsum_of_infinite_support (hsupp ▸ Set.infinite_univ)

/-- Mathlib's Euler characteristic of the graded module equal to `V` in every degree is `0`, for
every module `V`. -/
theorem eulerChar_const {R : Type*} [Ring R] (V : ModuleCat R) :
    GradedObject.eulerChar (ComplexShape.up ℤ) (fun _ ↦ V) = 0 := by
  simpa [GradedObject.eulerChar] using finsum_negOnePow_smul_const (Module.finrank R V : ℤ)

/-- If the rank of `V` is nonzero, the value `0` in `eulerChar_const` is not a signed sum of ranks:
the signed sums of the ranks have no common value over all sufficiently large finite sets of
degrees. -/
example {R : Type*} [Ring R] (V : ModuleCat R) (hV : Module.finrank R V ≠ 0) :
    ¬ EventuallyConst (finiteEulerSum fun _ ↦ (Module.finrank R V : ℤ)) atTop :=
  not_eventuallyConst_finiteEulerSum_const (Nat.cast_ne_zero.2 hV)

end TauCeti.AlternatingSumExamples
