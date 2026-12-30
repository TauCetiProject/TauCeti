/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.NoncommRing
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.FlagSymmetry

/-!
# The cd-index of an Eulerian poset of rank at most four

Let `P` be a finite bounded Eulerian poset, graded so that its least element has grade `0`
(`GradeMinOrder ℕ P`), of rank `n ≤ 4`. The numbers `W_i` of elements of grade `i` determine the
cd-index `Φ_P`:

* `Φ_P = 1` for `n ≤ 1`, and `Φ_P = c` for `n = 2`;
* `Φ_P = c² + (W₁ - 2) d` for `n = 3`;
* `Φ_P = c³ + (W₃ - 2) cd + (W₁ - 2) dc` for `n = 4`.

The number `W_i` is the value `flagF P {i}` of the flag f-vector (`TauCeti.flagF_singleton`). For
the face poset of a polyhedron, `n = 4`, `W₁` is the number of vertices and `W₃` the number of
faces: the octahedron has cd-index `c³ + 6cd + 4dc`, and the cube `c³ + 4cd + 6dc`.

As an application we compute the cd-indices of the boolean algebras of rank `2`, `3` and `4`, which
are `c`, `c² + d` and `c³ + 2cd + 2dc`.

## Main results

* `TauCeti.IsEulerian.cdIndex_of_grade_top_eq_two`,
  `TauCeti.IsEulerian.cdIndex_of_grade_top_eq_three` and
  `TauCeti.IsEulerian.cdIndex_of_grade_top_eq_four`: the cd-index in ranks `2`, `3` and `4`.
* `TauCeti.cdIndex_finset_of_card_eq_two`, `TauCeti.cdIndex_finset_of_card_eq_three` and
  `TauCeti.cdIndex_finset_of_card_eq_four`: the cd-index of a boolean algebra.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Section 3.17.
* M. M. Bayer and A. Klapper, *A new index for polytopes*, Discrete Comput. Geom. 6 (1991), 33–47.
-/

public section

namespace TauCeti

open Finset FreeAlgebra

/-- The cd-index of a graded poset of rank at most `1` is `1`. -/
theorem cdIndex_of_grade_top_le_one {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    [OrderTop P] (hn : grade ℕ (⊤ : P) ≤ 1) (R : Type*) [CommRing R] : cdIndex P R = 1 := by
  have hIoo : Ioo 0 (grade ℕ (⊤ : P)) = ∅ := by
    rwa [← coe_eq_empty, coe_Ioo, Order.Ioo_eq_empty_iff_le_succ]
  refine cdIndex_eq_of_cdSubst_eq ?_
  rw [abIndex_def, hIoo]
  simp [Nat.sub_eq_zero_of_le hn]

namespace IsEulerian

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [BoundedOrder P]
  [GradeMinOrder ℕ P]

/-- The cd-index of a finite bounded Eulerian poset of rank `2`, with `grade ℕ ⊥ = 0`, is `c`. -/
theorem cdIndex_of_grade_top_eq_two (hP : IsEulerian P) (hn : grade ℕ (⊤ : P) = 2) (R : Type*)
    [CommRing R] : cdIndex P R = ι R 0 := by
  have h₁ := hP.flagH_compl (S := ∅) (empty_subset _)
  rw [hn, show Ioo 0 2 \ ∅ = {1} by decide, flagH_empty] at h₁
  refine cdIndex_eq_of_cdSubst_eq ?_
  rw [abIndex_def, hn, show (Ioo 0 2).powerset = {∅, {1}} by decide, sum_pair (by decide)]
  simp [abWord_def, h₁]

/-- The cd-index of a finite bounded Eulerian poset of rank `3`, with `grade ℕ ⊥ = 0` and with `W₁`
elements of grade `1`, is `c² + (W₁ - 2) d`. -/
theorem cdIndex_of_grade_top_eq_three (hP : IsEulerian P) (hn : grade ℕ (⊤ : P) = 3) (R : Type*)
    [CommRing R] : cdIndex P R = ι R 0 ^ 2 + ((flagF P {1} : R) - 2) • ι R 1 := by
  have h₁₂ := hP.flagH_compl (S := ∅) (empty_subset _)
  have h₂ := hP.flagH_compl (S := {1}) (by rw [hn]; decide)
  rw [hn, show Ioo 0 3 \ ∅ = {1, 2} by decide, flagH_empty] at h₁₂
  rw [hn, show Ioo 0 3 \ {1} = {2} by decide, flagH_singleton P 1] at h₂
  -- The four terms are those of `∅`, `{2}`, `{1}` and `{1, 2}`, in this order.
  have hab : abIndex P R =
      ι R 0 * ι R 0 + ((flagF P {1} : R) - 1) • (ι R 0 * ι R 1) +
        (((flagF P {1} : R) - 1) • (ι R 1 * ι R 0) + ι R 1 * ι R 1) := by
    rw [abIndex_def, hn, show Ioo 0 3 = {1, 2} by decide]
    simp [sum_powerset_insert, show ({2} : Finset ℕ).powerset = {∅, {2}} by decide, abWord_def,
      show List.Ico 1 3 = [1, 2] by decide, h₁₂, h₂, flagH_singleton, Algebra.smul_def]
  refine cdIndex_eq_of_cdSubst_eq ?_
  simp only [hab, map_add, map_pow, map_mul, cdSubst_ι_zero, cdSubst_ι_one, Algebra.smul_def,
    map_sub, map_natCast, map_ofNat, map_one]
  noncomm_ring

/-- The cd-index of a finite bounded Eulerian poset of rank `4`, with `grade ℕ ⊥ = 0` and with `W₁`
elements of grade `1` and `W₃` elements of grade `3`, is `c³ + (W₃ - 2) cd + (W₁ - 2) dc`. -/
theorem cdIndex_of_grade_top_eq_four (hP : IsEulerian P) (hn : grade ℕ (⊤ : P) = 4) (R : Type*)
    [CommRing R] :
    cdIndex P R = ι R 0 ^ 3 + ((flagF P {3} : R) - 2) • (ι R 0 * ι R 1) +
      ((flagF P {1} : R) - 2) • (ι R 1 * ι R 0) := by
  have : Nontrivial P := ⟨⊥, ⊤, fun h => by simp [← h] at hn⟩
  -- By symmetry, the flag h-vector is determined by its values at `∅`, `{1}`, `{2}` and `{3}`.
  have h₁₂₃ := hP.flagH_compl (S := ∅) (empty_subset _)
  have h₂₃ := hP.flagH_compl (S := {1}) (by rw [hn]; decide)
  have h₁₃ := hP.flagH_compl (S := {2}) (by rw [hn]; decide)
  have h₁₂ := hP.flagH_compl (S := {3}) (by rw [hn]; decide)
  rw [hn, show Ioo 0 4 \ ∅ = {1, 2, 3} by decide, flagH_empty] at h₁₂₃
  rw [hn, show Ioo 0 4 \ {1} = {2, 3} by decide, flagH_singleton P 1] at h₂₃
  rw [hn, show Ioo 0 4 \ {3} = {1, 2} by decide, flagH_singleton P 3] at h₁₂
  -- By the Euler relation, the value at `{2}` is determined by the values at `{1}` and `{3}`.
  have hbot : flagF P {0} = 1 := by
    simpa using flagF_insert_grade (x := (⊥ : P)) (fun _ => .inr bot_le) ∅
  have htop : flagF P {4} = 1 := by
    simpa [hn] using flagF_insert_grade (x := (⊤ : P)) (fun _ => .inl le_top) ∅
  have h₂ : flagH P {2} = flagF P {1} + flagF P {3} - 3 := by
    have h := hP.sum_range_neg_one_pow_mul_flagF_singleton
    simp only [hn, sum_range_succ, range_zero, sum_empty, zero_add, hbot, htop] at h
    norm_num at h
    rw [flagH_singleton]
    linarith
  rw [h₂, hn, show Ioo 0 4 \ {2} = {1, 3} by decide] at h₁₃
  -- The eight terms are those of `∅`, `{3}`, `{2}`, `{2, 3}`, `{1}`, `{1, 3}`, `{1, 2}` and
  -- `{1, 2, 3}`, in this order.
  have hab : abIndex P R =
      ι R 0 * (ι R 0 * ι R 0) + ((flagF P {3} : R) - 1) • (ι R 0 * (ι R 0 * ι R 1)) +
        (((flagF P {1} : R) + flagF P {3} - 3) • (ι R 0 * (ι R 1 * ι R 0)) +
          ((flagF P {1} : R) - 1) • (ι R 0 * (ι R 1 * ι R 1))) +
      (((flagF P {1} : R) - 1) • (ι R 1 * (ι R 0 * ι R 0)) +
          ((flagF P {1} : R) + flagF P {3} - 3) • (ι R 1 * (ι R 0 * ι R 1)) +
        (((flagF P {3} : R) - 1) • (ι R 1 * (ι R 1 * ι R 0)) +
          ι R 1 * (ι R 1 * ι R 1))) := by
    rw [abIndex_def, hn, show Ioo 0 4 = {1, 2, 3} by decide]
    simp [sum_powerset_insert, show ({3} : Finset ℕ).powerset = {∅, {3}} by decide, abWord_def,
      show List.Ico 1 4 = [1, 2, 3] by decide, h₁₂₃, h₂₃, h₁₃, h₁₂, h₂, flagH_singleton,
      Algebra.smul_def, map_ofNat]
  refine cdIndex_eq_of_cdSubst_eq ?_
  simp only [hab, map_add, map_pow, map_mul, cdSubst_ι_zero, cdSubst_ι_one,
    Algebra.smul_def, map_sub, map_natCast, map_ofNat, map_one]
  noncomm_ring

end IsEulerian

section Finset

variable {α : Type*} [Fintype α]

/-- The cd-index of the boolean algebra of subsets of a two-element set is `c`. -/
theorem cdIndex_finset_of_card_eq_two (hα : Fintype.card α = 2) (R : Type*) [CommRing R] :
    cdIndex (Finset α) R = ι R 0 := by
  classical
  exact (isEulerian_finset α).cdIndex_of_grade_top_eq_two (by simpa using hα) R

/-- The cd-index of the boolean algebra of subsets of a three-element set is `c² + d`. -/
theorem cdIndex_finset_of_card_eq_three (hα : Fintype.card α = 3) (R : Type*) [CommRing R] :
    cdIndex (Finset α) R = ι R 0 ^ 2 + ι R 1 := by
  classical
  rw [(isEulerian_finset α).cdIndex_of_grade_top_eq_three (by simpa using hα),
    flagF_finset_singleton, hα]
  norm_num

/-- The cd-index of the boolean algebra of subsets of a four-element set is `c³ + 2cd + 2dc`. -/
theorem cdIndex_finset_of_card_eq_four (hα : Fintype.card α = 4) (R : Type*) [CommRing R] :
    cdIndex (Finset α) R = ι R 0 ^ 3 + 2 * (ι R 0 * ι R 1) + 2 * (ι R 1 * ι R 0) := by
  classical
  rw [(isEulerian_finset α).cdIndex_of_grade_top_eq_four (by simpa using hα),
    flagF_finset_singleton, flagF_finset_singleton, hα]
  norm_num [Nat.choose, two_smul, two_mul]

end Finset

end TauCeti
