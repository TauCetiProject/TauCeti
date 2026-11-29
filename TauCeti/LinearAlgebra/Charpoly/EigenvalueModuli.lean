/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Eigenvalue moduli

For an endomorphism `T` of a finite-dimensional complex vector space, `T.eigenvalueModuli` lists
the moduli `|λ|` of the eigenvalues of `T`, that is of the roots of its characteristic
polynomial, with multiplicity, in decreasing order and padded with zeros, as a function
`ℕ → ℝ`. It is the counterpart for eigenvalues of `LinearMap.singularValues`, against which it
is compared by Weyl's majorant theorem.

The ordering is by modulus: for `diag(1, -2)` the eigenvalue moduli are `2, 1`.

## Main definitions

* `LinearMap.eigenvalueModuli T`: the decreasingly sorted, zero-padded eigenvalue moduli of `T`.

## Main results

* `LinearMap.eigenvalueModuli_nonneg`, `LinearMap.eigenvalueModuli_antitone`: the eigenvalue
  moduli are nonnegative and nonincreasing.
* `LinearMap.eigenvalueModuli_of_finrank_le`: they vanish from the dimension on.
* `LinearMap.exists_mem_roots_charpoly_eigenvalueModuli_eq`: below the dimension, each is the
  modulus of an eigenvalue.
* `LinearMap.eigenvalueModuli_eq_zero_of_isNilpotent`: a nilpotent endomorphism has all
  eigenvalue moduli `0`.

## References

* R. Bhatia, *Matrix Analysis*, Springer, 1997, notation before Theorem II.3.6, p. 42.
* R. A. Horn, C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Theorem 3.3.2, p. 171.
-/

public section

open Module Polynomial

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The moduli of the eigenvalues of `T`, with multiplicity, in decreasing order and
zero-padded: the analogue for complex eigenvalues of `LinearMap.singularValues`. -/
noncomputable def eigenvalueModuli (T : E →ₗ[ℂ] E) (i : ℕ) : ℝ :=
  ((T.charpoly.roots.map (‖·‖)).sort (· ≥ ·)).getD i 0

variable (T : E →ₗ[ℂ] E)

/-- The defining formula of the eigenvalue moduli. -/
theorem eigenvalueModuli_def (i : ℕ) :
    T.eigenvalueModuli i = ((T.charpoly.roots.map (‖·‖)).sort (· ≥ ·)).getD i 0 := (rfl)

/-- The sorted list of eigenvalue moduli has one entry for each dimension. -/
theorem length_sort_map_norm_roots_charpoly :
    ((T.charpoly.roots.map (‖·‖)).sort (· ≥ ·)).length = finrank ℂ E := by
  rw [Multiset.length_sort, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree,
    charpoly_natDegree]

/-- The eigenvalue moduli vanish from the dimension on. -/
theorem eigenvalueModuli_of_finrank_le {i : ℕ} (hi : finrank ℂ E ≤ i) :
    T.eigenvalueModuli i = 0 := by
  rw [eigenvalueModuli_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none ((length_sort_map_norm_roots_charpoly T).trans_le hi), Option.getD_none]

/-- Below the dimension, each eigenvalue modulus is the modulus of a root of the characteristic
polynomial, that is of an eigenvalue (`Module.End.hasEigenvalue_iff_isRoot_charpoly`). -/
theorem exists_mem_roots_charpoly_eigenvalueModuli_eq {i : ℕ} (hi : i < finrank ℂ E) :
    ∃ μ ∈ T.charpoly.roots, T.eigenvalueModuli i = ‖μ‖ := by
  rw [← length_sort_map_norm_roots_charpoly T] at hi
  have hmem := List.getElem_mem hi
  rw [Multiset.mem_sort, Multiset.mem_map] at hmem
  obtain ⟨μ, hμ, hμi⟩ := hmem
  exact ⟨μ, hμ, by rw [eigenvalueModuli_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some, hμi]⟩

/-- The eigenvalue moduli are nonnegative. -/
theorem eigenvalueModuli_nonneg (i : ℕ) : 0 ≤ T.eigenvalueModuli i := by
  rcases lt_or_ge i (finrank ℂ E) with hi | hi
  · obtain ⟨μ, -, hμ⟩ := T.exists_mem_roots_charpoly_eigenvalueModuli_eq hi
    exact hμ ▸ norm_nonneg μ
  · exact (T.eigenvalueModuli_of_finrank_le hi).ge

/-- The eigenvalue moduli are nonincreasing. -/
theorem eigenvalueModuli_antitone : Antitone T.eigenvalueModuli := by
  intro i j hij
  rcases lt_or_ge j (finrank ℂ E) with hj | hj
  · rw [← length_sort_map_norm_roots_charpoly T] at hj
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    rw [eigenvalueModuli_def, eigenvalueModuli_def, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hij.trans hj), Option.getD_some, Option.getD_some]
    exact List.pairwise_iff_getElem.1 (Multiset.pairwise_sort _ _) i j (hij.trans hj) hj hij
  · exact (T.eigenvalueModuli_of_finrank_le hj).trans_le (T.eigenvalueModuli_nonneg i)

/-- A nilpotent endomorphism has all eigenvalue moduli `0`, although its singular values need
not vanish. -/
theorem eigenvalueModuli_eq_zero_of_isNilpotent {T : E →ₗ[ℂ] E} (hT : IsNilpotent T) (i : ℕ) :
    T.eigenvalueModuli i = 0 := by
  rcases lt_or_ge i (finrank ℂ E) with hi | hi
  · obtain ⟨μ, hμ, hμi⟩ := T.exists_mem_roots_charpoly_eigenvalueModuli_eq hi
    rw [hT.charpoly_eq_X_pow_finrank, roots_X_pow, Multiset.mem_nsmul] at hμ
    rw [hμi, Multiset.mem_singleton.1 hμ.2, norm_zero]
  · exact T.eigenvalueModuli_of_finrank_le hi

end LinearMap
