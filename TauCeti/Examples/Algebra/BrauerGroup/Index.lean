/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Quaternion
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Period
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Checks: period and index of the Hamilton quaternion class

* The Brauer class of Hamilton's quaternions `ℍ[ℝ]` has period and index `2`. The index is pinned
  between the period, which divides it, and the degree `[ℂ : ℝ] = 2` of a splitting field, which
  it divides.
* The class of `M₂(ℍ[ℝ])` is the same class, so it also has index `2`, although the algebra has
  degree `4`: the index is that of the division algebra in the class, not the degree of a
  representative.
* Over `ℂ` the class dies and its index drops to `1`, a divisor of `2`.
* The identity class has period and index `1`.

## References

* J.-L. Colliot-Thélène, *Algèbre simple centrale sur les corps de fonctions de deux variables
  (d'après A. J. de Jong)*, Séminaire Bourbaki, exposé 949 (2005), §2.2.
-/

public section

open scoped Quaternion

namespace TauCeti.Examples.BrauerGroupIndex

open TauCeti.BrauerGroup (mk baseChange)

/-- **Check.** The Brauer class of Hamilton's quaternions over `ℝ` has index `2`. -/
theorem index_mk_quaternion_real : BrauerGroup.index (mk (CSA.of ℝ ℍ[ℝ])) = 2 := by
  refine Nat.dvd_antisymm ?_ ?_
  · have h : baseChange ℝ ℂ (mk (CSA.of ℝ ℍ[ℝ])) = 1 := by
      rw [TauCeti.BrauerGroup.baseChange_eq_one_of_isAlgClosed, one_apply]
    simpa [Complex.finrank_real_complex] using BrauerGroup.index_dvd_finrank_of_baseChange_eq_one h
  · exact Quaternion.orderOf_mk_eq_two ▸ BrauerGroup.orderOf_dvd_index _

/-- **Check.** The Hamilton quaternion class over `ℝ` has period equal to its index. -/
example : orderOf (mk (CSA.of ℝ ℍ[ℝ])) = BrauerGroup.index (mk (CSA.of ℝ ℍ[ℝ])) := by
  rw [Quaternion.orderOf_mk_eq_two, index_mk_quaternion_real]

/-- **Check.** The class of `M₂(ℍ[ℝ])` has index `2`. -/
theorem index_mk_matrix_quaternion_real :
    BrauerGroup.index (mk (CSA.matrix (CSA.of ℝ ℍ[ℝ]) 2)) = 2 := by
  rw [TauCeti.BrauerGroup.mk_matrix, index_mk_quaternion_real]

/-- **Check.** The algebra `M₂(ℍ[ℝ])` has degree `4`, twice the index of its class. -/
theorem deg_matrix_quaternion_real : Algebra.deg ℝ (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 4 := by
  rw [Algebra.deg_matrix, Algebra.deg_eq_of_finrank_eq_sq (n := 2)
    (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)]

/-- **Check.** Over `ℂ` the Hamilton quaternion class has index `1`. -/
theorem index_baseChange_complex_mk_quaternion_real :
    BrauerGroup.index (baseChange ℝ ℂ (mk (CSA.of ℝ ℍ[ℝ]))) = 1 := by
  rw [TauCeti.BrauerGroup.baseChange_eq_one_of_isAlgClosed, one_apply,
    BrauerGroup.index_one]

/-- **Check.** The identity class has period and index `1`. -/
example :
    orderOf (1 : BrauerGroup.{0, 0} ℝ) = 1 ∧ BrauerGroup.index (1 : BrauerGroup.{0, 0} ℝ) = 1 :=
  ⟨orderOf_one, BrauerGroup.index_one⟩

end TauCeti.Examples.BrauerGroupIndex
