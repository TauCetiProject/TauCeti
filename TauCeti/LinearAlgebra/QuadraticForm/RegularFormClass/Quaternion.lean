/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic

/-!
# The diagonal presentation of the norm form of a quaternion algebra

For nonzero elements `a`, `b` of a field `K`, the norm form of `ℍ[K,a,b]` is the diagonal form with
the unit weights `1, -a, -b, ab`. This file states this for `TauCeti.presentedForm`, so that results
about diagonal presentations and isometry classes of regular forms apply to norm forms.

## Main results

* `TauCeti.QuaternionAlgebra.equivalent_normForm_presentedForm`: the norm form of `ℍ[K,a,b]` is
  isometric to the form presented by the weights `1, -a, -b, ab`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter III, §2.
-/

public section

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K]

/-- The norm form of `ℍ[K,a,b]` is the form presented by the weights `1, -a, -b, ab` of the two-fold
Pfister form `⟨⟨a,b⟩⟩`. -/
theorem equivalent_normForm_presentedForm (a b : Kˣ) :
    (_root_.QuaternionAlgebra.normForm (a : K) 0 (b : K)).Equivalent
      (presentedForm ⟨4, ![1, -a, -b, a * b]⟩) := by
  have hw : (fun i ↦ ((![1, -a, -b, a * b] i : Kˣ) : K)) =
      ![(1 : K), -(a : K), -(b : K), (a : K) * b] := by
    funext i
    fin_cases i <;> simp
  rw [presentedForm_eq_weightedSumSquares_coe, hw]
  exact _root_.QuaternionAlgebra.equivalent_normForm_weightedSumSquares (a : K) (b : K)

end TauCeti.QuaternionAlgebra
