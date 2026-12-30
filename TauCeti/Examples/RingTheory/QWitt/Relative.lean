/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.PNat.Basic
import TauCeti.RingTheory.LambdaRing.Arithmetic.FrobeniusLift
import TauCeti.RingTheory.LambdaRing.Arithmetic.MvPolynomial
import TauCeti.RingTheory.QWitt.Relative.Initial

/-!
# Checks for relative q-Witt vectors

Let `A = ℤ[T]` with its toric `Λ`-structure, `ψ_n(T) = T ^ n`.

* `qW_2(A/A)` is `A[q] / (q ^ 2 - 1)`, although the comparison map `c_2` from the absolute ring
  `qW_2(A)` to `A[q] / (q ^ 2 - 1)` is not surjective, see
  `TauCeti.Examples.RingTheory.QWitt.LambdaRing`.
* In `qW_2(A/A)` the coaction element `s_2(T)` is equal to `ψ_2(T) = T ^ 2`, and not to `T`.

For every algebra `R` over a `Λ`-ring `A`, the relative Frobenius `F_2` fixes the scalars `a ∈ A`,
where a `ψ_2`-semilinear map would send `a` to `ψ_2(a)`. Moreover `V_2(F_2(1)) = 1 + q` and
`F_2(V_2(1)) = 2`.
-/

open TauCeti ArithmeticLambdaStructure AdjoinRoot BigWitt TruncationSet RelativeQWittVector

-- `qW_2(A/A) ≃ A[q] / (q ^ 2 - 1)` sends the scalar `T` to `T`.
example : selfEquiv (int.mvPolynomial Unit) 2 (algebraMap (MvPolynomial Unit ℤ) _ (.X ())) =
    of _ (.X ()) :=
  (selfEquiv (int.mvPolynomial Unit) 2).commutes _

-- `s_2(T) = T ^ 2` in `qW_2(A/A)`, and this is not `T`.
example : ofQWitt (int.mvPolynomial Unit) 2 (MvPolynomial Unit ℤ)
      ((int.mvPolynomial Unit).qWittCoaction 2 _ (.X ())) =
    algebraMap (MvPolynomial Unit ℤ) _ (.X () ^ 2) := by
  rw [ofQWitt_qWittCoaction two_pos, mvPolynomial_adams_X, Nat.toPNat_coe]

example : algebraMap (MvPolynomial Unit ℤ)
      (RelativeQWittVector (int.mvPolynomial Unit) (2 : ℕ+) (MvPolynomial Unit ℤ)) (.X () ^ 2) ≠
    algebraMap (MvPolynomial Unit ℤ) _ (.X ()) := fun h ↦ by
  have h' := congrArg (AdjoinRoot.lift (RingHom.id (MvPolynomial Unit ℤ)) 1 (by simp))
    (congrArg (selfEquiv (int.mvPolynomial Unit) 2) h)
  rw [AlgEquiv.commutes, AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
    AdjoinRoot.lift_of] at h'
  have h2 := congrArg (MvPolynomial.eval fun _ ↦ (2 : ℤ)) h'
  norm_num at h2

-- `F_2` is `A`-linear, for every `Λ`-ring `A`.
example {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (Λ : ArithmeticLambdaStructure A)
    (h : 1 ∈ divisors 2) (a : A) :
    RelativeQWittVector.frobenius h (algebraMap A (RelativeQWittVector Λ 2 R) a) =
      algebraMap A _ a :=
  AlgHom.commutes _ a

-- `V_2(F_2(1)) = 1 + q` and `F_2(V_2(1)) = 2`.
example {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (Λ : ArithmeticLambdaStructure A)
    (h : 1 ∈ divisors 2) :
    verschiebung h (RelativeQWittVector.frobenius h (1 : RelativeQWittVector Λ 2 R)) =
      1 + q Λ 2 R := by
  simp [QCrys.qInteger_eq_sum, Finset.sum_range_succ]

example {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (Λ : ArithmeticLambdaStructure A)
    (h : 1 ∈ divisors 2) :
    RelativeQWittVector.frobenius h (verschiebung h (1 : RelativeQWittVector Λ 1 R)) = 2 := by
  rw [frobenius_verschiebung]
  simp
