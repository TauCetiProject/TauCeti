/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.LambdaRing.Arithmetic.MvPolynomial
import TauCeti.RingTheory.LambdaRing.Arithmetic.Perfection
import TauCeti.RingTheory.QWitt.LambdaRing

/-!
# Checks for q-Witt vectors of `Λ`-rings

The Adams operations of `ℤ` are the identity, so `c_m : qW_m(ℤ) → ℤ[q] / (q ^ m - 1)` is an
isomorphism with inverse `s_m`, and `c_2(V_2(1)) = 1 + q`. On the toric ring `ℤ[T]` the map `c_2` is
not surjective: at `q = -1` its image is `ψ_2(ℤ[T]) = ℤ[T²]`, which does not contain `T`. So the
bijectivity of `ψ_m` cannot be dropped.
-/

open TauCeti ArithmeticLambdaStructure AdjoinRoot BigWitt BigWittVector TruncationSet

-- `qW_m(ℤ) ≃ ℤ[q] / (q ^ m - 1)`, with inverse `s_m`.
example (m : ℕ+) : Function.Bijective (int.qComparison m) :=
  int.qComparison_bijective (isPerfect_int.bijective m)

example (m : ℕ+) (x : AdjoinRoot (Polynomial.X ^ (m : ℕ) - 1 : Polynomial ℤ)) :
    int.qComparison m (int.qCoaction m x) = x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  simp [AdjoinRoot.map_mk]

-- For `m = 1` the composite `c_1 ∘ s_1` is the identity, over every `Λ`-ring.
example {A : Type*} [CommRing A] (Λ : ArithmeticLambdaStructure A)
    (x : AdjoinRoot (Polynomial.X ^ ((1 : ℕ+) : ℕ) - 1 : Polynomial A)) :
    Λ.qComparison 1 (Λ.qCoaction 1 x) = x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  exact (Λ.qComparison_qCoaction 1 _).trans
    (by rw [AdjoinRoot.map_mk, Λ.adams_one, Polynomial.map_id])

-- `c_2(V_2(1)) = 1 + q`.
example (h : ((1 : ℕ+) : ℕ) ∈ divisors (2 : ℕ+)) :
    int.qComparison 2 (QWittVector.verschiebung h 1) = 1 + root _ := by
  rw [int.qComparison_verschiebung, map_one, xPowSubOneTransfer_one, PNat.one_coe, pow_one,
    QCrys.qInteger_eq_sum]
  exact (Finset.sum_range_succ _ 1).trans (by rw [Finset.sum_range_one, pow_zero, pow_one])

-- On `ℤ[T]` the class of `T` is not in the image of `c_2`. Setting `q = -1` sends the image of
-- `c_2` to the image of `ψ_2`, and if `ψ_2(f) = T`, then `f(1) = 1` and `f(1) = -1`.
example (x : QWittVector (2 : ℕ+) (MvPolynomial Unit ℤ)) :
    (int.mvPolynomial Unit).qComparison 2 x ≠ of _ (MvPolynomial.X ()) := fun hx ↦ by
  set Λ := int.mvPolynomial Unit
  let e : AdjoinRoot (Polynomial.X ^ ((2 : ℕ+) : ℕ) - 1 : Polynomial (MvPolynomial Unit ℤ)) →+*
      MvPolynomial Unit ℤ := AdjoinRoot.lift (RingHom.id _) (-1) (by simp)
  have he (y) : e (Λ.qComparison 2 y) ∈ (Λ.adams 2).range := by
    induction y using Λ.qWittVector_induction_on with
    | q_pow_mul n d h a =>
      rw [map_mul, map_pow, qComparison_q,
        qComparison_ofWitt_divisorsVerschiebung_truncatedCoaction, map_mul, map_pow, map_mul,
        QCrys.map_qInteger, map_pow, AdjoinRoot.lift_root, AdjoinRoot.lift_of]
      refine mul_mem (pow_mem (neg_mem (one_mem _)) n) ?_
      obtain hd | hd := (Nat.dvd_prime Nat.prime_two).1 (mem_divisors.1 h).1
      · simp [hd, QCrys.qInteger_eq_sum, Finset.sum_range_succ]
      · obtain rfl : d = 2 := PNat.eq hd
        exact mul_mem (by simp [QCrys.qInteger_eq_sum]) ⟨a, rfl⟩
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  obtain ⟨f, hf⟩ := he x
  rw [hx, AdjoinRoot.lift_of, RingHom.id_apply] at hf
  have hev (t : ℤ) : MvPolynomial.eval (fun _ ↦ t) (Λ.adams 2 f) =
      MvPolynomial.eval (fun _ ↦ t ^ 2) f := by
    simp [Λ, mvPolynomial_adams_apply, Pi.pow_def]
  have h1 := hev 1
  have h2 := hev (-1)
  rw [hf] at h1 h2
  norm_num at h1 h2
  lia
