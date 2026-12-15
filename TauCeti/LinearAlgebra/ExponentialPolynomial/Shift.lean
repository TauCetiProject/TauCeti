/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots

/-!
# Independence of exponential polynomials

Sequences of the form `n ↦ a ^ n * p.eval n` are generalized eigenvectors
of the shift with eigenvalue `a`. For distinct nonzero bases these
sequences are independent, so their sum determines each polynomial.
-/

@[expose] public section

open Polynomial Module

namespace ExponentialPolynomial

variable {K : Type*} [Field K]

/-- The shift on sequences. -/
def shift : End K (ℕ → K) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication by an exponential puts polynomial sequences in the
generalized eigenspace of the shift with the given eigenvalue. -/
theorem mem_maxGenEigenspace_shift (a : K) (p : K[X]) :
    (fun n : ℕ ↦ a ^ n * p.eval (n : K)) ∈ shift.maxGenEigenspace a := by
  induction p using (InvImage.wf (fun p : K[X] ↦ degree p) wellFounded_lt).induction with
  | h p ih =>
    by_cases hp : p = 0
    · convert (shift.maxGenEigenspace a).zero_mem using 1
      funext n
      simp [hp]
    have hd := degree_sub_lt_right (degree_taylor p 1) hp (leadingCoeff_taylor 1 p)
    have hm := ih (taylor 1 p - p) hd
    have he :
        (shift - a • 1 : End K (ℕ → K)) (fun n : ℕ ↦ a ^ n * p.eval (n : K)) =
          a • (fun n : ℕ ↦ a ^ n * (taylor 1 p - p).eval (n : K)) := by
      funext n
      change a ^ (n + 1) * p.eval (↑(n + 1) : K) - a * (a ^ n * p.eval (n : K)) =
        a * (a ^ n * (taylor 1 p - p).eval (n : K))
      rw [eval_sub, taylor_eval, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    have hs : _ ∈ shift.maxGenEigenspace a :=
      (shift.maxGenEigenspace a).smul_mem
        (x := fun n : ℕ ↦ a ^ n * (taylor 1 p - p).eval (n : K)) a hm
    rw [← he, End.mem_maxGenEigenspace] at hs
    obtain ⟨k, hk⟩ := hs
    exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨k + 1, by rw [pow_succ]; exact hk⟩

/-- Distinct nonzero bases make the polynomial coefficients unique. -/
theorem eq_zero_of_sum_pow_mul_eval [CharZero K] {ι : Type*} (s : Finset ι)
    {a : ι → K} (ha : Set.InjOn a s) (hn : ∀ i ∈ s, a i ≠ 0)
    (p : ι → K[X]) (he : ∀ n : ℕ, ∑ i ∈ s, a i ^ n * (p i).eval (n : K) = 0) :
    ∀ i ∈ s, p i = 0 := by
  let f := fun i (n : ℕ) ↦ a i ^ n * (p i).eval (n : K)
  have hf : ∑ i ∈ s, f i = 0 := by
    funext n
    rw [Finset.sum_apply]
    exact he n
  have ha' : Function.Injective (fun i : s ↦ a i) :=
    fun i j e ↦ Subtype.ext (ha i.property j.property e)
  have hs : ∑ i : s, f i = 0 := by
    rw [← Finset.attach_eq_univ, Finset.sum_attach, hf]
  have hi := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    ((shift (K := K)).independent_maxGenEigenspace.comp ha') Finset.univ (fun i : s ↦ f i)
    (fun _ _ ↦ mem_maxGenEigenspace_shift _ _) hs
  intro i h
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, eval_zero]
  exact (mul_eq_zero.mp (congrFun (hi ⟨i, h⟩ (Finset.mem_univ _)) n)).resolve_left
    (pow_ne_zero _ (hn i h))

/-- Distinct exponential sequences are independent. -/
theorem eq_zero_of_sum_pow_mul (s : Finset K) (a : K → K)
    (he : ∀ n : ℕ, ∑ i ∈ s, i ^ n * a i = 0) : ∀ i ∈ s, a i = 0 := by
  let f := fun i (n : ℕ) ↦ i ^ n * a i
  have hf : ∑ i ∈ s, f i = 0 := by
    funext n
    rw [Finset.sum_apply]
    exact he n
  have hi := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    ((shift (K := K)).independent_maxGenEigenspace) s f
    (fun i _ ↦ by simpa [f] using mem_maxGenEigenspace_shift i (C (a i))) hf
  intro i h
  simpa [f] using congrFun (hi i h) 0

end ExponentialPolynomial
