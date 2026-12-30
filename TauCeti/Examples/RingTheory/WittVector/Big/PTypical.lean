/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.CharP.Invertible
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.WittVector.Big.PTypical.Decomposition

/-!
# Checks for the `p`-typical decomposition of big Witt vectors

For `S = {1, 3}` and `p = 2` the decomposition over `ℤ` is `x ↦ (x_1, x_1 ^ 3 + 3 x_3)`. It is
injective, and its image misses `(0, 1)`, so the elements of `S` prime to `p` have to be units. The
hypothesis holds for every truncation set over a ring of characteristic `p` and over a
`ℤ_p`-algebra.
-/

open TauCeti BigWitt BigWittVector TruncationSet

/-- The decomposition over `ℤ` for `S = {1, 3}` and `p = 2` is injective. -/
example : Function.Injective (pTypicalDecomposition (S := divisors 3) (R := ℤ) 2) :=
  pTypicalDecomposition_injective fun _ hd ↦
    .of_ne_zero (Nat.cast_ne_zero.2 (ne_zero_of_mem hd))

/-- It is not surjective. -/
example : ¬ Function.Surjective (pTypicalDecomposition (S := divisors 3) (R := ℤ) 2) := by
  intro h
  obtain ⟨x, hx⟩ := h fun d ↦ if (d : ℕ) = 1 then 0 else 1
  have h₁ : (1 : ℕ) ∈ (divisors 3).withoutMultiples {2} := by simp
  have h₃ : (3 : ℕ) ∈ (divisors 3).withoutMultiples {2} := by simp
  have hcoeff {d : ℕ} (hd : d ∈ divisors 3) :
      (pTypicalComponent 2 d x).coeff 1 = ghostPolynomial d x.coeff := by
    rw [← coeff_one_frobenius d hd]
    simpa using coeff_pTypicalComponent_pow (p := 2) d 0 x
  have hx₁ : x.coeff 1 = 0 := by
    simpa [hcoeff] using congrArg (fun y ↦ y.coeff 1) (congrFun hx ⟨1, h₁⟩)
  have hx₃ : x.coeff 1 ^ 3 + 3 * x.coeff 3 = 1 := by
    simpa [hcoeff, ghostPolynomial_prime Nat.prime_three] using
      congrArg (fun y ↦ y.coeff 1) (congrFun hx ⟨3, h₃⟩)
  rw [hx₁] at hx₃
  omega

/-- The component of `V_3 y` at `3` is `3` times the component of `y` at `1`. -/
example (y : BigWittVector (divisors 3 / 3) ℤ) : pTypicalComponent 2 (3 * 1) (verschiebung 3 y) =
    3 * restrict ((divisors 3).pTypicalPart_div 2 3 1).ge (pTypicalComponent 2 1 y) :=
  pTypicalComponent_verschiebung_mul 3 1 y

/-- If `p ∤ d` and `d * p ∉ S`, the component of `V_p y` at `d` vanishes. -/
example (S : TruncationSet) (p d : ℕ) [Fact p.Prime] (hd : ¬ p ∣ d) (hdp : d * p ∉ S)
    (y : BigWittVector (S / p) ℤ) : pTypicalComponent p d (verschiebung p y) = 0 := by
  refine pTypicalComponent_verschiebung_eq_zero (fun j hj h ↦ ?_) y
  rcases j with _ | j
  · exact hd (by simpa using h)
  · exact hdp (S.mem_of_dvd hj (Nat.mul_dvd_mul_left d (dvd_pow_self p j.succ_ne_zero)))

/-- In characteristic `p`, the big Witt vectors indexed by a finite truncation set are a product of
truncated `p`-typical Witt vectors. -/
noncomputable example (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]
    (S : TruncationSet) (hS : (S : Set ℕ).Finite) : BigWittVector S R ≃+*
      ∀ d : S.withoutMultiples {p}, TruncatedWittVector p (S.pTypicalLength p d) R :=
  pTypicalTruncatedEquiv (fun _ _ _ ↦ mul_pow_mem_iff hp.out.ne_one hS)
    fun _ hd ↦ (CharP.isUnit_natCast_iff hp.out).2 ((mem_withoutMultiples.1 hd).2 p rfl)

/-- Over a `ℤ_p`-algebra, the big Witt vectors indexed by all positive integers are a product of
copies of the `p`-typical Witt vectors. -/
noncomputable example (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    BigWittVector ⊤ R ≃+* ((⊤ : TruncationSet).withoutMultiples {p} → WittVector p R) :=
  pTypicalWittVectorEquiv
    (fun _ hd j ↦ mem_top.2 (Nat.mul_pos (pos_of_mem hd) (pow_pos hp.out.pos j)))
    fun d hd ↦ by
      have hdp : IsUnit (d : ℤ_[p]) := PadicInt.isUnit_iff.2 <|
        PadicInt.norm_natCast_eq_one_iff.2 <|
          hp.out.coprime_iff_not_dvd.2 ((mem_withoutMultiples.1 hd).2 p rfl)
      simpa using hdp.map (algebraMap ℤ_[p] R)
