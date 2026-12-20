/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial

public import TauCeti.LinearAlgebra.ExponentialPolynomial.RealPath

/-!
# The unipotent factor

A matrix is unipotent when each entry of its natural powers is a
polynomial in the exponent. Apply this criterion to the additive
coordinate of the character family.
-/

public section

open Matrix Module Polynomial

namespace TauCeti.ExponentialPolynomial

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private theorem shift_sub_pow (A : Matrix ι ι K) (i j : ι) (d : ℕ) :
    ((LinearMap.funLeft K K Nat.succ - 1) ^ d) (fun n ↦ (A ^ n) i j) =
      fun n ↦ (A ^ n * (A - 1) ^ d) i j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    funext n
    change (A ^ (n + 1) * (A - 1) ^ d) i j - (A ^ n * (A - 1) ^ d) i j =
      (A ^ n * (A - 1) ^ (d + 1)) i j
    rw [pow_succ A, pow_succ' (A - 1), ← mul_assoc, mul_sub, mul_one, sub_mul,
      Matrix.sub_apply]

/-- Polynomial entries of the powers imply unipotence. -/
theorem isNilpotent_sub_one_of_pow (A : Matrix ι ι K)
    (hp : ∀ i j, ∃ p : K[X], ∀ n : ℕ, (A ^ n) i j = p.eval (n : K)) :
    IsNilpotent (A - 1) := by
  have hm (k : ι × ι) : (fun n : ℕ ↦ (A ^ n) k.1 k.2) ∈
      Module.End.maxGenEigenspace (LinearMap.funLeft K K Nat.succ) (1 : K) := by
    obtain ⟨p, he⟩ := hp k.1 k.2
    simpa only [he, one_pow, mul_one] using p.eval_mul_pow_mem_maxGenEigenspace 1
  choose d hd using fun k ↦ (End.mem_maxGenEigenspace _ _ _).mp (hm k)
  let D := Finset.univ.sup d
  refine ⟨D, Matrix.ext fun i j ↦ ?_⟩
  have hle : d (i, j) ≤ D := Finset.le_sup (f := d) (Finset.mem_univ _)
  have he : ((LinearMap.funLeft K K Nat.succ - 1) ^ D)
      (fun n ↦ (A ^ n) i j) = 0 := by
    have hk := hd (i, j)
    rw [one_smul] at hk
    exact (LinearMap.funLeft K K Nat.succ - 1).iterateKer.monotone hle hk
  rw [shift_sub_pow] at he
  simpa using congrFun he 0

private theorem Regular.translation_pow {f : Point → ℂ} (hf : Regular f) (t : ℝ) :
    ∃ p : ℂ[X], ∀ n : ℕ, f (translation t ^ n) = p.eval (n : ℂ) := by
  induction hf with
  | atom a p =>
    refine ⟨p.comp (X * C (t : ℂ)), fun n ↦ ?_⟩
    simp [eval_comp, mul_comm (t : ℂ)]
  | add _ _ ih jh =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := jh
    exact ⟨p + q, fun n ↦ by simp only [hp, hq, eval_add]⟩

/-- Every element of the additive path is unipotent. -/
theorem isNilpotent_of_translation {F : Point →* Matrix ι ι ℂ} (hf : IsRegularMatrixFamily F)
    {t : ℝ} {x : GeneralLinearGroup ι ℝ}
    (hx : Complex.ofRealHom.mapMatrix x.val = F (translation t)) :
    IsNilpotent (x.val - 1) := by
  have h : IsNilpotent (F (translation t) - 1) := by
    apply isNilpotent_sub_one_of_pow
    intro i j
    obtain ⟨p, hp⟩ := ((isRegularMatrixFamily_iff.mp hf) i j).translation_pow t
    exact ⟨p, fun n ↦ by rw [← map_pow F, hp]⟩
  obtain ⟨k, hk⟩ := h
  have hinj : Function.Injective (Complex.ofRealHom.mapMatrix (m := ι)) :=
    Matrix.map_injective Complex.ofReal_injective
  refine ⟨k, hinj ?_⟩
  rw [map_pow, map_sub, hx, map_one, map_zero]
  exact hk

end TauCeti.ExponentialPolynomial
