/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic

/-!
# Arithmetic Frobenius lifts are not geometric

Let `F` be a field, `O` the integral closure of `𝓞 F` in `F^alg` and `Q` a maximal ideal of `O`.
Two arithmetic Frobenius lifts `σ, τ ∈ G_F` at `Q` differ by an element of the inertia group:
`σ τ⁻¹ ∈ I_Q` is Mathlib's `IsArithFrobAt.mul_inv_mem_inertia`, applied as
`hσ.mul_inv_mem_inertia hτ` since `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime` and
`TauCeti.GaloisRep.inertiaGroup` are abbreviations of Mathlib's notions.

The inverse of an arithmetic Frobenius lift is never one. If `σ` and `σ⁻¹` both acted on
`O ⧸ Q` as `x ↦ x ^ q`, every element of `O ⧸ Q` would satisfy `x = x ^ (q²)`, while `O ⧸ Q` is
algebraically closed, hence infinite (`TauCeti.GaloisRep.isAlgClosure_quotient`). So the
arithmetic and geometric Frobenius conventions really differ.

These are Checks of ArithmeticGaloisRepresentations §2.1 (*Decomposition and inertia groups*).

## Main results

* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.not_inv`: `σ⁻¹` is not an arithmetic Frobenius
  at `Q`.
-/

public section

open NumberField

namespace TauCeti.GaloisRep.IsArithFrobAtIntegralPrime

variable {F : Type*} [Field F] {σ : Field.absoluteGaloisGroup F}
  {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}

/-- **The inverse of an arithmetic Frobenius is not an arithmetic Frobenius** at a maximal ideal
`Q` of `O`: otherwise every element of the infinite field `O ⧸ Q` would be a root of
`X ^ (q²) - X`. -/
theorem not_inv [Q.IsMaximal] (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ¬IsArithFrobAtIntegralPrime σ⁻¹ Q := by
  intro hσ'
  let _ := Ideal.Quotient.field Q
  have := (isAlgClosure_quotient (Q.under (𝓞 F)) Q).isAlgClosed
  set q := Nat.card (𝓞 F ⧸ Q.under (𝓞 F))
  -- In `O ⧸ Q`, both `σ` and `σ⁻¹` act as `x ↦ x ^ q`, so `x = (σ⁻¹ x) ^ q = x ^ (q * q)`.
  have hpow (z : integralClosure (𝓞 F) (AlgebraicClosure F) ⧸ Q) : z ^ (q * q) = z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [pow_mul]
    have h₁ := hσ'.mk_apply x
    have h₂ := hσ.mk_apply (σ⁻¹ • x)
    simp only [MulSemiringAction.toAlgHom_apply, smul_inv_smul] at h₁ h₂
    rw [← h₁, ← h₂]
  -- `q ≠ 1`, since `Q ∩ 𝓞 F` is a proper ideal, and `q ≠ 0`, so `2 ≤ q * q`.
  have hq1 : q ≠ 1 := by
    intro h
    have : Subsingleton (𝓞 F ⧸ Q.under (𝓞 F)) := (Nat.card_eq_one_iff_unique.mp h).1
    exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.Quotient.subsingleton_iff.mp this)
  have hge : 2 ≤ q * q := by
    have := hσ.card_pos
    nlinarith [show 2 ≤ q by omega]
  -- The roots of the nonzero polynomial `X ^ (q * q) - X` form a finite set.
  have hfin := Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_X_ne_zero (R := integralClosure (𝓞 F) (AlgebraicClosure F) ⧸ Q)
      (n := q * q) hge)
  refine Set.infinite_univ (hfin.subset fun z _ ↦ ?_)
  simp [Polynomial.IsRoot, hpow z]

end TauCeti.GaloisRep.IsArithFrobAtIntegralPrime
