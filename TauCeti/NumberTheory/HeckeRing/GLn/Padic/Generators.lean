/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.PolynomialRing

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion

/-!
# Hecke operators generating the spherical Hecke ring of `GL_n(ℚ_p)`

Let `K = GL_n(ℤ_p)`. For `r ≤ n` the Hecke operator `T_r` is the double coset of
`diag(p, …, p, 1, …, 1)` with `r` entries `p`. So `T_0 = 1`, and `T_n` is the central unit
`[K (p I) K]`. The double coset of the inverse matrix is `T_r' = T_n⁻¹ T_{n-r}`.

By the polynomial presentation of the integral local Hecke ring and the presentation of the
spherical Hecke ring as its localization away from `T_n`, the spherical Hecke ring over `ℤ` is
generated as a ring by `T_1, …, T_n` and `T_n' = T_n⁻¹`. The operators `T_1, …, T_n` alone do not
generate it for `n > 0`, as their double cosets have entries in `ℤ_p`.

The operators are defined for every `r`; for `r ≥ n` they are equal to `T_n`.

## Main definitions

* `HeckeRing.GLn.padicHeckeOperator n p S r`: the operator `T_r`, over a coefficient semiring `S`.
* `HeckeRing.GLn.padicHeckeOperatorInv n p S r`: the double coset `T_r'` of the inverse matrix.

## Main results

* `HeckeRing.GLn.mk_diagonal_comp_perm`: the double coset of a diagonal matrix does not depend on
  the order of its entries.
* `HeckeRing.GLn.padicHeckeOperatorInv_mul_padicHeckeOperator`: `T_r' T_n = T_{n-r}`.
* `HeckeRing.GLn.closure_padicHeckeOperator`: generation of the spherical Hecke ring over `ℤ`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Theorem 3.20.
* [J. A. Rhodes and T. R. Shemanske,
  *Rationality theorems for Hecke operators on GL_n*][rhodes1999], §3.1 Proposition 3.2 and §3.2
  Lemma 3.3.
-/

public section

open Matrix Subgroup TauCeti
open scoped HeckeCosetModule

namespace HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

variable {n p} in
/-- **The double coset of a diagonal matrix does not depend on the order of its entries.** -/
theorem mk_diagonal_comp_perm (t : Fin n → ℚ_[p]ˣ) (σ : Equiv.Perm (Fin n)) :
    HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        (⟨GeneralLinearGroup.diagonal (t ∘ σ), Submonoid.mem_top _⟩ :
          (⊤ : Submonoid (GL (Fin n) ℚ_[p]))) =
      HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨GeneralLinearGroup.diagonal t, Submonoid.mem_top _⟩ := by
  refine HeckeCoset.mk_eq_mk_of_mem ?_
  rw [glPadicInt_eq_integralGL]
  exact doubleCoset_diagGL_comp_perm (algebraMap ℤ_[p] ℚ_[p]) t σ ▸
    DoubleCoset.mem_doubleCoset_self _ _ _

variable {n p} in
/-- The matrix `diag(p, …, p)` with all `n` entries `p` is the scalar matrix `p I`. -/
private theorem minusculeDiag_padicPrimeUnit_self :
    minusculeDiag (padicPrimeUnit p) n n = padicScalar n p := by
  rw [minusculeDiag_of_le _ le_rfl, padicPrimeUnit_eq_mk0, padicScalar_def]

variable (S : Type*) [Semiring S]

/-- **The Hecke operator `T_r`** of the spherical Hecke ring of `GL_n(ℚ_p)`: the double coset of
`diag(p, …, p, 1, …, 1)` with `r` entries `p`. -/
noncomputable def padicHeckeOperator (r : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S :=
  HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
    ⟨minusculeDiag (padicPrimeUnit p) n r, Submonoid.mem_top _⟩) 1

/-- **The double coset `T_r'`** of the inverse of `diag(p, …, p, 1, …, 1)` with `r` entries `p`. -/
noncomputable def padicHeckeOperatorInv (r : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S :=
  HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
    ⟨(minusculeDiag (padicPrimeUnit p) n r)⁻¹, Submonoid.mem_top _⟩) 1

/-- Defining equation for `padicHeckeOperator`. -/
theorem padicHeckeOperator_def (r : ℕ) :
    padicHeckeOperator n p S r = HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p)
      (GLPadicInt (Fin n) p) ⟨minusculeDiag (padicPrimeUnit p) n r, Submonoid.mem_top _⟩) 1 :=
  (rfl)

/-- Defining equation for `padicHeckeOperatorInv`. -/
theorem padicHeckeOperatorInv_def (r : ℕ) :
    padicHeckeOperatorInv n p S r = HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p)
      (GLPadicInt (Fin n) p) ⟨(minusculeDiag (padicPrimeUnit p) n r)⁻¹, Submonoid.mem_top _⟩) 1 :=
  (rfl)

/-- `T_0 = 1`. -/
@[simp]
theorem padicHeckeOperator_zero : padicHeckeOperator n p S 0 = 1 := by
  rw [padicHeckeOperator, HeckeCosetModule.one_def, HeckeCoset.one_def]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val (minusculeDiag_zero (padicPrimeUnit p) n))

/-- `T_n` is the central unit `[K (p I) K]`. -/
theorem padicHeckeOperator_self : padicHeckeOperator n p S n = padicScalarUnit n p S := by
  rw [padicHeckeOperator, val_padicScalarUnit_eq_single]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val minusculeDiag_padicPrimeUnit_self)

/-- `T_n'` is the inverse of `T_n`. -/
theorem padicHeckeOperatorInv_self :
    padicHeckeOperatorInv n p S n = ↑(padicScalarUnit n p S)⁻¹ := by
  rw [padicHeckeOperatorInv, val_inv_padicScalarUnit]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val (congrArg (·⁻¹) minusculeDiag_padicPrimeUnit_self))

variable {n} in
/-- **The double coset of an inverse Hecke matrix**: `T_r' T_n = T_{n-r}`, that is
`T_r' = T_n⁻¹ T_{n-r}`. For `r ≥ n` both sides are the identity, with `n - r = 0`. -/
theorem padicHeckeOperatorInv_mul_padicHeckeOperator (r : ℕ) :
    padicHeckeOperatorInv n p S r * padicHeckeOperator n p S n =
      padicHeckeOperator n p S (n - r) := by
  have hc := minusculeDiag_self_mem_center (padicPrimeUnit p) n
  refine (HeckeCosetModule.single_mul_single_of_mem_normalizer_right S
    (center_le_normalizer _ hc)).trans
    (congrArg (HeckeCosetModule.single S · 1) (HeckeCoset.mk_eq_mk_of_mem ?_))
  have h := minusculeDiag_self_mul_inv_mem_doubleCoset (R := ℤ_[p]) (padicPrimeUnit p)
    (min_le_right r n)
  rw [minusculeDiag_min, ← mem_center_iff.mp hc, show n - min r n = n - r by omega] at h
  rw [glPadicInt_eq_integralGL]
  exact h

/-- The integral inclusion and the polynomial presentation send the variable `X k` to
`T_{k+1}`. -/
theorem padicIntegralToRationalRingHom_polynomialRingPadicEquiv_X (k : Fin n) :
    padicIntegralToRationalRingHom n p ℤ (polynomialRingPadicEquiv n p (MvPolynomial.X k)) =
      padicHeckeOperator n p ℤ (k + 1) := by
  rw [polynomialRingPadicEquiv_X, padicIntegralToRationalRingHom_single, HeckeCoset.map_mk,
    padicHeckeOperator, minusculeDiag_def]
  refine congrArg (HeckeCosetModule.single ℤ · 1) (Eq.trans (HeckeCoset.mk_congr_val ?_)
    (mk_diagonal_comp_perm (fun i : Fin n ↦ if (i : ℕ) < k + 1 then padicPrimeUnit p else 1)
      Fin.revPerm))
  rw [Submonoid.coe_inclusion]
  refine congrArg GeneralLinearGroup.diagonal (funext fun i ↦ ?_)
  have hi : (Fin.rev i : ℕ) < k + 1 ↔ ¬ (i : ℕ) < n - 1 - k := by
    rw [Fin.val_rev]
    omega
  simp only [heckeGenExponent_apply, Function.comp_apply, Fin.revPerm_apply, hi]
  split_ifs <;> simp

/-- **The spherical Hecke ring of `GL_n(ℚ_p)` over `ℤ` is generated by `T_1, …, T_n` and
`T_n⁻¹`.** -/
theorem closure_padicHeckeOperator :
    Subring.closure (insert (padicHeckeOperatorInv n p ℤ n)
      (Set.range fun k : Fin n ↦ padicHeckeOperator n p ℤ (k + 1))) = ⊤ := by
  refine top_le_iff.mp fun z _ ↦ ?_
  let A := Subring.closure (insert (padicHeckeOperatorInv n p ℤ n)
    (Set.range fun k : Fin n ↦ padicHeckeOperator n p ℤ (k + 1)))
  have hint (P : MvPolynomial (Fin n) ℤ) :
      padicIntegralToRationalRingHom n p ℤ (polynomialRingPadicEquiv n p P) ∈ A := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast, map_intCast]
      exact intCast_mem _ a
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact add_mem hP hQ
    | mul_X P k hP =>
      rw [map_mul, map_mul, padicIntegralToRationalRingHom_polynomialRingPadicEquiv_X]
      exact mul_mem hP (Subring.subset_closure (Or.inr ⟨k, rfl⟩))
  obtain ⟨k, a, ha⟩ := exists_mul_padicScalarUnit_pow_eq n p ℤ z
  obtain ⟨P, rfl⟩ := (polynomialRingPadicEquiv n p).surjective a
  have hz : z = padicIntegralToRationalRingHom n p ℤ (polynomialRingPadicEquiv n p P) *
      padicHeckeOperatorInv n p ℤ n ^ k := by
    rw [← ha, padicHeckeOperatorInv_self, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      inv_pow, Units.mul_inv_cancel_right]
  rw [hz]
  exact mul_mem (hint P) (pow_mem (Subring.subset_closure (Or.inl rfl)) k)

end HeckeRing.GLn
