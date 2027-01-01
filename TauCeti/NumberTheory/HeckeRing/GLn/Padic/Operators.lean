/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.AntiInvolution
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.PolynomialRing

import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Hecke operators generating the spherical Hecke ring of `GL_n(ℚ_p)`

Let `K = GL_n(ℤ_p)`. For `r ≤ n` the Hecke operator `T_r` is the double coset of
`diag(p, …, p, 1, …, 1)` with `r` entries `p`. So `T_0 = 1`, and `T_n` is the central unit
`[K (p I) K]`. The double coset of the inverse matrix is `T_r' = T_n⁻¹ T_{n-r}`.

By the polynomial presentation of the integral local Hecke ring and the presentation of the
spherical Hecke ring as its localization away from `T_n`, the spherical Hecke ring over `ℤ` is
generated as a ring by `T_1, …, T_n` and `T_n' = T_n⁻¹`. The operators `T_1, …, T_n` alone do not
generate it for `n > 0`, as their double cosets have entries in `ℤ_p`.

The operators are defined for every `r`; for `r ≥ n` they are equal to `T_n` and `T_n'`
respectively.

## Main definitions

* `HeckeRing.GLn.padicHeckeOperator n p S r`: the operator `T_r`, over a coefficient semiring `S`.
* `HeckeRing.GLn.padicHeckeOperatorInv n p S r`: the double coset `T_r'` of the inverse matrix.

## Main results

* `HeckeRing.GLn.padicHeckeOperatorInv_mul_padicHeckeOperator_self`,
  `HeckeRing.GLn.padicHeckeOperatorInv_eq`: `T_r' T_n = T_{n-r}`, that is `T_r' = T_n' T_{n-r}`.
* `HeckeRing.GLn.heckeLinearEquiv_inv_padicHeckeOperator`: inversion sends `T_r` to `T_r'`.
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

/-- `T_0' = 1`. -/
@[simp]
theorem padicHeckeOperatorInv_zero : padicHeckeOperatorInv n p S 0 = 1 := by
  rw [padicHeckeOperatorInv, HeckeCosetModule.one_def, HeckeCoset.one_def]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val (by rw [minusculeDiag_zero, inv_one]))

variable {n} in
/-- `T_r = T_n` for `r ≥ n`. -/
theorem padicHeckeOperator_of_le {r : ℕ} (hr : n ≤ r) :
    padicHeckeOperator n p S r = padicHeckeOperator n p S n := by
  simp only [padicHeckeOperator, minusculeDiag_of_le _ hr, minusculeDiag_of_le _ le_rfl]

variable {n} in
/-- `T_r' = T_n'` for `r ≥ n`. -/
theorem padicHeckeOperatorInv_of_le {r : ℕ} (hr : n ≤ r) :
    padicHeckeOperatorInv n p S r = padicHeckeOperatorInv n p S n := by
  simp only [padicHeckeOperatorInv, minusculeDiag_of_le _ hr, minusculeDiag_of_le _ le_rfl]

open HeckeAntiInvolution in
/-- **Inversion sends `T_r` to `T_r'`.** -/
@[simp]
theorem heckeLinearEquiv_inv_padicHeckeOperator (r : ℕ) :
    (HeckeAntiInvolution.inv (GLPadicInt (Fin n) p)).heckeLinearEquiv S
        (padicHeckeOperator n p S r) = padicHeckeOperatorInv n p S r := by
  rw [padicHeckeOperator, heckeLinearEquiv_single, onHeckeCoset_mk]
  exact congrArg (HeckeCosetModule.single S · 1) (HeckeCoset.mk_congr_val (inv_bar _ _))

/-- **Inversion sends `T_r'` to `T_r`.** -/
@[simp]
theorem heckeLinearEquiv_inv_padicHeckeOperatorInv (r : ℕ) :
    (HeckeAntiInvolution.inv (GLPadicInt (Fin n) p)).heckeLinearEquiv S
        (padicHeckeOperatorInv n p S r) = padicHeckeOperator n p S r := by
  rw [← heckeLinearEquiv_inv_padicHeckeOperator,
    HeckeAntiInvolution.heckeLinearEquiv_heckeLinearEquiv]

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

/-- `T_n' T_n = 1`. -/
@[simp]
theorem padicHeckeOperatorInv_self_mul_padicHeckeOperator_self :
    padicHeckeOperatorInv n p S n * padicHeckeOperator n p S n = 1 := by
  rw [padicHeckeOperatorInv_self, padicHeckeOperator_self, Units.inv_mul]

/-- `T_n T_n' = 1`. -/
@[simp]
theorem padicHeckeOperator_self_mul_padicHeckeOperatorInv_self :
    padicHeckeOperator n p S n * padicHeckeOperatorInv n p S n = 1 := by
  rw [padicHeckeOperatorInv_self, padicHeckeOperator_self, Units.mul_inv]

variable {n} in
/-- **The double coset of an inverse Hecke matrix**: `T_r' T_n = T_{n-r}`; see
`padicHeckeOperatorInv_eq` for the form `T_r' = T_n' T_{n-r}`. For `r ≥ n` both sides are the
identity, with `n - r = 0`. This is the case `ℤ_p ⊂ ℚ_p` of
`single_inv_mul_single_minusculeCoset_self`. -/
theorem padicHeckeOperatorInv_mul_padicHeckeOperator_self (r : ℕ) :
    padicHeckeOperatorInv n p S r * padicHeckeOperator n p S n =
      padicHeckeOperator n p S (n - r) := by
  -- generalizing the subgroup lets `subst` transport the statement with its Hecke-triple instance
  have key (H : Subgroup (GL (Fin n) ℚ_[p])) [IsHeckeTriple (⊤ : Submonoid _) H H]
      (hH : H = integralGL ℤ_[p] ℚ_[p] (Fin n)) :
      HeckeCosetModule.single S (HeckeCoset.mk H H
          ⟨(minusculeDiag (padicPrimeUnit p) n r)⁻¹, Submonoid.mem_top _⟩) 1 *
        HeckeCosetModule.single S (HeckeCoset.mk H H
          ⟨minusculeDiag (padicPrimeUnit p) n n, Submonoid.mem_top _⟩) 1 =
      HeckeCosetModule.single S (HeckeCoset.mk H H
        ⟨minusculeDiag (padicPrimeUnit p) n (n - r), Submonoid.mem_top _⟩) 1 := by
    subst hH
    simpa only [minusculeCoset_def] using
      single_inv_mul_single_minusculeCoset_self (R := ℤ_[p]) S (padicPrimeUnit p) r
  exact key _ glPadicInt_eq_integralGL

variable {n} in
/-- **The double coset of an inverse Hecke matrix through the operators `T_r`**:
`T_r' = T_n' T_{n-r}`, where `T_n' = T_n⁻¹`. This is the case `ℤ_p ⊂ ℚ_p` of
`single_inv_minusculeDiag_eq`. -/
theorem padicHeckeOperatorInv_eq (r : ℕ) :
    padicHeckeOperatorInv n p S r =
      padicHeckeOperatorInv n p S n * padicHeckeOperator n p S (n - r) := by
  -- as above, `subst` transports the statement with its Hecke-triple instance
  have key (H : Subgroup (GL (Fin n) ℚ_[p])) [IsHeckeTriple (⊤ : Submonoid _) H H]
      (hH : H = integralGL ℤ_[p] ℚ_[p] (Fin n)) :
      HeckeCosetModule.single S (HeckeCoset.mk H H
          ⟨(minusculeDiag (padicPrimeUnit p) n r)⁻¹, Submonoid.mem_top _⟩) 1 =
      HeckeCosetModule.single S (HeckeCoset.mk H H
          ⟨(minusculeDiag (padicPrimeUnit p) n n)⁻¹, Submonoid.mem_top _⟩) 1 *
        HeckeCosetModule.single S (HeckeCoset.mk H H
          ⟨minusculeDiag (padicPrimeUnit p) n (n - r), Submonoid.mem_top _⟩) 1 := by
    subst hH
    simpa only [minusculeCoset_def, val_inv_scalarCosetUnit] using
      single_inv_minusculeDiag_eq (R := ℤ_[p]) S (padicPrimeUnit p) r
  exact key _ glPadicInt_eq_integralGL

/-- The integral inclusion and the polynomial presentation send the variable `X k` to
`T_{k+1}`. -/
theorem padicIntegralToRationalRingHom_polynomialRingPadicEquiv_X (k : Fin n) :
    padicIntegralToRationalRingHom n p ℤ (polynomialRingPadicEquiv n p (MvPolynomial.X k)) =
      padicHeckeOperator n p ℤ (k + 1) := by
  rw [polynomialRingPadicEquiv_X, padicIntegralToRationalRingHom_single, HeckeCoset.map_mk,
    padicHeckeOperator, minusculeDiag_def]
  have hperm : HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
      (⟨GeneralLinearGroup.diagonal ((fun i : Fin n ↦ if (i : ℕ) < k + 1 then padicPrimeUnit p
        else 1) ∘ Fin.revPerm), Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin n) ℚ_[p]))) =
      HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨GeneralLinearGroup.diagonal fun i : Fin n ↦ if (i : ℕ) < k + 1 then padicPrimeUnit p
          else 1, Submonoid.mem_top _⟩ := by
    rw [glPadicInt_eq_integralGL]
    exact mk_diagonal_comp_perm _ _
  refine congrArg (HeckeCosetModule.single ℤ · 1) (Eq.trans (HeckeCoset.mk_congr_val ?_) hperm)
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
