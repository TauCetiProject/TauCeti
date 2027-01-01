/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.PolynomialRing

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

* `HeckeRing.GLn.padicHeckeMatrix n p r`: the matrix `diag(p, …, p, 1, …, 1)`.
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
  have hσ : permutationGL (k := ℚ_[p]) σ ∈ GLPadicInt (Fin n) p := by
    rw [glPadicInt_eq_integralGL]
    exact permutationGL_mem_integralGL σ
  refine HeckeCoset.mk_eq_mk_of_mem (DoubleCoset.mem_doubleCoset.mpr
    ⟨_, inv_mem hσ, _, hσ, ?_⟩)
  rw [mul_assoc, diagGL_mul_permutationGL, inv_mul_cancel_left]
  rfl

/-- The matrix `diag(p, …, p, 1, …, 1)` with entries `p` at the first `r` places. -/
noncomputable def padicHeckeMatrix (r : ℕ) : GL (Fin n) ℚ_[p] :=
  GeneralLinearGroup.diagonal fun i ↦ if (i : ℕ) < r then padicPrimeUnit p else 1

/-- Defining equation for `padicHeckeMatrix`. -/
theorem padicHeckeMatrix_def (r : ℕ) :
    padicHeckeMatrix n p r =
      GeneralLinearGroup.diagonal fun i : Fin n ↦
        if (i : ℕ) < r then padicPrimeUnit p else 1 :=
  (rfl)

/-- `padicHeckeMatrix n p 0` is the identity matrix. -/
@[simp]
theorem padicHeckeMatrix_zero : padicHeckeMatrix n p 0 = 1 := by
  simp only [padicHeckeMatrix, Nat.not_lt_zero, ite_false]
  exact map_one GeneralLinearGroup.diagonal

/-- `padicHeckeMatrix n p n` is the scalar matrix `p I`. -/
@[simp]
theorem padicHeckeMatrix_self : padicHeckeMatrix n p n = padicScalar n p := by
  ext i j
  simp [padicHeckeMatrix]

variable (S : Type*) [Semiring S]

/-- **The Hecke operator `T_r`** of the spherical Hecke ring of `GL_n(ℚ_p)`: the double coset of
`diag(p, …, p, 1, …, 1)` with `r` entries `p`. -/
noncomputable def padicHeckeOperator (r : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S :=
  HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
    ⟨padicHeckeMatrix n p r, Submonoid.mem_top _⟩) 1

/-- **The double coset `T_r'`** of the inverse of `diag(p, …, p, 1, …, 1)` with `r` entries `p`. -/
noncomputable def padicHeckeOperatorInv (r : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S :=
  HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
    ⟨(padicHeckeMatrix n p r)⁻¹, Submonoid.mem_top _⟩) 1

/-- Defining equation for `padicHeckeOperator`. -/
theorem padicHeckeOperator_def (r : ℕ) :
    padicHeckeOperator n p S r = HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p)
      (GLPadicInt (Fin n) p) ⟨padicHeckeMatrix n p r, Submonoid.mem_top _⟩) 1 :=
  (rfl)

/-- Defining equation for `padicHeckeOperatorInv`. -/
theorem padicHeckeOperatorInv_def (r : ℕ) :
    padicHeckeOperatorInv n p S r = HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p)
      (GLPadicInt (Fin n) p) ⟨(padicHeckeMatrix n p r)⁻¹, Submonoid.mem_top _⟩) 1 :=
  (rfl)

/-- `T_0 = 1`. -/
@[simp]
theorem padicHeckeOperator_zero : padicHeckeOperator n p S 0 = 1 := by
  rw [padicHeckeOperator, HeckeCosetModule.one_def, HeckeCoset.one_def]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val (padicHeckeMatrix_zero n p))

/-- `T_n` is the central unit `[K (p I) K]`. -/
theorem padicHeckeOperator_self : padicHeckeOperator n p S n = padicScalarUnit n p S := by
  rw [padicHeckeOperator, val_padicScalarUnit_eq_single]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val (padicHeckeMatrix_self n p))

/-- `T_n'` is the inverse of `T_n`. -/
theorem padicHeckeOperatorInv_self :
    padicHeckeOperatorInv n p S n = ↑(padicScalarUnit n p S)⁻¹ := by
  rw [padicHeckeOperatorInv, val_inv_padicScalarUnit]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val (congrArg (·⁻¹) (padicHeckeMatrix_self n p)))

variable {n} in
/-- **The double coset of an inverse Hecke matrix**: `T_r' T_n = T_{n-r}`, that is
`T_r' = T_n⁻¹ T_{n-r}`. For `r ≥ n` both sides are the identity, with `n - r = 0`. -/
theorem padicHeckeOperatorInv_mul_padicHeckeOperator (r : ℕ) :
    padicHeckeOperatorInv n p S r * padicHeckeOperator n p S n =
      padicHeckeOperator n p S (n - r) := by
  have hc : padicHeckeMatrix n p n ∈
      normalizer (GLPadicInt (Fin n) p : Set (GL (Fin n) ℚ_[p])) := by
    rw [padicHeckeMatrix_self]
    exact center_le_normalizer _ (padicScalar_mem_center n p)
  -- both sides are the diagonal matrix with entry `1` at the first `r` places and `p` elsewhere
  have hmul : (padicHeckeMatrix n p r)⁻¹ * padicHeckeMatrix n p n = GeneralLinearGroup.diagonal
      ((fun i : Fin n ↦ if (i : ℕ) < n - r then padicPrimeUnit p else 1) ∘ Fin.revPerm) := by
    rw [padicHeckeMatrix, padicHeckeMatrix, ← map_inv, ← map_mul]
    refine congrArg GeneralLinearGroup.diagonal (funext fun i ↦ ?_)
    have hi : (Fin.rev i : ℕ) < n - r ↔ ¬ (i : ℕ) < r := by
      rw [Fin.val_rev]
      omega
    simp only [Pi.mul_apply, Pi.inv_apply, i.isLt, ite_true, Function.comp_apply,
      Fin.revPerm_apply, hi]
    split_ifs <;> simp
  have h1 := HeckeCosetModule.single_mul_single_of_mem_normalizer_right (Γ := GLPadicInt (Fin n) p)
    (x := (⟨(padicHeckeMatrix n p r)⁻¹, Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin n) ℚ_[p]))))
    (y := ⟨padicHeckeMatrix n p n, Submonoid.mem_top _⟩) S hc
  have h2 := mk_diagonal_comp_perm (p := p)
    (fun i : Fin n ↦ if (i : ℕ) < n - r then padicPrimeUnit p else 1) Fin.revPerm
  exact h1.trans (congrArg (HeckeCosetModule.single S · 1)
    ((HeckeCoset.mk_congr_val hmul).trans h2))

/-- The integral inclusion and the polynomial presentation send the variable `X k` to
`T_{k+1}`. -/
theorem padicIntegralToRationalRingHom_polynomialRingPadicEquiv_X (k : Fin n) :
    padicIntegralToRationalRingHom n p ℤ (polynomialRingPadicEquiv n p (MvPolynomial.X k)) =
      padicHeckeOperator n p ℤ (k + 1) := by
  rw [polynomialRingPadicEquiv_X, padicIntegralToRationalRingHom_single, HeckeCoset.map_mk,
    padicHeckeOperator]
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
