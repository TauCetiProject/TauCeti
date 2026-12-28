/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic

/-!
# Hecke polynomials with coefficients in a field of values

Let `ρ` be a representation of `G_f` over a field `A`, `w` a split place, `v` a vector with Hecke
polynomial `P` at `w`, and `λ : W → A` a linear form with `λ v ≠ 0` whose values
`λ (ρ(ι_w(x)) v)`, `x ∈ GL_n(E_w)`, lie in a subfield `S` of `A`. The Hecke operator `T_{w,j}` is
a sum of such translates, so `λ (T_{w,j} v) ∈ S`
(`Representation.apply_splitHeckeOperator_mem_of_forall_apply_mem`); the eigenvalues
`T_{w,j} v = t_j v` are the quotients `λ (T_{w,j} v) / λ v`, so every coefficient of `P` lies in
`S` (`Representation.HasSplitHeckePolynomialAt.coeff_mem_of_forall_apply_mem`).

For algebraic modular forms, with `λ` an evaluation, this says that the Hecke polynomials of an
eigenform have coefficients in any field containing the values of the form.

## Provenance

Adapted and generalized from `New.HasHeckePolyAt.coeff_pred_mem` in
`src/Lib/GaloisRep/Main/SplitCase.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC, descended from
https://github.com/lsernau/grh-lean). There the field is an intermediate field of `PadicAlgCl ℓ`
pulled back along `ℂ ≃ PadicAlgCl ℓ`, the representation is the right regular one, and only the
coefficient of `X^{a-1}` is treated.
-/

public section

open NumberField IsDedekindDomain Polynomial
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [Field A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {v : W}

/-- **The Hecke polynomial has coefficients in a field of values.** Let `v` have Hecke
polynomial `P` at `w`, and let `λ` be a linear form with `λ v ≠ 0` and `λ (ρ(ι_w(x)) v) ∈ S` for
every `x ∈ GL_n(E_w)`, where `S` is a subfield of `A`. Then every coefficient of `P` lies in `S`:
the eigenvalues of `v` are quotients of values of `λ`. -/
theorem HasSplitHeckePolynomialAt.coeff_mem_of_forall_apply_mem {P : A[X]}
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) (l : W →ₗ[A] A) {S : Subfield A}
    (hS : ∀ x : GL (Fin n) (w.adicCompletion E), l (ρ (ofSplitPlace E (Fin n) w hw x) v) ∈ S)
    (hv : l v ≠ 0) (k : ℕ) : P.coeff k ∈ S := by
  obtain ⟨t, rfl, ht⟩ := hP.exists_eigenvalues
  have h_t (j : Fin (n + 1)) : t j ∈ S := by
    have h := apply_splitHeckeOperator_mem_of_forall_apply_mem hw l.toAddMonoidHom hS j
    rw [LinearMap.toAddMonoidHom_coe, ht j, map_smul, smul_eq_mul] at h
    have h1 : l v ∈ S := by simpa using hS 1
    simpa [mul_inv_cancel_right₀ hv] using S.mul_mem h (S.inv_mem h1)
  rcases le_or_gt k n with hk | hk
  · rw [← Fin.val_mk (Nat.lt_succ_of_le hk), coeff_glnHeckePolynomial_val]
    exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
      (S.pow_mem (natCast_mem S _) _)) (h_t _)
  · rw [coeff_glnHeckePolynomial_of_lt _ _ hk]
    exact S.zero_mem

end Representation
