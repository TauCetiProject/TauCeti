/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic
public import TauCeti.Algebra.Vertex.Commutative

/-!
# Zero-form Heisenberg fields as a differential algebra

At zero bilinear form, `formalVertexAxiomsZeroHomEquiv` identifies morphisms of
canonical Heisenberg vertex algebras with Fock algebra homomorphisms intertwining
translation. Its forward and inverse state maps are given by
`coe_formalVertexAxiomsZeroHomEquiv` and `coe_formalVertexAxiomsZeroHomEquiv_symm`.
This correspondence requires only the `HasUniqueDiv` instances used by canonical
reconstruction: additive division must be unique when it exists. It applies in
particular to the Fock algebra over the integers.

With a rational algebra structure on the Fock algebra,
`formalVertexAxioms_zero_eq_differential` identifies the canonical vertex algebra
with the commutative vertex algebra of its translation derivation. Its negative
modes are multiplication by divided translation iterates, as expressed by
`Derivation.ncoeff_formalVertexAxioms_field_neg`.

Neither result requires nondegeneracy, a dimension bound or a nonzero level.

## References

* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., §§1.4 and 4.5.
-/

public section
noncomputable section

open scoped VertexOperator
open SymmetricAlgebra VertexOperator

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

section ZeroHom

variable {H' : Type*} [AddCommGroup H'] [Module R H']
  [HasUniqueDiv (HeisenbergFockSpace R H)] [HasUniqueDiv (HeisenbergFockSpace R H')]

private theorem map_zero_field_of_translation
    (φ : HeisenbergFockSpace R H →ₐ[R] HeisenbergFockSpace R H')
    (hφ : ∀ p, φ (translation p) = translation (φ p))
    (p q : HeisenbergFockSpace R H) (n : ℤ) :
    φ ((((formalVertexAxioms (0 : LinearMap.BilinForm R H) ⟨fun _ _ ↦ by simp⟩).field p)[[n]]) q) =
      (((formalVertexAxioms (0 : LinearMap.BilinForm R H') ⟨fun _ _ ↦ by simp⟩).field (φ p))[[n]])
        (φ q) := by
  rcases le_or_gt 0 n with hn | hn
  · simp only [ncoeff_formalVertexAxioms_field_zero_of_nonneg _ hn, LinearMap.zero_apply, map_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    conv_lhs => rw [ncoeff_formalVertexAxioms_field_zero_apply, map_mul]
    conv_rhs => rw [ncoeff_formalVertexAxioms_field_zero_apply]
    congr 1
    apply (nsmul_right_inj k.factorial_ne_zero).mp
    rw [← map_nsmul]
    let A := formalVertexAxioms (0 : LinearMap.BilinForm R H) ⟨fun _ _ ↦ by simp⟩
    let A' := formalVertexAxioms (0 : LinearMap.BilinForm R H') ⟨fun _ _ ↦ by simp⟩
    have hp := A.factorial_smul_ncoeff_field_apply_vacuum p k
    have hp' := A'.factorial_smul_ncoeff_field_apply_vacuum (φ p) k
    rw [formalVertexAxioms_vacuum, formalVertexAxioms_translation] at hp hp'
    rw [hp, hp']
    simpa [FunLike.coe_pow_eq_iterate] using (Function.Semiconj.iterate_right hφ k).eq p

/-- Morphisms of zero-form Heisenberg vertex algebras are exactly Fock algebra homomorphisms
intertwining translation. The canonical reconstruction needs only uniqueness of
additive division. -/
def formalVertexAxiomsZeroHomEquiv :
    (formalVertexAxioms (0 : LinearMap.BilinForm R H) ⟨fun _ _ ↦ by simp⟩).Hom
      (formalVertexAxioms (0 : LinearMap.BilinForm R H') ⟨fun _ _ ↦ by simp⟩) ≃
        {φ : HeisenbergFockSpace R H →ₐ[R] HeisenbergFockSpace R H' //
          ∀ p, φ (translation p) = translation (φ p)} where
  toFun f :=
    ⟨AlgHom.ofLinearMap (f : HeisenbergFockSpace R H →ₗ[R] HeisenbergFockSpace R H')
      (by simpa only [formalVertexAxioms_vacuum,
        FormalVertexAxioms.Hom.coe_toLinearMap] using f.map_vacuum)
      (fun p q ↦ by
        simpa only [ncoeff_neg_one_formalVertexAxioms_field_zero_apply,
          FormalVertexAxioms.Hom.coe_toLinearMap] using
          f.map_ncoeff_field_apply p q (-1)),
      fun p ↦ by
        change f.toLinearMap (translation p) = translation (f.toLinearMap p)
        simpa only [formalVertexAxioms_translation,
          FormalVertexAxioms.Hom.coe_toLinearMap, Derivation.coeFn_coe] using f.map_translation p⟩
  invFun φ :=
    { toLinearMap := φ.val.toLinearMap
      map_vacuum' := by simp
      map_ncoeff_field_apply' := map_zero_field_of_translation φ.val φ.property }
  left_inv f := FormalVertexAxioms.Hom.ext fun _ ↦ rfl
  right_inv φ := Subtype.ext (AlgHom.ext fun _ ↦ rfl)

/-- The inverse correspondence has the supplied algebra homomorphism as its state map. -/
@[simp]
theorem coe_formalVertexAxiomsZeroHomEquiv_symm
    (φ : {φ : HeisenbergFockSpace R H →ₐ[R] HeisenbergFockSpace R H' //
      ∀ p, φ (translation p) = translation (φ p)}) :
    ⇑(formalVertexAxiomsZeroHomEquiv.symm φ) = φ.val := (rfl)

/-- The forward correspondence has the original vertex morphism as its state map. -/
@[simp]
theorem coe_formalVertexAxiomsZeroHomEquiv
    (f : (formalVertexAxioms (0 : LinearMap.BilinForm R H) ⟨fun _ _ ↦ by simp⟩).Hom
      (formalVertexAxioms (0 : LinearMap.BilinForm R H') ⟨fun _ _ ↦ by simp⟩)) :
    ⇑(formalVertexAxiomsZeroHomEquiv f).val = f := by
  simpa only [FormalVertexAxioms.Hom.coe_toLinearMap] using
    (show ⇑(formalVertexAxiomsZeroHomEquiv f).val = ⇑f.toLinearMap from rfl)

end ZeroHom

variable [Algebra ℚ (HeisenbergFockSpace R H)]

attribute [local instance] HasUniqueDiv.of_module_rat

private theorem differential_field_ι_single_zero (h : H) :
    (translation (R := R) (H := H)).formalVertexAxioms.field
      (ι R (ℕ →₀ H) (Finsupp.single 0 h)) =
      bosonField (0 : LinearMap.BilinForm R H) h := by
  apply ext_ncoeff
  intro n
  rcases le_or_gt 0 n with hn | hn
  · rw [Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ hn, ncoeff_bosonField]
    rcases hn.eq_or_lt with hn | hn
    · subst n
      simp
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [modeOperator_natCast_add_one]
      have ha : annihilation (0 : LinearMap.BilinForm R H) j h = 0 :=
        derivation_ext_single fun l v ↦ by simp
      simp [ha]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k - 1 := ⟨(-n - 1).toNat, by omega⟩
    have hk := factorial_smul_ncoeff_apply translation.map_one_eq_zero
      (lie_translation_ncoeff_bosonField (0 : LinearMap.BilinForm R H) h) k
    rw [ncoeff_neg_one_bosonField_one] at hk
    simp only [ncoeff_bosonField, modeOperator_neg_natCast_sub_one_apply, mul_one] at hk
    rw [Derivation.ncoeff_formalVertexAxioms_field_neg, ← hk,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by exact_mod_cast k.factorial_ne_zero)]
    ext p
    simp [modeOperator_neg_natCast_sub_one_apply]

/-- At zero form, the canonical Heisenberg vertex algebra is the vertex algebra of its
commutative Fock algebra and translation derivation. -/
theorem formalVertexAxioms_zero_eq_differential :
    formalVertexAxioms (0 : LinearMap.BilinForm R H) LinearMap.BilinForm.isSymm_zero =
      (translation (R := R) (H := H)).formalVertexAxioms := by
  symm
  exact eq_formalVertexAxioms (by simp) (by simp) differential_field_ι_single_zero

end TauCeti.HeisenbergFockSpace
