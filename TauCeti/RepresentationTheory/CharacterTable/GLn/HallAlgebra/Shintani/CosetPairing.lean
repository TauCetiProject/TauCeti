/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius

/-!
# Shintani coset pairing in prime degree

For a prime-degree Galois extension `k'/k`, combining
`TauCeti.fixedSubgroup_glMapMulAut_eq_range_map_of_prime_finrank` with
`TauCeti.card_mul_inv_card_mul_sum_star_mul_eq_add_sub_one_mul` yields the Shintani pairing formula
`|Gal(k'/k)| · ⟨Ψ, Ψ'⟩_{E_n} = ⟨Ψ|_{GL_n(k')}, Ψ'|_{GL_n(k')}⟩ + (|Gal(k'/k)| - 1) · ⟨A, A'⟩_n`
on `E_n = GL_n(k') ⋊ Gal(k'/k)` (`TauCeti.HallAlgebra.card_aut_mul_expect_conj_mul_eq`).

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from `New.DescendsTo.card_mul_classInner` in
  `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix TauCeti ComplexConjugate
open SemidirectProduct (inl inr)
open scoped BigOperators

namespace TauCeti.HallAlgebra

/-- **Shintani coset pairing in prime degree (`§5.4(c)`).** Let `k'/k` be a prime-degree extension
of finite fields and `E_n = GL_n(k') ⋊ Gal(k'/k)`. If `GL_n(k')`-conjugation-invariant functions
`Ψ, Ψ'` on `E_n` descend on every non-identity coset `σ ≠ 1` to `A, A' ∈ HallAlgebra k`, then
`|Gal(k'/k)| · ⟨Ψ, Ψ'⟩_{E_n} = ⟨Ψ|_{GL_n(k')}, Ψ'|_{GL_n(k')}⟩ + (|Gal(k'/k)| - 1) · ⟨A, A'⟩_n`. -/
theorem card_aut_mul_expect_conj_mul_eq {k k' n : Type*} [Field k] [Field k'] [Algebra k k']
    [Fintype k] [DecidableEq k] [Finite k'] [Fintype n] [DecidableEq n]
    (hp : Nat.Prime (Module.finrank k k')) [Fintype (GL n k')]
    [Fintype (GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k'))]
    {A A' : HallAlgebra k} {Ψ Ψ' : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k') → ℂ}
    (hΨ : ∀ x g, Ψ (inl x * g * (inl x)⁻¹) = Ψ g)
    (hΨ' : ∀ x g, Ψ' (inl x * g * (inl x)⁻¹) = Ψ' g)
    (hA : ∀ (σ : k' ≃ₐ[k] k') (_ : σ ≠ 1) (g) (γ : GL n k), g.right = σ →
      g ^ orderOf σ = inl (GeneralLinearGroup.map (algebraMap k k') γ) →
        Ψ g = (A.toClassFunction n).val γ)
    (hA' : ∀ (σ : k' ≃ₐ[k] k') (_ : σ ≠ 1) (g) (γ : GL n k), g.right = σ →
      g ^ orderOf σ = inl (GeneralLinearGroup.map (algebraMap k k') γ) →
        Ψ' g = (A'.toClassFunction n).val γ) :
    (Nat.card (k' ≃ₐ[k] k') : ℂ) * (𝔼 g, conj (Ψ g) * Ψ' g) =
      (𝔼 g : GL n k', conj (Ψ (inl g)) * Ψ' (inl g)) +
        ((Nat.card (k' ≃ₐ[k] k') : ℂ) - 1) * rankInner (Fintype.card n) A A' := by
  classical
  let _ := Fintype.ofFinite (k' ≃ₐ[k] k')
  have : Module.Finite k k' := Module.Finite.of_finite
  let f := GeneralLinearGroup.map (n := n) (algebraMap k k')
  have hf : Function.Injective f := GeneralLinearGroup.map_injective (algebraMap k k').injective
  let eH : GL n k ≃* f.range := MonoidHom.ofInjective hf
  have hroot (σ : k' ≃ₐ[k] k') (_ : σ ≠ 1) := exists_isTwistedRoot_glMapMulAut (n := n) (L := k')
    (G := k' ≃ₐ[k] k') σ (orderOf_injective (MulAction.toPermHom (k' ≃ₐ[k] k') k')
      (fun _ _ h ↦ AlgEquiv.ext fun x ↦ Equiv.congr_fun h x) σ)
  have hmain := TauCeti.card_mul_inv_card_mul_sum_star_mul_eq_add_sub_one_mul
    (φ := glMapMulAut n k' (k' ≃ₐ[k] k')) (K := ℂ)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (fun γ : f.range ↦ (A.toClassFunction n).val (eH.symm γ))
    (fun γ : f.range ↦ (A'.toClassFunction n).val (eH.symm γ)) Ψ Ψ'
    hΨ hΨ' (fun _ hσ ↦ fixedSubgroup_glMapMulAut_eq_range_map_of_prime_finrank hp hσ)
    (fun σ hσ ↦ ⟨(hroot σ hσ).choose, (hroot σ hσ).choose_spec.left⟩)
    (fun σ hσ g γ h1 h2 ↦
      hA σ hσ g (eH.symm γ) h1 (by rwa [MonoidHom.apply_ofInjective_symm hf γ]))
    (fun σ hσ g γ h1 h2 ↦
      hA' σ hσ g (eH.symm γ) h1 (by rwa [MonoidHom.apply_ofInjective_symm hf γ]))
  rw [Fintype.card_congr eH.symm.toEquiv, Fintype.sum_equiv eH.symm.toEquiv
    (fun γ : f.range ↦ star ((A.toClassFunction n).val (eH.symm γ)) *
      (A'.toClassFunction n).val (eH.symm γ))
    (fun γ : GL n k ↦ star ((A.toClassFunction n).val γ) * (A'.toClassFunction n).val γ)
    fun _ ↦ rfl] at hmain
  rw [← expect_toClassFunction_eq_rankInner n, Nat.card_eq_fintype_card]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, ← RCLike.star_def]
  -- Reconcile the caller's `Fintype` instance on `GL n k' ⋊ Gal(k'/k)` with the derived one.
  convert hmain using 3
  · congr 3
    exact Subsingleton.elim _ _
  · congr 2
    exact Subsingleton.elim _ _

end TauCeti.HallAlgebra
