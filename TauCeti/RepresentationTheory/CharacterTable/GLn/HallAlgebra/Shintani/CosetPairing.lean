/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius

/-!
# Coset splitting of inner products in semidirect products and Shintani descent

Splitting the normalized Hermitian pairing on `N ⋊[φ] Q` over cosets of `N` separates the identity
coset from `σ ≠ 1`. When every `σ ≠ 1` has the same fixed subgroup `H ≤ N`, admits a twisted root
(`MonoidHom.IsTwistedRoot`), and `N`-conjugation-invariant `Ψ, Ψ'` descend to `X, X'` on `H`,
`|Q| · ⟨Ψ, Ψ'⟩_{N ⋊ Q} = ⟨Ψ|_N, Ψ'|_N⟩_N + (|Q| - 1) · ⟨X, X'⟩_H`. For a prime-degree extension
`k'/k` of finite fields and `E_n = GL_n(k') ⋊ Gal(k'/k)`, this gives the Shintani pairing formula
`|Gal(k'/k)| · ⟨Ψ, Ψ'⟩_{E_n} = ⟨Ψ|_{GL_n(k')}, Ψ'|_{GL_n(k')}⟩ + (|Gal(k'/k)| - 1) · ⟨A, A'⟩_n`.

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

namespace SemidirectProduct

/-- Splitting the normalized Hermitian pairing on a finite semidirect product `N ⋊[φ] Q` over the
cosets of `N` separates the identity coset from the non-identity cosets `σ ≠ 1`. -/
theorem card_mul_inv_card_sum_star_mul {N Q K : Type*} [Group N] [Group Q] [Fintype N] [Fintype Q]
    [DecidableEq Q] [DivisionSemiring K] [Star K] {φ : Q →* MulAut N}
    (hQ : (Fintype.card Q : K) ≠ 0) (Ψ Ψ' : N ⋊[φ] Q → K) :
    (Fintype.card Q : K) * ((Fintype.card (N ⋊[φ] Q) : K)⁻¹ * ∑ g, star (Ψ g) * Ψ' g) =
      (Fintype.card N : K)⁻¹ * ∑ a : N, star (Ψ (inl a)) * Ψ' (inl a) +
        ∑ σ ∈ Finset.univ.erase (1 : Q),
          (Fintype.card N : K)⁻¹ * ∑ a : N, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ) := by
  let e : N × Q ≃ N ⋊[φ] Q :=
    ⟨fun p ↦ inl p.fst * inr p.snd, fun g ↦ (g.left, g.right),
      fun ⟨a, σ⟩ ↦ by simp, fun g ↦ by ext <;> simp⟩
  have hcard : (Fintype.card (N ⋊[φ] Q) : K) = (Fintype.card N : K) * (Fintype.card Q : K) := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hsum : ∑ g : N ⋊[φ] Q, star (Ψ g) * Ψ' g =
      ∑ σ : Q, ∑ a : N, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ) := by
    rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fintype.sum_prod_type_right]; rfl
  rw [hcard, hsum, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_left₀ hQ, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Q))]; simp [map_one, mul_one]

/-- **Coset-descent pairing identity on a semidirect product.** If `Ψ, Ψ'` on `N ⋊[φ] Q` are
invariant under conjugation by `N`, and on every non-identity coset `σ ≠ 1` the fixed subgroup of
`φ σ` equals `H`, a twisted root exists, and `Ψ, Ψ'` descend to `X, X'` on `H`, then
`|Q| · ⟨Ψ, Ψ'⟩_{N ⋊ Q} = ⟨Ψ|_N, Ψ'|_N⟩_N + (|Q| - 1) · ⟨X, X'⟩_H`. -/
theorem card_mul_inv_card_sum_star_mul_eq_add_sub_one_mul {N Q K : Type*} [Group N] [Group Q]
    [Fintype N] [Fintype Q] [DivisionRing K] [Star K] {φ : Q →* MulAut N}
    (hN : (Fintype.card N : K) ≠ 0) (hQ : (Fintype.card Q : K) ≠ 0)
    {H : Subgroup N} [Fintype H] (X X' : H → K) (Ψ Ψ' : N ⋊[φ] Q → K)
    (hΨ : ∀ (x : N) (g : N ⋊[φ] Q), Ψ (inl x * g * (inl x)⁻¹) = Ψ g)
    (hΨ' : ∀ (x : N) (g : N ⋊[φ] Q), Ψ' (inl x * g * (inl x)⁻¹) = Ψ' g)
    (hfix : ∀ σ : Q, σ ≠ 1 → fixedSubgroup (φ σ).toMonoidHom = H)
    (hroot : ∀ σ : Q, σ ≠ 1 → ∃ ρ, φ.IsTwistedRoot σ ρ)
    (hX : ∀ (σ : Q) (_ : σ ≠ 1) (g : N ⋊[φ] Q) (γ : H),
      g.right = σ → g ^ orderOf σ = inl (γ : N) → Ψ g = X γ)
    (hX' : ∀ (σ : Q) (_ : σ ≠ 1) (g : N ⋊[φ] Q) (γ : H),
      g.right = σ → g ^ orderOf σ = inl (γ : N) → Ψ' g = X' γ) :
    (Fintype.card Q : K) * ((Fintype.card (N ⋊[φ] Q) : K)⁻¹ * ∑ g, star (Ψ g) * Ψ' g) =
      (Fintype.card N : K)⁻¹ * ∑ a : N, star (Ψ (inl a)) * Ψ' (inl a) +
        ((Fintype.card Q : K) - 1) * ((Fintype.card H : K)⁻¹ * ∑ γ : H, star (X γ) * X' γ) := by
  classical
  rw [card_mul_inv_card_sum_star_mul hQ]
  congr 1
  have hcoset (σ : Q) (hσ : σ ∈ Finset.univ.erase (1 : Q)) :
      (Fintype.card N : K)⁻¹ * ∑ a : N, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ) =
        (Fintype.card H : K)⁻¹ * ∑ γ : H, star (X γ) * X' γ := by
    have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    obtain ⟨ρ, hρ⟩ := hroot σ hσ1
    have hinv (F : N ⋊[φ] Q → K) (hF : ∀ (x : N) (g : N ⋊[φ] Q), F (inl x * g * (inl x)⁻¹) = F g)
        (x a : N) : F (inl (x * a * (φ σ x)⁻¹) * inr σ) = F (inl a * inr σ) := by
      have hconj : (inl (x * a * (φ σ x)⁻¹) * inr σ : N ⋊[φ] Q) =
          inl x * (inl a * inr σ) * (inl x)⁻¹ := by
        ext <;> simp [mul_assoc]
      rw [hconj, hF]
    let eH : fixedSubgroup (φ σ).toMonoidHom ≃ H := (MulEquiv.subgroupCongr (hfix σ hσ1)).toEquiv
    rw [hρ.inv_card_mul_sum_star_mul_eq hN (fun a ↦ Ψ (inl a * inr σ))
      (fun a ↦ Ψ' (inl a * inr σ)) (fun γ ↦ X (eH γ)) (fun γ ↦ X' (eH γ))
      (hinv Ψ hΨ) (hinv Ψ' hΨ') (fun a γ hpow ↦ hX σ hσ1 (inl a * inr σ) (eH γ) (by simp) hpow)
      (fun a γ hpow ↦ hX' σ hσ1 (inl a * inr σ) (eH γ) (by simp) hpow), Fintype.card_congr eH]
    congr 1; exact Fintype.sum_equiv eH (fun γ ↦ star (X (eH γ)) * X' (eH γ))
      (fun γ ↦ star (X γ) * X' γ) fun _ ↦ rfl
  rw [Finset.sum_congr rfl hcoset, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end SemidirectProduct

namespace TauCeti.HallAlgebra

/-- **Shintani coset pairing in prime degree (`§5.4(c)`).** Let `k'/k` be a prime-degree extension
of finite fields and `E_n = GL_n(k') ⋊ Gal(k'/k)`. If `GL_n(k')`-conjugation-invariant functions
`Ψ, Ψ'` on `E_n` descend on every non-identity coset `σ ≠ 1` to `A, A' ∈ HallAlgebra k`, then
`|Gal(k'/k)| · ⟨Ψ, Ψ'⟩_{E_n} = ⟨Ψ|_{GL_n(k')}, Ψ'|_{GL_n(k')}⟩ + (|Gal(k'/k)| - 1) · ⟨A, A'⟩_n`. -/
theorem card_gal_mul_expect_star_mul_eq {k k' n : Type*} [Field k] [Field k'] [Algebra k k']
    [Finite k] [Finite k'] [Fintype n] [DecidableEq n] (hp : Nat.Prime (Module.finrank k k'))
    [Fintype (GL n k')] [Fintype (GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k'))]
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
      (𝔼 g : GL n k', conj (Ψ (inl g)) * Ψ' (inl g)) + ((Nat.card (k' ≃ₐ[k] k') : ℂ) - 1) *
        (let _ := Fintype.ofFinite k; let _ := Classical.decEq k; rankInner (Fintype.card n) A A')
    := by
  classical
  let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite (k' ≃ₐ[k] k')
  have : Module.Finite k k' := Module.Finite.of_finite
  let f := GeneralLinearGroup.map (n := n) (algebraMap k k')
  have hf : Function.Injective f := GeneralLinearGroup.map_injective (algebraMap k k').injective
  let eH : GL n k ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hfix (σ : k' ≃ₐ[k] k') (hσ : σ ≠ 1) :
      fixedSubgroup (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom = f.range := by
    have hgen : Subgroup.zpowers σ = ⊤ := Subgroup.eq_top_of_card_eq _ <|
      (((IsGalois.card_aut_eq_finrank k k').symm ▸ hp).eq_one_or_self_of_dvd _
        (Subgroup.zpowers σ).card_subgroup_dvd_card).resolve_left fun h1 ↦
        hσ (orderOf_eq_one_iff.mp (by rwa [Nat.card_zpowers] at h1))
    ext g
    rw [mem_fixedSubgroup, GeneralLinearGroup.mem_range_map_iff, Units.ext_iff]
    refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
    · have hmem : ((g : Matrix n n k') i j) ∈
          IntermediateField.fixedField (Subgroup.zpowers σ) := by
        intro ⟨τ, hτ⟩
        have hstab : σ ∈ MulAction.stabilizer (k' ≃ₐ[k] k') ((g : Matrix n n k') i j) := by
          simpa using congrFun (congrFun h i) j
        exact Subgroup.zpowers_le.mpr hstab hτ
      rw [hgen, IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem; exact hmem
    · obtain ⟨a, ha⟩ := h i j; simp [← ha]
  have hroot (σ : k' ≃ₐ[k] k') (_ : σ ≠ 1) := exists_isTwistedRoot_glMapMulAut (n := n) (L := k')
    (G := k' ≃ₐ[k] k') σ (orderOf_injective (MulAction.toPermHom (k' ≃ₐ[k] k') k')
      (fun _ _ h ↦ AlgEquiv.ext fun x ↦ Equiv.congr_fun h x) σ)
  have heH (γ : f.range) : f (eH.symm γ) = (γ : GL n k') :=
    congrArg Subtype.val (eH.apply_symm_apply γ)
  have hmain := SemidirectProduct.card_mul_inv_card_sum_star_mul_eq_add_sub_one_mul
    (φ := glMapMulAut n k' (k' ≃ₐ[k] k')) (K := ℂ)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (fun γ : f.range ↦ (A.toClassFunction n).val (eH.symm γ))
    (fun γ : f.range ↦ (A'.toClassFunction n).val (eH.symm γ)) Ψ Ψ'
    hΨ hΨ' hfix (fun σ hσ ↦ ⟨(hroot σ hσ).choose, (hroot σ hσ).choose_spec.left⟩)
    (fun σ hσ g γ h1 h2 ↦ hA σ hσ g (eH.symm γ) h1 (by rwa [heH γ]))
    (fun σ hσ g γ h1 h2 ↦ hA' σ hσ g (eH.symm γ) h1 (by rwa [heH γ]))
  rw [Fintype.card_congr eH.symm.toEquiv, Fintype.sum_equiv eH.symm.toEquiv
    (fun γ : f.range ↦ star ((A.toClassFunction n).val (eH.symm γ)) *
      (A'.toClassFunction n).val (eH.symm γ))
    (fun γ : GL n k ↦ star ((A.toClassFunction n).val γ) * (A'.toClassFunction n).val γ)
    fun _ ↦ rfl] at hmain
  rw [← expect_toClassFunction_eq_rankInner n, Nat.card_eq_fintype_card]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, ← RCLike.star_def]
  convert hmain

end TauCeti.HallAlgebra
