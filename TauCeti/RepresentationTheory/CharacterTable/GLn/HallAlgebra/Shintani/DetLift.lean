/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Basic
import TauCeti.GroupTheory.SemidirectProduct.NormHom

/-!
# Shintani lifting of determinant characters `χ ∘ det`

For an extension `k ⊆ k'` of finite fields and characters `χ : MulChar k ℂ`, `χ' : MulChar k' ℂ`
related by `χ' = χ ∘ N_{k'/k}` (in particular, `χ = θ_a|_k` and `χ' = θ_a|_{k'}` for the same
root name `a ∈ kˣ` via `MulChar.thetaCharHom`), `(g, σ) ↦ χ'(det g)` defines a one-dimensional
character `TauCeti.HallAlgebra.detNormLift` of `GL_n(k') ⋊ Gal(k'/k)`. Its character restricts to
`χ' ∘ det` on `GL_n(k')` and descends to `χ ∘ det` on every generator coset `σ` of `Gal(k'/k)`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from `New.lift_detChar` in `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of
  grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix SemidirectProduct TauCeti
open scoped BigOperators

namespace MulChar

/-- Base change of `MulChar.thetaCharHom` along an extension `k ⊆ k'` of finite fields: for
`a ∈ kˣ` and `y ∈ k'`, `θ_a` over `k'` evaluates at `y` to `θ_a` over `k` at `N_{k'/k}(y)`. -/
theorem thetaCharHom_algebraMap_eq_norm {k k' K : Type*} [Field k] [Field k'] [Field K]
    [Finite k] [Finite k'] [Algebra k k'] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
    (T : MulChar K ℂ) (a : kˣ) (y : k') :
    T.thetaCharHom (k := k') (Units.map (algebraMap k k').toMonoidHom a) y =
      T.thetaCharHom (k := k) a (Algebra.norm k y) := by
  classical
  let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite k'
  have : Module.Finite k k' := Module.Finite.of_finite
  rw [thetaCharHom_apply, thetaCharHom_apply]
  by_cases hy : y = 0
  · subst hy; simp [Algebra.norm_zero]
  · have hq : 2 ≤ Nat.card k := Finite.one_lt_card
    have hr : Module.finrank k k' ≠ 0 := Module.finrank_pos.ne'
    have hcard : Nat.card k' = Nat.card k ^ Module.finrank k k' := by
      simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := k) (V := k')
    have ha : (algebraMap k K (a : k)) ^ (Nat.card k - 1) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← Nat.card_units, pow_card_eq_one', Units.val_one,
        map_one]
    have hy_pow : (algebraMap k' K y) ^ (Nat.card k ^ Module.finrank k k' - 1) = 1 := by
      rw [← hcard, ← map_pow, ← Units.val_mk0 hy, ← Units.val_pow_eq_pow_val, ← Nat.card_units,
        pow_card_eq_one', Units.val_one, map_one]
    have hstep := T.thetaChar_eq_apply_norm_pow hq hr 1 ha hy_pow
    rw [pow_one, pow_one] at hstep
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ← IsScalarTower.algebraMap_apply k k' K, hcard, hstep, ← map_pow,
      ← FiniteField.algebraMap_norm_eq_pow_sum k k' y, ← IsScalarTower.algebraMap_apply k k' K]

end MulChar

namespace TauCeti.HallAlgebra

variable {k k' n : Type*} [Field k] [Field k'] [Algebra k k'] [Fintype n] [DecidableEq n]

/-- Given `χ : MulChar k ℂ` and `χ' : MulChar k' ℂ` with `χ' = χ ∘ N_{k'/k}` on `(k')ˣ`, the
one-dimensional character `(g, σ) ↦ χ'(det g)` of `GL_n(k') ⋊ Gal(k'/k)`. -/
noncomputable def detNormLift {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k'))) :
    GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k') →* ℂˣ where
  toFun g := χ'.toUnitHom g.left.det
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hσ (σ : k' ≃ₐ[k] k') (y : k'ˣ) : χ' (σ y) = χ' y := by
      have h1 := hnorm (Units.map σ.toMonoidHom y)
      simp [Units.coe_map, Algebra.norm_eq_of_algEquiv] at h1
      exact h1.trans (hnorm y).symm
    ext
    simp only [SemidirectProduct.mul_left, map_mul, Units.val_mul, MulChar.coe_toUnitHom]
    congr 1
    have hdet : ((glMapMulAut n k' (k' ≃ₐ[k] k') g₁.right g₂.left).det : k') =
        g₁.right (g₂.left.det : k') := by
      rw [glMapMulAut_apply]
      simpa [Units.coe_map] using congrArg Units.val
        (Matrix.GeneralLinearGroup.map_det
          (MulSemiringAction.toRingHom (k' ≃ₐ[k] k') k' g₁.right) g₂.left)
    rw [hdet, hσ]

/-- Evaluation of `detNormLift hnorm` on `(g, σ)`. -/
@[simp]
theorem detNormLift_apply {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k')))
    (g : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')) :
    detNormLift hnorm g = χ'.toUnitHom g.left.det :=
  (rfl)

/-- On `GL_n(k')`, `detNormLift` restricts to `χ' ∘ det`. -/
theorem character_ofLinearCharacter_detNormLift_inl {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k'))) (g : GL n k') :
    (FDRep.ofLinearCharacter (detNormLift (n := n) hnorm)).character (inl g) =
      (χ'.detChar.toClassFunction n).val g := by
  simp [detNormLift]

/-- On the coset of any generator `σ` of `Gal(k'/k)`, `detNormLift` descends to `χ ∘ det` on
`GL_n(k)`. -/
theorem character_ofLinearCharacter_detNormLift_descends [Finite k'] {χ : MulChar k ℂ}
    {χ' : MulChar k' ℂ} (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k'))) {σ : k' ≃ₐ[k] k'}
    (hσ : Subgroup.zpowers σ = ⊤)
    {g : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')} {γ : GL n k}
    (hg : g.right = σ) (hpow : g ^ orderOf σ = inl (GeneralLinearGroup.map (algebraMap k k') γ)) :
    (FDRep.ofLinearCharacter (detNormLift (n := n) hnorm)).character g =
      (χ.detChar.toClassFunction n).val γ := by
  classical
  let _ := Fintype.ofFinite (k' ≃ₐ[k] k')
  have : Module.Finite k k' := Module.Finite.of_finite
  have hdet_pow : algebraMap k k' (Algebra.norm k (g.left.det : k')) =
      algebraMap k k' (γ.det : k) := by
    have hnh := MonoidHom.normHom_eq_map_left_pow_orderOf
      (φ := glMapMulAut n k' (k' ≃ₐ[k] k')) (Matrix.GeneralLinearGroup.det (n := n) (R := k'))
      hσ hg
    rw [MonoidHom.normHom_apply, hpow, left_inl] at hnh
    have hval := congrArg Units.val hnh
    rw [Units.coe_prod] at hval
    have hmap : ((GeneralLinearGroup.map (algebraMap k k') γ).det : k') =
        algebraMap k k' (γ.det : k) := by
      simpa [Units.coe_map] using
        congrArg Units.val (Matrix.GeneralLinearGroup.map_det (algebraMap k k') γ)
    rw [Algebra.norm_eq_prod_automorphisms, ← hmap, ← hval]
    refine Finset.prod_congr (congrArg (@Finset.univ (k' ≃ₐ[k] k')) (Subsingleton.elim _ _))
      fun τ _ ↦ ?_
    rw [glMapMulAut_apply]
    simpa [Units.coe_map] using congrArg Units.val
      (Matrix.GeneralLinearGroup.map_det
        (MulSemiringAction.toRingHom (k' ≃ₐ[k] k') k' τ) g.left).symm
  have hnorm_eq : Algebra.norm k (g.left.det : k') = (γ.det : k) :=
    (algebraMap k k').injective hdet_pow
  have h1 := hnorm g.left.det
  rw [hnorm_eq] at h1
  rw [MulChar.toClassFunction_detChar, FDRep.char_ofLinearCharacter]
  simpa [detNormLift] using h1

/-- **Shintani lifting of determinant characters (`§5.4(b)`).** If `χ` on `k` and `χ'` on `k'`
share the same root name `a ∈ kˣ` under `T.thetaCharHom`, then `GL_n(k') ⋊ Gal(k'/k)` admits a
one-dimensional character restricting to `χ' ∘ det` on `GL_n(k')` and descending to `χ ∘ det` on
the coset of every generator `σ` of `Gal(k'/k)`. -/
theorem exists_linearCharacter_lift_detChar [Finite k] [Finite k'] {K : Type*} [Field K]
    [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] (T : MulChar K ℂ) (a : kˣ) {χ : MulChar k ℂ}
    {χ' : MulChar k' ℂ} (hχ : χ = T.thetaCharHom (k := k) a)
    (hχ' : χ' = T.thetaCharHom (k := k') (Units.map (algebraMap k k').toMonoidHom a)) :
    ∃ ρ : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k') →* ℂˣ,
      (∀ g : GL n k', (FDRep.ofLinearCharacter ρ).character (inl g) =
        (χ'.detChar.toClassFunction n).val g) ∧
      (∀ (σ : k' ≃ₐ[k] k') (_ : Subgroup.zpowers σ = ⊤) (g) (γ : GL n k), g.right = σ →
        g ^ orderOf σ = inl (GeneralLinearGroup.map (algebraMap k k') γ) →
          (FDRep.ofLinearCharacter ρ).character g = (χ.detChar.toClassFunction n).val γ) := by
  have hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k')) := fun y ↦ by
    rw [hχ, hχ', T.thetaCharHom_algebraMap_eq_norm a (y : k')]
  exact ⟨detNormLift hnorm, character_ofLinearCharacter_detNormLift_inl hnorm,
    fun _ hσ _ _ hg hpow ↦ character_ofLinearCharacter_detNormLift_descends hnorm hσ hg hpow⟩

end TauCeti.HallAlgebra
