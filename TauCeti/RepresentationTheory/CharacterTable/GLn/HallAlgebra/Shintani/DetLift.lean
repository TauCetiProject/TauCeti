/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Norm.Basic
import TauCeti.GroupTheory.SemidirectProduct.NormHom

/-!
# Shintani lifting of determinant characters `χ ∘ det`

For an extension `k ⊆ k'` of fields and characters `χ : MulChar k ℂ`, `χ' : MulChar k' ℂ`
related by `χ' = χ ∘ N_{k'/k}` (in particular, `χ = θ_a|_k` and `χ' = θ_a|_{k'}` for the same
root name `a ∈ kˣ` via `MulChar.thetaCharHom` when `k, k'` are finite), `(g, σ) ↦ χ'(det g)`
defines a one-dimensional character `TauCeti.HallAlgebra.detNormLift` of `GL_n(k') ⋊ Gal(k'/k)`.
Its character restricts to `χ' ∘ det` on `GL_n(k')` and equals `χ ∘ det` on every generator coset
`σ` of `Gal(k'/k)`
(`TauCeti.HallAlgebra.character_ofLinearCharacter_detNormLift_eq_detChar_of_pow_eq_inl`,
`MulChar.exists_linearCharacter_lift_detChar`).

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

/-- A multiplicative character `χ' : MulChar k' ℂ` factoring through `Algebra.norm k` is invariant
under every `k`-algebra automorphism `σ : k' ≃ₐ[k] k'`. -/
theorem apply_algEquiv_of_eq_comp_norm {k k' : Type*} [Field k] [Field k'] [Algebra k k']
    {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k'))) (σ : k' ≃ₐ[k] k') (y : k'ˣ) :
    χ' (σ y) = χ' y := by
  rw [hnorm y, ← Algebra.norm_eq_of_algEquiv σ (y : k')]
  simpa [Units.coe_map] using hnorm (Units.map σ.toMonoidHom y)

end MulChar

namespace TauCeti.HallAlgebra

variable {k k' n : Type*} [Field k] [Field k'] [Algebra k k'] [Fintype n] [DecidableEq n]

/-- Given `χ : MulChar k ℂ` and `χ' : MulChar k' ℂ` with `χ' = χ ∘ N_{k'/k}` on `(k')ˣ`, the
one-dimensional character `(g, σ) ↦ χ'(det g)` of `GL_n(k') ⋊ Gal(k'/k)`. -/
noncomputable def detNormLift {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k'))) :
    GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k') →* ℂˣ :=
  SemidirectProduct.lift (χ'.toUnitHom.comp Matrix.GeneralLinearGroup.det) 1 fun σ ↦
    MonoidHom.ext fun g ↦ Units.ext <| by
      simp only [MonoidHom.one_apply, map_one, MulEquiv.coe_toMonoidHom, MulAut.one_apply,
        MonoidHom.comp_apply, MulChar.coe_toUnitHom, val_det_glMapMulAut, AlgEquiv.smul_def]
      exact MulChar.apply_algEquiv_of_eq_comp_norm hnorm σ g.det

/-- Evaluation of `detNormLift hnorm` on `(g, σ)`. -/
@[simp]
theorem detNormLift_apply {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k')))
    (g : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')) :
    detNormLift hnorm g = χ'.toUnitHom g.left.det := by
  simp [detNormLift]

/-- On `GL_n(k')`, `detNormLift` restricts to `χ' ∘ det`. -/
theorem character_ofLinearCharacter_detNormLift_inl {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k'))) (g : GL n k') :
    (FDRep.ofLinearCharacter (detNormLift (n := n) hnorm)).character (inl g) =
      (χ'.detChar.toClassFunction n).val g := by
  simp [detNormLift_apply]

/-- On the coset of any generator `σ` of `Gal(k'/k)`, `detNormLift` equals `χ ∘ det` at any `γ`
whose scalar extension is `g ^ orderOf σ`. -/
theorem character_ofLinearCharacter_detNormLift_eq_detChar_of_pow_eq_inl
    [FiniteDimensional k k'] [IsGalois k k']
    {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k'))) {σ : k' ≃ₐ[k] k'}
    (hσ : Subgroup.zpowers σ = ⊤)
    {g : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')} {γ : GL n k}
    (hg : g.right = σ) (hpow : g ^ orderOf σ = inl (GeneralLinearGroup.map (algebraMap k k') γ)) :
    (FDRep.ofLinearCharacter (detNormLift (n := n) hnorm)).character g =
      (χ.detChar.toClassFunction n).val γ := by
  classical
  have hdet_pow : algebraMap k k' (Algebra.norm k (g.left.det : k')) =
      algebraMap k k' (γ.det : k) := by
    have hnh := MonoidHom.normHom_eq_map_left_pow_orderOf
      (φ := glMapMulAut n k' (k' ≃ₐ[k] k')) (Matrix.GeneralLinearGroup.det (n := n) (R := k'))
      hσ hg
    rw [MonoidHom.normHom_apply, hpow, left_inl] at hnh
    have hval := congrArg Units.val hnh
    rw [Units.coe_prod, Matrix.GeneralLinearGroup.val_det_map] at hval
    rw [Algebra.norm_eq_prod_automorphisms, ← hval]
    -- `Algebra.norm_eq_prod_automorphisms` and `MonoidHom.normHom_eq_map_left_pow_orderOf` use
    -- different `Fintype (k' ≃ₐ[k] k')` instances (`Fintype.ofFinite` vs. `classical`); reconcile
    -- their `Finset.univ` sets explicitly.
    exact Finset.prod_congr (Finset.ext fun _ ↦ by simp) fun τ _ ↦ by
      rw [← AlgEquiv.smul_def, ← val_det_glMapMulAut]
  have hnorm_eq : Algebra.norm k (g.left.det : k') = (γ.det : k) :=
    (algebraMap k k').injective hdet_pow
  have h1 := hnorm g.left.det
  rw [hnorm_eq] at h1
  rw [MulChar.toClassFunction_detChar, FDRep.char_ofLinearCharacter]
  simpa [detNormLift_apply] using h1

end TauCeti.HallAlgebra

namespace MulChar

/-- **Shintani lifting of determinant characters (`§5.4(b)`).** If `χ` on `k` and `χ'` on `k'`
share the same root name `a ∈ kˣ` under `T.thetaCharHom`, then `GL_n(k') ⋊ Gal(k'/k)` admits a
one-dimensional character restricting to `χ' ∘ det` on `GL_n(k')` and descending to `χ ∘ det` on
the coset of every generator `σ` of `Gal(k'/k)`. -/
theorem exists_linearCharacter_lift_detChar {k k' n K : Type*} [Field k] [Field k'] [Finite k]
    [Finite k'] [Algebra k k'] [Fintype n] [DecidableEq n] [CommRing K] [Nontrivial K]
    [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] (T : MulChar K ℂ) (a : kˣ) {χ : MulChar k ℂ}
    {χ' : MulChar k' ℂ} (hχ : χ = T.thetaCharHom (k := k) a)
    (hχ' : χ' = T.thetaCharHom (k := k') (Units.map (algebraMap k k').toMonoidHom a)) :
    ∃ ρ : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k') →* ℂˣ,
      (∀ g : GL n k', (FDRep.ofLinearCharacter ρ).character (inl g) =
        (χ'.detChar.toClassFunction n).val g) ∧
      (∀ (σ : k' ≃ₐ[k] k') (_ : Subgroup.zpowers σ = ⊤) (g) (γ : GL n k), g.right = σ →
        g ^ orderOf σ = inl (GeneralLinearGroup.map (algebraMap k k') γ) →
          (FDRep.ofLinearCharacter ρ).character g = (χ.detChar.toClassFunction n).val γ) := by
  have : Module.Finite k k' := Module.Finite.of_finite
  have hnorm : ∀ y : k'ˣ, χ' y = χ (Algebra.norm k (y : k')) := fun y ↦ by
    rw [hχ, hχ', T.thetaCharHom_algebraMap_eq_norm a (y : k')]
  exact ⟨TauCeti.HallAlgebra.detNormLift hnorm,
    TauCeti.HallAlgebra.character_ofLinearCharacter_detNormLift_inl hnorm,
    fun _ hσ _ _ hg hpow ↦
      TauCeti.HallAlgebra.character_ofLinearCharacter_detNormLift_eq_detChar_of_pow_eq_inl
        hnorm hσ hg hpow⟩

end MulChar
