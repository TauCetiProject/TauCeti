/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyDescent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Character

/-!
# Shintani norm classes and characterization of Shintani descent

For an extension of finite fields `k ⊆ k'`, `Γ = Gal(k'/k)`, and `σ ∈ Γ` with fixed field `k₀`,
the *Shintani norm* of `δ ∈ GL_n(k')` along `σ` is the twisted norm
`Nm_σ(δ) := δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)`, which equals `(δσ)^(ord σ)` inside the semidirect
product `GalSemidirect k k' n = GL_n(k') ⋊ Γ`.

By the existence of twisted roots (`TauCeti.exists_isTwistedRoot_glMapMulAut`), every `Nm_σ(δ)` is
conjugate in `GL_n(k')` to an element `γ ∈ GL_n(k₀)`. By conjugacy descent
(`Matrix.GeneralLinearGroup.isConj_of_isConj_map`), this element `γ` is unique up to conjugacy in
`GL_n(k₀)`, so for any `X ∈ HallAlgebra k₀` the *Shintani lift* `shintaniLift σ hσ X δ := X(γ)` is
well-defined and independent of the choice of `γ`.

A function `Ψ` on `GalSemidirect k k' n` invariant under conjugation by `GL_n(k')` descends to `X`
over the coset of `σ` if and only if `Ψ(δσ) = shintaniLift σ hσ X δ` for every `δ ∈ GL_n(k')`.
Moreover, when `k' ≠ k`, the relation `LiftsTo Z A A'` does not determine `A'` from `A`: adding
the character induced from the trivial character of the normal subgroup `GL_m(k')` shows that
`LiftsTo Z A A'` implies `LiftsTo Z A (A' + |Γ| • constOne)`.

## Main definitions

* `TauCeti.HallAlgebra.shintaniNorm`: the twisted norm `Nm_σ(δ) = δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)` in
  `GL_n(k')`.
* `TauCeti.HallAlgebra.shintaniLift`: the Shintani lift `Sh_σ(X)(δ) = X(γ_δ)` of `X` along `σ`.

## Main results

* `TauCeti.HallAlgebra.shintaniNorm_def`: unfolding of `shintaniNorm` to `MonoidHom.twistedNorm`.
* `TauCeti.HallAlgebra.inl_mul_inr_pow_eq_twistedNorm`,
  `TauCeti.HallAlgebra.inl_mul_inr_pow_orderOf_eq_shintaniNorm`,
  `TauCeti.HallAlgebra.shintaniNorm_twisted_conj`: twisted-norm powers in `GalSemidirect k k' n`
  and behavior of `Nm_σ` under `σ`-twisted conjugation.
* `TauCeti.HallAlgebra.exists_conj_pow_orderOf_eq_map`,
  `TauCeti.HallAlgebra.exists_isConj_map_shintaniNorm`: every `inl δ * inr σ` is conjugate by
  `GL_n(k')` to an element over `σ` whose `orderOf σ`-th power lies in `GL_n(k₀)`; in particular
  `Nm_σ(δ)` is conjugate in `GL_n(k')` to the image of some `γ ∈ GL_n(k₀)`.
* `TauCeti.HallAlgebra.shintaniLift_eq_of_isConj`, `TauCeti.HallAlgebra.shintaniLift_eq_of_eq`,
  `TauCeti.HallAlgebra.shintaniLift_twisted_conj`: independence of `Sh_σ(X)(δ)` from the chosen
  norm-class representative `γ ∈ GL_n(k₀)` and invariance under `σ`-twisted conjugation.
* `TauCeti.HallAlgebra.forall_pow_orderOf_eq_map_iff_forall_shintaniLift`,
  `TauCeti.HallAlgebra.descendsTo_iff_forall_shintaniLift`: characterization of coset descent and
  `DescendsTo` in terms of `shintaniLift`.
* `TauCeti.HallAlgebra.LiftsTo.zero_card_aut_smul_constOne`,
  `TauCeti.HallAlgebra.LiftsTo.add_card_aut_smul_constOne`: for a nontrivial extension `k ⊊ k'`,
  `LiftsTo Z 0 (|Γ| • constOne)` holds, so `LiftsTo Z A A'` implies
  `LiftsTo Z A (A' + |Γ| • constOne)`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Extends `TauCeti/RepresentationTheory/CharacterTable/GLn/HallAlgebra/Shintani/Lift.lean`
  (adapted from `src/Lib/LocalGL/Shintani/CosetDescent.lean` of https://github.com/lsernau/grh-lean
  at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix SemidirectProduct TauCeti
open scoped BigOperators

namespace TauCeti.HallAlgebra

/-! ### Shintani norm and norm classes -/

section NormClasses

variable {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
  [Fintype n] [DecidableEq n]

/-- The Shintani norm `Nm_σ(δ) = δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)` in `GL_n(k')`. -/
noncomputable def shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') : GL n k' :=
  MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ

/-- Unfolding lemma for `shintaniNorm` in terms of `MonoidHom.twistedNorm`. -/
theorem shintaniNorm_def (σ : k' ≃ₐ[k] k') (δ : GL n k') :
    shintaniNorm σ δ =
      MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ :=
  (rfl)

/-- `(inl δ * inr σ) ^ m = inl (twistedNorm σ m δ) * inr (σ ^ m)` in `GalSemidirect k k' n`. -/
theorem inl_mul_inr_pow_eq_twistedNorm (σ : k' ≃ₐ[k] k') (m : ℕ) (δ : GL n k') :
    (inl δ * inr σ : GalSemidirect k k' n) ^ m =
      inl (MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom m δ) *
        inr (σ ^ m) := by
  induction m with
  | zero => simp [MonoidHom.twistedNorm_zero]
  | succ m ih =>
    rw [pow_succ', ih, pow_succ', MonoidHom.twistedNorm_succ]
    refine SemidirectProduct.ext ?_ (by simp [mul_assoc])
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inl, SemidirectProduct.right_inr,
      map_one, mul_one, one_mul, mul_assoc]
    -- `MulEquiv.coe_toMonoidHom` identifies `(glMapMulAut ... σ).toMonoidHom` with `glMapMulAut`.
    rfl

/-- Inside `GalSemidirect k k' n`, `(inl δ * inr σ) ^ orderOf σ = inl (shintaniNorm σ δ)`. -/
@[simp]
theorem inl_mul_inr_pow_orderOf_eq_shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') :
    (inl δ * inr σ : GalSemidirect k k' n) ^ orderOf σ = inl (shintaniNorm σ δ) := by
  rw [inl_mul_inr_pow_eq_twistedNorm, pow_orderOf_eq_one, map_one, mul_one, shintaniNorm_def]

/-- The Shintani norm of a `σ`-twisted conjugate of `δ` is conjugate to `shintaniNorm σ δ` in
`GL_n(k')`. -/
theorem shintaniNorm_twisted_conj (σ : k' ≃ₐ[k] k') (g δ : GL n k') :
    shintaniNorm σ (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) =
      g * shintaniNorm σ δ * g⁻¹ := by
  have hpow :
      (inl (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) * inr σ :
        GalSemidirect k k' n) ^ orderOf σ =
      inl g * (inl δ * inr σ : GalSemidirect k k' n) ^ orderOf σ * (inl g)⁻¹ := by
    rw [← conj_pow, ← TauCeti.inl_mul_inl_mul_inr_mul_inv]
  rw [inl_mul_inr_pow_orderOf_eq_shintaniNorm, inl_mul_inr_pow_orderOf_eq_shintaniNorm] at hpow
  exact SemidirectProduct.inl_injective (by simpa [map_mul, map_inv] using hpow)

variable [Finite k']

/-- Every element `inl δ * inr σ` over `σ` is conjugate by some `g : GL n k'` to an element `s₀`
over `σ` whose `orderOf σ`-th power equals `inl (γ.map (algebraMap k₀ k'))` for some
`γ : GL n k₀`. -/
theorem exists_conj_pow_orderOf_eq_map (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) (δ : GL n k') :
    ∃ (g : GL n k') (s₀ : GalSemidirect k k' n) (γ : GL n k₀),
      inl g * s₀ * (inl g)⁻¹ = inl δ * inr σ ∧
        s₀.right = σ ∧ s₀ ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) := by
  obtain ⟨ρ, hρ, -⟩ :=
    exists_isTwistedRoot_glMapMulAut (n := n) (L := k') σ (orderOf_toPermHom_algEquiv σ)
  obtain ⟨g, γ₀, hg⟩ := hρ.exists_inl_mul_mul_inv_eq (inl δ * inr σ) (by simp)
  let e := fixedSubgroupGlMapMulAutEquiv (n := n) (L := k') (G := k' ≃ₐ[k] k') (by simpa using hσ)
  let γ : GL n k₀ := e.symm γ₀
  have hγ : γ.map (algebraMap k₀ k') = (γ₀ : GL n k') := by
    rw [← coe_fixedSubgroupGlMapMulAutEquiv_apply (n := n) (L := k') (G := k' ≃ₐ[k] k')
      (by simpa using hσ) γ]
    exact congrArg Subtype.val (e.apply_symm_apply γ₀)
  refine ⟨g, inl (ρ γ₀) * inr σ, γ, hg, by simp, ?_⟩
  rw [hρ.inl_mul_inr_pow_orderOf, hγ]

/-- **Existence of Shintani norm classes.** For `σ ∈ Gal(k'/k)` with fixed field `k₀`, the Shintani
norm `Nm_σ(δ)` of every `δ ∈ GL_n(k')` is conjugate in `GL_n(k')` to an element of `GL_n(k₀)`. -/
theorem exists_isConj_map_shintaniNorm (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) (δ : GL n k') :
    ∃ γ : GL n k₀, IsConj (γ.map (algebraMap k₀ k')) (shintaniNorm σ δ) := by
  obtain ⟨g, s₀, γ, hg, -, hpow⟩ := exists_conj_pow_orderOf_eq_map σ hσ δ
  refine ⟨γ, isConj_iff.mpr ⟨g, ?_⟩⟩
  have h' := congrArg (· ^ orderOf σ) hg
  rw [conj_pow, hpow, inl_mul_inr_pow_orderOf_eq_shintaniNorm] at h'
  exact SemidirectProduct.inl_injective (by simpa [map_mul, map_inv] using h')

/-- The *Shintani lift* `Sh_σ(X)(δ) := X(γ_δ)` of `X ∈ HallAlgebra k₀` along `σ ∈ Gal(k'/k)` with
fixed field `k₀`, where `γ_δ ∈ GL_n(k₀)` is any element whose image in `GL_n(k')` is conjugate to
`Nm_σ(δ)`. -/
noncomputable def shintaniLift (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) (δ : GL n k') : ℂ :=
  (X.toClassFunction n).val (exists_isConj_map_shintaniNorm σ hσ δ).choose

/-- `shintaniLift σ hσ X δ` evaluates `X` at any `γ ∈ GL_n(k₀)` whose image in `GL_n(k')` is
conjugate to `Nm_σ(δ)`. -/
theorem shintaniLift_eq_of_isConj (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) {δ : GL n k'} {γ : GL n k₀}
    (hγ : IsConj (γ.map (algebraMap k₀ k')) (shintaniNorm σ δ)) :
    shintaniLift σ hσ X δ = (X.toClassFunction n).val γ := by
  have : Module.Finite k₀ k' := Module.Finite.of_finite
  have hchoose := (exists_isConj_map_shintaniNorm σ hσ δ).choose_spec
  exact ClassFunction.eq_of_isConj (X.toClassFunction n)
    (GeneralLinearGroup.isConj_of_isConj_map (hchoose.trans hγ.symm))

/-- If `Nm_σ(δ)` is already the image of `γ ∈ GL_n(k₀)`, then `Sh_σ(X)(δ) = X(γ)`. -/
theorem shintaniLift_eq_of_eq (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) {δ : GL n k'} {γ : GL n k₀}
    (hγ : shintaniNorm σ δ = γ.map (algebraMap k₀ k')) :
    shintaniLift σ hσ X δ = (X.toClassFunction n).val γ :=
  shintaniLift_eq_of_isConj σ hσ X (hγ ▸ IsConj.refl _)

/-- The Shintani lift `Sh_σ(X)` is invariant under `σ`-twisted conjugation on `GL_n(k')`. -/
theorem shintaniLift_twisted_conj (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) (g δ : GL n k') :
    shintaniLift σ hσ X (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) =
      shintaniLift σ hσ X δ := by
  obtain ⟨γ, hγ⟩ := exists_isConj_map_shintaniNorm σ hσ δ
  rw [shintaniLift_eq_of_isConj σ hσ X hγ]
  exact shintaniLift_eq_of_isConj σ hσ X
    (by rw [shintaniNorm_twisted_conj]; exact hγ.trans (isConj_iff.mpr ⟨g, rfl⟩))

/-! ### Characterization of descent and non-uniqueness of lifts -/

/-- A function `Ψ` on `GalSemidirect k k' n` invariant under conjugation by `GL_n(k')` agrees with
`X` at every `s` over `σ` with `s ^ orderOf σ = inl (γ.map (algebraMap k₀ k'))` if and only if
`Ψ (inl δ * inr σ) = Sh_σ(X)(δ)` for all `δ ∈ GL_n(k')`. -/
theorem forall_pow_orderOf_eq_map_iff_forall_shintaniLift (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    {Ψ : GalSemidirect k k' n → ℂ}
    (hΨ : ∀ (g : GL n k') (s : GalSemidirect k k' n), Ψ (inl g * s * (inl g)⁻¹) = Ψ s)
    {X : HallAlgebra k₀} :
    (∀ (s : GalSemidirect k k' n) (γ : GL n k₀),
      s.right = σ → s ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) →
      Ψ s = (X.toClassFunction n).val γ) ↔
      ∀ δ : GL n k', Ψ (inl δ * inr σ) = shintaniLift σ hσ X δ := by
  constructor
  · intro hdesc δ
    obtain ⟨g, s₀, γ, hg, hs₀, hpow⟩ := exists_conj_pow_orderOf_eq_map σ hσ δ
    have hconj : IsConj (γ.map (algebraMap k₀ k')) (shintaniNorm σ δ) := by
      refine isConj_iff.mpr ⟨g, ?_⟩
      have h' := congrArg (· ^ orderOf σ) hg
      rw [conj_pow, hpow, inl_mul_inr_pow_orderOf_eq_shintaniNorm] at h'
      exact SemidirectProduct.inl_injective (by simpa [map_mul, map_inv] using h')
    rw [shintaniLift_eq_of_isConj σ hσ X hconj, ← hg, hΨ]
    exact hdesc s₀ γ hs₀ hpow
  · intro hval s γ hs hpow
    have hs_eq : s = inl s.left * inr σ := by
      rw [← hs]; exact (SemidirectProduct.inl_left_mul_inr_right s).symm
    rw [hs_eq] at hpow ⊢
    rw [inl_mul_inr_pow_orderOf_eq_shintaniNorm] at hpow
    rw [hval, shintaniLift_eq_of_eq σ hσ X (SemidirectProduct.inl_injective hpow)]

/-- A function `Ψ` on `GalSemidirect k k' n` invariant under conjugation by `GL_n(k')` satisfies
`DescendsTo Ψ X` if and only if `Ψ (inl δ * inr σ) = Sh_σ(X)(δ)` for every `σ` with fixed field
`k₀` and every `δ ∈ GL_n(k')`. -/
theorem descendsTo_iff_forall_shintaniLift {Ψ : GalSemidirect k k' n → ℂ}
    (hΨ : ∀ (g : GL n k') (s : GalSemidirect k k' n), Ψ (inl g * s * (inl g)⁻¹) = Ψ s)
    {X : HallAlgebra k₀} :
    DescendsTo Ψ X ↔
      ∀ (σ : k' ≃ₐ[k] k') (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
        (δ : GL n k'), Ψ (inl δ * inr σ) = shintaniLift σ hσ X δ := by
  rw [descendsTo_iff_forall]
  exact forall_congr' fun σ ↦ forall_congr' fun hσ ↦
    forall_pow_orderOf_eq_map_iff_forall_shintaniLift σ hσ hΨ

/-- For a nontrivial extension of finite fields `k ⊊ k'`, the zero function on `k` lifts to
`|Gal(k'/k)| • constOne` on `k'`, witnessed by the character induced from the trivial character
of the normal subgroup `GL_m(k')`. -/
theorem LiftsTo.zero_card_aut_smul_constOne {Z : Type*} [CommSemiring Z] [Algebra Z ℂ]
    (hproper : ¬Function.Surjective (algebraMap k k')) :
    LiftsTo Z (0 : HallAlgebra k)
      ((Nat.card (k' ≃ₐ[k] k') : ℂ) • (HallAlgebra.constOne : HallAlgebra k')) := by
  classical
  rw [liftsTo_iff_forall]
  intro m
  let H : Subgroup (GalSemidirect k k' (Fin m)) :=
    (SemidirectProduct.rightHom (N := GL (Fin m) k') (G := k' ≃ₐ[k] k')
      (φ := glMapMulAut (Fin m) k' (k' ≃ₐ[k] k'))).ker
  have : H.Normal := MonoidHom.normal_ker _
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [hasCommonLift_iff]
  refine ⟨H.indClassFun (1 : H → ℂ),
    Subgroup.indClassFun_mem_span_character H one_mem_span_character, ?_, ?_⟩
  · rw [descendsTo_iff_forall]
    intro σ hσ s γ hs _
    have hσ1 : σ ≠ 1 := fun h1 ↦ hproper fun x ↦ hσ.ge (by simp [h1, Function.IsFixedPt])
    have hsH : s ∉ H := fun hs_mem ↦ hσ1 (by simpa [H, hs] using hs_mem)
    simp [Subgroup.indClassFun_apply_of_notMem H (1 : H → ℂ) hsH]
  · rw [descendsTo_self_iff]
    funext g
    rw [Subgroup.indClassFun_apply]
    have hgH : inl g ∈ H := by simp [H]
    let := Fintype.ofFinite (GalSemidirect k k' (Fin m) ⧸ H)
    rw [Finset.sum_congr rfl fun t _ ↦ by
      rw [dite_eq_left (by simpa [mul_assoc] using ‹H.Normal›.conj_mem' _ hgH (Quotient.out t)),
        Pi.one_apply]]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      toClassFunction_apply, HallAlgebra.smul_apply, HallAlgebra.constOne_apply]
    congr 1
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective).toEquiv

/-- For a nontrivial extension of finite fields `k ⊊ k'`, the relation `LiftsTo Z A A'` does not
determine `A'` from `A`: it also implies `LiftsTo Z A (A' + |Gal(k'/k)| • constOne)`. -/
theorem LiftsTo.add_card_aut_smul_constOne {Z : Type*} [CommSemiring Z] [Algebra Z ℂ]
    (hproper : ¬Function.Surjective (algebraMap k k')) {A : HallAlgebra k} {A' : HallAlgebra k'}
    (h : LiftsTo Z A A') :
    LiftsTo Z A (A' + (Nat.card (k' ≃ₐ[k] k') : ℂ) • (HallAlgebra.constOne : HallAlgebra k')) := by
  simpa using h.add (LiftsTo.zero_card_aut_smul_constOne hproper)

end NormClasses

end TauCeti.HallAlgebra
