/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Shintani.Norm
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Descent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot

/-!
# Shintani lift and characterization of Shintani descent

For an extension of finite fields `k ⊆ k'`, `Γ = Gal(k'/k)`, and `σ ∈ Γ` with fixed field `k₀`,
by `AlgEquiv.exists_isConj_map_shintaniNorm` the Shintani norm `Nm_σ(δ)` (`AlgEquiv.shintaniNorm`)
of every `δ ∈ GL_n(k')` is conjugate in `GL_n(k')` to an element `γ ∈ GL_n(k₀)`. By conjugacy
descent (`Matrix.GeneralLinearGroup.isConj_of_isConj_map`), this element `γ` is unique up to
conjugacy in `GL_n(k₀)`, so for any `X ∈ HallAlgebra k₀` the *Shintani lift*
`σ.shintaniLift hσ X δ := X(γ)` is well-defined and independent of the choice of `γ`.

A function `Ψ` on `GalSemidirect k k' n` invariant under conjugation by `GL_n(k')` descends to `X`
over the coset of `σ` if and only if `Ψ(δσ) = σ.shintaniLift hσ X δ` for every `δ ∈ GL_n(k')`.

## Main definitions

* `AlgEquiv.shintaniLift`: the Shintani lift `Sh_σ(X)(δ) = X(γ_δ)` of `X` along `σ`.

## Main results

* `AlgEquiv.shintaniLift_eq_of_isConj`, `AlgEquiv.shintaniLift_eq_of_eq`,
  `AlgEquiv.shintaniLift_twisted_conj`: independence of `Sh_σ(X)(δ)` from the chosen
  norm-class representative `γ ∈ GL_n(k₀)` and invariance under `σ`-twisted conjugation.
* `AlgEquiv.shintaniLift_zero`, `AlgEquiv.shintaniLift_add`, `AlgEquiv.shintaniLift_smul`:
  `ℂ`-linearity of `X ↦ σ.shintaniLift hσ X δ`.
* `AlgEquiv.forall_pow_orderOf_eq_map_iff_forall_shintaniLift`,
  `TauCeti.HallAlgebra.descendsTo_iff_forall_shintaniLift`: characterization of coset descent and
  `DescendsTo` in terms of `shintaniLift`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan **28** (1976), 396–414.

Extends `TauCeti/RepresentationTheory/CharacterTable/GLn/HallAlgebra/Shintani/Lift.lean`
(adapted from `src/Lib/LocalGL/Shintani/CosetDescent.lean` of `grh-lean`,
https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open Matrix SemidirectProduct TauCeti TauCeti.HallAlgebra

namespace AlgEquiv

section NormClasses

variable {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
  [Fintype n] [DecidableEq n] [Finite k']

/-- The *Shintani lift* `Sh_σ(X)(δ) := X(γ_δ)` of `X ∈ HallAlgebra k₀` along `σ ∈ Gal(k'/k)` with
fixed field `k₀`, where `γ_δ ∈ GL_n(k₀)` is any element whose image in `GL_n(k')` is conjugate to
`Nm_σ(δ)`. -/
noncomputable def shintaniLift (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) (δ : GL n k') : ℂ :=
  (X.toClassFunction n).val (σ.exists_isConj_map_shintaniNorm hσ δ).choose

/-- `σ.shintaniLift hσ X δ` evaluates `X` at any `γ ∈ GL_n(k₀)` whose image in `GL_n(k')` is
conjugate to `Nm_σ(δ)`. -/
theorem shintaniLift_eq_of_isConj (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) {δ : GL n k'} {γ : GL n k₀}
    (hγ : IsConj (γ.map (algebraMap k₀ k')) (σ.shintaniNorm δ)) :
    σ.shintaniLift hσ X δ = (X.toClassFunction n).val γ := by
  have : Module.Finite k₀ k' := Module.Finite.of_finite
  have hchoose := (σ.exists_isConj_map_shintaniNorm hσ δ).choose_spec
  exact ClassFunction.eq_of_isConj (X.toClassFunction n)
    (GeneralLinearGroup.isConj_of_isConj_map (hchoose.trans hγ.symm))

/-- If `Nm_σ(δ)` is already the image of `γ ∈ GL_n(k₀)`, then `Sh_σ(X)(δ) = X(γ)`. -/
theorem shintaniLift_eq_of_eq (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) {δ : GL n k'} {γ : GL n k₀}
    (hγ : σ.shintaniNorm δ = γ.map (algebraMap k₀ k')) :
    σ.shintaniLift hσ X δ = (X.toClassFunction n).val γ :=
  σ.shintaniLift_eq_of_isConj hσ X (hγ ▸ IsConj.refl _)

/-- The Shintani lift `Sh_σ(X)` is invariant under `σ`-twisted conjugation on `GL_n(k')`. -/
theorem shintaniLift_twisted_conj (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) (g δ : GL n k') :
    σ.shintaniLift hσ X (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) =
      σ.shintaniLift hσ X δ := by
  obtain ⟨γ, hγ⟩ := σ.exists_isConj_map_shintaniNorm hσ δ
  rw [σ.shintaniLift_eq_of_isConj hσ X hγ]
  exact σ.shintaniLift_eq_of_isConj hσ X
    (by rw [σ.shintaniNorm_twisted_conj]; exact hγ.trans (isConj_iff.mpr ⟨g, rfl⟩))

/-- The Shintani lift of `0 : HallAlgebra k₀` vanishes everywhere. -/
@[simp]
theorem shintaniLift_zero (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) (δ : GL n k') :
    σ.shintaniLift hσ (0 : HallAlgebra k₀) δ = 0 := by
  obtain ⟨γ, hγ⟩ := σ.exists_isConj_map_shintaniNorm hσ δ
  simp [σ.shintaniLift_eq_of_isConj hσ 0 hγ]

/-- The Shintani lift is additive in `X : HallAlgebra k₀`. -/
@[simp]
theorem shintaniLift_add (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X Y : HallAlgebra k₀) (δ : GL n k') :
    σ.shintaniLift hσ (X + Y) δ = σ.shintaniLift hσ X δ + σ.shintaniLift hσ Y δ := by
  obtain ⟨γ, hγ⟩ := σ.exists_isConj_map_shintaniNorm hσ δ
  simp [σ.shintaniLift_eq_of_isConj hσ (X + Y) hγ, σ.shintaniLift_eq_of_isConj hσ X hγ,
    σ.shintaniLift_eq_of_isConj hσ Y hγ]

/-- The Shintani lift is `ℂ`-homogeneous in `X : HallAlgebra k₀`. -/
@[simp]
theorem shintaniLift_smul (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (c : ℂ) (X : HallAlgebra k₀) (δ : GL n k') :
    σ.shintaniLift hσ (c • X) δ = c * σ.shintaniLift hσ X δ := by
  obtain ⟨γ, hγ⟩ := σ.exists_isConj_map_shintaniNorm hσ δ
  simp [σ.shintaniLift_eq_of_isConj hσ (c • X) hγ, σ.shintaniLift_eq_of_isConj hσ X hγ]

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
      ∀ δ : GL n k', Ψ (inl δ * inr σ) = σ.shintaniLift hσ X δ := by
  constructor
  · intro hdesc δ
    obtain ⟨g, s₀, γ, hg, hs₀, hpow, hconj⟩ := σ.exists_conj_pow_orderOf_eq_map hσ δ
    rw [σ.shintaniLift_eq_of_isConj hσ X hconj, ← hg, hΨ]
    exact hdesc s₀ γ hs₀ hpow
  · intro hval s γ hs hpow
    have hs_eq : s = inl s.left * inr σ := by
      rw [← hs]; exact (SemidirectProduct.inl_left_mul_inr_right s).symm
    rw [hs_eq] at hpow ⊢
    rw [σ.inl_mul_inr_pow_orderOf_eq_shintaniNorm] at hpow
    rw [hval, σ.shintaniLift_eq_of_eq hσ X (SemidirectProduct.inl_injective hpow)]

end NormClasses

end AlgEquiv

namespace TauCeti.HallAlgebra

variable {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
  [Fintype n] [DecidableEq n] [Finite k']

/-- A function `Ψ` on `GalSemidirect k k' n` invariant under conjugation by `GL_n(k')` satisfies
`DescendsTo Ψ X` if and only if `Ψ (inl δ * inr σ) = Sh_σ(X)(δ)` for every `σ` with fixed field
`k₀` and every `δ ∈ GL_n(k')`. -/
theorem descendsTo_iff_forall_shintaniLift {Ψ : GalSemidirect k k' n → ℂ}
    (hΨ : ∀ (g : GL n k') (s : GalSemidirect k k' n), Ψ (inl g * s * (inl g)⁻¹) = Ψ s)
    {X : HallAlgebra k₀} :
    DescendsTo Ψ X ↔
      ∀ (σ : k' ≃ₐ[k] k') (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
        (δ : GL n k'), Ψ (inl δ * inr σ) = σ.shintaniLift hσ X δ := by
  rw [descendsTo_iff_forall]
  exact forall_congr' fun σ ↦ forall_congr' fun hσ ↦
    σ.forall_pow_orderOf_eq_map_iff_forall_shintaniLift hσ hΨ

end TauCeti.HallAlgebra
