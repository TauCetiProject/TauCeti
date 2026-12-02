/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Prod
public import TauCeti.RingTheory.Etale.Field
public import TauCeti.RingTheory.Etale.Idempotent

/-!
# The reflex norm of a CM type on `ℚ(i) × ℚ(i)`

This file checks the reflex norm of `TauCeti.CMType` on the CM algebra `E = ℚ(i) × ℚ(i)`, which is
not a field, with the CM type `Ψ = TauCeti.CMType.prod Φ ιΦ`
(`TauCeti.GaussianRationalsCMType.Square.Ψ`) made of `Φ = {i ↦ I}` on the first factor and
`ιΦ = {i ↦ -I}` on the second.

The embeddings of `E` factor through the projections (`RingHom.exists_eq_comp_fst_or_snd`) and have
nonzero kernels (`TauCeti.GaussianRationalsCMType.Square.ker_ne_bot`), so no embedding of `E` has an
inverse. The reflex field of `Ψ` is `ℚ(I)` (`reflexField_Ψ`), and the reflex norm `N_Ψ : ℚ(I) → E`
is the pair of the reflex norms of the Gaussian field, `N_Ψ(a) = (N_Φ(a), N_{ιΦ}(a))`
(`reflexNorm_Ψ_eq_prod`); for instance `N_Ψ(2 + I) = (2 + i, 2 - i)` (`reflexNorm_Ψ_two_add_I`). The
representation of `E` over `ℚ(I)` with the type trace is `E` itself, with `a ∈ ℚ(I)` acting by
`σ a = (φ⁻¹ a, (ιφ)⁻¹ a)` (`reflexNorm_Ψ`): no inverse of an embedding of `E` is used, only the
inverses of the isomorphisms `θ₁, θ₂ : ℚ(i) ≃ ℚ(I)` of the factors.
-/

public section

open NumberField IntermediateField

namespace TauCeti.GaussianRationalsCMType.Square

/-- The CM algebra `ℚ(i) × ℚ(i)`. -/
abbrev E : Type := K × K

-- A number field is étale over `ℚ`, so `ℚ(i) × ℚ(i)` is too (`TauCeti.Algebra.Etale.prod`); hence
-- it is formally unramified over `ℚ` and its reflex norms are defined.
attribute [local instance] Algebra.Etale.of_isSeparable

/-- The CM type `Ψ = {φ ∘ fst, ιφ ∘ snd}` on `ℚ(i) × ℚ(i)`: `Φ = {i ↦ I}` on the first factor and
`ιΦ = {i ↦ -I}` on the second. -/
noncomputable def Ψ : CMType E := CMType.prod Φ (star Φ)

/-! Embeddings of `ℚ(i) × ℚ(i)` factor through the projections
(`RingHom.exists_eq_comp_fst_or_snd`). -/

example (ψ : E →+* ℂ) :
    (∃ ψ' : K →+* ℂ, ψ = ψ'.comp (RingHom.fst K K)) ∨
      ∃ ψ' : K →+* ℂ, ψ = ψ'.comp (RingHom.snd K K) :=
  RingHom.exists_eq_comp_fst_or_snd ψ

/-- **Embeddings of `ℚ(i) × ℚ(i)` have nonzero kernels.** -/
theorem ker_ne_bot (ψ : E →+* ℂ) : RingHom.ker ψ ≠ ⊥ := by
  intro h
  -- `(1, 0) * (0, 1) = 0`, so `ψ` kills `(1, 0)` or `(0, 1)`.
  have h1 : ψ (1, 0) * ψ (0, 1) = 0 := by simp [← map_mul, Prod.mk_zero_zero]
  rcases mul_eq_zero.1 h1 with h0 | h0 <;>
    simpa [Prod.ext_iff] using (RingHom.injective_iff_ker_eq_bot ψ).2 h (h0.trans (map_zero ψ).symm)

/-- The reflex field of `Ψ` is the compositum of those of `Φ` and `ιΦ`, both `ℚ(I)`. -/
theorem reflexField_Ψ : Ψ.reflexField = Φ.reflexField := by
  simp [Ψ, CMType.reflexField_star]

/-- `φ` maps `ℚ(i)` onto the reflex field. -/
noncomputable def θ₁ : K ≃+* Φ.reflexField :=
  ((AlgEquiv.ofInjectiveField φ.toRatAlgHom).trans
    (IntermediateField.equivOfEq
      (CMType.reflexField_eq_fieldRange_of_coe_eq_singleton coe_Φ).symm)).toRingEquiv

@[simp]
theorem coe_θ₁ (c : K) : (θ₁ c : ℂ) = φ c := (rfl)

@[simp]
theorem φ_θ₁_symm (a : Φ.reflexField) : φ (θ₁.symm a) = a := by
  rw [← coe_θ₁, RingEquiv.apply_symm_apply]

/-- `ιφ` maps `ℚ(i)` onto the reflex field. -/
noncomputable def θ₂ : K ≃+* Φ.reflexField :=
  ((AlgEquiv.ofInjectiveField (star φ).toRatAlgHom).trans
    (IntermediateField.equivOfEq
      ((CMType.reflexField_eq_fieldRange_of_coe_eq_singleton coe_star_Φ).symm.trans
        (CMType.reflexField_star Φ)))).toRingEquiv

@[simp]
theorem coe_θ₂ (c : K) : (θ₂ c : ℂ) = star φ c := (rfl)

theorem star_φ_θ₂_symm (a : Φ.reflexField) : star φ (θ₂.symm a) = a := by
  rw [← coe_θ₂, RingEquiv.apply_symm_apply]

/-- The reflex field `ℚ(I)` acting on `ℚ(i) × ℚ(i)` through `(θ₁⁻¹, θ₂⁻¹)`. -/
noncomputable def σ : Φ.reflexField →+* E := θ₁.symm.toRingHom.prod θ₂.symm.toRingHom

@[simp]
theorem σ_apply (a : Φ.reflexField) : σ a = (θ₁.symm a, θ₂.symm a) := (rfl)

/-- **The reflex norm of `Ψ`:** `N_Ψ(a) = (θ₁⁻¹ a, θ₂⁻¹ a) = (φ⁻¹ a, (ιφ)⁻¹ a)`. -/
theorem reflexNorm_Ψ (a : Φ.reflexField) :
    Ψ.reflexNorm reflexField_Ψ.le a = σ a := by
  -- `N_Ψ(a)` is the determinant of `a` on `ℚ(i) × ℚ(i)`, free of rank one over itself, with `ℚ(I)`
  -- acting through `σ`.
  let : Module Φ.reflexField E := Module.compHom E σ
  have hsmul (a : Φ.reflexField) (v : E) : a • v = σ a * v := rfl
  have : SMulCommClass E Φ.reflexField E :=
    ⟨fun c a v ↦ by simp only [hsmul, smul_eq_mul, mul_left_comm c (σ a) v]⟩
  -- `ℚ(i) × ℚ(i) ≃ ℚ(I) × ℚ(I)` over `ℚ(I)` through `θ₁ × θ₂`.
  let e : E ≃ₗ[Φ.reflexField] Φ.reflexField × Φ.reflexField :=
    { (θ₁.prodCongr θ₂).toAddEquiv with
      map_smul' := fun a v ↦ by
        ext <;> simp [hsmul, σ] }
  have : FiniteDimensional Φ.reflexField E := Module.Finite.equiv e.symm
  have htr (c : E) : (LinearMap.trace Φ.reflexField E (DistribSMul.toLinearMap _ E c) : ℂ) =
      Ψ.typeTrace c := by
    obtain ⟨c₁, c₂⟩ := c
    rw [← LinearMap.trace_conj' _ e]
    have : e.conj (DistribSMul.toLinearMap Φ.reflexField E (c₁, c₂)) =
        (θ₁ c₁ • LinearMap.id).prodMap (θ₂ c₂ • LinearMap.id) := by
      ext <;> simp [e, LinearEquiv.conj_apply]
    rw [this, Ψ, CMType.typeTrace_prod, CMType.typeTrace_eq_of_coe_eq_singleton coe_Φ,
      CMType.typeTrace_eq_of_coe_eq_singleton coe_star_Φ]
    simp [LinearMap.trace_prodMap']
  rw [CMType.reflexNorm_eq_smulDet Ψ _ E htr,
    smulDet_eq_pow_of_smul_eq (c := σ a) fun v ↦ hsmul a v, Module.finrank_self, pow_one]

/-- **The reflex norm of `Ψ` is the pair of the Gaussian reflex norms** of `Φ` and `ιΦ`:
`N_Ψ(a) = (N_Φ(a), N_{ιΦ}(a))`. -/
theorem reflexNorm_Ψ_eq_prod (a : Φ.reflexField) :
    Ψ.reflexNorm reflexField_Ψ.le a =
      (Φ.reflexNorm le_rfl a,
        (star Φ).reflexNorm le_rfl ⟨a, (CMType.reflexField_star Φ).symm ▸ a.property⟩) := by
  rw [reflexNorm_Ψ, σ_apply]
  exact Prod.ext (CMType.reflexNorm_apply_of_coe_eq_singleton coe_Φ (φ_θ₁_symm a).symm).symm
    (CMType.reflexNorm_apply_of_coe_eq_singleton coe_star_Φ (star_φ_θ₂_symm a).symm).symm

/-- **The Check `N_Ψ(2 + I) = (2 + i, 2 - i)`.** -/
theorem reflexNorm_Ψ_two_add_I (h : 2 + Complex.I ∈ Φ.reflexField) :
    Ψ.reflexNorm reflexField_Ψ.le ⟨2 + Complex.I, h⟩ = (2 + ζ, 2 - ζ) := by
  rw [reflexNorm_Ψ, σ_apply]
  refine Prod.ext (θ₁.symm_apply_eq.2 (Subtype.ext ?_)) (θ₂.symm_apply_eq.2 (Subtype.ext ?_))
  · rw [coe_θ₁, φ_two_add_ζ]
  · rw [coe_θ₂, star_φ_two_sub_ζ]

end TauCeti.GaussianRationalsCMType.Square
