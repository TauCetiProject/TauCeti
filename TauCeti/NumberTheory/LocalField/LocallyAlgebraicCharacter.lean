/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AdditiveCharacter
public import TauCeti.RingTheory.AlgebraicCharacter
public import TauCeti.Topology.Algebra.Group.DualNumberDeformation

/-!
# Locally algebraic characters and their first-order deformations

Let `K` be a topological `F`-algebra (a finite extension of `ℚ_p`, with `F = ℚ_p`), `E` an
`F`-algebra receiving the embeddings `σ : K → E`, and `A` a commutative `E`-algebra (for instance
a local Artinian `E`-algebra such as the dual numbers `E[ε]`). A character `δ : Kˣ →* Aˣ` is
*locally algebraic* (`TauCeti.IsLocallyAlgebraicCharacter`) when it is the product of an algebraic
character `x ↦ ∏_σ σ(x) ^ k_σ`, read in `A`, and a smooth character, one with open kernel. For
`A = E` and `K = ℚ_p` these are the characters `x ↦ x ^ k χ(x)` with `χ` smooth.

The main result describes the locally algebraic first-order deformations
`δ (1 + ε ψ)` (`MonoidHom.dualNumberDeformation`) of a character `δ : Kˣ →* Eˣ`:

```text
δ (1 + ε ψ) is locally algebraic  ↔  δ is locally algebraic and ψ is locally constant
```

(`TauCeti.isLocallyAlgebraicCharacter_dualNumberDeformation_iff`). Indeed, if `δ = z^k χ` with `χ`
smooth, then `δ (1 + ε ψ) = z^k · χ (1 + ε ψ)`, and `χ (1 + ε ψ)` is smooth exactly when `ψ` is
locally constant; conversely the algebraic part of a locally algebraic deformation is read in `E`,
so it splits off the same way. So the first-order deformations of a locally algebraic character
that stay locally algebraic are parametrized by the smooth additive characters `Hom_sm(Kˣ, E)`
(`TauCeti.locallyAlgebraicDualNumberDeformationEquiv`), whereas all continuous first-order
deformations of a continuous character are parametrized by `Hom(Kˣ, E)`
(`MonoidHom.continuousDualNumberDeformationEquiv`). For a finite extension `K` of `ℚ_p` these
spaces have dimensions `1` and `1 + [K : ℚ_p]` (`TauCeti.finrank_locallyConstantAddHom_units`,
`TauCeti.finrank_continuousAddHom_units`), so some continuous first-order deformation of every
character is not locally algebraic
(`TauCeti.exists_continuous_not_isLocallyAlgebraicCharacter_dualNumberDeformation`), while the
deformation along the valuation is
(`TauCeti.isLocallyAlgebraicCharacter_dualNumberDeformation_valuationAddHom`).

In deformation-theoretic terms, `Hom(Kˣ, E)` and `Hom_sm(Kˣ, E)` are the tangent spaces of the
deformation problems of a character `δ` and of its locally algebraic deformations.

## Main definitions

* `TauCeti.IsLocallyAlgebraicCharacter F E δ`: `δ` is an algebraic character times a smooth one.
* `TauCeti.locallyAlgebraicDualNumberDeformationEquiv`: the locally algebraic first-order
  deformations of a locally algebraic `δ` correspond to the locally constant additive characters.

## Main results

* `TauCeti.isLocallyAlgebraicCharacter_dualNumberDeformation_iff`: the criterion above.
* `TauCeti.exists_continuous_not_isLocallyAlgebraicCharacter_dualNumberDeformation`: over a finite
  extension of `ℚ_p`, not every continuous first-order deformation is locally algebraic.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.1 and §3.2.2.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), Notation, p. 308.
-/

public section

noncomputable section

open TrivSqZeroExt

namespace TauCeti

section Definition

variable (F : Type*) {K : Type*} (E : Type*) {A : Type*} [CommSemiring F] [Semiring K]
  [TopologicalSpace K] [CommSemiring E] [Algebra F K] [Algebra F E] [Fintype (K →ₐ[F] E)]
  [CommSemiring A] [Algebra E A]

/-- A character `δ : Kˣ →* Aˣ` with values in an `E`-algebra `A` is **locally algebraic** when it
is the product of an algebraic character `x ↦ ∏_σ σ(x) ^ k_σ`, read in `A` through `E → A`, and a
smooth character. -/
def IsLocallyAlgebraicCharacter (δ : Kˣ →* Aˣ) : Prop :=
  ∃ (k : (K →ₐ[F] E) → ℤ) (χ : Kˣ →* Aˣ), IsSmoothCharacter χ ∧
    (Units.map (algebraMap E A : E →* A)).comp (algebraicCharacter F K E k) * χ = δ

variable {F E}

/-- The defining property of a locally algebraic character. -/
theorem isLocallyAlgebraicCharacter_iff {δ : Kˣ →* Aˣ} :
    IsLocallyAlgebraicCharacter F E δ ↔ ∃ (k : (K →ₐ[F] E) → ℤ) (χ : Kˣ →* Aˣ),
      IsSmoothCharacter χ ∧
        (Units.map (algebraMap E A : E →* A)).comp (algebraicCharacter F K E k) * χ = δ :=
  Iff.rfl

/-- For characters with values in `E` itself, a locally algebraic character is an algebraic
character times a smooth one. -/
theorem isLocallyAlgebraicCharacter_self_iff {δ : Kˣ →* Eˣ} :
    IsLocallyAlgebraicCharacter F E δ ↔ ∃ (k : (K →ₐ[F] E) → ℤ) (χ : Kˣ →* Eˣ),
      IsSmoothCharacter χ ∧ algebraicCharacter F K E k * χ = δ := by
  simp only [isLocallyAlgebraicCharacter_iff, Algebra.algebraMap_self, RingHom.toMonoidHom_id,
    Units.map_id, MonoidHom.id_comp]

/-- An algebraic character times a smooth character is locally algebraic. -/
theorem isLocallyAlgebraicCharacter_unitsMap_comp_algebraicCharacter_mul
    (k : (K →ₐ[F] E) → ℤ) {χ : Kˣ →* Aˣ} (hχ : IsSmoothCharacter χ) :
    IsLocallyAlgebraicCharacter F E
      ((Units.map (algebraMap E A : E →* A)).comp (algebraicCharacter F K E k) * χ) :=
  ⟨k, χ, hχ, rfl⟩

variable (F E) in
/-- Every algebraic character is locally algebraic. -/
theorem isLocallyAlgebraicCharacter_unitsMap_comp_algebraicCharacter (k : (K →ₐ[F] E) → ℤ) :
    IsLocallyAlgebraicCharacter F E
      ((Units.map (algebraMap E A : E →* A)).comp (algebraicCharacter F K E k)) :=
  ⟨k, 1, isSmoothCharacter_one, MonoidHom.ext fun _ ↦ mul_one _⟩

variable (F E) in
/-- Every smooth character is locally algebraic. -/
theorem IsSmoothCharacter.isLocallyAlgebraicCharacter {χ : Kˣ →* Aˣ} (hχ : IsSmoothCharacter χ) :
    IsLocallyAlgebraicCharacter F E χ :=
  ⟨0, χ, hχ, MonoidHom.ext fun _ ↦ by simp⟩

/-- The product of locally algebraic characters is locally algebraic. -/
theorem IsLocallyAlgebraicCharacter.mul [SeparatelyContinuousMul Kˣ] {δ δ' : Kˣ →* Aˣ}
    (hδ : IsLocallyAlgebraicCharacter F E δ) (hδ' : IsLocallyAlgebraicCharacter F E δ') :
    IsLocallyAlgebraicCharacter F E (δ * δ') := by
  obtain ⟨k, χ, hχ, rfl⟩ := hδ
  obtain ⟨k', χ', hχ', rfl⟩ := hδ'
  refine ⟨k + k', χ * χ', hχ.mul hχ', MonoidHom.ext fun x ↦ ?_⟩
  simp only [algebraicCharacter_add, mul_apply, MonoidHom.comp_apply, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- A map of `E`-algebras of coefficients preserves local algebraicity. -/
theorem IsLocallyAlgebraicCharacter.unitsMap [SeparatelyContinuousMul Kˣ] {B : Type*}
    [CommSemiring B] [Algebra E B]
    {δ : Kˣ →* Aˣ} (hδ : IsLocallyAlgebraicCharacter F E δ) (f : A →ₐ[E] B) :
    IsLocallyAlgebraicCharacter F E ((Units.map (f : A →* B)).comp δ) := by
  obtain ⟨k, χ, hχ, rfl⟩ := hδ
  refine ⟨k, (Units.map (f : A →* B)).comp χ, hχ.unitsMap _,
    MonoidHom.ext fun x ↦ Units.ext ?_⟩
  simp

end Definition

section Deformation

variable {F K E : Type*} [CommSemiring F] [Semiring K] [TopologicalSpace K]
  [SeparatelyContinuousMul Kˣ] [CommRing E] [Algebra F K] [Algebra F E] [Fintype (K →ₐ[F] E)]

/-- **Locally algebraic first-order deformations.** The deformation `δ (1 + ε ψ)` of a character
`δ : Kˣ →* Eˣ` is locally algebraic exactly when `δ` is locally algebraic and `ψ` is locally
constant. -/
theorem isLocallyAlgebraicCharacter_dualNumberDeformation_iff {δ : Kˣ →* Eˣ}
    {ψ : Additive Kˣ →+ E} :
    IsLocallyAlgebraicCharacter F E (δ.dualNumberDeformation ψ) ↔
      IsLocallyAlgebraicCharacter F E δ ∧ IsLocallyConstant ψ := by
  constructor
  · rintro ⟨k, χ, hχ, h⟩
    -- Write the smooth factor as a deformation of its reduction and compare both sides.
    obtain ⟨ψ₀, hψ₀⟩ := MonoidHom.exists_dualNumberDeformation_eq χ
    rw [← hψ₀] at h hχ
    rw [MonoidHom.unitsMap_algebraMap_comp_mul_dualNumberDeformation,
      MonoidHom.dualNumberDeformation_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hχ₀, hψ⟩ := MonoidHom.isSmoothCharacter_dualNumberDeformation_iff.1 hχ
    exact ⟨isLocallyAlgebraicCharacter_self_iff.2 ⟨k, _, hχ₀, rfl⟩, hψ⟩
  · rintro ⟨hδ, hψ⟩
    obtain ⟨k, χ, hχ, rfl⟩ := isLocallyAlgebraicCharacter_self_iff.1 hδ
    refine ⟨k, χ.dualNumberDeformation ψ,
      MonoidHom.isSmoothCharacter_dualNumberDeformation_iff.2 ⟨hχ, hψ⟩, ?_⟩
    exact MonoidHom.unitsMap_algebraMap_comp_mul_dualNumberDeformation _ _ _

/-- **The locally algebraic first-order deformations of a locally algebraic character are
parametrized by the smooth additive characters**: `ψ ↦ δ (1 + ε ψ)` is a bijection from the locally
constant `ψ` onto the locally algebraic characters `Kˣ →* E[ε]ˣ` reducing to `δ` modulo `ε`. -/
def locallyAlgebraicDualNumberDeformationEquiv {δ : Kˣ →* Eˣ}
    (hδ : IsLocallyAlgebraicCharacter F E δ) :
    locallyConstantAddHom (Additive Kˣ) E E ≃
      {δ' : Kˣ →* (DualNumber E)ˣ // IsLocallyAlgebraicCharacter F E δ' ∧
        (Units.map (fstHom E E E : DualNumber E →* E)).comp δ' = δ} where
  toFun ψ := ⟨δ.dualNumberDeformation ψ, isLocallyAlgebraicCharacter_dualNumberDeformation_iff.2
      ⟨hδ, mem_locallyConstantAddHom.1 ψ.property⟩,
    MonoidHom.unitsMap_fstHom_comp_dualNumberDeformation δ ψ⟩
  invFun δ' := ⟨δ.dualNumberDeformationEquiv.symm ⟨δ'.val, δ'.property.right⟩,
    mem_locallyConstantAddHom.2 (isLocallyAlgebraicCharacter_dualNumberDeformation_iff.1 (by
      rw [MonoidHom.dualNumberDeformation_dualNumberDeformationEquiv_symm_apply]
      exact δ'.property.left)).2⟩
  left_inv ψ := Subtype.ext <| (Equiv.symm_apply_eq _).2 <|
    Subtype.ext (MonoidHom.coe_dualNumberDeformationEquiv_apply δ ψ).symm
  right_inv δ' := Subtype.ext (by simp)

@[simp]
theorem coe_locallyAlgebraicDualNumberDeformationEquiv_apply {δ : Kˣ →* Eˣ}
    (hδ : IsLocallyAlgebraicCharacter F E δ) (ψ : locallyConstantAddHom (Additive Kˣ) E E) :
    (locallyAlgebraicDualNumberDeformationEquiv hδ ψ : Kˣ →* (DualNumber E)ˣ) =
      δ.dualNumberDeformation ψ :=
  (rfl)

end Deformation

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The first-order deformation of a locally algebraic character along the valuation `v_K`, the
unramified direction, is locally algebraic. -/
theorem isLocallyAlgebraicCharacter_dualNumberDeformation_valuationAddHom {F E : Type*}
    [CommSemiring F] [Field E] [Algebra F K] [Algebra F E] [Fintype (K →ₐ[F] E)]
    {δ : Kˣ →* Eˣ} (hδ : IsLocallyAlgebraicCharacter F E δ) :
    IsLocallyAlgebraicCharacter F E (δ.dualNumberDeformation (valuationAddHom K E)) :=
  isLocallyAlgebraicCharacter_dualNumberDeformation_iff.2
    ⟨hδ, mem_locallyConstantAddHom.1 (valuationAddHom_mem_locallyConstantAddHom K E)⟩

variable {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  {E : Type*} [Field E] [Algebra ℚ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]
  [ContinuousSMul ℚ_[p] E] [T2Space E] [Fintype (K →ₐ[ℚ_[p]] E)]

/-- **Not every continuous first-order deformation is locally algebraic.** Over a finite extension
`K` of `ℚ_p`, every character `δ : Kˣ →* Eˣ` has a continuous direction `ψ` (one that is not
smooth, such as a branch of `σ ∘ log`) along which `δ (1 + ε ψ)` is not locally algebraic. -/
theorem exists_continuous_not_isLocallyAlgebraicCharacter_dualNumberDeformation (δ : Kˣ →* Eˣ) :
    ∃ ψ : Additive Kˣ →+ E, Continuous ψ ∧
      ¬IsLocallyAlgebraicCharacter ℚ_[p] E (δ.dualNumberDeformation ψ) := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_mem_notMem_of_lt
    (locallyConstantAddHom_units_lt_continuousAddHom p K E)
  exact ⟨ψ, mem_continuousAddHom.1 hψ, fun h ↦
    hψ' (mem_locallyConstantAddHom.2 (isLocallyAlgebraicCharacter_dualNumberDeformation_iff.1 h).2)⟩

end LocalField

end TauCeti
