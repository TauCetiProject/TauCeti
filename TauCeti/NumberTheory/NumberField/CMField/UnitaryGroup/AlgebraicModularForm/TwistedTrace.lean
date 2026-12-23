/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Twist
public import TauCeti.RepresentationTheory.HeckeOperator.TwistedTrace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Twisted traces on algebraic modular forms

Let `V` be a definite space over a CM field `E`, that is, of signs `(1, …, 1)`, let `G_f` be its
finite adelic unitary group and `ρ` a representation of its infinite unitary group. Let `σ` be an
automorphism of `G_f` which restricts to an automorphism `τ` of the rational points `U(J)(E⁺)`, and
let `s` be an endomorphism of the coefficients which intertwines `ρ` with its twist by `τ`. Then
`ψ ↦ s ∘ ψ ∘ σ⁻¹` (`Representation.coindTwist`) maps algebraic modular forms to algebraic modular
forms if `σ⁻¹` is continuous, and forms of level `(L, 1)` to forms of level `(L, 1)` if `L` is open
and preserved by `σ`.

The trace of a Hecke operator of level `L`, composed with this map, is a weighted sample total in
the sense of `TauCeti.IsWeightedSampleTotal`: a weighted sum of `f (x⁻¹ γ σ(x)) * tr (ρ γ ∘ s)` over
finitely many pairs `(x, γ)` of an `x ∈ G_f` and a rational `γ`. For the Galois action of a cyclic
extension of CM fields this is one side of the twisted trace identity.

## Main results

* `TauCeti.FramedHermitianSpace.coindTwist_mem_algebraicModularForms` and
  `TauCeti.FramedHermitianSpace.coindTwist_mem_algebraicModularFormsOfLevel_one`: the twist
  preserves algebraic modular forms, and forms of level `(L, 1)`.
* `TauCeti.FramedHermitianSpace.isWeightedSampleTotal_trace_algebraicModularFormsOfLevel`: the
  twisted trace of a Hecke operator on the forms of level `(L, 1)`.

## References

* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the stabilization of the trace
  formula*, International Press, 2011.

## Provenance

Adapted from `New.Space.compLeft_comp_funLeft_mem_forms`,
`New.Space.restrict_compLeft_comp_funLeft_mem_levelSpace` and
`New.Space.isSampleTotal_twisted_trace` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Function Matrix NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

section Twist

variable {s₀ : ι → ℤˣ} (V : FramedHermitianSpace E s₀) {A W : Type*} [CommSemiring A]
  [AddCommMonoid W] [Module A W] (ρ : Representation A (infiniteAdelicUnitaryGroup E s₀) W)
  (σ : finiteAdelicUnitaryGroup E ι ≃* finiteAdelicUnitaryGroup E ι)
  (τ : unitaryGroupOf V.gram ≃* unitaryGroupOf V.gram)
  (hτ : ∀ γ, V.finiteRationalEmbedding (τ γ) = σ (V.finiteRationalEmbedding γ))
  (s : Module.End A W) (hs : ∀ γ, s ∘ₗ V.coefficientRep ρ γ = V.coefficientRep ρ (τ γ) ∘ₗ s)

/-- If `σ⁻¹` is continuous, the twist `ψ ↦ s ∘ ψ ∘ σ⁻¹` maps algebraic modular forms to algebraic
modular forms. -/
theorem coindTwist_mem_algebraicModularForms (hσ : Continuous σ.symm)
    {ψ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hψ : ψ ∈ V.algebraicModularForms ρ) :
    coindTwist σ τ hτ s hs ψ ∈ V.algebraicModularForms ρ := by
  rw [mem_algebraicModularForms_iff] at hψ ⊢
  obtain ⟨U, hU⟩ := hψ
  -- The twist is invariant under the open subgroup `σ U`, the preimage of `U` under `σ⁻¹`.
  refine ⟨U.comap (σ.symm : finiteAdelicUnitaryGroup E ι →* finiteAdelicUnitaryGroup E ι) hσ,
    fun u hu g ↦ ?_⟩
  rw [coindTwist_apply, coindTwist_apply, map_mul]
  exact congrArg s (hU _ (OpenSubgroup.mem_comap.1 hu) _)

/-- If `L` is open and `σ⁻¹ L ≤ L`, the twist `ψ ↦ s ∘ ψ ∘ σ⁻¹` maps forms of level `(L, 1)` to
forms of level `(L, 1)`. -/
theorem coindTwist_mem_algebraicModularFormsOfLevel_one
    {L : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hL : IsOpen (L : Set (finiteAdelicUnitaryGroup E ι))) (hσ : ∀ k ∈ L, σ.symm k ∈ L)
    {ψ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hψ : ψ ∈ V.algebraicModularFormsOfLevel ρ L 1) :
    coindTwist σ τ hτ s hs ψ ∈ V.algebraicModularFormsOfLevel ρ L 1 := by
  rw [V.algebraicModularFormsOfLevel_one_of_isOpen ρ hL] at hψ ⊢
  exact coindTwist_mem_weightSpace_one σ τ hτ s hs hσ hψ

end Twist

variable (V : FramedHermitianSpace E (1 : ι → ℤˣ)) {A W : Type*} [Field A] [CharZero A]
  [AddCommGroup W] [Module A W] [Module.Finite A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) W)

/-- **The twisted trace on algebraic modular forms.** Let `V` be a definite space, `L ≤ K` subgroups
of `G_f` with `L` open and `K` compact, and `σ` an automorphism of `G_f` which preserves `L` and
restricts to the automorphism `τ` of the rational points. Let `s` be an endomorphism of the
coefficients with `s ∘ ρ γ = ρ (τ γ) ∘ s`, let `f` be a right `L`-invariant function on `G_f`
supported on finitely many cosets, and let `T` be the Hecke operator of `f` on the forms of level
`(L, 1)`, composed with the twist `ψ ↦ s ∘ ψ ∘ σ⁻¹`.

Then `tr T` is a weighted sample total, with marginal constant `[K : L]`, of the function
`(x, γ) ↦ f (x⁻¹ γ σ(x)) * tr (ρ γ ∘ s)` on the pairs of an `x ∈ G_f` and a rational `γ`. The moves
from `(x, γ)` to `(y, δ)` are the rational `g` with `y⁻¹ g x ∈ K` and `g⁻¹ δ τ(g) = γ`. -/
theorem isWeightedSampleTotal_trace_algebraicModularFormsOfLevel
    {K L : Subgroup (finiteAdelicUnitaryGroup E ι)} (hLK : L ≤ K)
    (hL : IsOpen (L : Set (finiteAdelicUnitaryGroup E ι)))
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    (σ : finiteAdelicUnitaryGroup E ι ≃* finiteAdelicUnitaryGroup E ι)
    (hσ : L.comap (σ : finiteAdelicUnitaryGroup E ι →* finiteAdelicUnitaryGroup E ι) = L)
    (τ : unitaryGroupOf V.gram ≃* unitaryGroupOf V.gram)
    (hτ : ∀ γ, V.finiteRationalEmbedding (τ γ) = σ (V.finiteRationalEmbedding γ))
    (s : Module.End A W) (hs : ∀ γ, s ∘ₗ V.coefficientRep ρ γ = V.coefficientRep ρ (τ γ) ∘ₗ s)
    {f : finiteAdelicUnitaryGroup E ι → A} (hf : ∀ g, ∀ k ∈ L, f (g * k) = f g)
    (hf_fin : (support fun q : finiteAdelicUnitaryGroup E ι ⧸ L ↦ f q.out).Finite)
    {T : Module.End A (V.algebraicModularFormsOfLevel ρ L 1)}
    (hT : ∀ ψ, (T ψ).val = (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).heckeOperator L f
      (coindTwist σ τ hτ s hs ψ.val)) :
    IsWeightedSampleTotal
      (fun p q : finiteAdelicUnitaryGroup E ι × unitaryGroupOf V.gram ↦
        ({g | q.1⁻¹ * V.finiteRationalEmbedding g * p.1 ∈ K ∧ g⁻¹ * q.2 * τ g = p.2}.ncard : A))
      (fun p ↦ f (p.1⁻¹ * V.finiteRationalEmbedding p.2 * σ p.1) *
        LinearMap.trace A W (V.coefficientRep ρ p.2 * s))
      (L.relIndex K : A) (LinearMap.trace A _ T) := by
  have hLK_fin : L.IsFiniteRelIndex K := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hL hK
  have hL_type := V.hasFiniteType_finiteRationalPoints hL
    (hK.of_isClosed_subset (L.isClosed_of_isOpen hL) hLK)
  have hK_type := V.hasFiniteType_finiteRationalPoints (Subgroup.isOpen_mono hLK hL) hK
  rw [finiteRationalPoints_def] at hL_type hK_type
  have := hL_type.finite_doubleCoset
  refine isWeightedSampleTotal_trace (M := V.algebraicModularFormsOfLevel ρ L 1)
    V.finiteRationalEmbedding_injective hLK hK_type.finite_mackeySubgroup
    ((coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).subtype ∘ₗ
      (V.algebraicModularFormsOfLevel ρ L 1).subtype)
    ?_ (fun F ↦ ?_) σ hσ τ hτ hs hf hf_fin
    fun ψ x ↦ ?_
  · exact Subtype.val_injective.comp Subtype.val_injective
  · -- As `L` is open, the forms of level `(L, 1)` are all the `L`-invariant coinduced functions.
    constructor
    · rintro ⟨ψ, rfl⟩
      exact ⟨ψ.val.property, fun g k hk ↦ by
        simpa using ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 ψ.property).2 ⟨k, hk⟩ g⟩
    · rintro ⟨hF, hF_inv⟩
      refine ⟨⟨⟨F, hF⟩, ?_⟩, rfl⟩
      rw [V.algebraicModularFormsOfLevel_one_of_isOpen ρ hL, mem_weightSpace_coind_comp_subtype_iff]
      exact fun k g ↦ by simpa using hF_inv g k k.property
  · simpa [hT] using heckeOperator_coindTwist_apply σ τ hτ s hs hf_fin ψ.val x

end TauCeti.FramedHermitianSpace
