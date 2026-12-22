/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FrobeniusRecognition

/-!
# Recognition of global Galois representations by Frobenius traces

Let `F` be a number field and `ρ` a continuous representation of `G_F` over a commutative ring.
If `ρ` is unramified at a finite place `v`, all arithmetic Frobenius lifts above `v` have the same
trace under `ρ` (`TauCeti.ContinuousRep.IsUnramifiedAt.trace_apply_eq`). Equivalently, the character
is constant on the Frobenius set of the singleton `{v}`
(`IsUnramifiedAt.character_eq_of_mem_frobeniusSet`).

Frobenius lifts above a set `Pl` of places of Dirichlet density one are dense in `G_F`, so the trace
form of recognition on a dense subset
(`TauCeti.ContinuousRep.nonempty_equiv_semisimplification_baseChange_of_character_map_eq_of_dense`)
gives recognition by Frobenius traces. Let `ρ₁`, `ρ₂` be continuous representations of `G_F` of the
same dimension `n` over topological fields `E₁`, `E₂` with continuous embeddings into a common
Hausdorff topological field `E` in which `n!` is nonzero. If both are unramified at every place of
`Pl` and their Frobenius traces agree in `E` there, their scalar extensions to `E` have equivalent
semisimplifications, and are equivalent when they are semisimple. No finiteness of the
ramification sets is assumed.

## Main results

* `ContinuousRep.nonempty_equiv_semisimplification_baseChange_of_character_map_eq_of_frobeniusSet`,
  `ContinuousRep.nonempty_equiv_baseChange_of_character_map_eq_of_frobeniusSet`: agreement
  of the mapped traces on the Frobenius set of a set of places of density one.
* `ContinuousRep.nonempty_equiv_semisimplification_baseChange_of_frobenius_character_eq`,
  `ContinuousRep.nonempty_equiv_baseChange_of_frobenius_character_eq`: the same
  conclusions from unramifiedness on `Pl` and agreement at one Frobenius lift above each place of
  `Pl`.

## References

* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, Proposition 2.6 with (b).
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations of group algebras*, Example 2.31.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.ContinuousRep

variable {F : Type*} [Field F]

section Spread

/-- The character of an unramified representation is constant on the set of
arithmetic Frobenius lifts at the given place. -/
theorem IsUnramifiedAt.character_eq_of_mem_frobeniusSet
    {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] [TopologicalSpace V]
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A V}
    {v : HeightOneSpectrum (𝓞 F)} (h : ρ.IsUnramifiedAt v) {f g : Field.absoluteGaloisGroup F}
    (hf : f ∈ GaloisRep.frobeniusSet {v}) (hg : g ∈ GaloisRep.frobeniusSet {v}) :
    ρ.toRepresentation.character f = ρ.toRepresentation.character g := by
  obtain ⟨_, rfl, Q, hQ, hv, h₁⟩ := GaloisRep.mem_frobeniusSet.mp hf
  obtain ⟨_, rfl, Q', hQ', hv', h₂⟩ := GaloisRep.mem_frobeniusSet.mp hg
  exact h.trace_apply_eq hQ' hQ hv' hv h₂ h₁

variable {A₁ A₂ B M₁ M₂ : Type*} [CommRing A₁] [CommRing A₂] [CommRing B]
  [Algebra A₁ B] [Algebra A₂ B]
  [AddCommGroup M₁] [Module A₁ M₁] [TopologicalSpace M₁]
  [AddCommGroup M₂] [Module A₂ M₂] [TopologicalSpace M₂]
  {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup F) A₁ M₁}
  {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup F) A₂ M₂}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- Unramifiedness spreads agreement of the mapped traces at one Frobenius lift above each place to
all Frobenius lifts above the place. -/
theorem trace_map_eq_of_mem_frobeniusSet
    (hρ₁ : ∀ v ∈ Pl, ρ₁.IsUnramifiedAt v) (hρ₂ : ∀ v ∈ Pl, ρ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        algebraMap A₁ B (LinearMap.trace A₁ M₁ (ρ₁ Φ)) =
          algebraMap A₂ B (LinearMap.trace A₂ M₂ (ρ₂ Φ)))
    {Φ' : Field.absoluteGaloisGroup F} (hΦ' : Φ' ∈ GaloisRep.frobeniusSet Pl) :
    algebraMap A₁ B (LinearMap.trace A₁ M₁ (ρ₁ Φ')) =
      algebraMap A₂ B (LinearMap.trace A₂ M₂ (ρ₂ Φ')) := by
  obtain ⟨v, hv, Q', hQ', hQ'v, hΦ'⟩ := GaloisRep.mem_frobeniusSet.1 hΦ'
  obtain ⟨Q, hQ, hQv, Φ, hΦ, hΦeq⟩ := h v hv
  rw [(hρ₁ v hv).trace_apply_eq hQ hQ' hQv hQ'v hΦ hΦ',
    (hρ₂ v hv).trace_apply_eq hQ hQ' hQv hQ'v hΦ hΦ', hΦeq]

end Spread

section Character

variable {E₁ E₂ E V₁ V₂ : Type*} [Field E₁] [Field E₂] [Field E]
  [Algebra E₁ E] [Algebra E₂ E]
  [AddCommGroup V₁] [Module E₁ V₁] [TopologicalSpace V₁]
  [AddCommGroup V₂] [Module E₂ V₂] [TopologicalSpace V₂]
  {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup F) E₁ V₁}
  {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup F) E₂ V₂}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- The character form of `trace_map_eq_of_mem_frobeniusSet`: unramifiedness spreads agreement of
the mapped characters at one Frobenius lift above each place to the whole Frobenius set. -/
theorem character_map_eq_of_mem_frobeniusSet
    (hρ₁ : ∀ v ∈ Pl, ρ₁.IsUnramifiedAt v) (hρ₂ : ∀ v ∈ Pl, ρ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        algebraMap E₁ E (ρ₁.toRepresentation.character Φ) =
          algebraMap E₂ E (ρ₂.toRepresentation.character Φ)) :
    ∀ Φ ∈ GaloisRep.frobeniusSet Pl, algebraMap E₁ E (ρ₁.toRepresentation.character Φ) =
      algebraMap E₂ E (ρ₂.toRepresentation.character Φ) := by
  simp only [Representation.character, coe_toRepresentation] at h ⊢
  exact fun _ ↦ trace_map_eq_of_mem_frobeniusSet hρ₁ hρ₂ h

end Character

section Recognition

variable [NumberField F] {E₁ E₂ E V₁ V₂ : Type*}
  [Field E₁] [TopologicalSpace E₁] [Field E₂] [TopologicalSpace E₂]
  [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [Algebra E₁ E] [Algebra E₂ E]
  [AddCommGroup V₁] [Module E₁ V₁] [FiniteDimensional E₁ V₁]
  [TopologicalSpace V₁] [IsModuleTopology E₁ V₁]
  [AddCommGroup V₂] [Module E₂ V₂] [FiniteDimensional E₂ V₂]
  [TopologicalSpace V₂] [IsModuleTopology E₂ V₂]
  {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup F) E₁ V₁}
  {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup F) E₂ V₂}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- **Recognition by traces on Frobenius elements.** Let `ρ₁` and `ρ₂` have the same dimension `n`
with `n!` nonzero in `E`. If their mapped characters agree at every arithmetic Frobenius lift above
a set of places of Dirichlet density one, the semisimplifications of their scalar extensions to `E`
are equivalent. -/
theorem nonempty_equiv_semisimplification_baseChange_of_character_map_eq_of_frobeniusSet
    (h₁ : Continuous (algebraMap E₁ E)) (h₂ : Continuous (algebraMap E₂ E))
    (hV : Module.finrank E₁ V₁ = Module.finrank E₂ V₂)
    (hd : ((Module.finrank E₁ V₁).factorial : E) ≠ 0)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ GaloisRep.frobeniusSet Pl, algebraMap E₁ E (ρ₁.toRepresentation.character Φ) =
      algebraMap E₂ E (ρ₂.toRepresentation.character Φ)) :
    Nonempty ((ρ₁.toRepresentation.baseChange E).semisimplification.Equiv
      (ρ₂.toRepresentation.baseChange E).semisimplification) :=
  nonempty_equiv_semisimplification_baseChange_of_character_map_eq_of_dense h₁ h₂ hV hd
    (GaloisRep.dense_frobeniusSet hPl) h

/-- **Recognition by traces on Frobenius elements, semisimple case.** Let `ρ₁` and `ρ₂` have the
same dimension `n` with `n!` nonzero in `E`, and semisimple scalar extensions to `E`. If their
mapped characters agree at every arithmetic Frobenius lift above a set of places of Dirichlet
density one, the scalar extensions are equivalent. -/
theorem nonempty_equiv_baseChange_of_character_map_eq_of_frobeniusSet
    [(ρ₁.toRepresentation.baseChange E).IsSemisimpleRepresentation]
    [(ρ₂.toRepresentation.baseChange E).IsSemisimpleRepresentation]
    (h₁ : Continuous (algebraMap E₁ E)) (h₂ : Continuous (algebraMap E₂ E))
    (hV : Module.finrank E₁ V₁ = Module.finrank E₂ V₂)
    (hd : ((Module.finrank E₁ V₁).factorial : E) ≠ 0)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ GaloisRep.frobeniusSet Pl, algebraMap E₁ E (ρ₁.toRepresentation.character Φ) =
      algebraMap E₂ E (ρ₂.toRepresentation.character Φ)) :
    Nonempty ((ρ₁.toRepresentation.baseChange E).Equiv (ρ₂.toRepresentation.baseChange E)) :=
  nonempty_equiv_baseChange_of_character_map_eq_of_dense h₁ h₂ hV hd
    (GaloisRep.dense_frobeniusSet hPl) h

/-- **Recognition by Frobenius traces.** Let `ρ₁` and `ρ₂` have the same dimension `n` with `n!`
nonzero in `E`, be unramified at every place of a set `Pl` of Dirichlet density one, and have
Frobenius traces agreeing in `E` at every place of `Pl`, tested at one Frobenius lift above each
place. Then the semisimplifications of their scalar extensions to `E` are equivalent. No finiteness
of the ramification sets is assumed. -/
theorem nonempty_equiv_semisimplification_baseChange_of_frobenius_character_eq
    (h₁ : Continuous (algebraMap E₁ E)) (h₂ : Continuous (algebraMap E₂ E))
    (hV : Module.finrank E₁ V₁ = Module.finrank E₂ V₂)
    (hd : ((Module.finrank E₁ V₁).factorial : E) ≠ 0)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hρ₁ : ∀ v ∈ Pl, ρ₁.IsUnramifiedAt v) (hρ₂ : ∀ v ∈ Pl, ρ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        algebraMap E₁ E (ρ₁.toRepresentation.character Φ) =
          algebraMap E₂ E (ρ₂.toRepresentation.character Φ)) :
    Nonempty ((ρ₁.toRepresentation.baseChange E).semisimplification.Equiv
      (ρ₂.toRepresentation.baseChange E).semisimplification) :=
  nonempty_equiv_semisimplification_baseChange_of_character_map_eq_of_frobeniusSet h₁ h₂ hV hd
    hPl (character_map_eq_of_mem_frobeniusSet hρ₁ hρ₂ h)

/-- **Recognition by Frobenius traces, semisimple case.** If moreover the scalar extensions of `ρ₁`
and `ρ₂` to `E` are semisimple, they are equivalent. -/
theorem nonempty_equiv_baseChange_of_frobenius_character_eq
    [(ρ₁.toRepresentation.baseChange E).IsSemisimpleRepresentation]
    [(ρ₂.toRepresentation.baseChange E).IsSemisimpleRepresentation]
    (h₁ : Continuous (algebraMap E₁ E)) (h₂ : Continuous (algebraMap E₂ E))
    (hV : Module.finrank E₁ V₁ = Module.finrank E₂ V₂)
    (hd : ((Module.finrank E₁ V₁).factorial : E) ≠ 0)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hρ₁ : ∀ v ∈ Pl, ρ₁.IsUnramifiedAt v) (hρ₂ : ∀ v ∈ Pl, ρ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        algebraMap E₁ E (ρ₁.toRepresentation.character Φ) =
          algebraMap E₂ E (ρ₂.toRepresentation.character Φ)) :
    Nonempty ((ρ₁.toRepresentation.baseChange E).Equiv (ρ₂.toRepresentation.baseChange E)) :=
  nonempty_equiv_baseChange_of_character_map_eq_of_frobeniusSet h₁ h₂ hV hd hPl
    (character_map_eq_of_mem_frobeniusSet hρ₁ hρ₂ h)

end Recognition

end TauCeti.ContinuousRep
