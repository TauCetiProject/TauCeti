/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.DenseRecognition
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly

/-!
# Recognition of global Galois representations by Frobenius polynomials

Let `F` be a number field, `G_F` its absolute Galois group and `O` the integral closure of `𝓞 F`
in `F^alg`. If a continuous representation `ρ` of `G_F` on a finite free module is unramified at
a finite place `v`, then all arithmetic Frobenius lifts at all maximal ideals of `O` above `v` have
the same characteristic polynomial under `ρ`: two lifts at the same ideal differ by inertia, and
the ideals above `v` are `G_F`-conjugate. This is the Frobenius polynomial of `ρ` at `v`.

Frobenius lifts above a set of places of Dirichlet density one are dense in `G_F`
(`TauCeti.GaloisRep.dense_frobeniusSet`), so recognition on a dense subset
(`TauCeti.ContinuousRep.nonempty_equiv_semisimplification_baseChange_iff_charpoly_map_eq_of_dense`)
gives recognition by Frobenius polynomials. Let `ρ₁`, `ρ₂` be finite-dimensional continuous
representations of `G_F` over topological fields `E₁`, `E₂` with continuous embeddings into a
common Hausdorff topological field `E`. If both are unramified at every place of a set `Pl` of
density one and their Frobenius polynomials agree in `E[X]` there, then their scalar extensions
to `E` have equivalent semisimplifications, and are equivalent when they are semisimple. No
finiteness of the ramification sets is assumed.

## Main results

* `TauCeti.ContinuousRep.IsUnramifiedAt.charpoly_apply_eq`: at an unramified place, all
  arithmetic Frobenius lifts above it have the same characteristic polynomial.
* `TauCeti.ContinuousRep.nonempty_equiv_semisimplification_baseChange_of_frobeniusSet`,
  `TauCeti.ContinuousRep.nonempty_equiv_baseChange_of_frobeniusSet`: agreement of the mapped
  characteristic polynomials on the Frobenius set of a set of places of density one.
* `TauCeti.ContinuousRep.nonempty_equiv_semisimplification_baseChange_of_frobenius_charpoly_eq`,
  `TauCeti.ContinuousRep.nonempty_equiv_baseChange_of_frobenius_charpoly_eq`: the same
  conclusions from unramifiedness on `Pl` and agreement at one Frobenius lift above each place of
  `Pl`.

## References

* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, Proposition 2.6 with (b).
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ENS 7 (1974), Lemme 3.2.
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations of group algebras*, Example 2.31.
-/

public section

open NumberField IsDedekindDomain Pointwise
open scoped TensorProduct

namespace TauCeti.ContinuousRep

variable {F : Type*} [Field F]

section Unramified

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [Module.Free A M] [Module.Finite A M] {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}
  {v : HeightOneSpectrum (𝓞 F)}

/-- **The Frobenius polynomial at an unramified place is well defined.** If `ρ` is unramified at
`v`, then arithmetic Frobenius lifts `Φ`, `Φ'` at maximal ideals `Q`, `Q'` of `O` above `v` have
the same characteristic polynomial: `Q' = τ • Q`, so `τ Φ τ⁻¹` and `Φ'` are Frobenius lifts at
`Q'`, which differ by an element of the inertia group at `Q'`. -/
theorem IsUnramifiedAt.charpoly_apply_eq [PerfectField F] (h : ρ.IsUnramifiedAt v)
    {Q Q' : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} (hQ : Q.IsMaximal)
    (hQ' : Q'.IsMaximal) (hQv : Q.under (𝓞 F) = v.asIdeal) (hQ'v : Q'.under (𝓞 F) = v.asIdeal)
    {Φ Φ' : Field.absoluteGaloisGroup F} (hΦ : GaloisRep.IsArithFrobAtIntegralPrime Φ Q)
    (hΦ' : GaloisRep.IsArithFrobAtIntegralPrime Φ' Q') :
    (ρ Φ').charpoly = (ρ Φ).charpoly := by
  have := hQ.isPrime
  have := hQ'.isPrime
  obtain ⟨τ, rfl⟩ := GaloisRep.exists_smul_eq_of_under_eq Q Q' (hQv.trans hQ'v.symm)
  have hi : Φ' * (τ * Φ * τ⁻¹)⁻¹ ∈ GaloisRep.inertiaGroup F (τ • Q) :=
    hΦ'.mul_inv_mem_inertia (hΦ.conj τ)
  have h1 : ρ (Φ' * (τ * Φ * τ⁻¹)⁻¹) = 1 := isUnramifiedAt_iff.1 h _ hQ' hQ'v _ hi
  have h2 : ρ Φ' = ρ (τ * Φ * τ⁻¹) := by
    rw [← mul_one (ρ Φ'), ← mul_one Φ', ← inv_mul_cancel (τ * Φ * τ⁻¹), ← mul_assoc, map_mul,
      h1, one_mul]
    simp
  rw [h2, charpoly_apply_conj]

end Unramified

section Spread

variable [PerfectField F] {A₁ A₂ B M₁ M₂ : Type*} [CommRing A₁] [CommRing A₂] [CommRing B]
  [Algebra A₁ B] [Algebra A₂ B]
  [AddCommGroup M₁] [Module A₁ M₁] [TopologicalSpace M₁] [Module.Free A₁ M₁] [Module.Finite A₁ M₁]
  [AddCommGroup M₂] [Module A₂ M₂] [TopologicalSpace M₂] [Module.Free A₂ M₂] [Module.Finite A₂ M₂]
  {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup F) A₁ M₁}
  {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup F) A₂ M₂}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- Unramifiedness spreads agreement at one Frobenius lift above each place to all Frobenius
lifts above the place. -/
theorem charpoly_map_eq_of_mem_frobeniusSet
    (hρ₁ : ∀ v ∈ Pl, ρ₁.IsUnramifiedAt v) (hρ₂ : ∀ v ∈ Pl, ρ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        (ρ₁ Φ).charpoly.map (algebraMap A₁ B) = (ρ₂ Φ).charpoly.map (algebraMap A₂ B))
    {Φ' : Field.absoluteGaloisGroup F} (hΦ' : Φ' ∈ GaloisRep.frobeniusSet Pl) :
    (ρ₁ Φ').charpoly.map (algebraMap A₁ B) = (ρ₂ Φ').charpoly.map (algebraMap A₂ B) := by
  obtain ⟨v, hv, Q', hQ', hQ'v, hΦ'⟩ := GaloisRep.mem_frobeniusSet.1 hΦ'
  obtain ⟨Q, hQ, hQv, Φ, hΦ, hΦeq⟩ := h v hv
  rw [(hρ₁ v hv).charpoly_apply_eq hQ hQ' hQv hQ'v hΦ hΦ',
    (hρ₂ v hv).charpoly_apply_eq hQ hQ' hQv hQ'v hΦ hΦ', hΦeq]

end Spread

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

/-- **Recognition on Frobenius elements.** If the mapped characteristic polynomials of `ρ₁` and
`ρ₂` agree at every arithmetic Frobenius lift above a set of places of Dirichlet density one, then
the semisimplifications of their scalar extensions to `E` are equivalent. -/
theorem nonempty_equiv_semisimplification_baseChange_of_frobeniusSet
    (h₁ : Continuous (algebraMap E₁ E)) (h₂ : Continuous (algebraMap E₂ E))
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ GaloisRep.frobeniusSet Pl,
      (ρ₁ Φ).charpoly.map (algebraMap E₁ E) = (ρ₂ Φ).charpoly.map (algebraMap E₂ E)) :
    Nonempty ((ρ₁.toRepresentation.baseChange E).semisimplification.Equiv
      (ρ₂.toRepresentation.baseChange E).semisimplification) :=
  (nonempty_equiv_semisimplification_baseChange_iff_charpoly_map_eq_of_dense h₁ h₂
    (GaloisRep.dense_frobeniusSet hPl)).2 h

/-- **Recognition on Frobenius elements, semisimple case.** If the scalar extensions of `ρ₁` and
`ρ₂` to `E` are semisimple and the mapped characteristic polynomials agree at every arithmetic
Frobenius lift above a set of places of Dirichlet density one, the scalar extensions are
equivalent. -/
theorem nonempty_equiv_baseChange_of_frobeniusSet
    [(ρ₁.toRepresentation.baseChange E).IsSemisimpleRepresentation]
    [(ρ₂.toRepresentation.baseChange E).IsSemisimpleRepresentation]
    (h₁ : Continuous (algebraMap E₁ E)) (h₂ : Continuous (algebraMap E₂ E))
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ GaloisRep.frobeniusSet Pl,
      (ρ₁ Φ).charpoly.map (algebraMap E₁ E) = (ρ₂ Φ).charpoly.map (algebraMap E₂ E)) :
    Nonempty ((ρ₁.toRepresentation.baseChange E).Equiv (ρ₂.toRepresentation.baseChange E)) :=
  (nonempty_equiv_baseChange_iff_charpoly_map_eq_of_dense h₁ h₂
    (GaloisRep.dense_frobeniusSet hPl)).2 h

/-- **Recognition by Frobenius polynomials.** Let `ρ₁`, `ρ₂` be unramified at every place of a set
`Pl` of Dirichlet density one, with Frobenius polynomials agreeing in `E[X]` at every place of
`Pl`, tested at one Frobenius lift above each place. Then the semisimplifications of their scalar
extensions to `E` are equivalent. No finiteness of the ramification sets is assumed. -/
theorem nonempty_equiv_semisimplification_baseChange_of_frobenius_charpoly_eq
    (h₁ : Continuous (algebraMap E₁ E)) (h₂ : Continuous (algebraMap E₂ E))
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hρ₁ : ∀ v ∈ Pl, ρ₁.IsUnramifiedAt v) (hρ₂ : ∀ v ∈ Pl, ρ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        (ρ₁ Φ).charpoly.map (algebraMap E₁ E) = (ρ₂ Φ).charpoly.map (algebraMap E₂ E)) :
    Nonempty ((ρ₁.toRepresentation.baseChange E).semisimplification.Equiv
      (ρ₂.toRepresentation.baseChange E).semisimplification) :=
  nonempty_equiv_semisimplification_baseChange_of_frobeniusSet h₁ h₂ hPl
    fun _ hΦ ↦ charpoly_map_eq_of_mem_frobeniusSet hρ₁ hρ₂ h hΦ

/-- **Recognition by Frobenius polynomials, semisimple case.** If moreover the scalar extensions
of `ρ₁` and `ρ₂` to `E` are semisimple, they are equivalent. -/
theorem nonempty_equiv_baseChange_of_frobenius_charpoly_eq
    [(ρ₁.toRepresentation.baseChange E).IsSemisimpleRepresentation]
    [(ρ₂.toRepresentation.baseChange E).IsSemisimpleRepresentation]
    (h₁ : Continuous (algebraMap E₁ E)) (h₂ : Continuous (algebraMap E₂ E))
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hρ₁ : ∀ v ∈ Pl, ρ₁.IsUnramifiedAt v) (hρ₂ : ∀ v ∈ Pl, ρ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        (ρ₁ Φ).charpoly.map (algebraMap E₁ E) = (ρ₂ Φ).charpoly.map (algebraMap E₂ E)) :
    Nonempty ((ρ₁.toRepresentation.baseChange E).Equiv (ρ₂.toRepresentation.baseChange E)) :=
  nonempty_equiv_baseChange_of_frobeniusSet h₁ h₂ hPl
    fun _ hΦ ↦ charpoly_map_eq_of_mem_frobeniusSet hρ₁ hρ₂ h hΦ

end Recognition

end TauCeti.ContinuousRep
