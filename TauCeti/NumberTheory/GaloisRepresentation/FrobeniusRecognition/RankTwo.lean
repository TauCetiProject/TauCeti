/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FrobeniusRecognition
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.RankTwo
import TauCeti.LinearAlgebra.Charpoly.FinrankTwo

/-!
# Rank-two Galois representations: recognition by Frobenius traces and determinants

Let `F` be a number field and `G_F` its absolute Galois group. For continuous representations of
`G_F` on free modules of rank two over a Hausdorff topological commutative ring `A`, the
characteristic polynomial at `g` is `X ^ 2 - tr X + det`, so equality of traces and determinants
at `g` is equality of characteristic polynomials there
(`LinearMap.charpoly_eq_charpoly_iff_of_finrank_eq_two`). Frobenius lifts above a set `Pl` of
places of Dirichlet density one are dense in `G_F` (`TauCeti.GaloisRep.dense_frobeniusSet`), and at
a place where both representations are unramified all Frobenius lifts have the same
characteristic polynomial (`TauCeti.ContinuousRep.charpoly_map_eq_of_mem_frobeniusSet`). Hence two
such representations, unramified on `Pl`, with equal Frobenius traces and determinants on `Pl`
have equal characteristic polynomials everywhere, and over a Hausdorff topological field their
semisimplifications are equivalent. No invertibility of `2` is needed, unlike the trace-only test,
and no finiteness of the ramification sets is assumed.

## Main results

* `TauCeti.ContinuousRep.charpoly_eq_of_trace_eq_of_det_eq_of_frobeniusSet`,
  `TauCeti.ContinuousRep.charpoly_eq_of_frobenius_trace_eq_of_det_eq`: equality of the
  characteristic polynomials everywhere, from agreement on the Frobenius set, resp. from
  unramifiedness on `Pl` and agreement at one Frobenius lift above each place of `Pl`.
* `TauCeti.ContinuousRep.nonempty_equiv_semisimplification_of_trace_eq_of_det_eq_of_frobeniusSet`,
  `TauCeti.ContinuousRep.nonempty_equiv_semisimplification_of_frobenius_trace_eq_of_det_eq`:
  over a Hausdorff topological field, the semisimplifications are equivalent.

## References

* L. V. Dieulefait and A. M. Pacetti, *A simplified proof of Serre's conjecture*,
  arXiv:2108.07577v2, Remark 4, p. 7.
-/

public section

open NumberField IsDedekindDomain Module

namespace TauCeti.ContinuousRep

variable {F : Type*} [Field F] [NumberField F] {Pl : Set (HeightOneSpectrum (𝓞 F))}

section Ring

variable {A M₁ M₂ : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  [Nontrivial A]
  [AddCommGroup M₁] [Module A M₁] [Module.Free A M₁] [Module.Finite A M₁] [TopologicalSpace M₁]
  [IsModuleTopology A M₁]
  [AddCommGroup M₂] [Module A M₂] [Module.Free A M₂] [Module.Finite A M₂] [TopologicalSpace M₂]
  [IsModuleTopology A M₂]
  {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup F) A M₁}
  {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup F) A M₂}

/-- **Rank-two recognition on Frobenius elements, characteristic polynomials.** Two continuous
representations of `G_F` on free modules of rank two over a Hausdorff topological commutative ring,
with the same traces and determinants at every arithmetic Frobenius lift above a set of places of
Dirichlet density one, have the same characteristic polynomial at every `g`. -/
theorem charpoly_eq_of_trace_eq_of_det_eq_of_frobeniusSet (h₁ : finrank A M₁ = 2)
    (h₂ : finrank A M₂ = 2) (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (htr : ∀ Φ ∈ GaloisRep.frobeniusSet Pl,
      LinearMap.trace A M₁ (ρ₁ Φ) = LinearMap.trace A M₂ (ρ₂ Φ))
    (hdet : ∀ Φ ∈ GaloisRep.frobeniusSet Pl,
      LinearMap.det (ρ₁ Φ : M₁ →ₗ[A] M₁) = LinearMap.det (ρ₂ Φ : M₂ →ₗ[A] M₂))
    (g : Field.absoluteGaloisGroup F) :
    (ρ₁ g).charpoly = (ρ₂ g).charpoly :=
  charpoly_eq_of_trace_eq_of_det_eq_of_dense h₁ h₂ (GaloisRep.dense_frobeniusSet hPl) htr hdet g

/-- **Rank-two recognition by Frobenius traces and determinants, characteristic polynomials.** Let
two continuous representations of `G_F` on free modules of rank two over a Hausdorff topological
commutative ring be unramified at every place of a set `Pl` of Dirichlet density one, with the same
trace and determinant at one Frobenius lift above each place of `Pl`. Then they have the same
characteristic polynomial at every `g`. -/
theorem charpoly_eq_of_frobenius_trace_eq_of_det_eq (h₁ : finrank A M₁ = 2)
    (h₂ : finrank A M₂ = 2) (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hρ₁ : ∀ v ∈ Pl, ρ₁.IsUnramifiedAt v) (hρ₂ : ∀ v ∈ Pl, ρ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        LinearMap.trace A M₁ (ρ₁ Φ) = LinearMap.trace A M₂ (ρ₂ Φ) ∧
        LinearMap.det (ρ₁ Φ : M₁ →ₗ[A] M₁) = LinearMap.det (ρ₂ Φ : M₂ →ₗ[A] M₂))
    (g : Field.absoluteGaloisGroup F) :
    (ρ₁ g).charpoly = (ρ₂ g).charpoly := by
  have hcp : ∀ Φ ∈ GaloisRep.frobeniusSet Pl, (ρ₁ Φ).charpoly = (ρ₂ Φ).charpoly := by
    intro Φ hΦ
    simpa only [Algebra.algebraMap_self, Polynomial.map_id] using
      charpoly_map_eq_of_mem_frobeniusSet (B := A) hρ₁ hρ₂ (fun v hv ↦ by
        obtain ⟨Q, hQ, hQv, Φ₀, hΦ₀, htr, hdet⟩ := h v hv
        refine ⟨Q, hQ, hQv, Φ₀, hΦ₀, ?_⟩
        simpa only [Algebra.algebraMap_self, Polynomial.map_id] using
          (LinearMap.charpoly_eq_charpoly_iff_of_finrank_eq_two h₁ h₂ _ _).2 ⟨htr, hdet⟩) hΦ
  refine charpoly_eq_of_trace_eq_of_det_eq_of_frobeniusSet h₁ h₂ hPl (fun Φ hΦ ↦ ?_)
    (fun Φ hΦ ↦ ?_) g
  · exact ((LinearMap.charpoly_eq_charpoly_iff_of_finrank_eq_two h₁ h₂ _ _).1 (hcp Φ hΦ)).1
  · exact ((LinearMap.charpoly_eq_charpoly_iff_of_finrank_eq_two h₁ h₂ _ _).1 (hcp Φ hΦ)).2

end Ring

section Field

variable {k V₁ V₂ : Type*} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
  [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁] [TopologicalSpace V₁]
  [IsModuleTopology k V₁] [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
  [TopologicalSpace V₂] [IsModuleTopology k V₂]
  {σ₁ : ContinuousRep (Field.absoluteGaloisGroup F) k V₁}
  {σ₂ : ContinuousRep (Field.absoluteGaloisGroup F) k V₂}

/-- **Rank-two recognition on Frobenius elements.** Over a Hausdorff topological field, two
continuous two-dimensional representations of `G_F` with the same traces and determinants at
every arithmetic Frobenius lift above a set of places of Dirichlet density one have equivalent
semisimplifications. -/
theorem nonempty_equiv_semisimplification_of_trace_eq_of_det_eq_of_frobeniusSet
    (h₁ : finrank k V₁ = 2) (h₂ : finrank k V₂ = 2)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (htr : ∀ Φ ∈ GaloisRep.frobeniusSet Pl,
      LinearMap.trace k V₁ (σ₁ Φ) = LinearMap.trace k V₂ (σ₂ Φ))
    (hdet : ∀ Φ ∈ GaloisRep.frobeniusSet Pl,
      LinearMap.det (σ₁ Φ : V₁ →ₗ[k] V₁) = LinearMap.det (σ₂ Φ : V₂ →ₗ[k] V₂)) :
    Nonempty (σ₁.toRepresentation.semisimplification.Equiv
      σ₂.toRepresentation.semisimplification) :=
  nonempty_equiv_semisimplification_of_trace_eq_of_det_eq_of_dense h₁ h₂
    (GaloisRep.dense_frobeniusSet hPl) htr hdet

/-- **Rank-two recognition by Frobenius traces and determinants.** Over a Hausdorff topological
field, let two continuous two-dimensional representations of `G_F` be unramified at every place of
a set `Pl` of Dirichlet density one, with the same trace and determinant at one Frobenius lift
above each place of `Pl`. Then their semisimplifications are equivalent. -/
theorem nonempty_equiv_semisimplification_of_frobenius_trace_eq_of_det_eq
    (h₁ : finrank k V₁ = 2) (h₂ : finrank k V₂ = 2)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hσ₁ : ∀ v ∈ Pl, σ₁.IsUnramifiedAt v) (hσ₂ : ∀ v ∈ Pl, σ₂.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        LinearMap.trace k V₁ (σ₁ Φ) = LinearMap.trace k V₂ (σ₂ Φ) ∧
        LinearMap.det (σ₁ Φ : V₁ →ₗ[k] V₁) = LinearMap.det (σ₂ Φ : V₂ →ₗ[k] V₂)) :
    Nonempty (σ₁.toRepresentation.semisimplification.Equiv
      σ₂.toRepresentation.semisimplification) := by
  have hcp := charpoly_eq_of_frobenius_trace_eq_of_det_eq h₁ h₂ hPl hσ₁ hσ₂ h
  exact nonempty_equiv_semisimplification_of_trace_eq_of_det_eq_of_frobeniusSet h₁ h₂ hPl
    (fun Φ _ ↦ ((LinearMap.charpoly_eq_charpoly_iff_of_finrank_eq_two h₁ h₂ _ _).1 (hcp Φ)).1)
    (fun Φ _ ↦ ((LinearMap.charpoly_eq_charpoly_iff_of_finrank_eq_two h₁ h₂ _ _).1 (hcp Φ)).2)

end Field

end TauCeti.ContinuousRep
