/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.RepresentationTheory.Semisimplification
import TauCeti.LinearAlgebra.Charpoly.FinrankTwo
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly

/-!
# Rank-two continuous representations: recognition by trace and determinant

For an endomorphism of a free module of rank two the characteristic polynomial is
`X ^ 2 - tr X + det` (`LinearMap.charpoly_of_finrank_eq_two`), so two rank-two representations
have the same characteristic polynomial at `g` exactly when they have the same trace and the same
determinant at `g`. Combined with the density propagation of characteristic polynomials
(`TauCeti.ContinuousRep.charpoly_eq_of_dense`), equality of traces and determinants on a dense
subset of the acting monoid gives equality of characteristic polynomials everywhere; over a
Hausdorff topological field the semisimplifications are then equivalent, by Brauer–Nesbitt. No
invertibility of `2` is needed, unlike the trace-only test.

## Main results

* `TauCeti.ContinuousRep.charpoly_apply_eq_iff_of_finrank_eq_two`: in rank two, equal
  characteristic polynomials at `g` is equal trace and determinant at `g`.
* `TauCeti.ContinuousRep.charpoly_eq_of_trace_eq_of_det_eq_of_dense`: over a Hausdorff
  topological commutative ring, rank-two representations with equal traces and determinants on a
  dense subset have equal characteristic polynomials everywhere.
* `TauCeti.ContinuousRep.nonempty_equiv_semisimplification_of_trace_eq_of_det_eq_of_dense`: over a
  Hausdorff topological field, their semisimplifications are equivalent.
-/

public section

open Module Polynomial

namespace TauCeti.ContinuousRep

variable {Γ A M₁ M₂ : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A]
  [AddCommGroup M₁] [Module A M₁] [Module.Free A M₁] [Module.Finite A M₁] [TopologicalSpace M₁]
  [AddCommGroup M₂] [Module A M₂] [Module.Free A M₂] [Module.Finite A M₂] [TopologicalSpace M₂]
  {ρ₁ : ContinuousRep Γ A M₁} {ρ₂ : ContinuousRep Γ A M₂}

/-- **Rank-two characteristic polynomials are trace and determinant.** For representations on free
modules of rank two, the characteristic polynomials at `g` agree exactly when the traces and the
determinants at `g` agree. -/
theorem charpoly_apply_eq_iff_of_finrank_eq_two [Nontrivial A] (h₁ : finrank A M₁ = 2)
    (h₂ : finrank A M₂ = 2) (g : Γ) :
    (ρ₁ g).charpoly = (ρ₂ g).charpoly ↔
      LinearMap.trace A M₁ (ρ₁ g) = LinearMap.trace A M₂ (ρ₂ g) ∧
        LinearMap.det (ρ₁ g : M₁ →ₗ[A] M₁) = LinearMap.det (ρ₂ g : M₂ →ₗ[A] M₂) := by
  refine ⟨fun h ↦ ⟨LinearMap.trace_eq_of_charpoly_eq h, ?_⟩, fun ⟨ht, hd⟩ ↦ ?_⟩
  · rw [LinearMap.det_eq_sign_charpoly_coeff, LinearMap.det_eq_sign_charpoly_coeff, h, h₁, h₂]
  · rw [LinearMap.charpoly_of_finrank_eq_two h₁, LinearMap.charpoly_of_finrank_eq_two h₂, ht, hd]

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [IsModuleTopology A M₁]
  [IsModuleTopology A M₂]

/-- **Rank-two recognition on a dense subset, characteristic polynomials.** Over a Hausdorff
topological commutative ring, two continuous representations on free modules of rank two with the
same traces and determinants on a dense subset `s` have the same characteristic polynomials at
every `g`. -/
theorem charpoly_eq_of_trace_eq_of_det_eq_of_dense [Nontrivial A] (h₁ : finrank A M₁ = 2)
    (h₂ : finrank A M₂ = 2) {s : Set Γ} (hs : Dense s)
    (htr : ∀ g ∈ s, LinearMap.trace A M₁ (ρ₁ g) = LinearMap.trace A M₂ (ρ₂ g))
    (hdet : ∀ g ∈ s,
      LinearMap.det (ρ₁ g : M₁ →ₗ[A] M₁) = LinearMap.det (ρ₂ g : M₂ →ₗ[A] M₂)) (g : Γ) :
    (ρ₁ g).charpoly = (ρ₂ g).charpoly :=
  charpoly_eq_of_dense ρ₁ ρ₂ hs (fun x hx ↦
    (charpoly_apply_eq_iff_of_finrank_eq_two h₁ h₂ x).2 ⟨htr x hx, hdet x hx⟩) g

/-- **Rank-two recognition on a dense subset.** Over a Hausdorff topological field, two continuous
representations of dimension two with the same traces and determinants on a dense subset have
equivalent semisimplifications. -/
theorem nonempty_equiv_semisimplification_of_trace_eq_of_det_eq_of_dense {k V₁ V₂ : Type*}
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁] [TopologicalSpace V₁]
    [IsModuleTopology k V₁] [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    [TopologicalSpace V₂] [IsModuleTopology k V₂]
    {σ₁ : ContinuousRep Γ k V₁} {σ₂ : ContinuousRep Γ k V₂}
    (h₁ : finrank k V₁ = 2) (h₂ : finrank k V₂ = 2) {s : Set Γ} (hs : Dense s)
    (htr : ∀ g ∈ s, LinearMap.trace k V₁ (σ₁ g) = LinearMap.trace k V₂ (σ₂ g))
    (hdet : ∀ g ∈ s,
      LinearMap.det (σ₁ g : V₁ →ₗ[k] V₁) = LinearMap.det (σ₂ g : V₂ →ₗ[k] V₂)) :
    Nonempty (σ₁.toRepresentation.semisimplification.Equiv
      σ₂.toRepresentation.semisimplification) :=
  (Representation.nonempty_equiv_semisimplification_iff_charpoly_eq _ _).2
    (charpoly_eq_of_trace_eq_of_det_eq_of_dense h₁ h₂ hs htr hdet)

end TauCeti.ContinuousRep
