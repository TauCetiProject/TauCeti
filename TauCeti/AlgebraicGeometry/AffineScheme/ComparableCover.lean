/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Idempotents
import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant
import TauCeti.RingTheory.Spectrum.Prime.Idempotent

/-!
# Single-affine covers on comparable rings

For any quasi-compact scheme `X`, the disjoint union of a finite affine open cover yields a single
affine scheme `Spec T` with a locally-of-finite-type morphism `a : Spec T ⟶ X` through which every
morphism `Spec O ⟶ X` factors whenever any two elements of `O` become comparable for divisibility
after partitioning by an idempotent
(`AlgebraicGeometry.Scheme.exists_locallyOfFiniteType_forall_factors`).

## Main results

* `AlgebraicGeometry.Scheme.exists_locallyOfFiniteType_forall_factors`: a quasi-compact scheme `X`
  admits a locally-of-finite-type `a : Spec T ⟶ X` through which every `O`-valued point factors for
  every ring `O` with idempotent divisibility-comparability.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean`
(`New.Variety.exists_locallyOfFiniteType_forall_factors`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Ideal

namespace AlgebraicGeometry.Scheme

/-- Every quasi-compact scheme `X` admits a locally-of-finite-type morphism `a : Spec T ⟶ X`
through which every morphism `Spec O ⟶ X` factors whenever any two elements of `O` become
comparable for divisibility after partitioning by an idempotent. -/
theorem exists_locallyOfFiniteType_forall_factors (X : Scheme) [CompactSpace X] :
    ∃ (T : CommRingCat) (a : Spec T ⟶ X),
      LocallyOfFiniteType a ∧
      ∀ O : CommRingCat,
        (∀ a b : O, ∃ e : O, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a) →
          ∀ z : Spec O ⟶ X, ∃ u : T ⟶ O, Spec.map u ≫ a = z := by
  let 𝒰 : X.OpenCover := X.affineCover.finiteSubcover
  have : LocallyOfFiniteType (Sigma.desc 𝒰.f) :=
    HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc inferInstance
  refine ⟨_, inv (Scheme.toSpecΓ _) ≫ Sigma.desc 𝒰.f, locallyOfFiniteType_comp ..,
    fun O hcomp z ↦ ?_⟩
  let a := Sigma.desc 𝒰.f
  have hlocal (x : Spec O) : ∃ (U : (Spec O).Opens) (s : U.toScheme ⟶ pullback a z),
      x ∈ U ∧ s ≫ pullback.snd a z = U.ι := by
    let i := 𝒰.idx (z x)
    let U := z ⁻¹ᵁ (𝒰.f i).opensRange
    let v : U.toScheme ⟶ 𝒰.X i := IsOpenImmersion.lift (𝒰.f i) (U.ι ≫ z)
      (Set.range_subset_iff.mpr fun y ↦ by
        rw [Scheme.Hom.comp_apply, Opens.ι_apply U y, ← Scheme.Hom.coe_opensRange]
        exact (z.mem_preimage).mp y.property)
    refine ⟨U, pullback.lift (v ≫ Sigma.ι 𝒰.X i) U.ι (by simp [a, v]), ?_, by simp⟩
    exact (z.mem_preimage).mpr (𝒰.covers (z x))
  obtain ⟨s, hs⟩ := (pullback.snd a z).exists_section_of_openCoversSplit
    (PrimeSpectrum.openCoversSplit_of_idempotent_comparability hcomp) hlocal
  let glued : Spec O ⟶ ∐ 𝒰.X := s ≫ pullback.fst a z
  have h_glued : glued ≫ Sigma.desc 𝒰.f = z := by
    calc
      _ = s ≫ pullback.fst a z ≫ a := by simp only [glued, a, Category.assoc]
      _ = z := by rw [pullback.condition, reassoc_of% hs]
  exact ⟨Spec.preimage (glued ≫ Scheme.toSpecΓ _), by simpa using h_glued⟩

end AlgebraicGeometry.Scheme
