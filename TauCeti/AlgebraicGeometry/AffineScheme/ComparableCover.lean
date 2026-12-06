/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Idempotents
import Mathlib.Order.Disjointed
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.Idempotents.Comparable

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
  have h_local (x : Spec O) :
      ∃ (C : TopologicalSpace.Clopens (Spec O)) (i : 𝒰.I₀),
        x ∈ C ∧ ∀ y ∈ C, z y ∈ Set.range (𝒰.f i) := by
    obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
    obtain ⟨j, hj⟩ : ∃ j : 𝒰.I₀, z ⟨m, hm.isPrime⟩ ∈ Set.range (𝒰.f j) := ⟨_, 𝒰.covers _⟩
    obtain ⟨_, ⟨g, rfl⟩, hg, hg_sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
      (z ⁻¹ᵁ Scheme.Hom.opensRange (𝒰.f j)).isOpen ⟨m, hm.isPrime⟩ hj
    obtain ⟨e, hem, he, hge⟩ := TauCeti.exists_dvd_idempotent_of_notMem hcomp hm hg
    have hmem (p : PrimeSpectrum O) :
        p ∈ PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩ ↔ e ∉ p.asIdeal := by
      rw [← SetLike.mem_coe, PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply,
        SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    have hgmem (p : PrimeSpectrum O) : p ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum O)) ↔
        g ∉ p.asIdeal := by
      rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    refine ⟨PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩, j,
      (hmem x).mpr fun hex ↦ hem (hxm hex), fun y hy ↦ hg_sub
        ((hgmem y).mpr fun hgy ↦ (hmem y).mp hy (Ideal.mem_of_dvd _ hge hgy))⟩
  choose C i mem_C hC using h_local
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (C x : Set (Spec O)))
    (fun x ↦ (C x).isOpen.mem_nhds (mem_C x))
  obtain ⟨D, hD_le, hD_sup, hD_disj⟩ := Fintype.exists_disjointed_le fun x : t ↦ C x
  have hD_cover : ⨆ x : t, Scheme.Hom.opensRange (Scheme.Opens.ι (D x).toOpens) = ⊤ := by
    simp_all [TopologicalSpace.Clopens.ext_iff, Set.iUnion_subtype]
  obtain ⟨c⟩ : Nonempty (IsColimit (Cofan.mk (Spec O) fun x : t ↦ Scheme.Opens.ι (D x).toOpens)) :=
    nonempty_isColimit_cofanMk_of _ hD_cover
      (hD_disj.mono (by simp [← TopologicalSpace.Opens.coe_disjoint]))
  let piece (x : t) : Scheme.Opens.toScheme (D x).toOpens ⟶ 𝒰.X (i x) :=
    IsOpenImmersion.lift (𝒰.f (i x)) (Scheme.Opens.ι (D x).toOpens ≫ z)
      (Set.range_subset_iff.mpr fun y ↦ hC x y.val (hD_le x y.property))
  let glued : Spec O ⟶ ∐ 𝒰.X := Cofan.IsColimit.desc c fun x ↦ piece x ≫ Sigma.ι 𝒰.X (i x)
  have h_glued : glued ≫ Sigma.desc 𝒰.f = z :=
    Cofan.IsColimit.hom_ext c _ _ fun x ↦ by
      rw [reassoc_of% (Cofan.IsColimit.fac c (fun x ↦ piece x ≫ Sigma.ι 𝒰.X (i x)) x)]
      simp [piece]
  exact ⟨Spec.preimage (glued ≫ Scheme.toSpecΓ _), by simpa using h_glued⟩

end AlgebraicGeometry.Scheme
