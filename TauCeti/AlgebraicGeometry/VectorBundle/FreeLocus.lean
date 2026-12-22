/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Local freeness near a point of an affine open

Let `M` be a quasi-coherent sheaf on a scheme `X` and `V` an affine open of `X` whose sections
`Γ(M, V)` are finitely presented over `Γ(X, V)`. The sheaf `M` is finite locally free on some
neighbourhood of a point `x` of `V` exactly when the module `Γ(M, V)` is free at the prime of
`Γ(X, V)` corresponding to `x`, that is, when this prime lies in Mathlib's `Module.freeLocus`.
On a basic open `X.basicOpen a` of `V`, the sheaf `M` is finite locally free exactly when all the
primes of `Γ(X, V)` avoiding `a` lie in the free locus.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

/-- The restriction of `M` to an affine open `U` is finite locally free if and only if its pullback
along the chart `Spec Γ(X, U) ⟶ X` is. -/
theorem isFiniteLocallyFree_restrict_iff_pullback_fromSpec {U : X.Opens} (hU : IsAffineOpen U) :
    isFiniteLocallyFree U.toScheme (M.restrict U.ι) ↔
      isFiniteLocallyFree (Spec Γ(X, U)) ((pullback hU.fromSpec).obj M) := by
  rw [(isFiniteLocallyFree U.toScheme).prop_iff_of_iso
    ((restrictFunctorIsoPullback U.ι).app M)]
  constructor <;> intro h
  · have := isFiniteLocallyFree_pullback hU.isoSpec.inv h
    rwa [← isFiniteLocallyFree_pullback_comp_iff] at this
  · have := isFiniteLocallyFree_pullback hU.isoSpec.hom h
    rwa [← isFiniteLocallyFree_pullback_comp_iff, hU.isoSpec_hom_fromSpec] at this

variable [M.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V)
  [Module.FinitePresentation Γ(X, V) Γ(M, V)]

include hV

/-- For a quasi-coherent sheaf `M` with finitely presented sections over an affine open `V`, the
restriction of `M` to the basic open `X.basicOpen a` of `V` is finite locally free if and only if
`Γ(M, V)` is free at all primes of `Γ(X, V)` not containing `a`. -/
theorem isFiniteLocallyFree_restrict_basicOpen_iff (a : Γ(X, V)) :
    isFiniteLocallyFree (X.basicOpen a).toScheme (M.restrict (X.basicOpen a).ι) ↔
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum Γ(X, V))) ⊆
        Module.freeLocus Γ(X, V) Γ(M, V) := by
  let D := X.basicOpen a
  have hD : IsAffineOpen D := hV.basicOpen a
  have : IsLocalization.Away a Γ(X, D) := hV.isLocalization_basicOpen a
  have := M.isLocalizedModule_basicOpenRestrict hV a
  let e := (IsLocalizedModule.isBaseChange (.powers a) Γ(X, D) (M.basicOpenRestrict a)).equiv
  have : Module.Finite Γ(X, D) Γ(M, D) := Module.Finite.equiv e
  rw [isFiniteLocallyFree_restrict_iff_pullback_fromSpec M hD,
    isFiniteLocallyFree_pullback_fromSpec_iff M hD, and_iff_right ‹_›]
  constructor <;> intro h
  · rw [Module.basicOpen_subset_freeLocus_iff]
    let L := Localization.Away a
    let : Algebra Γ(X, D) L := (IsLocalization.Away.lift a
      (IsLocalization.Away.algebraMap_isUnit (S := L) a)).toAlgebra
    have : IsScalarTower Γ(X, V) Γ(X, D) L := .of_algebraMap_eq fun r ↦
      (IsLocalization.Away.lift_eq a _ r).symm
    have : Module.Projective Γ(X, D) (Γ(X, D) ⊗[Γ(X, V)] Γ(M, V)) := .of_equiv e.symm
    exact Module.Projective.of_equiv
      ((AlgebraTensorModule.cancelBaseChange Γ(X, V) Γ(X, D) L L Γ(M, V)).trans
        (IsLocalizedModule.isBaseChange (.powers a) L
          (LocalizedModule.mkLinearMap (.powers a) Γ(M, V))).equiv)
  · have : Module.Projective Γ(X, D) (Γ(X, D) ⊗[Γ(X, V)] Γ(M, V)) := by
      rw [← Module.freeLocus_eq_univ_iff, Set.eq_univ_iff_forall]
      refine fun q ↦ Module.comap_freeLocus_le (h ?_)
      have : q.comap (algebraMap Γ(X, V) Γ(X, D)) ∈ Set.range _ := ⟨q, rfl⟩
      rwa [PrimeSpectrum.localization_away_comap_range Γ(X, D) a] at this
    exact .of_equiv e

/-- **Local freeness at a point.** Let `M` be a quasi-coherent sheaf with finitely presented
sections over an affine open `V`. Then `M` is finite locally free on some open neighbourhood of the
point of `V` corresponding to a prime `p` of `Γ(X, V)` if and only if `Γ(M, V)` is free at `p`. -/
theorem exists_isFiniteLocallyFree_restrict_iff_mem_freeLocus (p : PrimeSpectrum Γ(X, V)) :
    (∃ U : X.Opens, hV.fromSpec p ∈ U ∧ isFiniteLocallyFree U.toScheme (M.restrict U.ι)) ↔
      p ∈ Module.freeLocus Γ(X, V) Γ(M, V) := by
  have hmem (a : Γ(X, V)) : hV.fromSpec p ∈ X.basicOpen a ↔ p ∈ PrimeSpectrum.basicOpen a := by
    rw [← hV.fromSpec_preimage_basicOpen]
    rfl
  constructor
  · rintro ⟨U, hpU, hU⟩
    -- Shrink the neighbourhood to a basic open of `V`.
    obtain ⟨_, ⟨a, rfl⟩, hpa, haU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p ∈ SetLike.coe (hV.fromSpec ⁻¹ᵁ U) from hpU) (hV.fromSpec ⁻¹ᵁ U).isOpen
    have hle : X.basicOpen a ≤ U := by
      rw [← hV.fromSpec_image_basicOpen]
      exact (hV.fromSpec.image_mono haU).trans (hV.fromSpec.image_preimage_le U)
    refine (M.isFiniteLocallyFree_restrict_basicOpen_iff hV a).mp ?_ hpa
    have := isFiniteLocallyFree_pullback (X.homOfLE hle)
      ((isFiniteLocallyFree U.toScheme).prop_of_iso ((restrictFunctorIsoPullback U.ι).app M) hU)
    rw [← isFiniteLocallyFree_pullback_comp_iff, X.homOfLE_ι] at this
    exact (isFiniteLocallyFree _).prop_of_iso ((restrictFunctorIsoPullback _).app M).symm this
  · intro hp
    obtain ⟨_, ⟨a, rfl⟩, hpa, ha⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp
        Module.isOpen_freeLocus
    exact ⟨X.basicOpen a, (hmem a).mpr hpa,
      (M.isFiniteLocallyFree_restrict_basicOpen_iff hV a).mpr ha⟩

end AlgebraicGeometry.Scheme.Modules
