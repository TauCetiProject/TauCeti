/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom

/-!
# Morphisms of spectral objects as morphisms of converging spectral sequences

A spectral object `X` indexed by `EInt` with convergence bounds in every degree of a set `I`
gives a spectral sequence weakly converging in degrees `I` to its filtered abutment
(`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfHasConvergenceBounds`). A morphism
`φ : X ⟶ Y` of such spectral objects induces a morphism of weakly converging spectral sequences
`(spectralSequenceMap φ, filteredAbutmentFunctor.map φ)`: the comparison isomorphisms
`E_∞ ≅ gr` are composites of maps from a late page onto `E∞`, an `eqToIso` and `EInftyIsoGr`,
each natural in `φ`. The construction is functorial.

## Main definitions

* `CategoryTheory.Abelian.SpectralObject.weaklyConvergingSpectralSequence`: the weakly
  converging spectral sequence of a spectral object with convergence bounds in degrees `I`.
* `CategoryTheory.Abelian.SpectralObject.weaklyConvergingSpectralSequenceMap`: the morphism of
  weakly converging spectral sequences induced by a morphism of spectral objects.

## Main results

* `CategoryTheory.Abelian.SpectralObject.weaklyConvergingSpectralSequenceMap_id`,
  `CategoryTheory.Abelian.SpectralObject.weaklyConvergingSpectralSequenceMap_comp`:
  functoriality.
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] {I : Set ℤ}

/-- The spectral sequence of a spectral object `X` indexed by `EInt` with convergence bounds in
every degree of `I`, weakly converging in degrees `I` to its filtered abutment. -/
noncomputable def weaklyConvergingSpectralSequence (X : SpectralObject C EInt) (I : Set ℤ)
    (h : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    TauCeti.WeaklyConvergingSpectralSequence C (TauCeti.BidegreeAssignment.cohomological 2) I where
  E := X.spectralSequence coreE₂Cohomological
  H := X.filteredAbutment
  V := (X.strongConvergenceOfHasConvergenceBounds I h).toConvergence.toWeakConvergence

@[simp]
lemma weaklyConvergingSpectralSequence_E (X : SpectralObject C EInt)
    (h : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    (X.weaklyConvergingSpectralSequence I h).E = X.spectralSequence coreE₂Cohomological :=
  rfl

@[simp]
lemma weaklyConvergingSpectralSequence_H (X : SpectralObject C EInt)
    (h : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    (X.weaklyConvergingSpectralSequence I h).H = X.filteredAbutment :=
  rfl

/-- The comparison isomorphisms of `X.weaklyConvergingSpectralSequence I h` can be computed from
any convergence bounds in the given degree. -/
lemma weaklyConvergingSpectralSequence_V_comparison (X : SpectralObject C EInt)
    (h : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 ∈ I)
    {a b : ℤ} (hab : X.HasConvergenceBounds (pq.1 + pq.2) a b) :
    (X.weaklyConvergingSpectralSequence I h).V.comparison pq hpq = hab.limitPageIsoGr pq rfl :=
  strongConvergenceOfHasConvergenceBounds_comparison X I h pq hpq hab

variable {X Y Z : SpectralObject C EInt}

/-- The morphism of weakly converging spectral sequences induced by a morphism `φ : X ⟶ Y` of
spectral objects with convergence bounds in degrees `I`: the morphism of spectral sequences
`spectralSequenceMap φ` together with the filtered morphisms of the abutments. -/
noncomputable def weaklyConvergingSpectralSequenceMap (φ : X ⟶ Y)
    (hX : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b)
    (hY : ∀ n ∈ I, ∃ a b, Y.HasConvergenceBounds n a b) :
    X.weaklyConvergingSpectralSequence I hX ⟶ Y.weaklyConvergingSpectralSequence I hY :=
  TauCeti.WeaklyConvergingSpectralSequence.Hom.mk
    (spectralSequenceMap coreE₂Cohomological φ) (fun n ↦ (filteredAbutmentFunctor n).map φ)
    (fun pq hpq ↦ by
      obtain ⟨a, b, ha⟩ := hX _ hpq
      obtain ⟨a', b', hb⟩ := hY _ hpq
      obtain ⟨a'', b'', ha'', hb''⟩ := ha.exists_common hb
      rw [weaklyConvergingSpectralSequence_V_comparison X hX pq hpq ha'',
        weaklyConvergingSpectralSequence_V_comparison Y hY pq hpq hb'']
      exact HasConvergenceBounds.limitPageMap_comp_limitPageIsoGr_hom φ ha'' hb'' pq rfl)

@[simp]
lemma weaklyConvergingSpectralSequenceMap_f (φ : X ⟶ Y)
    (hX : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b)
    (hY : ∀ n ∈ I, ∃ a b, Y.HasConvergenceBounds n a b) :
    (weaklyConvergingSpectralSequenceMap φ hX hY).f = spectralSequenceMap coreE₂Cohomological φ :=
  rfl

@[simp]
lemma weaklyConvergingSpectralSequenceMap_h (φ : X ⟶ Y)
    (hX : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b)
    (hY : ∀ n ∈ I, ∃ a b, Y.HasConvergenceBounds n a b) (n : ℤ) :
    (weaklyConvergingSpectralSequenceMap φ hX hY).h n = (filteredAbutmentFunctor n).map φ :=
  rfl

/-- The identity of a spectral object induces the identity morphism of weakly converging spectral
sequences. -/
@[simp]
lemma weaklyConvergingSpectralSequenceMap_id
    (hX : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    weaklyConvergingSpectralSequenceMap (𝟙 X) hX hX = 𝟙 _ :=
  TauCeti.WeaklyConvergingSpectralSequence.hom_ext (spectralSequenceMap_id _)
    fun n ↦ (filteredAbutmentFunctor n).map_id X

/-- The morphism of weakly converging spectral sequences induced by a composite is the composite
of the induced morphisms. -/
@[reassoc]
lemma weaklyConvergingSpectralSequenceMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hX : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b)
    (hY : ∀ n ∈ I, ∃ a b, Y.HasConvergenceBounds n a b)
    (hZ : ∀ n ∈ I, ∃ a b, Z.HasConvergenceBounds n a b) :
    weaklyConvergingSpectralSequenceMap (φ ≫ ψ) hX hZ =
      weaklyConvergingSpectralSequenceMap φ hX hY ≫ weaklyConvergingSpectralSequenceMap ψ hY hZ :=
  TauCeti.WeaklyConvergingSpectralSequence.hom_ext (spectralSequenceMap_comp _ _ _)
    fun n ↦ (filteredAbutmentFunctor n).map_comp φ ψ

end CategoryTheory.Abelian.SpectralObject
