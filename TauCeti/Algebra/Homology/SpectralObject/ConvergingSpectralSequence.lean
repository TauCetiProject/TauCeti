/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Naturality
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

variable {X Y Z : SpectralObject C EInt}

open ComposableArrows in
/-- `EMap φ` on `E^n(⊥ ≤ q ≤ q + 1 ≤ ⊤)` commutes with the identifications along `q = q'`. -/
@[reassoc]
private lemma EMap_comp_eqToHom (φ : X ⟶ Y) (n q q' : ℤ) (e : q = q') :
    EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (coe_le_coe_add_one q))
        (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤)) (n - 1) n (n + 1) (sub_add_cancel n 1)
        rfl ≫ eqToHom (congrArg (fun q ↦ Y.EInfty q n) e) =
      eqToHom (congrArg (fun q ↦ X.EInfty q n) e) ≫
        EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ q')) (homOfLE (coe_le_coe_add_one q'))
          (homOfLE (le_top : ((q' + 1 : ℤ) : EInt) ≤ ⊤)) (n - 1) n (n + 1)
          (sub_add_cancel n 1) rfl := by
  subst e
  simp

/-- The comparison isomorphisms `E_∞ ≅ gr` of the convergence structures of spectral objects with
convergence bounds are natural in morphisms of spectral objects. -/
private lemma limitPageMap_comp_limitPageIsoGr_hom (φ : X ⟶ Y) {n a b : ℤ}
    (hX : X.HasConvergenceBounds n a b) (hY : Y.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    let := hX.hasLimitPageAt pq hn
    let := hY.hasLimitPageAt pq hn
    (spectralSequenceMap coreE₂Cohomological φ).limitPageMap pq ≫
        (hY.limitPageIsoGr pq hn).hom =
      (hX.limitPageIsoGr pq hn).hom ≫
        (FilteredObject.gr pq.1).map ((filteredAbutmentFunctor n).map φ) := by
  intro _ _
  let r := max 2 (max (pq.2 - a + 2) (b - pq.2 + 1))
  have hr : 2 ≤ r := le_max_left _ _
  have ha : pq.2 - a + 2 ≤ r := by dsimp [r]; omega
  have hb : b - pq.2 + 1 ≤ r := by dsimp [r]; omega
  rw [hX.limitPageIsoGr_hom pq hn hr ha hb, hY.limitPageIsoGr_hom pq hn hr ha hb,
    SpectralSequence.Hom.limitPageMap_comp_limitPageIsoPageX_hom_assoc _ pq r hr
      (hX.stabilisesAt pq hn hr ha hb) (hY.stabilisesAt pq hn hr ha hb)]
  simp only [Category.assoc, spectralSequenceMap_hom, spectralSequencePageMap_f,
    eqToIso.hom]
  rw [spectralSequencePageXToEInfty_naturality_assoc φ r hr pq n hn
      (hX.isZero_H_add_one _ (by omega)) (hY.isZero_H_add_one _ (by omega)),
    EMap_comp_eqToHom_assoc φ n pq.2 (n - pq.1) (by omega), EInftyIsoGr_hom_naturality]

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
      dsimp only [weaklyConvergingSpectralSequence]
      rw [strongConvergenceOfHasConvergenceBounds_comparison X I hX pq hpq ha'',
        strongConvergenceOfHasConvergenceBounds_comparison Y I hY pq hpq hb'']
      exact limitPageMap_comp_limitPageIsoGr_hom φ ha'' hb'' pq rfl)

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
