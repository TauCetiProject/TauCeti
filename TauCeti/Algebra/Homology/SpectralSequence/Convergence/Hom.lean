/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic

/-!
# Morphisms of weakly converging spectral sequences

A weakly converging spectral sequence in degrees `I` (`TauCeti.WeaklyConvergingSpectralSequence`)
bundles a spectral sequence `E`, a family `H` of decreasingly filtered abutments and a weak
convergence structure `CategoryTheory.SpectralSequence.WeakConvergence E A I H`, whose comparison
isomorphisms `β : E_∞(pq) ≅ gr^s H^n` identify the limit page at a position of total degree
`n ∈ I` and filtration degree `s` with a graded piece of the abutment.

A morphism `(f, h)` of weakly converging spectral sequences is a morphism `f : E ⟶ E'` of spectral
sequences together with filtered morphisms `h_n : H^n ⟶ H′^n` such that
`E_∞(f, pq) ≫ β′ = β ≫ gr^s(h_n)` at every position of total degree `n ∈ I`. These form a category
with forgetful functors to spectral sequences and to families of filtered objects, which together
determine morphisms, and restricting the set of degrees is a functor.

## Main definitions

* `TauCeti.WeaklyConvergingSpectralSequence`: a weakly converging spectral sequence in degrees
  `I`.
* `TauCeti.WeaklyConvergingSpectralSequence.Hom`: a morphism of weakly converging spectral
  sequences.
* `TauCeti.WeaklyConvergingSpectralSequence.forgetSpectralSequence`,
  `TauCeti.WeaklyConvergingSpectralSequence.forgetAbutment`: the forgetful functors.
* `TauCeti.WeaklyConvergingSpectralSequence.restrictFunctor`: restriction of the set of degrees.

## References

* [Stacks, Tag 012O](https://stacks.math.columbia.edu/tag/012O), Lemma 24.4, for filtered
  complexes.
-/

@[expose] public section

open CategoryTheory Limits

universe v u w

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Abelian C] {κ : Type w}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A spectral sequence `E` weakly converging in the total degrees `I`, for the bidegree
assignment `A`, to a family `H` of decreasingly filtered objects. -/
structure WeaklyConvergingSpectralSequence (A : BidegreeAssignment c r₀) (I : Set ℤ) where
  /-- The spectral sequence. -/
  E : SpectralSequence C c r₀
  /-- The filtered abutments. -/
  H : ℤ → FilteredObject C ℤᵒᵖ
  /-- The weak convergence structure. -/
  V : E.WeakConvergence A I H

namespace WeaklyConvergingSpectralSequence

variable {C} {A : BidegreeAssignment c r₀} {I J : Set ℤ}

/-- A **morphism of weakly converging spectral sequences** `(f, h)`: a morphism `f` of spectral
sequences and filtered morphisms `h n` of the abutments, compatible with the comparison
isomorphisms `E_∞ ≅ gr` at every position of total degree in `I`. -/
@[ext]
structure Hom (X Y : WeaklyConvergingSpectralSequence C A I) where
  /-- The morphism of spectral sequences. -/
  f : X.E ⟶ Y.E
  /-- The filtered morphisms of the abutments. -/
  h : ∀ n, X.H n ⟶ Y.H n
  /-- Compatibility with the comparison isomorphisms. -/
  comm : ∀ pq (hpq : A.deg pq ∈ I),
    let := X.V.hasLimitPageAt pq hpq
    let := Y.V.hasLimitPageAt pq hpq
    f.limitPageMap pq ≫ (Y.V.comparison pq hpq).hom =
      (X.V.comparison pq hpq).hom ≫ (FilteredObject.gr (A.fil pq)).map (h (A.deg pq))

/-- The identity morphism of a weakly converging spectral sequence. -/
def Hom.id (X : WeaklyConvergingSpectralSequence C A I) : Hom X X where
  f := 𝟙 X.E
  h n := 𝟙 (X.H n)
  comm pq hpq := by
    dsimp only
    rw [SpectralSequence.limitPageMap_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]

/-- The composite of morphisms of weakly converging spectral sequences. -/
def Hom.comp {X Y Z : WeaklyConvergingSpectralSequence C A I} (φ : Hom X Y) (ψ : Hom Y Z) :
    Hom X Z where
  f := φ.f ≫ ψ.f
  h n := φ.h n ≫ ψ.h n
  comm pq hpq := by
    have hψ := ψ.comm pq hpq
    have hφ := φ.comm pq hpq
    dsimp only at hψ hφ ⊢
    let := Y.V.hasLimitPageAt pq hpq
    simp only [SpectralSequence.limitPageMap_comp, Category.assoc, hψ, reassoc_of% hφ,
      CategoryTheory.Functor.map_comp]

/-- Weakly converging spectral sequences in degrees `I` form a category: composition and
identities are those of the components. -/
instance category : Category (WeaklyConvergingSpectralSequence C A I) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp φ := Hom.ext (Category.id_comp φ.f) (funext fun n ↦ Category.id_comp (φ.h n))
  comp_id φ := Hom.ext (Category.comp_id φ.f) (funext fun n ↦ Category.comp_id (φ.h n))
  assoc φ ψ χ := Hom.ext (Category.assoc φ.f ψ.f χ.f)
    (funext fun n ↦ Category.assoc (φ.h n) (ψ.h n) (χ.h n))

/-- Morphisms of weakly converging spectral sequences are determined by their components. -/
@[ext]
lemma hom_ext {X Y : WeaklyConvergingSpectralSequence C A I} {φ ψ : X ⟶ Y} (hf : φ.f = ψ.f)
    (hh : ∀ n, φ.h n = ψ.h n) : φ = ψ :=
  Hom.ext hf (funext hh)

@[simp]
lemma id_f (X : WeaklyConvergingSpectralSequence C A I) : Hom.f (𝟙 X) = 𝟙 X.E := rfl

@[simp]
lemma id_h (X : WeaklyConvergingSpectralSequence C A I) (n : ℤ) : Hom.h (𝟙 X) n = 𝟙 (X.H n) :=
  rfl

@[simp, reassoc]
lemma comp_f {X Y Z : WeaklyConvergingSpectralSequence C A I} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    Hom.f (φ ≫ ψ) = φ.f ≫ ψ.f := rfl

@[simp, reassoc]
lemma comp_h {X Y Z : WeaklyConvergingSpectralSequence C A I} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (n : ℤ) :
    Hom.h (φ ≫ ψ) n = φ.h n ≫ ψ.h n := rfl

variable (C A I)

/-- The forgetful functor to spectral sequences. -/
@[simps]
def forgetSpectralSequence : WeaklyConvergingSpectralSequence C A I ⥤ SpectralSequence C c r₀ where
  obj X := X.E
  map φ := φ.f

/-- The forgetful functor to families of filtered objects. -/
@[simps]
def forgetAbutment : WeaklyConvergingSpectralSequence C A I ⥤ (ℤ → FilteredObject C ℤᵒᵖ) where
  obj X := X.H
  map φ := φ.h

variable {C A I}

/-- A morphism of weakly converging spectral sequences is determined by its images under the two
forgetful functors. -/
lemma hom_ext_of_forget {X Y : WeaklyConvergingSpectralSequence C A I} {φ ψ : X ⟶ Y}
    (hf : (forgetSpectralSequence C A I).map φ = (forgetSpectralSequence C A I).map ψ)
    (hh : (forgetAbutment C A I).map φ = (forgetAbutment C A I).map ψ) : φ = ψ :=
  hom_ext hf (congrFun hh)

/-- The restriction of a weakly converging spectral sequence to a smaller set of degrees. -/
@[simps]
def restrict (X : WeaklyConvergingSpectralSequence C A I) (h : J ⊆ I) :
    WeaklyConvergingSpectralSequence C A J where
  E := X.E
  H := X.H
  V := X.V.restrict h

/-- The restriction of a morphism of weakly converging spectral sequences to a smaller set of
degrees. -/
@[simps]
def Hom.restrict {X Y : WeaklyConvergingSpectralSequence C A I} (φ : X ⟶ Y) (h : J ⊆ I) :
    X.restrict h ⟶ Y.restrict h where
  f := φ.f
  h := φ.h
  comm pq hpq := by
    have hφ := φ.comm pq (h hpq)
    dsimp only at hφ ⊢
    have := X.V.hasLimitPageAt pq (h hpq)
    have := Y.V.hasLimitPageAt pq (h hpq)
    -- Neither `simp only [restrict_V]` nor `dsimp only [restrict_V]` rewrites `(X.restrict h).V`
    -- inside `comparison`, whose limit page instances depend on it, so restate the goal by
    -- `change`: `restrict_V` holds by `rfl`.
    change φ.f.limitPageMap pq ≫ ((Y.V.restrict h).comparison pq hpq).hom =
      ((X.V.restrict h).comparison pq hpq).hom ≫ _
    simp only [SpectralSequence.WeakConvergence.restrict_comparison]
    exact hφ

variable (A) in
/-- **Restriction of the set of degrees is a functor.** -/
@[simps]
def restrictFunctor (h : J ⊆ I) :
    WeaklyConvergingSpectralSequence C A I ⥤ WeaklyConvergingSpectralSequence C A J where
  obj X := X.restrict h
  map φ := φ.restrict h

variable (C A) in
/-- Restricting along `J ⊆ I` and then forgetting the convergence is forgetting it. -/
lemma restrictFunctor_comp_forgetSpectralSequence (h : J ⊆ I) :
    restrictFunctor A h ⋙ forgetSpectralSequence C A J = forgetSpectralSequence C A I :=
  rfl

variable (C A) in
/-- Restricting along `J ⊆ I` and then forgetting to the abutments is forgetting to them. -/
lemma restrictFunctor_comp_forgetAbutment (h : J ⊆ I) :
    restrictFunctor A h ⋙ forgetAbutment C A J = forgetAbutment C A I :=
  rfl

end WeaklyConvergingSpectralSequence

end TauCeti
