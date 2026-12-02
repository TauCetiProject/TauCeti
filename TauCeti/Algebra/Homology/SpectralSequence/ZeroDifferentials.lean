/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage

/-!
# Spectral sequences with zero differentials

A family `X` of objects indexed by `κ` is a spectral sequence with zero differentials
(`CategoryTheory.SpectralSequence.ofZeroDifferentials`): every page is
`HomologicalComplex.graded`, that is `X` with zero differentials, and the homology of a page is
identified with `X` through `HomologicalComplex.XIsoHomologyOfDEqZero`. A family of morphisms
`X pq ⟶ Y pq` is a morphism of such spectral sequences
(`CategoryTheory.SpectralSequence.ofZeroDifferentialsMap`, through `HomologicalComplex.gradedMap`).
Every position stabilises from the first page
(`CategoryTheory.SpectralSequence.stabilisesAt_ofZeroDifferentials`), so the limit page exists
everywhere and is `X` (`CategoryTheory.SpectralSequence.limitPageIsoOfZeroDifferentials`), with the
limit-page map of a family of morphisms being that family
(`CategoryTheory.SpectralSequence.limitPageMap_ofZeroDifferentialsMap`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

variable (c r₀) in
-- Exposed so that its pages are `HomologicalComplex.graded (c r) X` by definition, which the
-- statements of `ofZeroDifferentialsMap_hom` and `limitPageIsoOfZeroDifferentials` use.
/-- The spectral sequence with every page `X` and zero differentials: every page is
`HomologicalComplex.graded (c r) X`, and the homology of each page is identified with `X` through
`HomologicalComplex.XIsoHomologyOfDEqZero`. -/
@[expose]
noncomputable def ofZeroDifferentials (X : κ → C) : SpectralSequence C c r₀ where
  page r _ := HomologicalComplex.graded (c r) X
  iso r _ pq _ _ := ((HomologicalComplex.graded (c r) X).XIsoHomologyOfDEqZero pq rfl rfl).symm

@[simp]
lemma ofZeroDifferentials_page (X : κ → C) (r : ℤ) (hr : r₀ ≤ r) :
    (ofZeroDifferentials c r₀ X).page r hr = HomologicalComplex.graded (c r) X := (rfl)

@[simp]
lemma ofZeroDifferentials_iso (X : κ → C) (r r' : ℤ) (pq : κ) (hrr' : r + 1 = r')
    (hr : r₀ ≤ r) :
    (ofZeroDifferentials c r₀ X).iso r r' pq hrr' hr =
      ((HomologicalComplex.graded (c r) X).XIsoHomologyOfDEqZero pq rfl rfl).symm := (rfl)

variable (c r₀) in
/-- The morphism of spectral sequences with zero differentials induced by a family of
morphisms. -/
noncomputable def ofZeroDifferentialsMap {X Y : κ → C} (f : ∀ pq, X pq ⟶ Y pq) :
    ofZeroDifferentials c r₀ X ⟶ ofZeroDifferentials c r₀ Y where
  hom r _ := HomologicalComplex.gradedMap (c r) f
  comm r _ pq hrr' _ := by
    subst hrr'
    have h := HomologicalComplex.XIsoHomologyOfDEqZero_hom_naturality
      (HomologicalComplex.gradedMap (c r) f) pq rfl rfl rfl rfl
    rw [HomologicalComplex.gradedMap_f, ← Iso.inv_comp_eq, ← Category.assoc,
      ← Iso.eq_comp_inv] at h
    rw [ofZeroDifferentials_iso, ofZeroDifferentials_iso, Iso.symm_hom, Iso.symm_hom,
      HomologicalComplex.gradedMap_f]
    -- the page `r` of `ofZeroDifferentials c r₀ X` is `HomologicalComplex.graded (c r) X`
    exact h.symm

@[simp]
lemma ofZeroDifferentialsMap_hom {X Y : κ → C} (f : ∀ pq, X pq ⟶ Y pq) (r : ℤ) (hr : r₀ ≤ r) :
    (ofZeroDifferentialsMap c r₀ f).hom r hr = HomologicalComplex.gradedMap (c r) f := (rfl)

/-- `ofZeroDifferentialsMap` sends identity morphisms to the identity. -/
@[simp]
lemma ofZeroDifferentialsMap_id (X : κ → C) :
    ofZeroDifferentialsMap c r₀ (fun pq ↦ 𝟙 (X pq)) = 𝟙 (ofZeroDifferentials c r₀ X) := by
  ext r hr : 1
  rw [ofZeroDifferentialsMap_hom, HomologicalComplex.gradedMap_id, id_hom]
  -- the page `r` of `ofZeroDifferentials c r₀ X` is `HomologicalComplex.graded (c r) X`
  rfl

/-- `ofZeroDifferentialsMap` commutes with composition of families of morphisms. -/
@[reassoc (attr := simp)]
lemma ofZeroDifferentialsMap_comp {X Y Z : κ → C} (f : ∀ pq, X pq ⟶ Y pq)
    (g : ∀ pq, Y pq ⟶ Z pq) :
    ofZeroDifferentialsMap c r₀ f ≫ ofZeroDifferentialsMap c r₀ g =
      ofZeroDifferentialsMap c r₀ fun pq ↦ f pq ≫ g pq := by
  ext r hr : 1
  rw [comp_hom, ofZeroDifferentialsMap_hom, ofZeroDifferentialsMap_hom,
    ofZeroDifferentialsMap_hom]
  exact HomologicalComplex.gradedMap_comp (c r) f g

/-- A spectral sequence with zero differentials stabilises at every position from its first
page. -/
lemma stabilisesAt_ofZeroDifferentials (X : κ → C) (pq : κ) :
    (ofZeroDifferentials c r₀ X).StabilisesAt pq r₀ le_rfl :=
  ((ofZeroDifferentials c r₀ X).stabilisesAt_iff_forall_d_eq_zero pq r₀ le_rfl).mpr
    fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- A spectral sequence with zero differentials has a limit page at every position. -/
instance hasLimitPageAt_ofZeroDifferentials (X : κ → C) (pq : κ) :
    (ofZeroDifferentials c r₀ X).HasLimitPageAt pq :=
  hasLimitPageAt_of_stabilisesAt _ pq le_rfl (stabilisesAt_ofZeroDifferentials X pq)

/-- The limit page of a spectral sequence with zero differentials is its object. -/
noncomputable def limitPageIsoOfZeroDifferentials (X : κ → C) (pq : κ) :
    (ofZeroDifferentials c r₀ X).limitPage pq ≅ X pq :=
  (ofZeroDifferentials c r₀ X).limitPageIsoPageX pq r₀ le_rfl
    (stabilisesAt_ofZeroDifferentials X pq)

/-- Through `limitPageIsoOfZeroDifferentials`, the map induced on limit pages by a family of
morphisms is that family. -/
@[simp]
lemma limitPageMap_ofZeroDifferentialsMap {X Y : κ → C} (f : ∀ pq, X pq ⟶ Y pq) (pq : κ) :
    (ofZeroDifferentialsMap c r₀ f).limitPageMap pq =
      (limitPageIsoOfZeroDifferentials X pq).hom ≫ f pq ≫
        (limitPageIsoOfZeroDifferentials Y pq).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, limitPageIsoOfZeroDifferentials,
    limitPageIsoOfZeroDifferentials, ← HomologicalComplex.gradedMap_f (c r₀) f pq,
    ← ofZeroDifferentialsMap_hom (c := c) f r₀ le_rfl]
  exact (ofZeroDifferentialsMap c r₀ f).limitPageMap_comp_limitPageIsoPageX_hom pq r₀ le_rfl
    (stabilisesAt_ofZeroDifferentials X pq) (stabilisesAt_ofZeroDifferentials Y pq)

end CategoryTheory.SpectralSequence
