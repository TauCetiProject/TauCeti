/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Boundary
public import TauCeti.Algebra.Homology.Embedding.Restriction.Homology

/-!
# Restriction along surjective embeddings of complex shapes

An embedding of complex shapes `e : c.Embedding c'` which reflects the relations
(`ComplexShape.Embedding.IsRelIff`) and whose index map `e.f` is surjective identifies the two
shapes: it carries previous and next indices of `c` to those of `c'`
(`ComplexShape.Embedding.prev_f_of_surjective`, `ComplexShape.Embedding.next_f_of_surjective`).
So the restriction of a complex along `e` has, at every index `j`, the homology of the complex at
`e.f j` (`HomologicalComplex.restrictionHomologyIsoOfSurjective`), naturally in the complex
(`HomologicalComplex.homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom`) and
sending the class of a cycle to the class of the same cycle
(`HomologicalComplex.liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom`). This
is Mathlib's `HomologicalComplex.restrictionHomologyIso`, whose compatibility hypotheses on
previous and next indices then hold at every index. It is the map in homology of the
identification of the short complexes of the restriction at `j` and of the complex at `e.f j`
(`HomologicalComplex.restrictionScIsoOfSurjective`,
`HomologicalComplex.homologyMap_restrictionScIsoOfSurjective_hom`). Such embeddings are given by
bijections of indices compatible with the relations (`ComplexShape.Embedding.mk'`); they are used
to read a complex, or the pages of a spectral sequence, in other coordinates.

## Main definitions

* `HomologicalComplex.restrictionScIsoOfSurjective`: the short complexes of a restriction along a
  surjective embedding of complex shapes.
* `HomologicalComplex.restrictionHomologyIsoOfSurjective`: the homology of a restriction along a
  surjective embedding of complex shapes.
-/

public section

open CategoryTheory Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  [e.IsRelIff]

/-- An embedding of complex shapes which is surjective and reflects the relations carries previous
indices to previous indices. -/
lemma prev_f_of_surjective (he : Function.Surjective e.f) (j : ι) :
    c'.prev (e.f j) = e.f (c.prev j) :=
  have : e.IsTruncLE := { mem_prev := fun {i' _} _ ↦ he i' }
  e.prev_f rfl

/-- An embedding of complex shapes which is surjective and reflects the relations carries next
indices to next indices. -/
lemma next_f_of_surjective (he : Function.Surjective e.f) (j : ι) :
    c'.next (e.f j) = e.f (c.next j) :=
  have : e.IsTruncGE := { mem_next := fun {_ k'} _ ↦ he k' }
  e.next_f rfl

end ComplexShape.Embedding

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff] (he : Function.Surjective e.f)

/-- The homology of the restriction of a complex along a surjective embedding of complex shapes
which reflects the relations is the homology of the complex at the corresponding index `j'`, the
image of `j`. -/
noncomputable def restrictionHomologyIsoOfSurjective (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    (K.restriction e).homology j ≅ K.homology j' :=
  K.restrictionHomologyIso e _ j _ rfl rfl rfl hj rfl
    (by rw [← hj, e.prev_f_of_surjective he j]) (by rw [← hj, e.next_f_of_surjective he j])

/-- The comparison `restrictionHomologyIsoOfSurjective` is natural in the complex. -/
@[reassoc (attr := simp)]
lemma homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) (j : ι) (j' : ι') (hj : e.f j = j')
    [K.HasHomology j'] [L.HasHomology j'] [(K.restriction e).HasHomology j]
    [(L.restriction e).HasHomology j] :
    homologyMap (restrictionMap φ e) j ≫ (L.restrictionHomologyIsoOfSurjective e he j j' hj).hom =
      (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom ≫ homologyMap φ j' :=
  restrictionHomologyIso_hom_naturality φ e ..

/-- The comparison `restrictionHomologyIsoOfSurjective` on cycles: the class of a cycle `x` of the
restriction at `j` is sent to the class of the same cycle of the complex at `j' = e.f j`. -/
@[reassoc]
lemma liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom (K : HomologicalComplex C c')
    (j : ι) (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j]
    {A : C} (x : A ⟶ (K.restriction e).X j) (k : ι) (hk : c.next j = k)
    (hx : x ≫ (K.restriction e).d j k = 0) :
    (K.restriction e).liftCycles x k hk hx ≫ (K.restriction e).homologyπ j ≫
        (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom =
      K.liftCycles (x ≫ (K.restrictionXIso e hj).hom) (e.f k)
          (by rw [← hj, ← hk, e.next_f_of_surjective he j])
          (by rw [← cancel_mono (K.restrictionXIso e (rfl : e.f k = e.f k)).inv, zero_comp,
            Category.assoc, Category.assoc, ← K.restriction_d_eq e hj rfl, hx]) ≫
        K.homologyπ j' := by
  rw [restrictionHomologyIsoOfSurjective, homologyπ_restrictionHomologyIso_hom,
    ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.iCycles j')]
  simp

/-- The short complex of the restriction of `K` at `j` is the short complex of `K` at `j' = e.f j`,
through the identifications `HomologicalComplex.restrictionXIso` of the three objects: Mathlib's
`HomologicalComplex.restriction.sc'Iso` at the previous and next indices, which `e` preserves. -/
noncomputable def restrictionScIsoOfSurjective (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') : (K.restriction e).sc j ≅ K.sc j' :=
  (K.restriction e).isoSc' _ j _ rfl rfl ≪≫
    restriction.sc'Iso K e _ j _ rfl hj rfl (by rw [← hj, e.prev_f_of_surjective he j])
      (by rw [← hj, e.next_f_of_surjective he j]) ≪≫
    (K.isoSc' _ j' _ (by rw [← hj, e.prev_f_of_surjective he j])
      (by rw [← hj, e.next_f_of_surjective he j])).symm

/-- On the middle objects, `restrictionScIsoOfSurjective` is `restrictionXIso`. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₂ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₂ = (K.restrictionXIso e hj).hom := by
  simp [restrictionScIsoOfSurjective]

/-- On the middle objects, the inverse of `restrictionScIsoOfSurjective` is the inverse of
`restrictionXIso`. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₂ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₂ = (K.restrictionXIso e hj).inv := by
  simp [restrictionScIsoOfSurjective]

/-- On the left objects, `restrictionScIsoOfSurjective` is `restrictionXIso` at the previous
indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₁ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₁ =
      (K.restrictionXIso e (by rw [← hj, e.prev_f_of_surjective he j])).hom := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the left objects, the inverse of `restrictionScIsoOfSurjective` is the inverse of
`restrictionXIso` at the previous indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₁ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₁ =
      (K.restrictionXIso e (by rw [← hj, e.prev_f_of_surjective he j])).inv := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the right objects, `restrictionScIsoOfSurjective` is `restrictionXIso` at the next
indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₃ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₃ =
      (K.restrictionXIso e (by rw [← hj, e.next_f_of_surjective he j])).hom := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the right objects, the inverse of `restrictionScIsoOfSurjective` is the inverse of
`restrictionXIso` at the next indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₃ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₃ =
      (K.restrictionXIso e (by rw [← hj, e.next_f_of_surjective he j])).inv := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- The map in homology of `restrictionScIsoOfSurjective` is the comparison
`restrictionHomologyIsoOfSurjective`. -/
@[simp]
lemma homologyMap_restrictionScIsoOfSurjective_hom (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    ShortComplex.homologyMap (K.restrictionScIsoOfSurjective e he j j' hj).hom =
      (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom := by
  rw [← cancel_epi ((K.restriction e).homologyπ j), restrictionHomologyIsoOfSurjective,
    homologyπ_restrictionHomologyIso_hom]
  refine (ShortComplex.homologyπ_naturality _).trans (congrArg (· ≫ _) ?_)
  rw [← cancel_mono (K.iCycles j')]
  refine (ShortComplex.cyclesMap_i _).trans ?_
  -- `HomologicalComplex.iCycles` is defined as the `iCycles` of the short complex `sc`.
  rw [restrictionScIsoOfSurjective_hom_τ₂, restrictionCyclesIso_hom_iCycles,
    Iso.cancel_iso_hom_right, HomologicalComplex.iCycles]

end HomologicalComplex
