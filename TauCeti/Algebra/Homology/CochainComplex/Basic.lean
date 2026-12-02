/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Basic lemmas on cochain complexes

Equality lemmas and degreewise-isomorphism constructors for cochain complexes constructed via
`CochainComplex.of` and `CochainComplex.ofHom`.

## Main results

* `CochainComplex.of_eq`: two cochain complexes built with `CochainComplex.of` over the same
  index type are equal when their degreewise objects are equal and their consecutive differentials
  are heterogeneously equal.
* `CochainComplex.ofHomOfIso`: construct a cochain-complex morphism `K ⟶ L` from degreewise
  isomorphisms intertwining the differentials with `dK` and `dL` and degreewise morphisms
  commuting with `dK` and `dL`, with component formula `CochainComplex.ofHomOfIso_f`.
-/

public section

namespace CochainComplex

open CategoryTheory

/-- Two cochain complexes constructed with `CochainComplex.of` are equal when their degreewise
objects are equal and their consecutive differentials are heterogeneously equal. -/
theorem of_eq {V : Type*} [Category* V] [Limits.HasZeroMorphisms V]
    {α : Type*} [AddRightCancelSemigroup α] [One α] [DecidableEq α]
    {F₁ F₂ : α → V} (hF : ∀ n, F₁ n = F₂ n)
    {d₁ : ∀ n, F₁ n ⟶ F₁ (n + 1)} {d₂ : ∀ n, F₂ n ⟶ F₂ (n + 1)}
    (hd : ∀ n, d₁ n ≍ d₂ n)
    {hc₁ : ∀ n, d₁ n ≫ d₁ (n + 1) = 0} {hc₂ : ∀ n, d₂ n ≫ d₂ (n + 1) = 0} :
    CochainComplex.of F₁ d₁ hc₁ = CochainComplex.of F₂ d₂ hc₂ := by
  refine HomologicalComplex.ext (funext hF) ?_
  rintro i _ rfl
  simp only [CochainComplex.of_d, comp_eqToHom_iff, Category.assoc]
  exact (conj_eqToHom_iff_heq' _ _ _ _).2 (hd i)

/-- Construct a morphism `K ⟶ L` of `α`-indexed cochain complexes from degreewise isomorphisms
`eK : ∀ n, K.X n ≅ XK n` and `eL : ∀ n, L.X n ≅ XL n` intertwining the differentials of `K` and
`L` with `dK` and `dL`, together with degreewise morphisms `f n : XK n ⟶ XL n` commuting with `dK`
and `dL`. -/
def ofHomOfIso {V : Type*} [Category* V] [Limits.HasZeroMorphisms V]
    {α : Type*} [AddRightCancelSemigroup α] [One α]
    {K L : CochainComplex V α} {XK XL : α → V}
    (eK : ∀ n, K.X n ≅ XK n) (eL : ∀ n, L.X n ≅ XL n)
    (dK : ∀ n, XK n ⟶ XK (n + 1)) (dL : ∀ n, XL n ⟶ XL (n + 1))
    (hdK : ∀ n, K.d n (n + 1) ≫ (eK (n + 1)).hom = (eK n).hom ≫ dK n)
    (hdL : ∀ n, L.d n (n + 1) ≫ (eL (n + 1)).hom = (eL n).hom ≫ dL n)
    (f : ∀ n, XK n ⟶ XL n)
    (hcomm : ∀ n, f n ≫ dL n = dK n ≫ f (n + 1)) :
    K ⟶ L :=
  CochainComplex.ofHom (fun n ↦ (eK n).hom ≫ f n ≫ (eL n).inv) fun n ↦ by
    rw [(Iso.eq_comp_inv _).mpr (hdL n)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hcomm n), reassoc_of% (hdK n)]

/-- In degree `n`, `CochainComplex.ofHomOfIso` is `(eK n).hom ≫ f n ≫ (eL n).inv`. -/
@[reassoc, simp]
theorem ofHomOfIso_f {V : Type*} [Category* V] [Limits.HasZeroMorphisms V]
    {α : Type*} [AddRightCancelSemigroup α] [One α]
    {K L : CochainComplex V α} {XK XL : α → V}
    (eK : ∀ n, K.X n ≅ XK n) (eL : ∀ n, L.X n ≅ XL n)
    (dK : ∀ n, XK n ⟶ XK (n + 1)) (dL : ∀ n, XL n ⟶ XL (n + 1))
    (hdK : ∀ n, K.d n (n + 1) ≫ (eK (n + 1)).hom = (eK n).hom ≫ dK n)
    (hdL : ∀ n, L.d n (n + 1) ≫ (eL (n + 1)).hom = (eL n).hom ≫ dL n)
    (f : ∀ n, XK n ⟶ XL n)
    (hcomm : ∀ n, f n ≫ dL n = dK n ≫ f (n + 1)) (n : α) :
    (ofHomOfIso eK eL dK dL hdK hdL f hcomm).f n = (eK n).hom ≫ f n ≫ (eL n).inv :=
  (rfl)

end CochainComplex
