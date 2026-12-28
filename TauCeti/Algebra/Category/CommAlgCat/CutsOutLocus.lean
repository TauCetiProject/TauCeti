/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Category.CommAlgCat.AffineSpace
import TauCeti.Algebra.Category.CommAlgCat.Quotient

/-!
# Equations cutting out loci of functors on commutative algebras

Let `k` be a commutative ring and `X : CommAlgCat k ⥤ Type _` a functor on commutative
`k`-algebras. Given a property `P` of points of `X`, the subfunctor `X.fieldLocus P` collects the
points whose specializations to every field satisfy `P`, and `X.CutsOutLocus P x f` expresses that
a family of equations `f : ι → R` cuts out `P` at `x ∈ X(R)` (a morphism `α : R ⟶ C` kills every
`f i` if and only if `X.map α x` satisfies `P`).

The main result `CategoryTheory.Functor.CutsOutLocus.preimage_fieldLocus_not` shows that equations
cutting out `P` at `x` identify the fieldwise complement of `P` with the unimodular locus of the
equation tuple `f` in affine space, compatibly with base change
(`CategoryTheory.Functor.CutsOutLocus.map`). Together with
`TauCeti.Algebra.Category.CommAlgCat.AffineSpace`, this provides the functorial setup for
Grothendieck-symbol and point-class constructions.

## Main definitions

* `CategoryTheory.Functor.fieldLocus`: the subfunctor of `X` of points whose image in `X(K)`
  satisfies `P` for every morphism to a field `K`.
* `CategoryTheory.Functor.CutsOutLocus`: the predicate that a family `f : ι → R` cuts out `P` at
  `x ∈ X(R)`.

## Main results

* `CategoryTheory.Functor.mem_fieldLocus_iff` and `CategoryTheory.Functor.cutsOutLocus_iff`:
  characterizations of `fieldLocus` and `CutsOutLocus`.
* `CategoryTheory.Functor.CutsOutLocus.map`: cutting out a locus is preserved under base change.
* `CategoryTheory.Functor.CutsOutLocus.span_le_ker_iff`: the defining property of `CutsOutLocus`.
* `CategoryTheory.Functor.CutsOutLocus.span_range_eq`: two families cutting out the same locus at
  the same point generate the same ideal.
* `CategoryTheory.Functor.CutsOutLocus.preimage_fieldLocus_not`: the pullback of the fieldwise
  complement of `P` along `x` equals the pullback of `unimodular` along `g`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` (`New.Variety.CutsOutLocus`,
  `New.Variety.CutsOutLocus.preimage_fieldLocus_not`) and
  `src/Lib/General/Geometry/EtaleCharts.lean` (`New.Variety.fieldLocus`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary commutative base
  rings, index types, and universes.
-/

public section

open CategoryTheory TauCeti.CommAlgCat TauCeti.FunctorOfPoints

universe u v w w'

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k]

/-- The subfunctor of `X` of points whose image in `X(K)` satisfies `P` for every morphism
`φ : A ⟶ K` to a field `K`. -/
def fieldLocus (X : CommAlgCat.{w} k ⥤ Type w')
    (P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop) : Subfunctor X where
  obj A := {x | ∀ (K : CommAlgCat.{w} k) (φ : A ⟶ K), IsField K → P K (X.map φ x)}
  map f _ hx K φ hK := by
    rw [← Functor.map_comp_apply]
    exact hx K (f ≫ φ) hK

/-- Membership in `fieldLocus`. -/
@[simp]
lemma mem_fieldLocus_iff {X : CommAlgCat.{w} k ⥤ Type w'}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {A : CommAlgCat.{w} k} {x : X.obj A} :
    x ∈ (X.fieldLocus P).obj A ↔
      ∀ (K : CommAlgCat.{w} k) (φ : A ⟶ K), IsField K → P K (X.map φ x) := by
  rfl

/-- A family `f : ι → R` *cuts out* the locus `P` at `x ∈ X(R)` if a `k`-algebra morphism
`α : R ⟶ C` kills every `f i` if and only if `X.map α x` satisfies `P`. -/
def CutsOutLocus (X : CommAlgCat.{w} k ⥤ Type w')
    (P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop) {R : CommAlgCat.{w} k}
    (x : X.obj R) {ι : Type v} (f : ι → R) : Prop :=
  ∀ (C : CommAlgCat.{w} k) (α : R ⟶ C),
    Ideal.span (Set.range f) ≤ RingHom.ker (α.hom : R →+* C) ↔ P C (X.map α x)

/-- Characterization of `CutsOutLocus` in terms of coordinatewise vanishing of the equations. -/
lemma cutsOutLocus_iff {X : CommAlgCat.{w} k ⥤ Type w'}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {R : CommAlgCat.{w} k}
    {x : X.obj R} {ι : Type v} {f : ι → R} :
    X.CutsOutLocus P x f ↔
      ∀ (C : CommAlgCat.{w} k) (α : R ⟶ C),
        (∀ i, α.hom (f i) = 0) ↔ P C (X.map α x) := by
  simp [CutsOutLocus, Ideal.span_le, Set.range_subset_iff]

/-- Cutting out a locus is preserved under base change along any morphism `β : R ⟶ S`. -/
lemma CutsOutLocus.map {X : CommAlgCat.{w} k ⥤ Type w'}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {R S : CommAlgCat.{w} k}
    {x : X.obj R} {ι : Type v} {f : ι → R} (hf : X.CutsOutLocus P x f) (β : R ⟶ S) :
    X.CutsOutLocus P (X.map β x) (β.hom ∘ f) := by
  rw [cutsOutLocus_iff]
  intro C α
  simpa [CommAlgCat.hom_comp] using cutsOutLocus_iff.mp hf C (β ≫ α)

/-- If `f` cuts out `P` at `x`, the ideal generated by `f` lies in the kernel of `α : R ⟶ C` exactly
when `P` holds at the image of `x`. This is the definition of `CutsOutLocus`; `cutsOutLocus_iff`
states it with the coordinates of `f`. -/
lemma CutsOutLocus.span_le_ker_iff {X : CommAlgCat.{w} k ⥤ Type w'}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {R : CommAlgCat.{w} k} {x : X.obj R}
    {ι : Type v} {f : ι → R} (hf : X.CutsOutLocus P x f) (C : CommAlgCat.{w} k) (α : R ⟶ C) :
    Ideal.span (Set.range f) ≤ RingHom.ker (α.hom : R →+* C) ↔ P C (X.map α x) := by
  simpa [Ideal.span_le, Set.range_subset_iff] using cutsOutLocus_iff.mp hf C α

/-- Two families that cut out the same locus at the same point generate the same ideal. -/
lemma CutsOutLocus.span_range_eq {X : CommAlgCat.{w} k ⥤ Type w'}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {R : CommAlgCat.{w} k} {x : X.obj R}
    {ι : Type v} {ι' : Type*} {f : ι → R} {g : ι' → R} (hf : X.CutsOutLocus P x f)
    (hg : X.CutsOutLocus P x g) : Ideal.span (Set.range f) = Ideal.span (Set.range g) := by
  -- Both ideals are the kernels of their quotient maps, and `CutsOutLocus` tests the inclusion of
  -- the ideal in the kernel of a map by a condition that does not mention the family.
  have hker (I : Ideal R) :
      RingHom.ker ((CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).hom : R →+* R ⧸ I) = I :=
    Ideal.mk_ker
  refine le_antisymm ?_ ?_
  · have h := (hf.span_le_ker_iff _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _))).2
      ((hg.span_le_ker_iff _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _))).1 (hker _).ge)
    rwa [hker] at h
  · have h := (hg.span_le_ker_iff _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _))).2
      ((hf.span_le_ker_iff _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _))).1 (hker _).ge)
    rwa [hker] at h

/-- If `g : ι → R` cuts out `P` at `x ∈ X(R)`, then the preimage along `x` of the field locus where
`P` fails equals the preimage along `g` of the unimodular subfunctor of affine space. -/
lemma CutsOutLocus.preimage_fieldLocus_not {X : CommAlgCat.{w} k ⥤ Type (max v w)}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {R : CommAlgCat.{w} k}
    {x : X.obj R} {ι : Type v} {g : ι → R} (h : X.CutsOutLocus P x g) :
    (X.fieldLocus fun K y ↦ ¬ P K y).preimage (uliftCoyonedaEquiv.symm x) =
      (unimodular.{u, v, w} k ι).preimage (uliftCoyonedaEquiv.symm g) := by
  ext C ⟨φ⟩
  have h_left : ⟨φ⟩ ∈ ((X.fieldLocus fun K y ↦ ¬ P K y).preimage
      (uliftCoyonedaEquiv.symm x)).obj C ↔
      ∀ (K : CommAlgCat.{w} k) (ψ : C ⟶ K), IsField K →
        ¬ Ideal.span (Set.range g) ≤ RingHom.ker ((φ ≫ ψ).hom : R →+* K) := by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, mem_fieldLocus_iff,
      uliftCoyonedaEquiv_symm_apply_app x C, TypeCat.ofHom_apply, ← Functor.map_comp_apply,
      ← h _ _]
  have h_right : ⟨φ⟩ ∈ ((unimodular.{u, v, w} k ι).preimage
      (uliftCoyonedaEquiv.symm g)).obj C ↔
      (Ideal.span (Set.range g)).map (φ.hom : R →+* C) = ⊤ := by
    -- Retype `g` along `opOp_comp_affineSpaceFunctor_obj` so `uliftCoyonedaEquiv_symm_apply_app`
    -- applies directly.
    let g' : (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, v, w} k ι).obj R := g
    rw [Subfunctor.preimage_obj, Set.mem_preimage, uliftCoyonedaEquiv_symm_apply_app g' C]
    simp only [TypeCat.ofHom_apply, Ideal.map_span, RingHom.coe_coe, ← Set.range_comp]
    exact mem_unimodular_iff k (v := φ.hom ∘ g)
  rw [h_left, h_right, Ideal.map_eq_top_iff_forall_isField_not_le_ker]

end CategoryTheory.Functor
