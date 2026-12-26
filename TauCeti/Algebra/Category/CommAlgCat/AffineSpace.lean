/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSpace
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.CategoryTheory.Subfunctor.Basic
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# Unimodular subfunctor and coordinate appending on affine space

Let `k` be a commutative ring. Transporting `TauCeti.FunctorOfPoints.affineSpaceFunctor` along
`CategoryTheory.opOp (CommAlgCat k)` gives affine space `𝔸^ι` as a covariant functor on
`CommAlgCat k`. This file defines its punctured (unimodular) open subfunctor `𝔸^ι \ {0}`,
coordinate appending `𝔸^d × 𝔸^1 ⟶ 𝔸^(d + 1)`, and its compatibility with unimodular loci. These
provide the functorial building blocks for Grothendieck-symbol and point-class constructions.

## Main definitions

* `TauCeti.CommAlgCat.unimodular`: the subfunctor of `opOp (CommAlgCat k) ⋙ affineSpaceFunctor k ι`
  consisting of tuples whose entries generate the unit ideal.
* `TauCeti.CommAlgCat.affineSpaceSnoc`: the natural transformation `𝔸^d × 𝔸^1 ⟶ 𝔸^(d + 1)`
  appending a last coordinate.
* `RingHom.affineSpaceRestrictScalarsIso`: for `f : E →+* k`, affine space over `E` restricted to
  `k`-algebras is affine space over `k`.

## Main results

* `TauCeti.CommAlgCat.mem_unimodular_iff`,
  `TauCeti.CommAlgCat.unimodular_obj_eq_openSubfunctor_preimage`,
  `TauCeti.CommAlgCat.affineSpaceSnoc_app_apply`:
  membership, open-subfunctor identification, and evaluation lemmas for `unimodular` and
  `affineSpaceSnoc`.
* `TauCeti.CommAlgCat.isUnit_of_mem_unimodular_one`: the coordinate of a point of `𝔸¹ ∖ 0` is a
  unit.
* `TauCeti.CommAlgCat.unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc`:
  if either `v ∈ 𝔸^d` or `x ∈ 𝔸^1` is unimodular, then `(v, x) ∈ 𝔸^(d + 1)` is unimodular.
* `RingHom.unimodular_whiskerLeft_restrictScalars`: the unimodular locus over `E`, restricted to
  `k`-algebras, is the unimodular locus over `k`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/General/Geometry/EtaleCharts.lean` (`New.Variety.unimodular`) and
  `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` (`New.Variety.affineSpace.snoc`,
  `New.Variety.unimodularSup_le_preimage_snoc`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary commutative base
  rings, index types, and universes.
-/

public section

open CategoryTheory CartesianMonoidalCategory TauCeti.FunctorOfPoints
open scoped MonoidalCategory

universe u u' v w

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- On objects, `opOp (CommAlgCat k) ⋙ affineSpaceFunctor k ι` evaluates to `ι → A`.
Not `@[simp]`: `simp` already unfolds the composite through `Functor.comp_obj` and `opOp_obj`. -/
lemma opOp_comp_affineSpaceFunctor_obj (ι : Type v) (A : CommAlgCat.{w} k) :
    (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, v, w} k ι).obj A = (ι → A) :=
  rfl

/-- On morphisms, `opOp (CommAlgCat k) ⋙ affineSpaceFunctor k ι` acts by postcomposition with
`φ.hom`. Not `@[simp]`: `simp` already unfolds the composite through `Functor.comp_map` and
`opOp_map`. -/
lemma opOp_comp_affineSpaceFunctor_map_apply {ι : Type v} {A B : CommAlgCat.{w} k}
    (φ : A ⟶ B) (g : ι → A) :
    (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, v, w} k ι).map φ g = φ.hom ∘ g :=
  rfl

/-- The unimodular subfunctor of affine space: tuples whose entries generate the unit ideal. -/
def unimodular (ι : Type v) :
    Subfunctor (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, v, w} k ι) where
  obj A := {v : ι → A | Ideal.span (Set.range v) = ⊤}
  map f _ hv := Ideal.span_range_comp_eq_top f.hom.toRingHom hv

/-- Membership in the unimodular subfunctor of affine space. -/
@[simp]
lemma mem_unimodular_iff {ι : Type v} {A : CommAlgCat.{w} k} {v : ι → A} :
    v ∈ (unimodular.{u, v, w} k ι).obj A ↔ Ideal.span (Set.range v) = ⊤ := by
  rfl

/-- The coordinate of a point of `𝔸¹ ∖ 0` is a unit. -/
theorem isUnit_of_mem_unimodular_one {A : CommAlgCat.{w} k} {v : Fin 1 → A}
    (hv : v ∈ (unimodular.{u, 0, w} k (Fin 1)).obj A) : IsUnit (v 0) := by
  rw [mem_unimodular_iff] at hv
  simpa [Set.range_unique, Ideal.span_singleton_eq_top] using hv

/-- Functorial action of `unimodular.toFunctor` evaluates coordinatewise via `f.hom`. -/
@[simp]
theorem unimodular_toFunctor_map_apply {ι : Type v} {A B : CommAlgCat.{w} k} (f : A ⟶ B)
    (v : (unimodular.{u, v, w} k ι).toFunctor.obj A) (i : ι) :
    (((unimodular.{u, v, w} k ι).toFunctor.map f v).val : ι → B) i =
      f.hom ((v.val : ι → A) i) :=
  rfl

/-- In a single universe `u`, the `A`-points of `unimodular` agree with the open subfunctor
`D((Xᵢ))` of `Spec k[Xᵢ]` pulled back along `affineSpaceFunctorIsoYoneda`. -/
theorem unimodular_obj_eq_openSubfunctor_preimage (ι : Type u) (A : CommAlgCat.{u} k) :
    (unimodular.{u, u, u} k ι).obj A =
      ((openSubfunctor (CommAlgCat.of k (MvPolynomial ι k))
          (Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)))).preimage
        (affineSpaceFunctorIsoYoneda k ι).hom).obj (Opposite.op (Opposite.op A)) := by
  ext v
  simp only [Subfunctor.preimage_obj, Set.mem_preimage, affineSpaceFunctorIsoYoneda_hom_app_apply]
  rw [mem_openSubfunctor_iff, Ideal.map_span, ← Set.range_comp]
  have hcomp : (CommAlgCat.ofHom (MvPolynomial.aeval (R := k) v)).hom ∘ MvPolynomial.X = v :=
    funext (MvPolynomial.aeval_X v)
  rw [RingHom.coe_coe, hcomp]
  exact mem_unimodular_iff k

/-- The natural transformation `𝔸^d × 𝔸^1 ⟶ 𝔸^(d + 1)` appending a last coordinate. -/
def affineSpaceSnoc (d : ℕ) :
    (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin d)) ⊗
      (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin 1)) ⟶
      opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin (d + 1)) where
  app _ := TypeCat.ofHom fun p ↦ Fin.snoc p.fst (p.snd 0)
  naturality _ _ f := by
    ext ⟨v, x⟩
    -- `⊗` on `CommAlgCat k ⥤ Type _` is pointwise `Prod`, with `⊗ₘ` acting componentwise.
    exact (Fin.comp_snoc f.hom v (x 0)).symm

/-- Action of `affineSpaceSnoc` on a pair of tuples. Not `@[simp]`: `simp` normalizes the
domain and codomain types first. -/
lemma affineSpaceSnoc_app_apply (d : ℕ) (A : CommAlgCat.{w} k)
    (p : (Fin d → A) × (Fin 1 → A)) :
    (affineSpaceSnoc.{u, w} k d).app A p = Fin.snoc p.fst (p.snd 0) := by
  rfl

/-- If either `v ∈ 𝔸^d` or `x ∈ 𝔸^1` is unimodular, then `(v, x) ∈ 𝔸^(d + 1)` is unimodular. -/
lemma unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc (d : ℕ) :
    (unimodular.{u, 0, w} k (Fin d)).preimage
        (CartesianMonoidalCategory.fst
          (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin d))
          (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin 1))) ⊔
      (unimodular.{u, 0, w} k (Fin 1)).preimage
        (CartesianMonoidalCategory.snd
          (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin d))
          (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin 1))) ≤
      (unimodular.{u, 0, w} k (Fin (d + 1))).preimage (affineSpaceSnoc k d) := by
  -- `⊗` on `CommAlgCat k ⥤ Type _` is pointwise `Prod`, with `fst`/`snd` acting as
  -- `Prod.fst`/`Prod.snd`.
  have hsnoc {A : Type w} [CommRing A] (v : Fin d → A) (a : A)
      (h : Ideal.span (Set.range v) = ⊤ ∨ Ideal.span {a} = ⊤) :
      Ideal.span (Set.range (Fin.snoc v a)) = ⊤ := by
    rcases h with hv | ha <;> simp [Fin.range_snoc, Ideal.span_insert, *]
  rintro A ⟨v, x⟩ h
  -- Retype `v` and `x` as functions via `opOp_comp_affineSpaceFunctor_obj` for `Fin.snoc` and
  -- `mem_unimodular_iff`.
  simp only [opOp_comp_affineSpaceFunctor_obj] at v x
  simp only [Subfunctor.preimage_obj, Set.mem_preimage]
  refine (mem_unimodular_iff k (v := Fin.snoc v (x 0))).mpr (hsnoc v (x 0) (h.imp ?_ ?_))
  · intro hv
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, Functor.Monoidal.fst_app] at hv
    exact (mem_unimodular_iff k (v := v)).mp hv
  · intro hx
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, Functor.Monoidal.snd_app] at hx
    simpa only [Set.range_unique, Fin.default_eq_zero] using (mem_unimodular_iff k (v := x)).mp hx

end TauCeti.CommAlgCat

open TauCeti.CommAlgCat

namespace RingHom

variable {E : Type u} {k : Type u'} [CommRing E] [CommRing k] (f : E →+* k) (ι : Type v)

/-- Affine space `𝔸^ι` over `E`, restricted to `k`-algebras along `f : E →+* k`, is affine space
`𝔸^ι` over `k`: both send a `k`-algebra `A` to `ι → A`. -/
noncomputable def affineSpaceRestrictScalarsIso :
    CommAlgCat.restrictScalars f ⋙
        (opOp (CommAlgCat.{w} E) ⋙ affineSpaceFunctor.{u, v, w} E ι) ≅
      opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u', v, w} k ι :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

/-- `f.affineSpaceRestrictScalarsIso ι` is the identity on points. Not `@[simp]`: `simp`
normalizes the domain and codomain types first. -/
lemma affineSpaceRestrictScalarsIso_hom_app_apply (A : CommAlgCat.{w} k)
    (x : (CommAlgCat.restrictScalars f ⋙
      (opOp (CommAlgCat.{w} E) ⋙ affineSpaceFunctor.{u, v, w} E ι)).obj A) :
    (f.affineSpaceRestrictScalarsIso ι).hom.app A x = x :=
  (rfl)

/-- The inverse of `f.affineSpaceRestrictScalarsIso ι` is the identity on points. Not `@[simp]`,
as for `affineSpaceRestrictScalarsIso_hom_app_apply`. -/
lemma affineSpaceRestrictScalarsIso_inv_app_apply (A : CommAlgCat.{w} k)
    (x : (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u', v, w} k ι).obj A) :
    (f.affineSpaceRestrictScalarsIso ι).inv.app A x = x :=
  (rfl)

/-- A tuple is unimodular over `E` exactly when it is unimodular over `k`: the unimodular locus
over `E`, restricted to `k`-algebras, is the unimodular locus over `k`. -/
lemma unimodular_whiskerLeft_restrictScalars :
    (unimodular.{u, v, w} E ι).whiskerLeft (CommAlgCat.restrictScalars f) =
      (unimodular.{u', v, w} k ι).preimage (f.affineSpaceRestrictScalarsIso ι).hom := by
  ext A x
  rw [Subfunctor.mem_whiskerLeft_obj_iff, Subfunctor.preimage_obj, Set.mem_preimage,
    affineSpaceRestrictScalarsIso_hom_app_apply]
  -- Both sides say that the entries of `x : ι → A` generate the unit ideal of `A`.
  exact (mem_unimodular_iff E).trans (mem_unimodular_iff k).symm

end RingHom
