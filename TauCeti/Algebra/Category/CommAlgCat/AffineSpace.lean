/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# Affine space and its unimodular subfunctor on commutative algebras

Let `k` be a commutative ring. This file models affine space `𝔸^ι` and its punctured (unimodular)
open subfunctor `𝔸^ι \ {0}` as functors on `CommAlgCat k`, together with coordinate appending
`𝔸^d × 𝔸^1 ⟶ 𝔸^(d + 1)` and its compatibility with unimodular loci. These provide the basic
functorial building blocks for Grothendieck-symbol and point-class constructions.

## Main definitions

* `TauCeti.CommAlgCat.affineSpace`: the functor `A ↦ (ι → A)` representing affine space `𝔸^ι` on
  `CommAlgCat k`.
* `TauCeti.CommAlgCat.unimodular`: the subfunctor of `affineSpace k ι` consisting of tuples whose
  entries generate the unit ideal.
* `TauCeti.CommAlgCat.affineSpace.snoc`: the natural transformation `𝔸^d × 𝔸^1 ⟶ 𝔸^(d + 1)`
  appending a last coordinate.

## Main results

* `TauCeti.CommAlgCat.affineSpace_obj`, `TauCeti.CommAlgCat.affineSpace_map_apply`,
  `TauCeti.CommAlgCat.mem_unimodular_iff`, `TauCeti.CommAlgCat.affineSpace.snoc_app_apply`:
  evaluation and membership lemmas for affine space, its unimodular subfunctor, and `snoc`.
* `TauCeti.CommAlgCat.unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc`:
  if either `v ∈ 𝔸^d` or `x ∈ 𝔸^1` is unimodular, then `(v, x) ∈ 𝔸^(d + 1)` is unimodular.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/General/Geometry/EtaleCharts.lean` (`New.Variety.affineSpace`,
  `New.Variety.unimodular`) and `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`
  (`New.Variety.affineSpace.snoc`, `New.Variety.unimodularSup_le_preimage_snoc`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary commutative base
  rings, index types, and universes.
-/

public section

open CategoryTheory CartesianMonoidalCategory
open scoped MonoidalCategory

universe u v w

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- Affine space indexed by `ι`: the functor `A ↦ (ι → A)` on commutative `k`-algebras. -/
@[expose]
def affineSpace (ι : Type v) : CommAlgCat.{w} k ⥤ Type (max v w) where
  obj A := ι → A
  map f := TypeCat.ofHom fun v ↦ f.hom ∘ v

/-- Evaluation of `affineSpace` on an object. -/
@[simp]
lemma affineSpace_obj (ι : Type v) (A : CommAlgCat.{w} k) :
    (affineSpace.{u, v, w} k ι).obj A = (ι → A) :=
  rfl

/-- Evaluation of `affineSpace` on a morphism. -/
@[simp]
lemma affineSpace_map_apply {ι : Type v} {A B : CommAlgCat.{w} k} (f : A ⟶ B) (v : ι → A) :
    (affineSpace.{u, v, w} k ι).map f v = f.hom ∘ v :=
  rfl

/-- The unimodular subfunctor of affine space: tuples whose entries generate the unit ideal. -/
def unimodular (ι : Type v) : Subfunctor (affineSpace.{u, v, w} k ι) where
  obj A := {v : ι → A | Ideal.span (Set.range v) = ⊤}
  map f _ hv := Ideal.span_range_comp_eq_top f.hom.toRingHom hv

/-- Membership in the unimodular subfunctor of affine space. -/
@[simp]
lemma mem_unimodular_iff {ι : Type v} {A : CommAlgCat.{w} k} {v : ι → A} :
    v ∈ (unimodular.{u, v, w} k ι).obj A ↔ Ideal.span (Set.range v) = ⊤ := by
  rfl

/-- The natural transformation `𝔸^d × 𝔸^1 ⟶ 𝔸^(d + 1)` appending a last coordinate. -/
def affineSpace.snoc (d : ℕ) :
    affineSpace.{u, 0, w} k (Fin d) ⊗ affineSpace.{u, 0, w} k (Fin 1) ⟶
      affineSpace.{u, 0, w} k (Fin (d + 1)) where
  app _ := TypeCat.ofHom fun p ↦ Fin.snoc p.fst (p.snd 0)
  naturality _ _ f := by
    ext ⟨v, x⟩
    -- `⊗` on `CommAlgCat k ⥤ Type _` is pointwise `Prod`, with `⊗ₘ` acting componentwise.
    exact (Fin.comp_snoc f.hom v (x 0)).symm

/-- Action of `affineSpace.snoc` on a pair of tuples. -/
@[simp]
lemma affineSpace.snoc_app_apply (d : ℕ) (A : CommAlgCat.{w} k)
    (p : (Fin d → A) × (Fin 1 → A)) :
    (affineSpace.snoc.{u, w} k d).app A p = Fin.snoc p.fst (p.snd 0) := by
  rfl

/-- If either `v ∈ 𝔸^d` or `x ∈ 𝔸^1` is unimodular, then `(v, x) ∈ 𝔸^(d + 1)` is unimodular. -/
lemma unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc (d : ℕ) :
    (unimodular.{u, 0, w} k (Fin d)).preimage
        (CartesianMonoidalCategory.fst (affineSpace k (Fin d)) (affineSpace k (Fin 1))) ⊔
      (unimodular.{u, 0, w} k (Fin 1)).preimage
        (CartesianMonoidalCategory.snd (affineSpace k (Fin d)) (affineSpace k (Fin 1))) ≤
      (unimodular.{u, 0, w} k (Fin (d + 1))).preimage (affineSpace.snoc k d) := by
  -- `⊗` on `CommAlgCat k ⥤ Type _` is pointwise `Prod`, with `fst`/`snd` acting as
  -- `Prod.fst`/`Prod.snd`.
  have hsnoc {A : Type w} [CommRing A] (v : Fin d → A) (a : A)
      (h : Ideal.span (Set.range v) = ⊤ ∨ Ideal.span {a} = ⊤) :
      Ideal.span (Set.range (Fin.snoc v a)) = ⊤ :=
    h.elim
      (eq_top_mono <| Ideal.span_mono <| by simp [Fin.range_snoc, Set.subset_insert])
      (eq_top_mono <| Ideal.span_mono <| by simp [Fin.range_snoc])
  rintro A ⟨v, x⟩ h
  dsimp only [affineSpace_obj] at v x
  simp only [Subfunctor.preimage_obj, Set.mem_preimage]
  refine (mem_unimodular_iff k (v := Fin.snoc v (x 0))).mpr (hsnoc v (x 0) (h.imp ?_ ?_))
  · intro hv
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, Functor.Monoidal.fst_app] at hv
    exact (mem_unimodular_iff k (v := v)).mp hv
  · intro hx
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, Functor.Monoidal.snd_app] at hx
    simpa only [Set.range_unique, Fin.default_eq_zero] using (mem_unimodular_iff k (v := x)).mp hx

end TauCeti.CommAlgCat
