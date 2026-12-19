/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.FieldTheory.Minpoly.Lifts
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Trace.Basic

import TauCeti.FieldTheory.Normal.Closure
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite Galois descent along a directed union of fields

A finite family of polynomials over a directed union of intermediate fields has all its
coefficients in one member. For a finite Galois extension of the union, choose a primitive
element and express every conjugate as a polynomial in that element. At a stage containing the
coefficients of these polynomials and of its minimal polynomial, the descended minimal polynomial
splits in the descended simple field. The same holds at every larger stage.

The descended extension is Galois, has the original relative degree, and is linearly disjoint
from the union over the chosen stage. The canonical multiplication map after base change is
an algebra equivalence, and field trace commutes with the inclusion of that stage.

This is the finite-stage algebraic descent needed before taking trace-ideal estimates along
an infinite cyclotomic tower; see Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*,
§13.1 and Exercise 13.7.2.

## Main results

* `IntermediateField.exists_finset_polynomials_mem_lifts_of_iSup_eq_top`: finite polynomial
  coefficient descent through the directed union.
* `IntermediateField.linearDisjoint_adjoin_simple_of_minpoly_mem_lifts`: linear disjointness when
  the minimal polynomial has coefficients in the smaller field.
* `TauCeti.isGalois_adjoin_simple_of_minpoly_mem_lifts`: Galois descent in a general tower.
* `TauCeti.exists_isGalois_adjoin_simple_of_iSup_eq_top`: finite Galois descent with degree
  preservation at all containing stages.
* `TauCeti.adjoinSimpleBaseChangeEquiv`: the scalar extension isomorphism.
* `TauCeti.trace_adjoin_simple_of_minpoly_mem_lifts`: trace compatibility across the descent.
-/

public section

open Polynomial IntermediateField
open scoped IntermediateField

namespace TauCeti

section Tower

variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [IsGalois F E]

/-- If the minimal polynomial of a primitive element and polynomials expressing its conjugates
lift over the smaller field, its descended simple extension is Galois of the original degree. -/
theorem isGalois_adjoin_simple_of_minpoly_mem_lifts {x : E} (hgen : F⟮x⟯ = ⊤)
    (hLift : minpoly F x ∈ lifts (algebraMap k F)) (f : E → F[X])
    (hf : ∀ r ∈ (minpoly F x).rootSet E, aeval x (f r) = r)
    (hfk : ∀ r ∈ (minpoly F x).rootSet E, f r ∈ lifts (algebraMap k F)) :
    IsGalois k k⟮x⟯ ∧ Module.finrank k k⟮x⟯ = Module.finrank F E := by
  have hxI : IsIntegral k x := (IsGalois.integral F x).of_minpoly_mem_lifts hLift
  have hmp : (minpoly k x).map (algebraMap k F) = minpoly F x :=
    minpoly.map_algebraMap hxI hLift
  have hroot : (minpoly k x).rootSet E = (minpoly F x).rootSet E := by
    rw [← hmp, Polynomial.rootSet_map]
  have hsp : ((minpoly k x).map (algebraMap k E)).Splits := by
    rw [IsScalarTower.algebraMap_eq k F E, ← Polynomial.map_map, hmp]
    exact IsGalois.splits F x
  have hroot_mem (r : E) (hr : r ∈ (minpoly k x).rootSet E) : r ∈ k⟮x⟯ := by
    rw [hroot] at hr
    obtain ⟨g, hg⟩ := (mem_lifts (f r)).mp (hfk r hr)
    rw [← hf r hr, ← hg, aeval_map_algebraMap]
    have hm := Polynomial.aeval_mem_adjoin_singleton (p := g) k x
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxI.isAlgebraic] at hm
    exact hm
  let : (minpoly k x).IsSplittingField k k⟮x⟯ :=
    isSplittingField_minpoly_adjoin_simple_of_splits hxI hsp hroot_mem
  have hsep : (minpoly k x).Separable :=
    (Polynomial.separable_map (algebraMap k F)).mp (by rw [hmp]; exact IsGalois.separable F x)
  refine ⟨IsGalois.of_separable_splitting_field hsep, ?_⟩
  rw [IntermediateField.finrank_adjoin_simple_eq_of_minpoly_mem_lifts hLift, hgen, finrank_top']

end Tower

section Descent

variable {K F E ι : Type*} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
  [Nonempty ι] [FiniteDimensional F E] [IsGalois F E]

/-- A finite Galois extension of a directed union is defined by a primitive element
whose minimal polynomial splits already in the descended simple field. -/
theorem exists_isGalois_adjoin_simple_of_iSup_eq_top
    (S : ι → IntermediateField K F) (hdir : Directed (· ≤ ·) S) (hSup : iSup S = ⊤) :
    ∃ (i : ι) (x : E), F⟮x⟯ = ⊤ ∧ ∀ j : ι, S i ≤ S j →
      minpoly F x ∈ lifts (algebraMap (S j) F) ∧ IsGalois (S j) (S j)⟮x⟯ ∧
      Module.finrank (S j) (S j)⟮x⟯ = Module.finrank F E ∧
      ((S j)⟮x⟯).LinearDisjoint F := by
  classical
  obtain ⟨x, hgen⟩ := Field.exists_primitive_element F E
  have hx : IsIntegral F x := IsGalois.integral F x
  have hgenAlg : Algebra.adjoin F {x} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hx.isAlgebraic hgen
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hgenAlg
  choose f hf using hgenAlg
  let R := (rootSet_finite (minpoly F x) E).toFinset
  let P := insert (minpoly F x) (R.image f)
  obtain ⟨i, hi⟩ := exists_finset_polynomials_mem_lifts_of_iSup_eq_top S hdir hSup P
  refine ⟨i, x, hgen, fun j hij ↦ ?_⟩
  have hLift : minpoly F x ∈ lifts (algebraMap (S j) F) :=
    hi j hij _ (Finset.mem_insert_self _ _)
  have hfk (r : E) (hr : r ∈ (minpoly F x).rootSet E) :
      f r ∈ lifts (algebraMap (S j) F) := by
    have hrR : r ∈ R := (rootSet_finite (minpoly F x) E).mem_toFinset.mpr hr
    exact hi j hij _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hrR))
  obtain ⟨hgal, hdeg⟩ :=
    isGalois_adjoin_simple_of_minpoly_mem_lifts hgen hLift f (fun r _ ↦ hf r) hfk
  exact ⟨hLift, hgal, hdeg,
    IntermediateField.linearDisjoint_adjoin_simple_of_minpoly_mem_lifts hLift⟩

end Descent

open scoped TensorProduct

variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

private theorem productLeftAlgHom_bijective_of_minpoly_mem_lifts {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) :
    Function.Bijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E) (k⟮x⟯).val) := by
  constructor
  · have hmap : (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E)
        (k⟮x⟯).val).restrictScalars k =
        Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F E)
          (IsScalarTower.toAlgHom k k⟮x⟯ E) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp [AlgHom.restrictScalars_apply, Algebra.TensorProduct.lift_tmul,
        IsScalarTower.toAlgHom_apply, IntermediateField.algebraMap_apply]
    rw [← AlgHom.coe_restrictScalars' k, hmap, productMap_injective_iff_linearDisjoint]
    have hval : IsScalarTower.toAlgHom k k⟮x⟯ E = (k⟮x⟯).val := by
      ext b
      simp [IntermediateField.algebraMap_apply]
    rw [hval, IntermediateField.fieldRange_val]
    exact IntermediateField.linearDisjoint_adjoin_simple_of_minpoly_mem_lifts h
  · rw [← AlgHom.range_eq_top]
    apply top_unique
    rw [← Algebra.adjoin_eq_top_of_primitive_element hx.isAlgebraic hgen]
    apply Algebra.adjoin_le
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨(1 : F) ⊗ₜ[k] AdjoinSimple.gen k x, by simp⟩

/-- When the minimal polynomial of a primitive element lifts, the canonical multiplication
map from the scalar extension of the descended simple field is an algebra equivalence. -/
noncomputable def adjoinSimpleBaseChangeEquiv {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) :
    F ⊗[k] k⟮x⟯ ≃ₐ[F] E :=
  AlgEquiv.ofBijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E) (k⟮x⟯).val)
    (productLeftAlgHom_bijective_of_minpoly_mem_lifts hx hgen h)

/-- The scalar extension equivalence sends a pure tensor to the product of its factors. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_tmul {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F))
    (a : F) (b : k⟮x⟯) :
    adjoinSimpleBaseChangeEquiv hx hgen h (a ⊗ₜ[k] b) = algebraMap F E a * (b : E) := by
  rw [adjoinSimpleBaseChangeEquiv, AlgEquiv.ofBijective_apply]
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

/-- The inverse sends an element of the descended simple field to the right tensor factor. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_symm_coe {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) (b : k⟮x⟯) :
    (adjoinSimpleBaseChangeEquiv hx hgen h).symm (b : E) = (1 : F) ⊗ₜ[k] b := by
  apply (adjoinSimpleBaseChangeEquiv hx hgen h).injective
  simp

/-- The inverse sends an element of the larger base field to the left tensor factor. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_symm_algebraMap {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) (a : F) :
    (adjoinSimpleBaseChangeEquiv hx hgen h).symm (algebraMap F E a) = a ⊗ₜ[k] (1 : k⟮x⟯) := by
  apply (adjoinSimpleBaseChangeEquiv hx hgen h).injective
  simp

/-- The inverse sends the primitive element to the generator in the right tensor factor. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_symm_gen {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) :
    (adjoinSimpleBaseChangeEquiv hx hgen h).symm x = (1 : F) ⊗ₜ[k] AdjoinSimple.gen k x := by
  simpa using adjoinSimpleBaseChangeEquiv_symm_coe hx hgen h (AdjoinSimple.gen k x)

/-- Field trace commutes with the finite-stage descent of a primitive element. -/
theorem trace_adjoin_simple_of_minpoly_mem_lifts {x : E}
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) (b : k⟮x⟯) :
    Algebra.trace F E (b : E) = algebraMap k F (Algebra.trace k k⟮x⟯ b) := by
  by_cases hx : IsIntegral F x
  · let e : F ⊗[k] k⟮x⟯ ≃ₐ[F] E := adjoinSimpleBaseChangeEquiv hx hgen h
    calc
      _ = Algebra.trace F E (e ((1 : F) ⊗ₜ[k] b)) := by
        rw [show e ((1 : F) ⊗ₜ[k] b) = _ from adjoinSimpleBaseChangeEquiv_tmul hx hgen h 1 b,
          map_one, one_mul]
      _ = Algebra.trace F (F ⊗[k] k⟮x⟯) ((1 : F) ⊗ₜ[k] b) :=
        Algebra.trace_eq_of_algEquiv (A := F) (B := F ⊗[k] k⟮x⟯) (C := E) e _
      _ = _ := TauCeti.Algebra.trace_baseChange_tmul b
  · have hxk : ¬ IsIntegral k x := fun h ↦ hx h.tower_top
    have hnF : ¬ Module.Finite F E := fun _ ↦ hx (IsIntegral.of_finite F x)
    have hnk : ¬ Module.Finite k k⟮x⟯ := fun _ ↦
      hxk (by simpa using (IsIntegral.of_finite k (AdjoinSimple.gen k x)).map k⟮x⟯.val)
    rw [TauCeti.Algebra.trace_eq_zero_of_not_finite hnF,
      TauCeti.Algebra.trace_eq_zero_of_not_finite hnk]
    simp

end TauCeti
