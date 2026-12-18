/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.FieldTheory.Minpoly.Lifts
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Trace.Basic

import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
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

* `TauCeti.exists_finset_polynomials_mem_lifts_of_iSup_eq_top`: finite polynomial coefficient
  descent through the directed union.
* `TauCeti.linearDisjoint_adjoin_simple_of_minpoly_mem_lifts`: linear disjointness when the
  minimal polynomial has coefficients in the smaller field.
* `TauCeti.exists_galois_adjoin_simple_of_iSup_eq_top`: finite Galois descent with degree
  preservation at all containing stages.
* `TauCeti.adjoinSimpleBaseChangeEquiv`: the scalar extension isomorphism.
* `TauCeti.trace_adjoinSimple_of_minpoly_mem_lifts`: trace compatibility across the descent.
-/

public section

open Polynomial IntermediateField
open scoped IntermediateField

namespace TauCeti

section Polynomials

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] [Nonempty ι]

/-- Every finite collection of polynomials over a directed union of intermediate fields
is defined over a common member of the family. -/
theorem exists_finset_polynomials_mem_lifts_of_iSup_eq_top
    (S : ι → IntermediateField K F) (hdir : Directed (· ≤ ·) S) (hSup : iSup S = ⊤)
    (P : Finset F[X]) :
    ∃ i : ι, ∀ f ∈ P, f ∈ lifts (algebraMap (S i) F) := by
  classical
  let B := P.biUnion Polynomial.coeffs
  have hcover : (B : Set F) ⊆ ⋃ i, (S i : Set F) := by
    intro x _
    have hx : x ∈ iSup S := by rw [hSup]; exact mem_top
    obtain ⟨i, hi⟩ := (mem_iSup_of_directed hdir).mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hsets : Directed (· ⊆ ·) (fun i ↦ (S i : Set F)) := hdir
  obtain ⟨i, hi⟩ := hsets.exists_mem_subset_of_finset_subset_biUnion hcover
  refine ⟨i, fun f hf ↦ (lifts_iff_coeffs_subset_range f).mpr fun c hc ↦ ?_⟩
  have hmem : c ∈ B := Finset.mem_biUnion.mpr ⟨f, hf, hc⟩
  exact ⟨⟨c, hi hmem⟩, rfl⟩

end Polynomials

section LinearDisjoint

variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

/-- Adjoining an element whose minimal polynomial over the larger field lifts to
the smaller field yields a simple extension linearly disjoint from the larger field. -/
theorem linearDisjoint_adjoin_simple_of_minpoly_mem_lifts {x : E}
    (h : minpoly F x ∈ lifts (algebraMap k F)) :
    (k⟮x⟯).LinearDisjoint F := by
  by_cases hx : IsIntegral F x
  · have hxk := hx.of_minpoly_mem_lifts h
    let bK := adjoin.powerBasis hxk
    let bF := adjoin.powerBasis hx
    have hdim : bK.dim = bF.dim := by
      rw [← bK.finrank, ← bF.finrank]
      exact IntermediateField.finrank_adjoin_simple_eq_of_minpoly_mem_lifts h
    apply IntermediateField.LinearDisjoint.of_basis_left bK.basis
    have hli : LinearIndependent F ((F⟮x⟯).val ∘ bF.basis) :=
      bF.basis.linearIndependent.map' (F⟮x⟯).val.toLinearMap
        (LinearMap.ker_eq_bot.mpr (F⟮x⟯).val.injective)
    have hh (i : Fin bK.dim) :
        (k⟮x⟯).val (bK.basis i) = (F⟮x⟯).val (bF.basis (finCongr hdim i)) := by
      rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow, map_pow, map_pow]
      rfl
    have heq : (k⟮x⟯).val ∘ bK.basis = ((F⟮x⟯).val ∘ bF.basis) ∘ finCongr hdim :=
      funext hh
    rw [heq]
    exact hli.comp _ (finCongr hdim).injective
  · have htr : Transcendental F x := fun ha ↦ hx ha.isIntegral
    have hd := (IntermediateField.linearDisjoint_adjoin_simple_of_transcendental (k := k) htr).symm
    rw [IntermediateField.linearDisjoint_iff, ← AlgHom.fieldRange_toSubalgebra]
    exact IntermediateField.linearDisjoint_iff'.mp hd

end LinearDisjoint

section Descent

variable {K F E ι : Type*} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
  [Nonempty ι] [FiniteDimensional F E] [IsGalois F E]

/-- A finite Galois extension of a directed union is defined by a primitive element
whose minimal polynomial splits already in the descended simple field. -/
theorem exists_galois_adjoin_simple_of_iSup_eq_top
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
  have hj (g : F[X]) (hg : g ∈ P) : g ∈ lifts (algebraMap (S j) F) := by
    refine (lifts_iff_coeff_lifts g).mpr fun n ↦ ?_
    obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts g).mp (hi g hg) n
    exact ⟨⟨a, hij a.property⟩, ha⟩
  have hLift : minpoly F x ∈ lifts (algebraMap (S j) F) := hj _ (Finset.mem_insert_self _ _)
  have hxI : IsIntegral (S j) x := hx.of_minpoly_mem_lifts hLift
  have hmp : (minpoly (S j) x).map (algebraMap (S j) F) = minpoly F x :=
    minpoly.map_algebraMap hxI hLift
  have hroot : (minpoly (S j) x).rootSet E = (minpoly F x).rootSet E := by
    rw [← hmp, Polynomial.rootSet_map]
  have hsp : ((minpoly (S j) x).map (algebraMap (S j) E)).Splits := by
    rw [IsScalarTower.algebraMap_eq (S j) F E, ← Polynomial.map_map, hmp]
    exact IsGalois.splits F x
  have hroot_mem (r : E) (hr : r ∈ (minpoly (S j) x).rootSet E) : r ∈ (S j)⟮x⟯ := by
    rw [hroot] at hr
    have hrR : r ∈ R := (rootSet_finite (minpoly F x) E).mem_toFinset.mpr hr
    have hfr := hj (f r) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hrR))
    obtain ⟨g, hg⟩ := (mem_lifts (f r)).mp hfr
    rw [← hf r, ← hg, aeval_map_algebraMap]
    have hm := Polynomial.aeval_mem_adjoin_singleton (p := g) (S j) x
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxI.isAlgebraic] at hm
    exact hm
  let : (minpoly (S j) x).IsSplittingField (S j) (S j)⟮x⟯ :=
    IntermediateField.isSplittingField_iff.mpr
      ⟨IntermediateField.splits_of_splits hsp hroot_mem, by
        apply le_antisymm
        · rw [adjoin_le_iff, Set.singleton_subset_iff]
          apply subset_adjoin
          rw [Polynomial.mem_rootSet]
          exact ⟨minpoly.ne_zero hxI, minpoly.aeval _ _⟩
        · exact adjoin_le_iff.mpr hroot_mem⟩
  have hsep : (minpoly (S j) x).Separable :=
    (Polynomial.separable_map (algebraMap (S j) F)).mp (by
      rw [hmp]
      exact IsGalois.separable F x)
  refine ⟨hLift, IsGalois.of_separable_splitting_field hsep, ?_,
    linearDisjoint_adjoin_simple_of_minpoly_mem_lifts hLift⟩
  rw [IntermediateField.finrank_adjoin_simple_eq_of_minpoly_mem_lifts hLift, hgen, finrank_top']

end Descent

open scoped TensorProduct

variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

/-- When the minimal polynomial of a primitive element lifts, the canonical multiplication
map from the scalar extension of the descended simple field is an algebra equivalence. -/
noncomputable def adjoinSimpleBaseChangeEquiv {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) :
    F ⊗[k] k⟮x⟯ ≃ₐ[F] E := by
  let f : F ⊗[k] k⟮x⟯ →ₐ[F] E :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E) (k⟮x⟯).val
  have hdis := linearDisjoint_adjoin_simple_of_minpoly_mem_lifts h
  have hinj : Function.Injective f := by
    change Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F E)
      (IsScalarTower.toAlgHom k k⟮x⟯ E))
    apply productMap_injective_iff_linearDisjoint.mpr
    change (k⟮x⟯).val.fieldRange.LinearDisjoint F
    rw [IntermediateField.fieldRange_val]
    exact hdis
  have hsurj : Function.Surjective f := by
    rw [← AlgHom.range_eq_top]
    apply top_unique
    rw [← Algebra.adjoin_eq_top_of_primitive_element hx.isAlgebraic hgen]
    apply Algebra.adjoin_le
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨(1 : F) ⊗ₜ[k] AdjoinSimple.gen k x, by simp [f]⟩
  exact AlgEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- The scalar extension equivalence sends a pure tensor to the product of its factors. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_tmul {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F))
    (a : F) (b : k⟮x⟯) :
    adjoinSimpleBaseChangeEquiv hx hgen h (a ⊗ₜ[k] b) = algebraMap F E a * (b : E) := by
  change Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E) (k⟮x⟯).val
    (a ⊗ₜ[k] b) = _
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

/-- Field trace commutes with the finite-stage descent of a primitive element. -/
theorem trace_adjoinSimple_of_minpoly_mem_lifts {x : E}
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
