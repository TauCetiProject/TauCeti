/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Homology isomorphisms induced by morphisms of short complexes of differentials

Let `K` and `L` be homological complexes, possibly of different shapes. A morphism `ψ` from the
short complex `K.sc' i j k` of the differentials of `K` into and out of degree `j` to the short
complex `L.sc' i' j' k'` of the differentials of `L` into and out of degree `j'`, whose first
component is an epimorphism, middle component an isomorphism and last component a monomorphism,
induces an isomorphism from the homology of `K` in degree `j` to the homology of `L` in degree `j'`
(`HomologicalComplex.homologyIsoOfScMap`). It sends the class of a cycle `x` to the class of the
cycle `ψ.τ₂ x` (`HomologicalComplex.homologyπ_comp_homologyIsoOfScMap_hom`).

This is the common core of the identifications of (co)homology of complexes matched in shifted or
complementary degrees, `CochainComplex.homologyIsoOfAntidiagonal` and
`CochainComplex.homologyIsoOfOffset`.

## Main declarations

* `HomologicalComplex.iCycles_comp_τ₂_comp_d`: the middle component of such a morphism sends
  cycles of `K` to cycles of `L`.
* `HomologicalComplex.homologyIsoOfScMap`: the induced isomorphism on homology.
* `HomologicalComplex.homologyπ_comp_homologyIsoOfScMap_hom`: the isomorphism on classes.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {V : Type*} [Category V] [HasZeroMorphisms V] [CategoryWithHomology V]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex V c) (L : HomologicalComplex V c') {i j k : ι} {i' j' k' : ι'}

/-- The middle component of a morphism from the short complex of the differentials of `K` into and
out of degree `j` to that of `L` into and out of degree `j'` sends the cycles of `K` in degree `j`
to cycles of `L` in degree `j'`. -/
theorem iCycles_comp_τ₂_comp_d (ψ : K.sc' i j k ⟶ L.sc' i' j' k') :
    (K.iCycles j ≫ ψ.τ₂) ≫ L.d j' k' = 0 := by
  -- The second differential of `L.sc' i' j' k'` is `L.d j' k'` by definition.
  have h : ψ.τ₂ ≫ L.d j' k' = K.d j k ≫ ψ.τ₃ := ψ.comm₂₃
  rw [Category.assoc, h, K.iCycles_d_assoc, zero_comp]

/-- **A morphism of short complexes of differentials that is epi, iso and mono induces an
isomorphism on homology.** Let `ψ` be a morphism from the short complex of the differentials of
`K` into and out of degree `j` to that of `L` into and out of degree `j'`, with `ψ.τ₁` an
epimorphism, `ψ.τ₂` an isomorphism and `ψ.τ₃` a monomorphism. Then the homology of `K` in degree
`j` is isomorphic to the homology of `L` in degree `j'`. -/
noncomputable def homologyIsoOfScMap (hi : c.prev j = i) (hk : c.next j = k)
    (hi' : c'.prev j' = i') (hk' : c'.next j' = k') (ψ : K.sc' i j k ⟶ L.sc' i' j' k')
    [Epi ψ.τ₁] [IsIso ψ.τ₂] [Mono ψ.τ₃] :
    K.homology j ≅ L.homology j' :=
  K.homologyIsoSc' i j k hi hk ≪≫ asIso (ShortComplex.homologyMap ψ) ≪≫
    (L.homologyIsoSc' i' j' k' hi' hk').symm

/-- **The homology isomorphism induced by a morphism of short complexes on classes.**
`HomologicalComplex.homologyIsoOfScMap` sends the class of a cycle `x` of `K` of degree `j` to the
class of the cycle `ψ.τ₂ x` of `L` of degree `j'`. -/
@[reassoc (attr := simp)]
theorem homologyπ_comp_homologyIsoOfScMap_hom (hi : c.prev j = i) (hk : c.next j = k)
    (hi' : c'.prev j' = i') (hk' : c'.next j' = k') (ψ : K.sc' i j k ⟶ L.sc' i' j' k')
    [Epi ψ.τ₁] [IsIso ψ.τ₂] [Mono ψ.τ₃] :
    K.homologyπ j ≫ (K.homologyIsoOfScMap L hi hk hi' hk' ψ).hom =
      L.liftCycles (K.iCycles j ≫ ψ.τ₂) k' hk' (K.iCycles_comp_τ₂_comp_d L ψ) ≫
        L.homologyπ j' := by
  -- Each step of the composite is induced on cycles, where it acts as `ψ.τ₂`.
  simp only [homologyIsoOfScMap, Iso.trans_hom, asIso_hom, Iso.symm_hom]
  rw [π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality_assoc,
    π_homologyIsoSc'_inv, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (L.iCycles j')]
  simp only [Category.assoc, cyclesIsoSc'_inv_iCycles, ShortComplex.cyclesMap_i,
    cyclesIsoSc'_hom_iCycles_assoc, liftCycles_i]

end HomologicalComplex
