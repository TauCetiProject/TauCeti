/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Right exact functors and homology next to a vanishing differential

Let `K` be a homological complex and `i` a degree in which the outgoing differential of `K`
vanishes, for instance the top degree of a cochain complex concentrated in degrees `≤ i`. Then the
homology of `K` in degree `i` is the cokernel of the incoming differential. A functor `F`
preserving that cokernel, for instance any right exact functor, therefore commutes with homology
in degree `i`: `HomologicalComplex.mapHomologyIsoOfDEqZero` identifies the homology of `F(K)` in
degree `i` with `F` applied to the homology of `K`. No exactness on the left is needed, so this
applies to the tensor product with a module, which computes `H⁰(N ⊗ K) ≅ N ⊗ H⁰(K)` for a complex
of modules `K` concentrated in nonpositive degrees.

## Main declarations

* `HomologicalComplex.preservesRightHomologyOf_sc_of_d_eq_zero`: `F` preserves the right homology
  of the short complex of `K` in degree `i` when the outgoing differential vanishes there.
* `HomologicalComplex.mapHomologyIsoOfDEqZero`: the identification
  `Hᵢ(F(K)) ≅ F(Hᵢ(K))` when the outgoing differential of `K` in degree `i` vanishes.
* `HomologicalComplex.homologyπ_mapHomologyIsoOfDEqZero_hom_map_homologyι`: its value, on the
  classes of the cycles of `F(K)`.
* `HomologicalComplex.mapHomologyIsoOfDEqZero_hom_naturality`: its naturality in the functor.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]

section

variable (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [((F.mapHomologicalComplex c).obj K).HasHomology i]
  [PreservesColimit (parallelPair (K.d (c.prev i) i) 0) F]

omit [K.HasHomology i] [((F.mapHomologicalComplex c).obj K).HasHomology i] in
/-- The functor `F` preserves the right homology of the short complex of `K` in degree `i`, when
the outgoing differential vanishes there and `F` preserves the cokernel of the incoming one. -/
lemma preservesRightHomologyOf_sc_of_d_eq_zero (h : K.d i (c.next i) = 0) :
    F.PreservesRightHomologyOf (K.sc i) :=
  -- The first map of `K.sc i` is the incoming differential, up to unfolding.
  have : PreservesColimit (parallelPair (K.sc i).f 0) F :=
    inferInstanceAs (PreservesColimit (parallelPair (K.d (c.prev i) i) 0) F)
  F.preservesRightHomology_of_zero_g (K.sc i) h

/-- **Homology next to a vanishing differential commutes with right exact functors.** If the
differential of `K` out of degree `i` vanishes and `F` preserves the cokernel of the differential
into degree `i`, then the homology of `F(K)` in degree `i` is `F` applied to the homology of `K`
in degree `i`. -/
def mapHomologyIsoOfDEqZero (h : K.d i (c.next i) = 0) :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) :=
  have := K.preservesRightHomologyOf_sc_of_d_eq_zero i F h
  -- The short complex of `F(K)` in degree `i` is `(K.sc i).map F`, up to unfolding.
  have : ((K.sc i).map F).HasHomology := ‹((F.mapHomologicalComplex c).obj K).HasHomology i›
  (K.sc i).mapHomologyIso' F

/-- The value of `mapHomologyIsoOfDEqZero`: it sends the class of a cycle of `F(K)` in degree `i`
to `F` applied to its image in the opcycles of `K`, after the identification `K.homologyι i` of
the homology of `K` with its opcycles. -/
@[reassoc]
lemma homologyπ_mapHomologyIsoOfDEqZero_hom_map_homologyι (h : K.d i (c.next i) = 0) :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫ (K.mapHomologyIsoOfDEqZero i F h).hom ≫
        F.map (K.homologyι i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i ≫ F.map (K.pOpcycles i) := by
  have := K.preservesRightHomologyOf_sc_of_d_eq_zero i F h
  -- The short complex of `F(K)` in degree `i` is `(K.sc i).map F`, up to unfolding.
  have : ((K.sc i).map F).HasHomology := ‹((F.mapHomologicalComplex c).obj K).HasHomology i›
  change ((K.sc i).map F).homologyπ ≫ ((K.sc i).mapHomologyIso' F).hom ≫ F.map (K.sc i).homologyι =
    ((K.sc i).map F).iCycles ≫ F.map (K.sc i).pOpcycles
  let hr := (K.sc i).homologyData.right
  have e₁ : F.map hr.ι = (hr.map F).ι := by simp
  have e₂ : F.map (K.sc i).pOpcycles = (hr.map F).p ≫ F.map hr.opcyclesIso.inv := by
    simp [← Functor.map_comp]
  simp only [ShortComplex.mapHomologyIso', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, ← Functor.map_comp,
    ShortComplex.RightHomologyData.homologyIso_inv_comp_homologyι]
  rw [Functor.map_comp, e₁, e₂, ShortComplex.RightHomologyData.homologyIso_hom_comp_ι_assoc,
    ShortComplex.homology_π_ι_assoc,
    ShortComplex.RightHomologyData.pOpcycles_comp_opcyclesIso_hom_assoc]

end

/-- `mapHomologyIsoOfDEqZero` is natural in the functor: a natural transformation `τ : F ⟶ G`
induces on homology in degree `i` the component of `τ` at the homology of `K`. -/
@[reassoc]
lemma mapHomologyIsoOfDEqZero_hom_naturality {F G : C ⥤ D} [F.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] [((F.mapHomologicalComplex c).obj K).HasHomology i]
    [((G.mapHomologicalComplex c).obj K).HasHomology i]
    [PreservesColimit (parallelPair (K.d (c.prev i) i) 0) F]
    [PreservesColimit (parallelPair (K.d (c.prev i) i) 0) G] (τ : F ⟶ G)
    (h : K.d i (c.next i) = 0) :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        (K.mapHomologyIsoOfDEqZero i G h).hom =
      (K.mapHomologyIsoOfDEqZero i F h).hom ≫ τ.app (K.homology i) := by
  have := K.preservesRightHomologyOf_sc_of_d_eq_zero i F h
  have := K.preservesRightHomologyOf_sc_of_d_eq_zero i G h
  -- The short complexes of `F(K)` and `G(K)` in degree `i` are `(K.sc i).map F` and
  -- `(K.sc i).map G`, up to unfolding.
  have : ((K.sc i).map F).HasHomology := ‹((F.mapHomologicalComplex c).obj K).HasHomology i›
  have : ((K.sc i).map G).HasHomology := ‹((G.mapHomologicalComplex c).obj K).HasHomology i›
  let hr := (K.sc i).homologyData.right
  -- Evaluating `τ` on a right homology data of `K.sc i` gives right homology map data.
  let ψ : ShortComplex.RightHomologyMapData ((K.sc i).mapNatTrans τ) (hr.map F) (hr.map G) :=
    { φQ := τ.app hr.Q
      φH := τ.app hr.H
      commp := by simp
      commg' := by simp
      commι := by simp }
  -- The map of short complexes induced by `τ` in degree `i` is `(K.sc i).mapNatTrans τ`, up to
  -- unfolding.
  change ShortComplex.homologyMap ((K.sc i).mapNatTrans τ) ≫ ((K.sc i).mapHomologyIso' G).hom =
    ((K.sc i).mapHomologyIso' F).hom ≫ τ.app _
  rw [ψ.homologyMap_eq]
  simp [ShortComplex.mapHomologyIso', ψ, hr]

end HomologicalComplex
