/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Homology of opposite and unopposite complexes

For a homological complex `K` in an opposite category `Vᵒᵖ`, Mathlib identifies the homology of
the complex `K.unop` in `V` with the unopposite of the homology of `K`
(`HomologicalComplex.homologyUnop`), and proves that the analogous identification
`HomologicalComplex.homologyOp` is natural (`HomologicalComplex.homologyOp_hom_naturality`).
This file records the naturality of `homologyUnop` itself.

It is what lets a morphism of chain complexes of projectives, read through the contravariant
functor `Hom(-, Y)`, be compared with the induced map on the cohomology of the `Hom`-complexes:
Mathlib's computation of `Ext` from a projective resolution passes through `homologyUnop`.

The file also compares homology across an exact contravariant functor. Given functors
`M : A ⥤ B`, `L : Aᵒᵖ ⥤ D` and an exact functor `H : Bᵒᵖ ⥤ D` with `e : M.op ⋙ H ≅ L`,
applying `H` to the homology of the complex `M(K)` computes the homology of the complex `L(K.op)`,
naturally in the complex `K` and in compatible natural transformations of `M` and `L`. For
instance, with `H = Hom(-, E)` for an injective `E`, this identifies the dual of the homology of a
complex with the cohomology of its dual complex.

## Main results

* `TauCeti.HomologicalComplex.homologyUnop_inv_naturality`: the inverse of `homologyUnop` is
  natural in the complex.
* `HomologicalComplex.cyclesOpIso_inv_op_iCycles`: the identification of the cycles of
  `K.op` with the opposite of the opcycles of `K` turns the inclusion of the cycles into the
  opposite of the projection onto the opcycles.
* `HomologicalComplex.opMapHomologicalComplexIso`: for `e : M.op ⋙ H ≅ L`, the complexes
  obtained by applying `H` to the opposite of `M(K)` and `L` to `K.op` are isomorphic.
* `HomologicalComplex.opHomologyCompIso`: for an exact `H`, applying `H` to the homology of
  `M(K)` computes the homology of `L(K.op)`.
* `HomologicalComplex.opHomologyCompIso_naturality`, with the special cases
  `opHomologyCompIso_naturality_complex` and `opHomologyCompIso_naturality_functor`:
  `opHomologyCompIso` is natural in compatible chain maps, in particular in the complex and in
  compatible natural transformations of the functors.
-/

public section

open CategoryTheory HomologicalComplex

namespace TauCeti.HomologicalComplex

variable {V : Type*} [Category* V] [Limits.HasZeroMorphisms V] {ι : Type*} {c : ComplexShape ι}

/-- **`homologyUnop` is natural.** For a morphism `φ : K ⟶ L` of complexes in `Vᵒᵖ`, the square
comparing the unopposite of `homologyMap φ` with the homology map of the unopposite morphism
`L.unop ⟶ K.unop` commutes. -/
@[reassoc]
theorem homologyUnop_inv_naturality {K L : HomologicalComplex Vᵒᵖ c} (φ : K ⟶ L) (i : ι)
    [K.HasHomology i] [L.HasHomology i] :
    (homologyMap φ i).unop ≫ (K.homologyUnop i).inv =
      (L.homologyUnop i).inv ≫ homologyMap ((unopFunctor _ _).map φ.op) i := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  -- `homologyUnop` is by definition the unopposite of `homologyOp` of the unopposite complex, and
  -- applying `opFunctor` to the unopposite of `φ` gives back `φ` definitionally.
  exact congrArg Quiver.Hom.unop (homologyOp_hom_naturality ((unopFunctor _ _).map φ.op) i)

end TauCeti.HomologicalComplex

namespace HomologicalComplex

variable {V : Type*} [Category* V] [Limits.HasZeroMorphisms V] {ι : Type*} {c : ComplexShape ι}

/-- The inverse of the identification of the cycles of `K.op` with the opposite of the opcycles of
`K`, followed by the inclusion of the cycles of `K.op`, is the opposite of the projection onto the
opcycles. -/
@[reassoc (attr := simp)]
theorem cyclesOpIso_inv_op_iCycles (K : HomologicalComplex V c) (i : ι) [K.HasHomology i] :
    (K.cyclesOpIso i).inv ≫ K.op.iCycles i = (K.pOpcycles i).op :=
  -- `K.op.sc i` is `(K.sc i).op` by definition.
  (K.sc i).cyclesOpIso_inv_op_iCycles

section OpHomologyComp

open CategoryTheory.Category CategoryTheory.Limits Opposite

/-- Given `e : M.op ⋙ H ≅ L`, applying `H` to the opposite of `M(K)` agrees degreewise with
applying `L` to `K.op`. -/
noncomputable def opMapHomologicalComplexIso {A B D : Type*}
    [Category* A] [Category* B] [Category* D]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms D]
    {M : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L : Aᵒᵖ ⥤ D}
    [M.PreservesZeroMorphisms] [H.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (e : M.op ⋙ H ≅ L) {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) :
    (H.mapHomologicalComplex c.symm).obj ((M.mapHomologicalComplex c).obj K).op ≅
      (L.mapHomologicalComplex c.symm).obj K.op :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ e.app (op (K.X i))) fun i j _ ↦ by
    simpa only [Functor.mapHomologicalComplex_obj_d, HomologicalComplex.op_d, Functor.comp_map,
      Functor.op_map, Quiver.Hom.unop_op, Iso.app_hom] using (e.hom.naturality (K.d j i).op).symm

/-- The components of `opMapHomologicalComplexIso e K` are the components of `e`. -/
@[simp]
theorem opMapHomologicalComplexIso_hom_f {A B D : Type*}
    [Category* A] [Category* B] [Category* D]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms D]
    {M : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L : Aᵒᵖ ⥤ D}
    [M.PreservesZeroMorphisms] [H.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (e : M.op ⋙ H ≅ L) {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) (i : ι) :
    (opMapHomologicalComplexIso e K).hom.f i = e.hom.app (op (K.X i)) := by
  simp only [opMapHomologicalComplexIso, Hom.isoOfComponents_hom_f, Iso.app_hom]

/-- The components of the inverse of `opMapHomologicalComplexIso e K` are the components of the
inverse of `e`. -/
@[simp]
theorem opMapHomologicalComplexIso_inv_f {A B D : Type*}
    [Category* A] [Category* B] [Category* D]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms D]
    {M : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L : Aᵒᵖ ⥤ D}
    [M.PreservesZeroMorphisms] [H.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (e : M.op ⋙ H ≅ L) {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) (i : ι) :
    (opMapHomologicalComplexIso e K).inv.f i = e.inv.app (op (K.X i)) := by
  simp only [opMapHomologicalComplexIso, Hom.isoOfComponents_inv_f, Iso.app_inv]

/-- For an exact contravariant functor `H : Bᵒᵖ ⥤ D` and `e : M.op ⋙ H ≅ L`, applying `H` to the
homology of `M(K)` computes the homology of `L(K.op)`. -/
noncomputable def opHomologyCompIso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [HasZeroMorphisms A] [Abelian B] [Abelian D] {M : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L : Aᵒᵖ ⥤ D}
    [M.PreservesZeroMorphisms] [H.Additive] [H.PreservesHomology] [L.PreservesZeroMorphisms]
    (e : M.op ⋙ H ≅ L) {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) (n : ι) :
    H.obj (op (((M.mapHomologicalComplex c).obj K).homology n)) ≅
      ((L.mapHomologicalComplex c.symm).obj K.op).homology n :=
  let KM := (M.mapHomologicalComplex c).obj K
  H.mapIso (KM.homologyOp n).symm ≪≫
    ((KM.op.sc n).mapHomologyIso H).symm ≪≫
    homologyMapIso (opMapHomologicalComplexIso e K) n

/-- General naturality of `opHomologyCompIso`: any compatible pair of chain maps between the
`M`-mapped and `L`-mapped complexes commutes with `opHomologyCompIso`. -/
theorem opHomologyCompIso_naturality {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [HasZeroMorphisms A] [Abelian B] [Abelian D]
    {M₁ M₂ : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L₁ L₂ : Aᵒᵖ ⥤ D}
    [M₁.PreservesZeroMorphisms] [M₂.PreservesZeroMorphisms] [H.Additive] [H.PreservesHomology]
    [L₁.PreservesZeroMorphisms] [L₂.PreservesZeroMorphisms]
    (e₁ : M₁.op ⋙ H ≅ L₁) (e₂ : M₂.op ⋙ H ≅ L₂) {ι : Type*} {c : ComplexShape ι}
    {K K' : HomologicalComplex A c}
    (ψM : (M₁.mapHomologicalComplex c).obj K' ⟶ (M₂.mapHomologicalComplex c).obj K)
    (ψL : (L₂.mapHomologicalComplex c.symm).obj K.op ⟶ (L₁.mapHomologicalComplex c.symm).obj K'.op)
    (hsq : (H.mapHomologicalComplex c.symm).map ((opFunctor B c).map ψM.op) ≫
        (opMapHomologicalComplexIso e₁ K').hom =
      (opMapHomologicalComplexIso e₂ K).hom ≫ ψL) (n : ι) :
    H.map (homologyMap ψM n).op ≫ (opHomologyCompIso e₁ K' n).hom =
      (opHomologyCompIso e₂ K n).hom ≫ homologyMap ψL n := by
  let KM₁ := (M₁.mapHomologicalComplex c).obj K'
  let KM₂ := (M₂.mapHomologicalComplex c).obj K
  have h0 : (homologyMap ψM n).op ≫ (KM₁.homologyOp n).inv =
      (KM₂.homologyOp n).inv ≫ homologyMap ((opFunctor B c).map ψM.op) n := by
    rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
    exact (homologyOp_hom_naturality ψM n).symm
  have h1 : H.map (homologyMap ((opFunctor B c).map ψM.op) n) ≫
        ((KM₁.op.sc n).mapHomologyIso H).inv =
      ((KM₂.op.sc n).mapHomologyIso H).inv ≫
        homologyMap ((H.mapHomologicalComplex c.symm).map ((opFunctor B c).map ψM.op)) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((shortComplexFunctor Bᵒᵖ c.symm n).map ((opFunctor B c).map ψM.op)) H
  have h2 : homologyMap ((H.mapHomologicalComplex c.symm).map ((opFunctor B c).map ψM.op)) n ≫
        homologyMap (opMapHomologicalComplexIso e₁ K').hom n =
      homologyMap (opMapHomologicalComplexIso e₂ K).hom n ≫ homologyMap ψL n := by
    rw [← homologyMap_comp, ← homologyMap_comp, hsq]
  dsimp only [opHomologyCompIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← assoc, ← H.map_comp, h0, H.map_comp, assoc, reassoc_of% h1,
    homologyMapIso_hom, homologyMapIso_hom, h2, assoc, assoc]

/-- Naturality of `opHomologyCompIso` in a morphism of complexes. -/
theorem opHomologyCompIso_naturality_complex {A B D : Type*} [Category* A] [Category* B]
    [Category* D] [HasZeroMorphisms A] [Abelian B] [Abelian D]
    {M : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L : Aᵒᵖ ⥤ D}
    [M.PreservesZeroMorphisms] [H.Additive] [H.PreservesHomology] [L.PreservesZeroMorphisms]
    (e : M.op ⋙ H ≅ L) {ι : Type*} {c : ComplexShape ι}
    {K K' : HomologicalComplex A c} (φ : K' ⟶ K) (n : ι) :
    H.map (homologyMap ((M.mapHomologicalComplex c).map φ) n).op ≫
        (opHomologyCompIso e K' n).hom =
      (opHomologyCompIso e K n).hom ≫
        homologyMap ((L.mapHomologicalComplex c.symm).map ((opFunctor A c).map φ.op)) n :=
  opHomologyCompIso_naturality e e ((M.mapHomologicalComplex c).map φ)
    ((L.mapHomologicalComplex c.symm).map ((opFunctor A c).map φ.op)) (by
      ext i
      simpa only [comp_f, opMapHomologicalComplexIso_hom_f,
        Functor.mapHomologicalComplex_map_f, opFunctor_map_f, Functor.comp_map, Functor.op_map,
        Quiver.Hom.unop_op] using e.hom.naturality (φ.f i).op) n

/-- Naturality of `opHomologyCompIso` in compatible natural transformations of functors. -/
theorem opHomologyCompIso_naturality_functor {A B D : Type*} [Category* A] [Category* B]
    [Category* D] [HasZeroMorphisms A] [Abelian B] [Abelian D]
    {M₁ M₂ : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L₁ L₂ : Aᵒᵖ ⥤ D}
    [M₁.PreservesZeroMorphisms] [M₂.PreservesZeroMorphisms] [H.Additive] [H.PreservesHomology]
    [L₁.PreservesZeroMorphisms] [L₂.PreservesZeroMorphisms]
    (e₁ : M₁.op ⋙ H ≅ L₁) (e₂ : M₂.op ⋙ H ≅ L₂) (τ : M₁ ⟶ M₂) (σ : L₂ ⟶ L₁)
    (h : Functor.whiskerRight (NatTrans.op τ) H ≫ e₁.hom = e₂.hom ≫ σ)
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) (n : ι) :
    H.map (homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) n).op ≫
        (opHomologyCompIso e₁ K n).hom =
      (opHomologyCompIso e₂ K n).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex σ c.symm).app K.op) n :=
  opHomologyCompIso_naturality e₁ e₂ ((NatTrans.mapHomologicalComplex τ c).app K)
    ((NatTrans.mapHomologicalComplex σ c.symm).app K.op) (by
      ext i
      simpa only [comp_f, opMapHomologicalComplexIso_hom_f,
        Functor.mapHomologicalComplex_map_f, opFunctor_map_f, Quiver.Hom.unop_op,
        NatTrans.mapHomologicalComplex_app_f, op_X, NatTrans.comp_app, Functor.whiskerRight_app,
        NatTrans.op_app] using NatTrans.congr_app h (op (K.X i))) n

end OpHomologyComp

end HomologicalComplex
