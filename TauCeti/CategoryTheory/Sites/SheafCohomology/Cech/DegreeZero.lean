/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Degree zero Čech cohomology for a covering of a site

Let `(C, J)` be a site with finite products and a terminal object `T`, and let `U` be a family of
objects covering the terminal object (`CategoryTheory.GrothendieckTopology.CoversTop`), so that
their maps to `T` generate a covering sieve. For a sheaf `F`, the sheaf condition for this sieve
says that the augmentation `F(T) ⟶ Č(U, F)` is a quasi-isomorphism in degree `0`: the degree
`0` Čech cohomology `H⁰(U, F)` is the object of global sections. For an abelian sheaf this is also
the degree `0` sheaf cohomology `H⁰(F)`, and the identification is natural in `F` and compatible
with refinement of coverings. This is the base case of Leray's acyclicity theorem
(`TauCeti.CategoryTheory.homologyCechComplexIsoH`).

## Main results

* `TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_of_coversTop`: for a sheaf and a
  covering family, the augmentation of the Čech complex is a quasi-isomorphism in degree `0`;
* `TauCeti.CategoryTheory.isIso_kernelLift_cechAugmentation₀_of_coversTop`: equivalently, the
  degree `0` augmentation identifies the global sections with the chosen kernel of the Čech
  differential from degree `0` to degree `1`;
* `TauCeti.CategoryTheory.homologyZeroCechIso`: for an abelian sheaf and a covering family,
  `H⁰(U, F) ≅ H⁰(F)`, induced by the augmentation
  (`TauCeti.CategoryTheory.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom`), naturally
  in `F`
  (`TauCeti.CategoryTheory.homologyMap_comp_homologyZeroCechIso_hom`) and compatibly with
  refinement maps
  (`TauCeti.CategoryTheory.homologyMap_cechComplexMap_comp_homologyZeroCechIso_hom`).

## References

The formalization is adapted from split 6 of the
[lookahead development](https://github.com/roed-math/TauCeti-w2-fresh/tree/lookahead/SchemeAndStackFoundations/leray-spectral-sequence),
at commit `877ee62`
(<https://github.com/roed-math/TauCeti-w2-fresh/tree/877ee6253118ae038b46aca137f48841db354fe9>),
where it is part of the proof of Leray's acyclicity theorem; it is split off here so that the
degree `0` comparison for open covers can use it.

* [Stacks: Tag 03AV](https://stacks.math.columbia.edu/tag/03AV), Section 21.10 on Čech cohomology
  and cohomology.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w w' v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  {ι : Type w} (U : ι → C) {T : C} (hT : IsTerminal T) (hU : J.CoversTop U)

include hU

omit [HasFiniteProducts C] in
/-- A sheaf satisfies the sheaf condition for a family covering the terminal object, in the form
used by the augmentation of the Čech complex. -/
theorem isSheafFor_ofArrows_of_coversTop {A : Type*} [Category* A] (F : Sheaf J A) (E : Aᵒᵖ) :
    (Presieve.ofArrows U fun i ↦ hT.from (U i)).IsSheafFor (F.obj ⋙ coyoneda.obj E) := by
  rw [Presieve.isSheafFor_iff_generate]
  exact F.property E.unop (Sieve.ofArrows U _) (Sieve.ofArrows_eq_ofObjects hT U _ ▸ hU T)

/-- For a sheaf and a family covering the terminal object, the augmentation of the Čech complex is
a quasi-isomorphism in degree `0`: the degree `0` Čech cohomology is the object of global
sections. -/
theorem quasiIsoAt_cechAugmentation_zero_of_coversTop {A : Type*} [Category* A] [Preadditive A]
    [HasProducts.{w} A] [HasZeroObject A] [CategoryWithHomology A] (F : Sheaf J A) :
    QuasiIsoAt (cechAugmentation U hT F.obj) 0 :=
  (quasiIsoAt_cechAugmentation_zero_iff U hT F.obj).2 (isSheafFor_ofArrows_of_coversTop U hT hU F)

/-- For a sheaf and a family covering the terminal object, the global sections are the kernel of
the Čech differential from degree zero to degree one: the degree-zero augmentation induces an
isomorphism onto the chosen kernel. -/
theorem isIso_kernelLift_cechAugmentation₀_of_coversTop {A : Type*} [Category* A] [Preadditive A]
    [HasProducts.{w} A] [HasZeroObject A] [CategoryWithHomology A] (F : Sheaf J A)
    [HasKernel (((cechComplexFunctor U).obj F.obj).d 0 1)] :
    IsIso (kernel.lift _ (cechAugmentation₀ U hT F.obj) (cechAugmentation₀_comp_d U hT F.obj)) := by
  obtain ⟨L⟩ := (quasiIsoAt_cechAugmentation_zero_iff_isLimit U hT F.obj).mp
    (quasiIsoAt_cechAugmentation_zero_of_coversTop U hT hU F)
  exact ((kernelIsKernel _).nonempty_isLimit_iff_isIso_lift).mp ⟨L⟩

/-- For a covering family, a degree-zero Čech cocycle of an abelian sheaf comes from a
global section at the terminal object. -/
theorem exists_global_of_cech_zero [HasProducts.{w} AddCommGrpCat.{w'}]
    (F : Sheaf J AddCommGrpCat.{w'}) (x : ((cechComplexFunctor U).obj F.obj).X 0)
    (hx : ((cechComplexFunctor U).obj F.obj).d 0 1 x = 0) :
    ∃ s : F.obj.obj (op T), cechAugmentation₀ U hT F.obj s = x := by
  obtain ⟨L⟩ := (quasiIsoAt_cechAugmentation_zero_iff_isLimit U hT F.obj).mp
    (quasiIsoAt_cechAugmentation_zero_of_coversTop U hT hU F)
  let S := ShortComplex.mk _ _ (cechAugmentation₀_comp_d U hT F.obj)
  exact (ShortComplex.ab_exact_iff S).mp (S.exact_of_f_is_kernel L) x hx

variable [HasSheafify J AddCommGrpCat.{w'}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w'})]
  [HasProducts.{w} AddCommGrpCat.{w'}]

/-- The degree `0` Čech cohomology of a sheaf for a covering family is the group of global
sections, which is also the degree `0` sheaf cohomology. -/
def homologyZeroCechIso (F : Sheaf J AddCommGrpCat.{w'}) :
    ((cechComplexFunctor U).obj F.obj).homology 0 ≅
      AddCommGrpCat.of (_root_.CategoryTheory.Sheaf.H.{w'} F 0) :=
  have := quasiIsoAt_cechAugmentation_zero_of_coversTop U hT hU F
  (asIso (HomologicalComplex.homologyMap (cechAugmentation U hT F.obj) 0)).symm ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 _ ≪≫
      ((_root_.CategoryTheory.Sheaf.H.equiv₀ F hT).symm.toAddCommGrpIso)

/-- The identification of degree `0` Čech cohomology with degree `0` sheaf cohomology is induced
by the augmentation `F(T) ⟶ Č(U, F)`: composed with it, it is the identification of the global
sections `F(T)` with `H⁰(F)`. -/
@[reassoc (attr := simp)]
theorem homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom (F : Sheaf J AddCommGrpCat.{w'}) :
    HomologicalComplex.homologyMap (cechAugmentation U hT F.obj) 0 ≫
        (homologyZeroCechIso U hT hU F).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 _).hom ≫
        ((_root_.CategoryTheory.Sheaf.H.equiv₀ F hT).symm.toAddCommGrpIso).hom := by
  have := quasiIsoAt_cechAugmentation_zero_of_coversTop U hT hU F
  simp only [homologyZeroCechIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc]

/-- A map of augmented Čech complexes and a compatible map on global sections induce a
commuting square for the degree-zero cohomology identifications. -/
@[reassoc]
theorem homologyMap_comp_homologyZeroCechIso_hom_of_augmentation
    {D : Type*} [Category* D] [HasFiniteProducts D] {K : GrothendieckTopology D}
    [HasSheafify K AddCommGrpCat.{w'}] [HasExt.{w'} (Sheaf K AddCommGrpCat.{w'})]
    {κ : Type w} (V : κ → D) {T' : D} (hT' : IsTerminal T') (hV : K.CoversTop V)
    {P : Sheaf J AddCommGrpCat.{w'}} {Q : Sheaf K AddCommGrpCat.{w'}}
    (m : (cechComplexFunctor U).obj P.obj ⟶ (cechComplexFunctor V).obj Q.obj)
    (g : P.obj.obj (op T) ⟶ Q.obj.obj (op T'))
    (k : AddCommGrpCat.of (_root_.CategoryTheory.Sheaf.H.{w'} P 0) ⟶
      AddCommGrpCat.of (_root_.CategoryTheory.Sheaf.H.{w'} Q 0))
    (haug : cechAugmentation U hT P.obj ≫ m =
      (CochainComplex.single₀ AddCommGrpCat.{w'}).map g ≫ cechAugmentation V hT' Q.obj)
    (h₀ : ∀ x, (_root_.CategoryTheory.Sheaf.H.equiv₀ Q hT').symm (g x) =
      k ((_root_.CategoryTheory.Sheaf.H.equiv₀ P hT).symm x)) :
    HomologicalComplex.homologyMap m 0 ≫ (homologyZeroCechIso V hT' hV Q).hom =
      (homologyZeroCechIso U hT hU P).hom ≫ k := by
  have := quasiIsoAt_cechAugmentation_zero_of_coversTop U hT hU P
  rw [← cancel_epi (HomologicalComplex.homologyMap (cechAugmentation U hT P.obj) 0),
    ← HomologicalComplex.homologyMap_comp_assoc, haug,
    HomologicalComplex.homologyMap_comp_assoc,
    homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom,
    homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom_assoc,
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality_assoc]
  congr 1
  ext x
  exact h₀ x

/-- The identification of degree `0` Čech cohomology with degree `0` sheaf cohomology is natural
in the sheaf. -/
@[reassoc (attr := simp)]
theorem homologyMap_comp_homologyZeroCechIso_hom {P Q : Sheaf J AddCommGrpCat.{w'}} (g : P ⟶ Q) :
    HomologicalComplex.homologyMap ((cechComplexFunctor U).map g.hom) 0 ≫
        (homologyZeroCechIso U hT hU Q).hom =
      (homologyZeroCechIso U hT hU P).hom ≫
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map g 0) := by
  refine homologyMap_comp_homologyZeroCechIso_hom_of_augmentation U hT hU U hT hU
    _ (g.hom.app (op T)) _ (cechAugmentation_naturality U hT P.obj g.hom) fun x ↦ ?_
  exact (_root_.CategoryTheory.Sheaf.H.equiv₀_symm_naturality hT g x).symm

/-- Refinement maps commute with the identification of degree `0` Čech cohomology with the global
sections. -/
@[reassoc]
theorem homologyMap_cechComplexMap_comp_homologyZeroCechIso_hom {κ : Type w} (V : κ → C)
    (hV : J.CoversTop V) (F : Sheaf J AddCommGrpCat.{w'})
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    HomologicalComplex.homologyMap (cechComplexMap F.obj φ) 0 ≫
        (homologyZeroCechIso U hT hU F).hom = (homologyZeroCechIso V hT hV F).hom := by
  have := quasiIsoAt_cechAugmentation_zero_of_coversTop V hT hV F
  rw [← cancel_epi (HomologicalComplex.homologyMap (cechAugmentation V hT F.obj) 0),
    ← HomologicalComplex.homologyMap_comp_assoc, cechAugmentation_comp_cechComplexMap,
    homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom,
    homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom]

end TauCeti.CategoryTheory
