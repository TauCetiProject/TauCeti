/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Composition
public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory

/-!
# Composition of DG Hom complexes of cochain complexes

The DG Hom-complex maps induced by closed degree-zero morphisms agree with the maps of
linear Hom complexes induced by the corresponding cochain maps. The same comparison holds
in a full DG subcategory, including the full DG subcategory of K-injective complexes.
-/

public section

open CategoryTheory CochainComplex HomComplex TauCeti

namespace TauCeti

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {F G K : CochainComplex C ℤ}

/-- The postcomposition map of DG Hom complexes is the linear Hom postcomposition map
for cochain complexes. -/
theorem _root_.CochainComplex.dgHomComplexPostcomp_cochainHomLinearEquivDGCycles
    (F : CochainComplex C ℤ) (f : G ⟶ K) :
    dgHomComplexPostcomp F (cochainHomLinearEquivDGCycles R G K f) =
      linearHomComplexPostcomp R F f := by
  ext d : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [dgHomComplexPostcomp_f_apply, dgComp_degree_zero_right,
    cochainHomLinearEquivDGCycles_apply_coe]
  exact (linearHomComplexPostcomp_f_apply F f _ _).symm

/-- The precomposition map of DG Hom complexes is the linear Hom precomposition map
for cochain complexes. -/
theorem dgHomComplexPrecomp_cochainHomLinearEquivDGCycles (f : F ⟶ G) (K : CochainComplex C ℤ) :
    dgHomComplexPrecomp (cochainHomLinearEquivDGCycles R F G f) K =
      linearHomComplexPrecomp R f K := by
  ext d : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [dgHomComplexPrecomp_f_apply, dgComp_degree_zero_left,
    cochainHomLinearEquivDGCycles_apply_coe]
  exact (linearHomComplexPrecomp_f_apply f K _ _).symm

namespace DGFullSubcategory

variable {P : CochainComplex C ℤ → Prop} {F G K : DGFullSubcategory P}

/-- In a full DG subcategory of cochain complexes, postcomposition of Hom complexes is
postcomposition of linear Hom complexes by the underlying cochain map. -/
theorem dgHomComplexPostcomp_eq_linearHomComplexPostcomp (F : DGFullSubcategory P)
    (f : G.obj ⟶ K.obj) (g : dgCycles R G K) (hg : g.val = Cochain.ofHom f) :
    dgHomComplexPostcomp F g = linearHomComplexPostcomp R F.obj f := by
  rw [DGFullSubcategory.dgHomComplexPostcomp_eq F g
    (cochainHomLinearEquivDGCycles R G.obj K.obj f)
    (hg.trans (cochainHomLinearEquivDGCycles_apply_coe R f).symm),
    CochainComplex.dgHomComplexPostcomp_cochainHomLinearEquivDGCycles]

/-- In a full DG subcategory of cochain complexes, precomposition of Hom complexes is
precomposition of linear Hom complexes by the underlying cochain map. -/
theorem dgHomComplexPrecomp_eq_linearHomComplexPrecomp (f : F.obj ⟶ G.obj)
    (K : DGFullSubcategory P) (g : dgCycles R F G) (hg : g.val = Cochain.ofHom f) :
    dgHomComplexPrecomp g K = linearHomComplexPrecomp R f K.obj := by
  rw [DGFullSubcategory.dgHomComplexPrecomp_eq g K
    (cochainHomLinearEquivDGCycles R F.obj G.obj f)
    (hg.trans (cochainHomLinearEquivDGCycles_apply_coe R f).symm),
    TauCeti.dgHomComplexPrecomp_cochainHomLinearEquivDGCycles]

end DGFullSubcategory

end TauCeti
