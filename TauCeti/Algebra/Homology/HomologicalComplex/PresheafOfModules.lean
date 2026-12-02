/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

import Mathlib.Algebra.Homology.Functor
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Scalar endomorphisms on the homology of module presheaves

A chain endomorphism acting by a scalar on a term of a complex of module presheaves
acts by the same scalar on its homology in that degree, object by object. This lets
one identify scalar actions on derived functors computed using such complexes.
The result is `HomologicalComplex.homologyMap_app_eq_smul`.
-/

public section

open CategoryTheory

namespace HomologicalComplex

universe v w w' u

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}
  {ι : Type*} {c : ComplexShape ι}

/-- A chain endomorphism acting by a scalar on the degree-`n` term at `U` acts by
that scalar on the degree-`n` homology at `U`. No condition in other degrees is needed. -/
lemma homologyMap_app_eq_smul (K : HomologicalComplex (PresheafOfModules.{w'} R) c)
    (φ : K ⟶ K) (n : ι) (U : Cᵒᵖ) (r : R.obj U)
    (hφ : ∀ x, (φ.f n).app U x = r • x) (x : (K.homology n).obj U) :
    (homologyMap φ n).app U x = r • x := by
  let E := PresheafOfModules.evaluation.{w'} R U
  let e : ((E.mapHomologicalComplex c).obj K).homology n ≅ (K.homology n).obj U :=
    (E.mapHomologicalComplexCompHomologyFunctorIso c n).app K
  have hcomm : e.hom ≫ (homologyMap φ n).app U =
      homologyMap ((E.mapHomologicalComplex c).map φ) n ≫ e.hom :=
    ((E.mapHomologicalComplexCompHomologyFunctorIso c n).hom.naturality φ).symm
  have hy : homologyMap ((E.mapHomologicalComplex c).map φ) n (e.inv x) = r • e.inv x :=
    homologyMap_apply_eq_smul _ n _ r hφ (e.inv x)
  calc
    (homologyMap φ n).app U x = (homologyMap φ n).app U (e.hom (e.inv x)) := by
      rw [Iso.inv_hom_id_apply]
    _ = (e.hom ≫ (homologyMap φ n).app U) (e.inv x) := (ModuleCat.comp_apply _ _ _).symm
    _ = e.hom (homologyMap ((E.mapHomologicalComplex c).map φ) n (e.inv x)) := by
      rw [hcomm, ModuleCat.comp_apply]
    _ = e.hom (r • e.inv x) := congrArg e.hom hy
    _ = r • x := by rw [map_smul, Iso.inv_hom_id_apply]

end HomologicalComplex
