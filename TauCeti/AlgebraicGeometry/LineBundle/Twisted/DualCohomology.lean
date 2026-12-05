/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Degree-zero cohomology of a twisted dual

For a line bundle `L` and a sheaf of modules `N`, the degree-zero cohomology of `N ⊗ L⁻¹`
is additively equivalent to the morphisms `L ⟶ N`. A class acts by evaluating its global
section on `L`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

noncomputable section

variable {X : Scheme.{u}}

private def tensorDualHomEquiv (L : InvertibleSheaf X) (N : X.Modules) :
    Cohomology (N ⊗ L.dual.obj) 0 ≃ (L.obj ⟶ N) :=
  (cohomologyAddEquivOfIso (L.tensorDualIhomIso N) 0).toEquiv.trans <|
    (cohomologyZeroEquiv ((ihom (C := X.Modules) L.obj).obj N)).toEquiv.trans <|
      ((ihom (C := X.Modules) L.obj).obj N).unitHomEquivTop.symm.trans
        (curryHomEquiv' (C := X.Modules) (X := L.obj) (Y := N)).symm

private theorem tensorDualHomEquiv_apply (L : InvertibleSheaf X) (N : X.Modules)
    (s : Cohomology (N ⊗ L.dual.obj) 0) :
    tensorDualHomEquiv L N s =
      tensorWithSection L.obj (cohomologyZeroEquiv _ s) ≫
        L.tensorDualEvaluation N := by
  let A := (ihom (C := X.Modules) L.obj).obj N
  let a := cohomologyAddEquivOfIso (L.tensorDualIhomIso N) 0
  let b := cohomologyZeroEquiv A
  let c := A.unitHomEquivTop.symm
  let d := (curryHomEquiv' (C := X.Modules) (X := L.obj) (Y := N)).symm
  have h : tensorDualHomEquiv L N s = d (c (b (a s))) := by
    simp only [tensorDualHomEquiv, Equiv.trans_apply]
    -- The local abbreviations use the same underlying functions of the equivalences.
    rfl
  have hs : b (a s) = (L.tensorDualIhomIso N).hom.app ⊤ (cohomologyZeroEquiv _ s) :=
    (congrArg b (cohomologyAddEquivOfIso_apply (L.tensorDualIhomIso N) 0 s)).trans
      (cohomologyZeroEquiv_naturality (L.tensorDualIhomIso N).hom s)
  refine h.trans ((congrArg (fun t ↦ d (c t)) hs).trans ?_)
  let t : 𝟙_ X.Modules ⟶ (ihom (C := X.Modules) L.obj).obj N :=
    c ((L.tensorDualIhomIso N).hom.app ⊤ (cohomologyZeroEquiv _ s))
  rw [tensorDualEvaluation_def, tensorWithSection_comp_whiskerLeft_assoc]
  calc
    d t = uncurry' t := curryHomEquiv'_symm_apply t
    _ = _ := by
      rw [uncurry', uncurry_eq, tensorWithSection_def, Category.assoc]

private theorem tensorDualHomEquiv_map_add (L : InvertibleSheaf X) (N : X.Modules)
    (s t : Cohomology (N ⊗ L.dual.obj) 0) :
    tensorDualHomEquiv L N (s + t) = tensorDualHomEquiv L N s + tensorDualHomEquiv L N t := by
  rw [tensorDualHomEquiv_apply, tensorDualHomEquiv_apply, tensorDualHomEquiv_apply,
    map_add, tensorWithSection_add, Preadditive.add_comp]

/-- Degree-zero classes of the twisted dual are additively equivalent to morphisms from
the line bundle to the coefficient sheaf. -/
def cohomologyZeroTensorDualEquivHom (L : InvertibleSheaf X) (N : X.Modules) :
    Cohomology (N ⊗ L.dual.obj) 0 ≃+ (L.obj ⟶ N) where
  toEquiv := tensorDualHomEquiv L N
  map_add' := tensorDualHomEquiv_map_add L N

/-- The morphism associated to a class is obtained by tensoring with its section
and then evaluating. -/
theorem cohomologyZeroTensorDualEquivHom_apply (L : InvertibleSheaf X) (N : X.Modules)
    (s : Cohomology (N ⊗ L.dual.obj) 0) :
    L.cohomologyZeroTensorDualEquivHom N s =
      tensorWithSection L.obj (cohomologyZeroEquiv _ s) ≫
        L.tensorDualEvaluation N :=
  tensorDualHomEquiv_apply L N s

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
