/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Degree-zero cohomology of a twisted dual

For a line bundle `L` and a sheaf of modules `N`, the degree-zero cohomology of `N ⊗ L⁻¹`
is additively equivalent to the morphisms `L ⟶ N`. A class acts by evaluating its global
section on `L`. The equivalence is natural in `N`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

noncomputable section

variable {X : Scheme.{u}}

private def tensorDualHomEquiv (L : InvertibleSheaf X) (N : X.Modules) :
    Cohomology (N ⊗ L.dual.obj) 0 ≃ (L.obj ⟶ N) :=
  (cohomologyZeroEquiv _).toEquiv.trans <|
    (N ⊗ L.dual.obj).unitHomEquivTop.symm.trans (L.homEquivUnitHom N).symm

private theorem tensorDualHomEquiv_apply (L : InvertibleSheaf X) (N : X.Modules)
    (s : Cohomology (N ⊗ L.dual.obj) 0) :
    tensorDualHomEquiv L N s =
      tensorWithSection L.obj (cohomologyZeroEquiv _ s) ≫ L.tensorDualEvaluation N := by
  let t : 𝟙_ X.Modules ⟶ N ⊗ L.dual.obj :=
    (N ⊗ L.dual.obj).unitHomEquivTop.symm (cohomologyZeroEquiv _ s)
  calc
    -- Unfolding the composite equivalence, its first two maps send `s` to `t`.
    _ = (L.homEquivUnitHom N).symm t := rfl
    _ = (ρ_ L.obj).inv ≫ L.obj ◁ t ≫ L.tensorDualEvaluation N := L.homEquivUnitHom_symm_apply t
    _ = _ := by rw [tensorWithSection_def, Category.assoc]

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

/-- The cohomology comparison takes a class to its global section and applies the inverse of
`homEquivUnitHom` to the corresponding morphism from the structure sheaf. -/
theorem cohomologyZeroTensorDualEquivHom_eq_homEquivUnitHom_symm (L : InvertibleSheaf X)
    (N : X.Modules) (s : Cohomology (N ⊗ L.dual.obj) 0) :
    L.cohomologyZeroTensorDualEquivHom N s =
      (L.homEquivUnitHom N).symm
        ((N ⊗ L.dual.obj).unitHomEquivTop.symm (cohomologyZeroEquiv _ s)) :=
  (rfl)

/-- The morphism associated to a class is obtained by tensoring with its section
and then evaluating. -/
theorem cohomologyZeroTensorDualEquivHom_apply (L : InvertibleSheaf X) (N : X.Modules)
    (s : Cohomology (N ⊗ L.dual.obj) 0) :
    L.cohomologyZeroTensorDualEquivHom N s =
      tensorWithSection L.obj (cohomologyZeroEquiv _ s) ≫
        L.tensorDualEvaluation N :=
  tensorDualHomEquiv_apply L N s

/-- The comparison of degree-zero classes with morphisms from the line bundle is natural in the
coefficient sheaf. -/
theorem cohomologyZeroTensorDualEquivHom_comp (L : InvertibleSheaf X) {M N : X.Modules}
    (s : Cohomology (M ⊗ L.dual.obj) 0) (g : M ⟶ N) :
    L.cohomologyZeroTensorDualEquivHom M s ≫ g =
      L.cohomologyZeroTensorDualEquivHom N (cohomologyMap (g ▷ L.dual.obj) 0 s) := by
  rw [cohomologyZeroTensorDualEquivHom_eq_homEquivUnitHom_symm,
    cohomologyZeroTensorDualEquivHom_eq_homEquivUnitHom_symm]
  refine (L.homEquivUnitHom_symm_comp _ g).symm.trans (congrArg _ ?_)
  refine (unitHomEquivTop_symm_comp _ _).trans (congrArg _ ?_)
  exact (cohomologyZeroEquiv_cohomologyMap _ _).symm

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
