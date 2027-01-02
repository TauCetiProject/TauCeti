/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.GlobalSections
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Coordinate

import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# Closed subgroup schemes of affine group schemes are cut out by Hopf ideals

Let `Y` be an affine group scheme over `Spec R`, so that its ring of global functions `Γ(Y, ⊤)`
carries Mathlib's native commutative Hopf algebra structure over `R`. A closed subscheme `V(I)` of
`Y`, given by an ideal sheaf `I`, is a subgroup scheme when it carries a group law for which its
inclusion into `Y` is a homomorphism. This file shows that the ideal of global sections of such an
`I` is then a Hopf ideal of `Γ(Y, ⊤)`
(`AlgebraicGeometry.Scheme.IdealSheafData.isHopfIdeal_ideal_top`): it is the kernel of the
surjective bialgebra map `Γ(Y, ⊤) → Γ(V(I), ⊤)` given by pullback of functions along the inclusion
(`CommRingCat.globalSectionsBialgHomOfHom`).

This is the ideal-sheaf form, over an arbitrary affine group scheme, of one direction of the
classification of closed subgroup schemes of `Spec H` by Hopf ideals of `H`
(`TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup`). Applied to the affine pieces
`G ×_X Spec Γ(X, U)` of a group scheme `G` over `X` whose structure morphism is affine, it shows
that a closed subgroup scheme of `G` is cut out over each affine open `U` of `X` by a Hopf ideal of
the coordinate Hopf algebra over `Γ(X, U)`
(`AlgebraicGeometry.Scheme.IdealSheafData.isHopfIdeal_ideal_comap_pullbackFst`).

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (Springer, 1979), §2.1, for closed
  subgroup schemes of affine group schemes as quotients by Hopf ideals.
-/

public section

open scoped CategoryTheory.Obj

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} [Y.Over (Spec R)] [GrpObj (Y.asOver (Spec R))]
  [IsAffine Y]

/-- **The ideal of a closed subgroup scheme of an affine group scheme is a Hopf ideal.** Let `Y` be
an affine group scheme over `Spec R` and `I` an ideal sheaf on `Y` whose closed subscheme carries a
group law over `Spec R` for which its inclusion into `Y` is a homomorphism. Then the ideal of
global sections of `I` is a Hopf ideal of `Γ(Y, ⊤)`. -/
theorem isHopfIdeal_ideal_top (I : Y.IdealSheafData)
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ Y ↘ Spec R)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ Y ↘ Spec R) ⟶ Y.asOver (Spec R))) :
    (I.ideal ⟨⊤, isAffineOpen_top Y⟩).IsHopfIdeal R := by
  obtain ⟨_, hmon⟩ := hI
  -- view the closed subscheme as an affine group scheme over `Spec R`
  let : I.subscheme.Over (Spec R) := ⟨I.subschemeι ≫ Y ↘ Spec R⟩
  let : GrpObj (I.subscheme.asOver (Spec R)) := ‹GrpObj (Over.mk _)›
  have : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  -- `Over.mk` and `asOver` agree only up to unfolding, so the instance is supplied explicitly
  let e : Grp.mk (I.subscheme.asOver (Spec R)) ⟶ Grp.mk (Y.asOver (Spec R)) :=
    @Grp.homMk _ _ _ (Grp.mk (I.subscheme.asOver (Spec R))) (Grp.mk (Y.asOver (Spec R)))
      (Over.homMk I.subschemeι) hmon
  -- the ideal is the kernel of the surjective bialgebra map given by restriction of functions
  have hφ : Function.Surjective (CommRingCat.globalSectionsBialgHomOfHom R e) := fun y ↦ by
    obtain ⟨x, hx⟩ := I.subschemeι_app_surjective ⟨⊤, isAffineOpen_top Y⟩ y
    exact ⟨x, (CommRingCat.globalSectionsBialgHomOfHom_apply R e x).trans hx⟩
  have hker : (TauCeti.HopfIdeal.kerOfSurjective _ hφ).toIdeal =
      I.ideal ⟨⊤, isAffineOpen_top Y⟩ := by
    rw [TauCeti.HopfIdeal.kerOfSurjective_toIdeal, ← I.ker_subschemeι_app]
    ext x
    simp only [RingHom.mem_ker]
    exact iff_of_eq (congrArg (· = 0) (CommRingCat.globalSectionsBialgHomOfHom_apply R e x))
  rw [← hker]
  infer_instance

/-- **Closed subgroup schemes are cut out by Hopf ideals over affine opens of the base.** Let `G`
be a group scheme over `X` whose structure morphism is affine, and `I` an ideal sheaf on `G` whose
closed subscheme is a subgroup scheme of `G`. Over an affine open `U` of `X`, the ideal of
`V(I) ×_X U` in the affine group scheme `G ×_X U` over `Spec Γ(X, U)` is a Hopf ideal. -/
theorem isHopfIdeal_ideal_comap_pullbackFst {X : Scheme.{u}} {G : Over X} [GrpObj G]
    [IsAffineHom G.hom] (I : G.left.IdealSheafData)
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ G.hom)),
      IsMonHom (Over.homMk I.subschemeι : Over.mk (I.subschemeι ≫ G.hom) ⟶ G))
    (U : X.affineOpens) :
    ((I.comap (Limits.pullback.fst G.hom U.property.fromSpec)).ideal
      ⟨⊤, isAffineOpen_top _⟩).IsHopfIdeal Γ(X, U.val) := by
  -- the inverse image of `V(I)` in the base change `G ×_X U` is a subgroup scheme of it
  -- `G'` is the bundled `((Over.pullback _).mapGrp.obj (Grp.mk G)).X`, and `mul_left_pullback_fst`
  -- is about the plain `(Over.pullback _).obj G`. The two agree by definition
  -- (`Functor.mapGrp_obj_X`, `Functor.mapGrp_obj_grp_mul`).
  have h := TauCeti.GroupScheme.exists_grpObj_isMonHom_comap
    (G' := ((Over.pullback U.property.fromSpec).mapGrp.obj (Grp.mk G)).X)
    (g := Limits.pullback.fst G.hom U.property.fromSpec) Limits.pullback.condition
    (Over.mul_left_pullback_fst U.property.fromSpec G) I hI
  -- `isHopfIdeal_ideal_top` is about `(pullback G.hom _).asOver (Spec Γ(X, U))`. This is the plain
  -- form by definition (`OverClass.asOver_left`, `OverClass.asOver_hom`, `Over.pullback_obj_left`,
  -- `Over.pullback_obj_hom`, `Scheme.Hom.pullback_Spec_over`), with the same group structure
  -- (`Over.grpObjAsOverPullbackSpec`). As `h` is about `G'`, the units are compared too
  -- (`Functor.mapGrp_obj_grp_one`).
  exact isHopfIdeal_ideal_top (R := Γ(X, U.val)) _ h

end AlgebraicGeometry.Scheme.IdealSheafData
