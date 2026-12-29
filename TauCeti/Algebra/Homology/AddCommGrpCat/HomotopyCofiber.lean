/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Mapping cones of complexes of abelian groups

Let `φ : K ⟶ L` be a morphism of homological complexes of abelian groups. An element `x` of the
mapping cone `homotopyCofiber φ` has the coordinates `fstX x` in `K` and `sndX x` in `L`. Those of
its differential are `-d (fstX x)` (`HomologicalComplex.homotopyCofiber.addCommGrpCat_d_fstX_apply`)
and `φ (fstX x) + d (sndX x)`
(`HomologicalComplex.homotopyCofiber.addCommGrpCat_d_sndX_apply`). These are the `AddCommGrpCat`
counterparts of the lemmas for complexes of modules in
`TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber`.
-/

public section

open CategoryTheory

namespace HomologicalComplex.homotopyCofiber

variable {ι : Type*} {c : ComplexShape ι} [DecidableRel c.Rel]
  {K L : HomologicalComplex AddCommGrpCat c} (φ : K ⟶ L) [HasHomotopyCofiber φ]

/-- The coordinate in `K` of the differential of an element of the mapping cone. -/
theorem addCommGrpCat_d_fstX_apply {i j k : ι} (hij : c.Rel i j) (hjk : c.Rel j k)
    (x : (homotopyCofiber φ).X i) :
    (fstX φ j k hjk).hom (((homotopyCofiber φ).d i j).hom x) =
      -(K.d j k).hom ((fstX φ i j hij).hom x) :=
  congr(($(d_fstX φ i j k hij hjk)).hom x)

/-- The coordinate in `L` of the differential of an element of the mapping cone. -/
theorem addCommGrpCat_d_sndX_apply {i j : ι} (hij : c.Rel i j) (x : (homotopyCofiber φ).X i) :
    (sndX φ j).hom (((homotopyCofiber φ).d i j).hom x) =
      (φ.f j).hom ((fstX φ i j hij).hom x) + (L.d i j).hom ((sndX φ i).hom x) :=
  congr(($(d_sndX φ i j hij)).hom x)

end HomologicalComplex.homotopyCofiber
