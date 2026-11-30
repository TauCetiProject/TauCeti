/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Affine
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Henselian
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LocalSite

/-!
# Small Nisnevich cohomology of henselian local spectra

The small Nisnevich site of a henselian local spectrum is local, so its positive-degree
cohomology vanishes with arbitrary abelian coefficients.

## References

* Morel and Voevodsky, *A¹-homotopy theory of schemes*, §3.1, Proposition 1.8, for the field case.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace CommRingCat

/-- Every abelian sheaf on the small Nisnevich site of a henselian local spectrum has zero
cohomology in each positive degree. -/
theorem subsingleton_smallNisnevich_H_succ (R : CommRingCat.{u}) [HenselianLocalRing R]
    (F : Sheaf (Spec R).smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (Sheaf.H F (n + 1)) :=
  F.subsingleton_H_succ_of_isLocalSite n

end CommRingCat
