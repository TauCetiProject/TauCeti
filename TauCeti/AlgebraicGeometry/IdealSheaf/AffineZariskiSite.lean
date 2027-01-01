/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-!
# The ideals of an ideal sheaf on the small affine Zariski site

An ideal sheaf `I` on a scheme `Y` is given by its ideals of sections over the affine opens of `Y`.
This file indexes these ideals by the small affine Zariski site of `Y`, on which Mathlib glues
schemes affine over `Y` from presheaves of rings.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.idealOn I U`: the ideal `I(U)` of `Γ(Y, U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.idealOn_le_comap`: restriction maps `I(V)` into `I(U)`.
-/

public section

open CategoryTheory
open AlgebraicGeometry.Scheme.AffineZariskiSite

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {Y : Scheme.{u}} (I : Y.IdealSheafData)

/-- The ideal of sections of an ideal sheaf over an affine open, indexed by the small affine
Zariski site. -/
abbrev idealOn (U : Y.AffineZariskiSite) : Ideal Γ(Y, U.toOpens) :=
  I.ideal ⟨U.toOpens, U.property⟩

/-- Restriction maps the ideal of sections over an affine open into that over a smaller one. -/
lemma idealOn_le_comap {U V : Y.AffineZariskiSite} (i : U ⟶ V) :
    I.idealOn V ≤ (I.idealOn U).comap (Y.presheaf.map (homOfLE (toOpens_mono i.le)).op).hom :=
  I.ideal_le_comap_ideal (U := ⟨U.toOpens, U.property⟩) (V := ⟨V.toOpens, V.property⟩)
    (toOpens_mono i.le)

end AlgebraicGeometry.Scheme.IdealSheafData
