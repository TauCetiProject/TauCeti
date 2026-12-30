/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Characterization

import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# Discrete condensed and light condensed objects

Every condensed object in the image of `Condensed.discrete` is discrete
(`Condensed.isDiscrete_discrete`), and every light condensed object in the image of
`LightCondensed.discrete` is discrete (`LightCondensed.isDiscrete_discrete`). Both are special
cases of `CategoryTheory.Sheaf.isConstant_constantSheaf_obj`.
-/

public section

universe u

open CategoryTheory

namespace Condensed

/-- Every condensed object of the form `(Condensed.discrete C).obj X` is discrete. -/
instance isDiscrete_discrete {C : Type*} [Category.{u + 1} C]
    [HasWeakSheafify (coherentTopology CompHaus.{u}) C] (X : C) :
    Condensed.IsDiscrete ((Condensed.discrete C).obj X) :=
  -- `Condensed.discrete C` is by definition `constantSheaf (coherentTopology CompHaus) C`.
  inferInstanceAs (((constantSheaf _ C).obj X).IsConstant _)

end Condensed

namespace LightCondensed

/-- Every light condensed object of the form `(LightCondensed.discrete C).obj X` is discrete. -/
instance isDiscrete_discrete {C : Type*} [Category.{u} C]
    [HasSheafify (coherentTopology LightProfinite.{u}) C] (X : C) :
    LightCondensed.IsDiscrete ((LightCondensed.discrete C).obj X) :=
  -- `LightCondensed.discrete C` is by definition
  -- `constantSheaf (coherentTopology LightProfinite) C`.
  inferInstanceAs (((constantSheaf _ C).obj X).IsConstant _)

end LightCondensed
