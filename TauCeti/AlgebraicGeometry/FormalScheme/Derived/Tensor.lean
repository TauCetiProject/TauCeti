/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.AlgebraicGeometry.FormalScheme.Modules

/-!
# The derived tensor product of modules on a formal scheme

For a formal scheme `X`, the K-flat complexes of `𝒪_X`-modules form a left derivability structure
(`TauCeti.FormalScheme.isLeftDerivabilityStructure_kFlat_localizerMorphism`), so the derived tensor
product `TauCeti.derivedTensor X.Modules` exists on the unbounded derived category `D(𝒪_X)`. Every
`𝒪_X`-module has a flat resolution (`TauCeti.FormalScheme.hasFlatResolutions_modules`). Both are the
site-level statements for the structure sheaf of `X`, stated on `X.Modules`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.FormalScheme

variable (X : FormalScheme.{u})

/-- K-flat complexes of `𝒪_X`-modules form a left derivability structure, so the derived tensor
product exists on `D(𝒪_X)`. This is the site-level instance for the structure sheaf of `X`. -/
instance isLeftDerivabilityStructure_kFlat_localizerMorphism :
    (CochainComplex.KFlat.localizerMorphism X.Modules).IsLeftDerivabilityStructure :=
  CochainComplex.KFlat.instIsLeftDerivabilityStructureLocalizerMorphismSheafOfModules
    (R := X.sheaf)

/-- Every `𝒪_X`-module has a flat, K-flat resolution. -/
instance hasFlatResolutions_modules : HasFlatResolutions X.Modules :=
  hasFlatResolutions_sheafOfModules (R := X.sheaf)

end TauCeti.FormalScheme
