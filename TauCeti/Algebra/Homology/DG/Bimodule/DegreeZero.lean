/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.Category

/-!
# Ordinary bimodules in cohomological degree zero

The original bimodule actions give a DG bimodule over the trivially graded algebra.
-/

public section

namespace TauCeti.DGBimoduleCat

universe v u w

variable (k : Type v) (S : Type u) (V : Type w) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "hS" => isDGAlgebra_zero (trivialGrading k S)

/-- Place an ordinary bimodule, with its given left and right actions, in degree zero. -/
abbrev ofBimodule : DGBimoduleCat.{v, u, u, w} hS hS :=
  of (ℳ := trivialGrading k V) (dM := 0)
    { toIsDGLeftModule := isDGLeftModule_zero _ _
      leibniz_right := fun _ _ ↦ by simp }

/-- The DG bimodule associated to an ordinary bimodule is concentrated in degree zero. -/
theorem isConcentratedInDegreeZero_ofBimodule :
    (ofBimodule k S V).toDGRightModuleCat.IsConcentratedInDegreeZero :=
  DGRightModuleCat.isConcentratedInDegreeZero_iff.2 fun _ hp ↦ trivialGrading_eq_bot k V hp

end TauCeti.DGBimoduleCat
