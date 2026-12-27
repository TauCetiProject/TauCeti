/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.Slope
import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology

/-!
# Integral homology of a boundary torus

Transporting the standard torus coordinates gives a basis of the first homology of any
boundary torus.
-/

public section

open CategoryTheory AlgebraicTopology Module

namespace TauCeti.BoundaryTorus

/-- The first homology of a boundary torus has a basis indexed by two coordinates. -/
theorem nonempty_firstHomology_basis {T : BoundaryTorus} :
    Nonempty (Basis (Fin 2) ℤ T.firstHomology) := by
  obtain ⟨e⟩ := T.parametrization
  let F := (singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  exact ⟨.ofEquivFun ((F.mapIso (TopCat.isoOfHomeo e)).toLinearEquiv.trans
    (torusFirstHomologyEquiv (fun _ ↦ 1) (fun _ ↦ one_ne_zero)))⟩

end TauCeti.BoundaryTorus
