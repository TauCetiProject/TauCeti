/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.LowDimTopology.DehnSurgery.Slope
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology

/-!
# Integral homology of a boundary torus

Transporting the standard torus coordinates gives a basis of the first homology of any
boundary torus. A homeomorphism of boundary tori has unit degree on second homology.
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

open ContinuousMap (singularHomologyMap singularHomologyMap_eq_singularHomologyFunctor_map)

/-- A homeomorphism of boundary tori has degree a unit of the integers, hence either one or
minus one in any chosen orientations. -/
theorem isUnit_singularHomologyMap_fundamentalClass (T : BoundaryTorus) {U : BoundaryTorus}
    (o : T.secondHomology ≃ₗ[ℤ] ℤ) (o' : U.secondHomology ≃ₗ[ℤ] ℤ)
    (f : T.carrier ≃ₜ U.carrier) :
    IsUnit (o' (singularHomologyMap ℤ 2 f.toContinuousMap (o.symm 1))) := by
  rw [singularHomologyMap_eq_singularHomologyFunctor_map]
  let F := (singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  let e : ℤ ≃ₗ[ℤ] ℤ :=
    (o.symm.trans (F.mapIso (TopCat.isoOfHomeo f)).toLinearEquiv).trans o'
  exact ModuleCat.isUnit_apply_one_of_isIso e.toModuleIso.hom

end TauCeti.BoundaryTorus
