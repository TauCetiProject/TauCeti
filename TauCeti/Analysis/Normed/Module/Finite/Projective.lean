/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Lemmas
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Norms on finite projective modules

A finite projective module over a normed ring is a summand of a finite power of the ring.
The induced norm gives the module topology independently of the splitting. This needs neither
a noetherian hypothesis nor a Tate topology on the ring.
-/

public section

/-- A finite projective module over a normed ring admits a norm inducing its module topology.
Pull back a finite product norm along a linear section of a finite free presentation. -/
theorem TauCeti.exists_norm_of_finite_projective (R M : Type*) [NormedRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ p : AddGroupNorm M, let := p.toNormedAddCommGroup
      IsModuleTopology R M := by
  obtain ⟨n, f, g, -, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let := NormedAddCommGroup.induced M (Fin n → R) g hg
  let p := normAddGroupNorm M
  refine ⟨p, ?_⟩
  let := p.toNormedAddCommGroup
  have : IsModuleTopology R (LinearMap.range g) := by
    refine IsModuleTopology.submodule_of_retraction _ (g.rangeRestrict.comp f) ?_
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (congrArg g (DFunLike.congr_fun hfg x))
  let e : M →ₗᵢ[R] (Fin n → R) := ⟨g, fun _ ↦ rfl⟩
  exact IsModuleTopology.iso e.equivRange.toContinuousLinearEquiv.symm
