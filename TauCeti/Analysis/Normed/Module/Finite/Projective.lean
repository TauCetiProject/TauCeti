/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Norms on finite projective modules

A finite projective module over a normed ring is a summand of a finite power of the ring.
The induced norm gives the module topology independently of the splitting. This needs neither
a noetherian hypothesis nor a Tate topology on the ring.
-/

public section

/-- A finite projective module over a normed ring admits a norm inducing its module topology.
Pull back a finite product norm along a linear section of a finite free presentation. -/
theorem Module.Finite.exists_norm_of_projective (R M : Type*) [NormedRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ p : AddGroupNorm M, let := p.toNormedAddCommGroup
      IsModuleTopology R M := by
  obtain ⟨n, f, g, -, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hf : @Continuous _ _ _ (moduleTopology R M) f := by
    let := moduleTopology R M
    have := ModuleTopology.continuousAdd R M
    exact IsModuleTopology.continuous_of_linearMap f
  let := NormedAddCommGroup.induced M (Fin n → R) g hg
  let p := normAddGroupNorm M
  refine ⟨p, ?_⟩
  let := p.toNormedAddCommGroup
  have hn (x : M) : ‖x‖ = ‖g x‖ := rfl
  have : IsBoundedSMul R M := .of_norm_smul_le fun r x ↦ by
    rw [hn, map_smul, hn]
    exact norm_smul_le r (g x)
  apply IsModuleTopology.of_continuous_id
  have hgc : Continuous g := (AddMonoidHomClass.isometry_of_norm g fun x ↦ (hn x).symm).continuous
  have heq : f ∘ g = id := congr(↑$hfg)
  rw [← heq]
  exact @Continuous.comp M (Fin n → R) M _ _ (moduleTopology R M) g f hf hgc
