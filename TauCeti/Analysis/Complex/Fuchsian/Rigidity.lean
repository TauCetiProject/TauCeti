/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LimitSet
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import TauCeti.Analysis.Complex.Fuchsian.Centralizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry.Quotient.Homotopy

/-!
# Homotopy rigidity of Fuchsian quotients

An isometric self-equivalence of the hyperbolic quotient of a discrete torsion-free
subgroup of `PSL(2, ℝ)` with at least three limit points is the identity if it is
homotopic to the identity. The centralizing projective lift must be the identity in
the full `PGL(2, ℝ)`.
-/

public section

open UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups

/-- A discrete torsion-free Fuchsian group with at least three limit points has no nonidentity
quotient isometry homotopic to the identity. The quotient is by its image in `PGL(2, ℝ)`. -/
theorem IsometryEquiv.eq_refl_of_homotopic_id_of_three_le_encard_limitSet
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ ≃ᵢ
      MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ)
    (he : (ContinuousMap.ofClass e).Homotopic (ContinuousMap.id _))
    (hΓ : 3 ≤ Γ.limitSet.encard) : e = IsometryEquiv.refl _ := by
  have : DiscreteTopology (Γ.map toPGL) :=
    (isOpenEmbedding_toPGL.isEmbedding.homeomorphImage (Γ : Set PSL(2, ℝ))).discreteTopology
  have : IsMulTorsionFree (Γ.map toPGL) :=
    let m := (Γ.equivMapOfInjective toPGL toPGL_injective).symm
    m.injective.isMulTorsionFree m.toMonoidHom
  obtain ⟨a, ha, hLift⟩ := e.exists_pgl_lift_mem_centralizer_of_homotopic_id he
  have ha1 : a = 1 := by
    rwa [Γ.centralizer_map_toPGL_eq_bot_of_three_le_encard_limitSet hΓ, Subgroup.mem_bot] at ha
  ext q
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  change e ⟦z⟧ = ⟦z⟧
  simpa only [ha1, one_smul] using (hLift z).symm
