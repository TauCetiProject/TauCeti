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
import TauCeti.Analysis.Complex.Fuchsian.LimitSet.Cocompact
import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry.Quotient.Homotopy

/-!
# Homotopy rigidity of Fuchsian quotients

An isometric self-equivalence of the hyperbolic quotient of a discrete torsion-free
subgroup of `PSL(2, ℝ)` with at least three limit points is the identity if it is
homotopic to the identity. The centralizing projective lift must be the identity in
the full `PGL(2, ℝ)`.

A compact metric space isometric to such a quotient has the same rigidity property. Compactness
implies that the limit set is the entire ideal boundary.

## Main results

* `IsometryEquiv.eq_refl_of_homotopic_id_of_three_le_encard_limitSet` gives rigidity on the
  quotient.
* `IsometryEquiv.eq_refl_of_homotopic_id_of_hyperbolicQuotient` gives rigidity on any compact metric
  space isometric to the quotient.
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
  obtain ⟨a, ha, hLift⟩ := e.exists_pgl_lift_mem_centralizer_of_homotopic_id he
  have ha1 : a = 1 := by
    rwa [Γ.centralizer_map_toPGL_eq_bot_of_three_le_encard_limitSet hΓ, Subgroup.mem_bot] at ha
  calc
    e = 1 := by
      ext q
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      simpa only [ha1, one_smul, IsometryEquiv.coe_one, id_eq] using (hLift z).symm
    _ = IsometryEquiv.refl _ := rfl

/-- A self-isometry of a compact metric space is the identity if it is homotopic to the identity
and the space is isometric to the quotient of the upper half-plane by a discrete torsion-free
subgroup of `PSL(2, ℝ)`. -/
theorem IsometryEquiv.eq_refl_of_homotopic_id_of_hyperbolicQuotient
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (f : X ≃ᵢ X) (e : X ≃ᵢ MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ)
    (hf : (ContinuousMap.ofClass f).Homotopic (ContinuousMap.id X)) :
    f = IsometryEquiv.refl X := by
  let q := (e.symm.trans f).trans e
  let a := e.toHomeomorph
  have hq : (ContinuousMap.ofClass q).Homotopic (ContinuousMap.id _) := by
    -- Write `ContinuousMap.ofClass q` as the composition of the continuous maps of its factors
    -- so that `ContinuousMap.Homotopic.comp` applies to `hf`.
    change (a.toContinuousMap.comp ((ContinuousMap.ofClass f).comp
      a.symm.toContinuousMap)).Homotopic (ContinuousMap.id _)
    simpa only [ContinuousMap.id_comp, Homeomorph.toContinuousMap_comp_symm] using
      (ContinuousMap.Homotopic.refl a.toContinuousMap).comp
        (hf.comp (ContinuousMap.Homotopic.refl a.symm.toContinuousMap))
  let : CompactSpace (MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ) := a.compactSpace
  have hΓ : 3 ≤ Γ.limitSet.encard := by
    rw [Γ.limitSet_eq_univ_of_compactSpace_orbitRelQuotient, Set.encard_univ,
      ENat.card_eq_top_of_infinite]
    exact le_top
  have hqRefl := q.eq_refl_of_homotopic_id_of_three_le_encard_limitSet hq hΓ
  refine IsometryEquiv.ext fun x ↦ e.injective ?_
  calc
    e (f x) = q (e x) := by
      simp only [q, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]
    _ = e x := DFunLike.congr_fun hqRefl (e x)
