/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.InnerProductSpace.StrongStarTopology
import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# The spatial action of a unitary representation on a von Neumann algebra

If conjugation by each `U g` maps `M` into itself, conjugation by `U g⁻¹` gives the
reverse inclusion. Hence `M.spatialAction` restricts conjugation to an action by normal
star-automorphisms of `M`. A strongly continuous representation gives strong-star
continuous orbits, even without continuity of inversion in the parameter group.

This generalizes the action on the double commutant of a covariant representation,
`TauCeti.CStarAction.CovariantRepresentation.vonNeumannAction`. In that case covariance
ensures that conjugation preserves the range of the coefficient representation.
-/

namespace VonNeumannAlgebra

open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) {G : Type*} [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H))
    (hstable : ∀ g, Set.MapsTo (U g).conjStarAlgEquiv (M : Set _) (M : Set _))

include hstable in
/-- One-sided invariance at every group element gives setwise equality under conjugation. -/
public theorem mapLinearIsometryEquiv_eq_self_of_mapsTo (g : G) :
    mapLinearIsometryEquiv (U g) M = M := by
  apply le_antisymm
  · rw [← SetLike.coe_subset_coe, coe_mapLinearIsometryEquiv]
    exact (hstable g).image_subset
  · intro y hy
    rw [mem_mapLinearIsometryEquiv, ← LinearIsometryEquiv.inv_def, ← map_inv]
    exact hstable g⁻¹ hy

/-- The action of `G` on `M` by conjugation with the implementing unitaries `U g`. -/
public noncomputable def spatialAction :
    G →* (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra) :=
  MonoidHom.mk' (G := M ≃⋆ₐ[ℂ] M)
    (fun g => (equivMapLinearIsometryEquiv (U g) M).trans
      (equivOfEq (M.mapLinearIsometryEquiv_eq_self_of_mapsTo U hstable g))) fun g h => by
    ext a
    simp [LinearIsometryEquiv.mul_def, LinearIsometryEquiv.conjStarAlgEquiv_trans]

/-- The underlying operator of the spatial action is the conjugated operator. -/
@[simp, norm_cast]
public theorem coe_spatialAction_apply (g : G) (a : M.toStarSubalgebra) :
    (M.spatialAction U hstable g a : H →L[ℂ] H) = (U g).conjStarAlgEquiv a :=
  (coe_equivOfEq_apply (M.mapLinearIsometryEquiv_eq_self_of_mapsTo U hstable g)
    (equivMapLinearIsometryEquiv (U g) M a)).trans (coe_equivMapLinearIsometryEquiv (U g) M a)

/-- The spatial action on vectors, with the inverse expressed in the parameter group. -/
public theorem spatialAction_apply_apply (g : G) (a : M.toStarSubalgebra) (v : H) :
    (M.spatialAction U hstable g a).val v = U g (a.val (U g⁻¹ v)) := by
  rw [coe_spatialAction_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, map_inv,
    LinearIsometryEquiv.inv_def]

/-- Each automorphism is normal, preserving every existing supremum in the Loewner order. -/
public theorem isLUB_image_spatialAction (g : G) {S : Set M.toStarSubalgebra}
    {a : M.toStarSubalgebra} (ha : IsLUB S a) :
    IsLUB (M.spatialAction U hstable g '' S) (M.spatialAction U hstable g a) :=
  (OrderIso.ofClass (M.spatialAction U hstable g)).isLUB_image'.mpr ha

/-- Strong continuity of the implementing unitaries gives strong-star continuous orbits. -/
public theorem continuous_ofCLM_spatialAction [TopologicalSpace G]
    (hcont : ∀ v, Continuous fun g => U g v) (a : M.toStarSubalgebra) :
    Continuous fun g => TauCeti.ContinuousLinearMapStrongStar.ofCLM
      (M.spatialAction U hstable g a).val := by
  have hu : Continuous (fun g => (U g).toIsometryEquiv) :=
    IsometryEquiv.continuous_iff.mpr hcont
  have strong (b : M.toStarSubalgebra) (v : H) :
      Continuous fun g => (M.spatialAction U hstable g b).val v := by
    simp_rw [coe_spatialAction_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact hu.eval (b.val.continuous.comp ((IsometryEquiv.continuous_symm.comp hu).eval_const v))
  apply TauCeti.ContinuousLinearMapStrongStar.continuous_of_continuous_apply (strong a)
  intro v
  simpa only [map_star, StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint] using
    strong (star a) v

end VonNeumannAlgebra
