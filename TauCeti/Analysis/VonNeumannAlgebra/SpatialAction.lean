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
# The normal action of a unitary group on a stable von Neumann algebra

Conjugation by a strongly continuous unitary group restricts to a normal action
when it carries the algebra into itself at every group element. Applying this
inclusion at the inverse gives equality. Each orbit is strong-star continuous.

The restriction argument adapts Bora Basa's
`OperatorAlgebras.SpatialMaps.StateEquivalence`.
-/

namespace VonNeumannAlgebra

open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {G : Type*} [AddGroup G]

/-- The action of an implementing unitary group restricts to normal star-automorphisms
of a stable algebra. Normality here means preservation of all existing suprema in the
Loewner order. Only pointwise continuity of the unitaries is needed for strong-star
continuity of the orbits, since inversion is continuous on the isometry group. -/
public theorem exists_normal_action_of_stabilizes [TopologicalSpace G] (U : G → H ≃ₗᵢ[ℂ] H)
    (hadd : ∀ s t v, U (s + t) v = U s (U t v))
    (cont : ∀ v, Continuous (fun t => U t v))
    (hstable : ∀ t, Set.MapsTo (U t).conjStarAlgEquiv (M : Set _) (M : Set _)) :
    ∃ σ : G → M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra,
      (∀ t a v, (σ t a).val v = U t (a.val (U (-t) v))) ∧
      (∀ a, σ 0 a = a) ∧ (∀ s t a, σ (s + t) a = σ s (σ t a)) ∧
      (∀ t S a, IsLUB S a → IsLUB (σ t '' S) (σ t a)) ∧
      (∀ a, Continuous fun t => TauCeti.ContinuousLinearMapStrongStar.ofCLM (σ t a).val) := by
  have hzero (v : H) : U 0 v = v := (U 0).injective (by rw [← hadd, zero_add])
  have inv (t : G) : (U t).symm = U (-t) := by
    ext v
    apply (U t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← hadd, add_neg_cancel, hzero]
  have stable (t : G) : mapLinearIsometryEquiv (U t) M = M := by
    apply le_antisymm
    · rw [← SetLike.coe_subset_coe, coe_mapLinearIsometryEquiv]
      exact (hstable t).image_subset
    · intro y hy
      rw [mem_mapLinearIsometryEquiv, inv]
      exact hstable (-t) hy
  let σ (t : G) : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra :=
    (equivMapLinearIsometryEquiv (U t) M).trans (equivOfEq (stable t))
  have eq (t : G) (a : M.toStarSubalgebra) (v : H) : (σ t a).val v = U t (a.val (U (-t) v)) := by
    have he := (coe_equivOfEq_apply (stable t) (equivMapLinearIsometryEquiv (U t) M a)).trans
      (coe_equivMapLinearIsometryEquiv (U t) M a)
    rw [← inv, ← LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact DFunLike.congr_fun he v
  refine ⟨σ, eq, ?_, ?_, fun t _ _ => (OrderIso.ofClass (σ t)).isLUB_image'.mpr, ?_⟩
  · intro a
    exact Subtype.ext (ContinuousLinearMap.ext fun v => by rw [eq, neg_zero, hzero, hzero])
  · intro s t a
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    rw [eq, eq, eq, ← hadd, ← hadd, neg_add_rev]
  · have hu : Continuous (fun t => (U t).toIsometryEquiv) :=
      IsometryEquiv.continuous_iff.mpr cont
    have strong (a : M.toStarSubalgebra) (v : H) : Continuous (fun t => (σ t a).val v) := by
      simp_rw [eq, ← inv]
      exact hu.eval (a.val.continuous.comp ((IsometryEquiv.continuous_symm.comp hu).eval_const v))
    intro a
    apply TauCeti.ContinuousLinearMapStrongStar.continuous_of_continuous_apply (strong a)
    intro v
    simpa only [map_star, StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint] using
      strong (star a) v

end VonNeumannAlgebra
