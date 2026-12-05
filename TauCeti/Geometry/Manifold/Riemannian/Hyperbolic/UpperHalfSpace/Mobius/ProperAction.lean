/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Basic
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.GroupAction.Transitive
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Properness of the Möbius action on hyperbolic three-space

Every discrete subgroup of `PSL(2, ℂ)` acts properly discontinuously on hyperbolic three-space.
Indeed, the joint action is continuous and transitive, and the stabilizer of the base point is
the compact image of `SU(2)`. The orbit-stabilizer homeomorphism therefore identifies the orbit
map with the proper projection onto the quotient by a compact subgroup.

As in Mathlib's `UpperHalfPlane.instProperSMul` for the hyperbolic plane, properness of one orbit
map gives properness of the whole action.
-/

public section

open scoped MatrixGroups
open Matrix

namespace TauCeti.UpperHalfSpace

/-- The denominator of the Möbius action depends continuously on the matrix and the point. -/
@[fun_prop]
theorem continuous_denom : Continuous fun p : SL(2, ℂ) × UpperHalfSpace ℂ ↦ denom p.1 p.2 := by
  have hc := (isOpenEmbedding_coe (E := ℂ)).continuous
  have ht := (contMDiff_height (E := ℂ)).continuous
  simp only [denom_def]
  fun_prop

/-- The Möbius action is jointly continuous in the matrix and the point of three-space. -/
instance : ContinuousSMul SL(2, ℂ) (UpperHalfSpace ℂ) where
  continuous_smul := by
    apply isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    have hc := (isOpenEmbedding_coe (E := ℂ)).continuous
    have ht := (contMDiff_height (E := ℂ)).continuous
    -- In the product topology it suffices to check the horizontal and height coordinates.
    apply (WithLp.prod_continuous_toLp 2 ℂ ℝ).comp
    refine Continuous.prodMk (f := fun p : SL(2, ℂ) × UpperHalfSpace ℂ ↦
      ((p.1 • p.2 : UpperHalfSpace ℂ) : WithLp 2 (ℂ × ℝ)).fst)
      (g := fun p ↦ ((p.1 • p.2 : UpperHalfSpace ℂ) : WithLp 2 (ℂ × ℝ)).snd) ?_ ?_
    · simp only [fst_smul]
      fun_prop (disch := simp [denom_ne_zero])
    · simp only [snd_coe, height_smul]
      fun_prop (disch := simp [denom_ne_zero])

/-- Joint continuity descends to the projective Möbius action. -/
instance : ContinuousSMul PSL(2, ℂ) (UpperHalfSpace ℂ) where
  continuous_smul := by
    apply (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff.mp
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, pslMk_smul] using
      (continuous_smul : Continuous fun p : SL(2, ℂ) × UpperHalfSpace ℂ ↦ p.1 • p.2)

/-- The projective Möbius action on hyperbolic three-space is proper. -/
instance : ProperSMul PSL(2, ℂ) (UpperHalfSpace ℂ) := by
  have : LocallyCompactSpace (UpperHalfSpace ℂ) := isOpenEmbedding_coe.locallyCompactSpace
  apply MulAction.properSMul_of_proper_orbitMap (x := basePoint)
  have hK : IsCompact (MulAction.stabilizer PSL(2, ℂ) (basePoint : UpperHalfSpace ℂ) :
      Set PSL(2, ℂ)) := by
    rw [stabilizer_basePoint]
    exact specialUnitaryGroup.isCompact_range_toPSL
  let e := quotientStabilizerHomeomorphOfSigmaCompact PSL(2, ℂ) (basePoint : UpperHalfSpace ℂ)
  simpa only [e, Function.comp_def, quotientStabilizerHomeomorphOfSigmaCompact_mk] using
    e.isProperMap.comp (QuotientGroup.isProperMap_mk_of_isCompact hK)

/-- Every discrete subgroup of `PSL(2, ℂ)` acts properly discontinuously on hyperbolic
three-space. -/
instance (Γ : Subgroup PSL(2, ℂ)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ) := by
  have : IsClosed (Γ : Set PSL(2, ℂ)) := Subgroup.isClosed_of_discreteTopology
  rw [properlyDiscontinuousSMul_iff_properSMul]
  infer_instance

end TauCeti.UpperHalfSpace
