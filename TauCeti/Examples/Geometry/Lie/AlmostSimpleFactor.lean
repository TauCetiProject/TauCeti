/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Geometry.Lie.SpecialLinear.Basic
public import TauCeti.Geometry.Lie.Subgroup.AlmostSimpleFactor.Prod
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Algebra.Lie.Prod.Ideal
import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.Symplectic.SpecialLinear
import TauCeti.Geometry.Lie.Prod

/-!
# The almost-simple factors of `SL₂(ℝ) × SL₂(ℝ)`

The Lie algebra `𝔰𝔩₂(ℝ)` of `SL₂(ℝ)` is simple, so `SL₂(ℝ) × SL₂(ℝ)` has exactly two almost-simple
factors, one in each coordinate, and the Lie algebra of each has real rank `1`.

## Main results

* `TauCeti.Lie.range_almostSimpleFactor_specialLinearGroup_two_prod_self`: the two factors.
* `TauCeti.Lie.ncard_range_almostSimpleFactor_specialLinearGroup_two_prod_self`: there are exactly
  two.
* `TauCeti.Lie.realRank_almostSimpleFactor_specialLinearGroup_two_prod_self`: each has real rank
  `1`.
-/

public section

open LieAlgebra Matrix Matrix.SpecialLinearGroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "SL2" => SpecialLinearGroup (Fin 2) ℝ
local notation "I2" => 𝓘(ℝ, Model (Fin 2) ℝ)

/-- The Lie algebra of `SL₂(ℝ)` is simple. -/
instance isSimple_leftInvariantDerivation_specialLinearGroup_two :
    IsSimple ℝ (LeftInvariantDerivation I2 SL2) :=
  (realLieAlgebraLieEquiv (Fin 2)).isSimple_iff.mpr inferInstance

/-- `SL₂(ℝ)` has one almost-simple factor, its identity component. -/
theorem range_almostSimpleFactor_specialLinearGroup_two :
    Set.range (almostSimpleFactor (I := I2) (G := SL2)) =
      {Subgroup.connectedComponentOfOne SL2} := by
  have : Nonempty {𝔞 : LieIdeal ℝ (LeftInvariantDerivation I2 SL2) // IsAtom 𝔞} :=
    ⟨⟨⊤, isAtom_top⟩⟩
  rw [funext (almostSimpleFactor_eq_connectedComponentOfOne (I := I2) (G := SL2)), Set.range_const]

/-- **The almost-simple factors of `SL₂(ℝ) × SL₂(ℝ)`** are the identity components of the two
coordinate copies of `SL₂(ℝ)`. -/
theorem range_almostSimpleFactor_specialLinearGroup_two_prod_self :
    Set.range (almostSimpleFactor (I := (I2).prod I2) (G := SL2 × SL2)) =
      {(Subgroup.connectedComponentOfOne SL2).prod ⊥,
        (⊥ : Subgroup SL2).prod (Subgroup.connectedComponentOfOne SL2)} := by
  rw [range_almostSimpleFactor_prod, Set.range_comp' (Subgroup.prod · ⊥),
    Set.range_comp' (Subgroup.prod ⊥), range_almostSimpleFactor_specialLinearGroup_two,
    Set.image_singleton, Set.image_singleton, Set.singleton_union]

/-- `SL₂(ℝ) × SL₂(ℝ)` has exactly two almost-simple factors. -/
theorem ncard_range_almostSimpleFactor_specialLinearGroup_two_prod_self :
    (Set.range (almostSimpleFactor (I := (I2).prod I2) (G := SL2 × SL2))).ncard = 2 := by
  rw [range_almostSimpleFactor_specialLinearGroup_two_prod_self, Set.ncard_pair]
  intro h
  -- The identity component of `SL₂(ℝ)` is an almost-simple factor, so it is nontrivial.
  obtain ⟨𝔞, h𝔞⟩ := range_almostSimpleFactor_specialLinearGroup_two.ge
    (Set.mem_singleton (Subgroup.connectedComponentOfOne SL2))
  refine almostSimpleFactor_ne_bot 𝔞 (h𝔞.trans (eq_bot_iff.mpr fun g hg ↦ ?_))
  have hg' := h.le (Subgroup.mem_prod.mpr ⟨hg, Subgroup.one_mem ⊥⟩ :
    (g, (1 : SL2)) ∈ (Subgroup.connectedComponentOfOne SL2).prod ⊥)
  exact (Subgroup.mem_prod.mp hg').1

/-- Each almost-simple factor of `SL₂(ℝ) × SL₂(ℝ)` has real rank `1`. -/
theorem realRank_almostSimpleFactor_specialLinearGroup_two_prod_self
    (𝔞 : {𝔞 : LieIdeal ℝ (LeftInvariantDerivation ((I2).prod I2) (SL2 × SL2)) // IsAtom 𝔞}) :
    realRank (lieSubalgebraOfSubgroup (I := (I2).prod I2) (almostSimpleFactor 𝔞)) = 1 := by
  rw [lieSubalgebraOfSubgroup_almostSimpleFactor]
  let e := prodLieEquiv (I := I2) (G := SL2) (I' := I2) (G' := SL2)
  let J := 𝔞.val.comap e.symm.toLieHom
  have hJ : (𝔞.val : LieSubalgebra ℝ _).map e.toLieHom = J := by
    ext x
    rw [LieSubalgebra.mem_map, LieIdeal.mem_toLieSubalgebra, LieIdeal.mem_comap]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (e.symm_apply_apply y).symm ▸ hy,
      fun hx ↦ ⟨_, hx, e.apply_symm_apply x⟩⟩
  let e' : 𝔞.val ≃ₗ⁅ℝ⁆ J := e.ofSubalgebras _ _ hJ
  have : IsSimple ℝ J := e'.isSimple_iff.mp (IsSemisimple.isSimple_of_isAtom _ 𝔞.property)
  have h : realRank (LeftInvariantDerivation I2 SL2) = 1 := by
    rw [realRank_congr (realLieAlgebraLieEquiv (Fin 2)), realRank_sl 1]
  refine (realRank_congr e').trans ?_
  rcases J.nonempty_equiv_left_or_right with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;> rw [realRank_congr f, h]

end TauCeti.Lie
