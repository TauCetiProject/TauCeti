/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Algebra.Lie.Derivation.NormedExp
public import TauCeti.Topology.Algebra.Lie.Automorphism
import TauCeti.Analysis.Normed.Algebra.Derivation.Exponential
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Topology.Algebra.Group.Connected

/-!
# The identity component of the automorphism group of a real Lie algebra

Let `L` be a finite-dimensional real Lie algebra. Its automorphism group `Aut(L) = L ≃ₗ⁅ℝ⁆ L` is a
closed subgroup of `GL(L)` (`TauCeti.isClosedEmbedding_toLinearEquivMonoidHom`), with Lie algebra
the derivations of `L`: the one-parameter group `t ↦ exp (t D)` of an endomorphism `D` consists of
automorphisms exactly when `D` is a derivation. By the closed-subgroup theorem every automorphism
close to the identity is `exp D` for a derivation `D`, so the exponentials of the derivations, which
are joined to `1` by the paths `t ↦ exp (t D)`, generate the identity component of `Aut(L)`.

The exponential of a derivation is `LieDerivation.normedExp`.

## Main results

* `LieDerivation.continuous_normedExp_smul`: the one-parameter group `t ↦ exp (t D)` is continuous.
* `LieDerivation.normedExp_mem_connectedComponentOfOne`: `exp D` lies in the identity component.
* `LieDerivation.range_normedExp_mem_nhds_one`: every automorphism close to `1` is the exponential
  of a derivation.
* `LieDerivation.closure_range_normedExp_eq_connectedComponentOfOne`: the exponentials of the
  derivations generate the identity component of `Aut(L)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §2.
-/

public section

open Module Topology TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace LieDerivation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-! ### Automorphisms as units of a normed algebra -/

section Units

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear equivalence `e` of `L` with a normed space `E` identifies the endomorphisms of `L`
with the operators on `E`. -/
private noncomputable def endEquiv (e : L ≃ₗ[ℝ] E) : Module.End ℝ L ≃ₜ* (E →L[ℝ] E) where
  __ := ((e.conjAlgEquiv ℝ).trans (Module.End.toContinuousLinearMap E)).toMulEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap
    ((e.conjAlgEquiv ℝ).trans (Module.End.toContinuousLinearMap E)).toLinearMap
  continuous_invFun := by
    have : IsTopologicalAddGroup (Module.End ℝ L) := inferInstance
    have : ContinuousSMul ℝ (Module.End ℝ L) := IsModuleTopology.toContinuousSMul ℝ _
    exact LinearMap.continuous_of_finiteDimensional
      ((e.conjAlgEquiv ℝ).trans (Module.End.toContinuousLinearMap E)).symm.toLinearMap

/-- The automorphisms of `L` as units of the normed algebra of operators on `E`. -/
private noncomputable def autToUnits (e : L ≃ₗ[ℝ] E) : (L ≃ₗ⁅ℝ⁆ L) →* (E →L[ℝ] E)ˣ :=
  (Units.mapContinuousMulEquiv (endEquiv e)).toMulEquiv.toMonoidHom.comp <|
    (generalLinearContinuousMulEquiv (K := ℝ) (V := L)).symm.toMulEquiv.toMonoidHom.comp
      LieEquiv.toLinearEquivMonoidHom

private theorem autToUnits_apply (e : L ≃ₗ[ℝ] E) (g : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    (autToUnits e g : E →L[ℝ] E) (e x) = e (g x) := by
  have h : (autToUnits e g : E →L[ℝ] E) = endEquiv e (g : L →ₗ[ℝ] L) := by
    rw [← LieEquiv.toLinearEquivMonoidHom_apply, ← coe_generalLinearContinuousMulEquiv_symm_apply]
    rfl
  rw [h]
  exact congrArg (fun y ↦ e (g y)) (e.symm_apply_apply x)

private theorem isClosedEmbedding_autToUnits (e : L ≃ₗ[ℝ] E) : IsClosedEmbedding (autToUnits e) :=
  (Units.mapContinuousMulEquiv (endEquiv e)).toHomeomorph.isClosedEmbedding.comp <|
    (generalLinearContinuousMulEquiv (K := ℝ) (V := L)).symm.toHomeomorph.isClosedEmbedding.comp <|
      isClosedEmbedding_toLinearEquivMonoidHom ℝ L

/-- The unit of `exp D` is the exponential of the operator on `E` corresponding to `D`. -/
private theorem autToUnits_normedExp (e : L ≃ₗ[ℝ] E) [CompleteSpace E] (D : LieDerivation ℝ L L)
    {A : E →L[ℝ] E} (hA : ∀ x, A (e x) = e (D x)) : autToUnits e D.normedExp = expUnit A := by
  refine Units.ext (ContinuousLinearMap.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [autToUnits_apply, expUnit_coe, D.linearEquiv_normedExp_apply e hA]

/-- An operator on `E` whose exponential line consists of automorphisms of `L` corresponds to a
derivation of `L`. -/
private theorem exists_forall_apply_eq_of_forall_expUnit_smul_mem (e : L ≃ₗ[ℝ] E) [CompleteSpace E]
    {A : E →L[ℝ] E} (hA : ∀ t : ℝ, expUnit (t • A) ∈ (autToUnits e).range) :
    ∃ D : LieDerivation ℝ L L, ∀ x, A (e x) = e (D x) := by
  -- The bracket, as a continuous bilinear map on `E`.
  let β : E →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : Module.End ℝ E ≃ₗ[ℝ] (E →L[ℝ] E)).toLinearMap ∘ₗ
      e.conj.toLinearMap ∘ₗ (LieAlgebra.ad ℝ L : L →ₗ[ℝ] Module.End ℝ L) ∘ₗ e.symm.toLinearMap)
  have hβ (x y : L) : β (e x) (e y) = e ⁅x, y⁆ := by simp [β, LinearEquiv.conj_apply]
  have hleib (x y : L) : A (β (e x) (e y)) = β (A (e x)) (e y) + β (e x) (A (e y)) := by
    refine ContinuousLinearMap.leibniz_of_forall_exp_smul_apply_apply β fun t ↦ ?_
    obtain ⟨g, hg⟩ := hA t
    have h (z : L) : NormedSpace.exp (t • A) (e z) = e (g z) := by
      rw [← autToUnits_apply, hg, expUnit_coe]
    rw [hβ, h, h, h, hβ, LieEquiv.map_lie]
  let D₀ : L →ₗ[ℝ] L := e.symm.toLinearMap ∘ₗ (A : E →ₗ[ℝ] E) ∘ₗ e.toLinearMap
  have hD₀ (x : L) : A (e x) = e (D₀ x) := by simp [D₀]
  refine ⟨⟨D₀, fun x y ↦ e.injective ?_⟩, hD₀⟩
  rw [← hD₀, ← hβ, hleib, hD₀, hD₀, hβ, hβ, ← map_add, ← lie_skew (D₀ x) y, neg_add_eq_sub]

end Units

/-! ### The identity component -/

/-- The one-parameter group `t ↦ exp (t D)` of automorphisms generated by a derivation is
continuous. -/
theorem continuous_normedExp_smul (D : LieDerivation ℝ L L) :
    Continuous fun t : ℝ ↦ (t • D).normedExp := by
  let e := (finBasis ℝ L).equivFun
  let A := endEquiv e (D : L →ₗ[ℝ] L)
  have hA (x : L) : A (e x) = e (D x) := congrArg (fun y ↦ e (D y)) (e.symm_apply_apply x)
  rw [(isClosedEmbedding_autToUnits e).isEmbedding.continuous_iff]
  have h : (autToUnits e ∘ fun t : ℝ ↦ (t • D).normedExp) = fun t : ℝ ↦ expUnit (t • A) :=
    funext fun t ↦ autToUnits_normedExp e (t • D) fun x ↦ by simp [hA]
  rw [h]
  exact continuous_expUnit.comp (continuous_id.smul continuous_const)

/-- The exponential of a derivation lies in the identity component of the automorphism group: the
path `t ↦ exp (t D)` joins `1` to `exp D`. -/
theorem normedExp_mem_connectedComponentOfOne (D : LieDerivation ℝ L L) :
    D.normedExp ∈ Subgroup.connectedComponentOfOne (L ≃ₗ⁅ℝ⁆ L) := by
  rw [Subgroup.mem_connectedComponentOfOne_iff]
  exact (isPreconnected_range D.continuous_normedExp_smul).subset_connectedComponent
    ⟨0, by simp [LieEquiv.one_eq_refl]⟩ ⟨1, by simp⟩

variable (L) in
/-- **Every automorphism of a real Lie algebra close to the identity is the exponential of a
derivation**, by the closed-subgroup theorem. -/
theorem range_normedExp_mem_nhds_one :
    Set.range (normedExp : LieDerivation ℝ L L → L ≃ₗ⁅ℝ⁆ L) ∈ 𝓝 1 := by
  let e := (finBasis ℝ L).equivFun
  have hΦ := isClosedEmbedding_autToUnits e
  have hcont : Continuous (autToUnits e).rangeRestrict := hΦ.continuous.subtype_mk _
  have hone : Filter.Tendsto (autToUnits e).rangeRestrict (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using hcont.tendsto 1
  refine Filter.mem_of_superset (hone.eventually
    ((autToUnits e).range.eventually_exists_expUnit_of_isClosed hΦ.isClosed_range)) ?_
  rintro g ⟨A, hA, hAg⟩
  obtain ⟨D, hD⟩ := exists_forall_apply_eq_of_forall_expUnit_smul_mem e
    (Subgroup.mem_linearLieAlgebra_iff.mp hA)
  exact ⟨D, hΦ.injective ((autToUnits_normedExp e D hD).trans hAg)⟩

variable (L) in
/-- **The exponentials of the derivations generate the identity component of the automorphism
group** of a finite-dimensional real Lie algebra. -/
theorem closure_range_normedExp_eq_connectedComponentOfOne :
    Subgroup.closure (Set.range (normedExp : LieDerivation ℝ L L → L ≃ₗ⁅ℝ⁆ L)) =
      Subgroup.connectedComponentOfOne (L ≃ₗ⁅ℝ⁆ L) :=
  Subgroup.closure_eq_connectedComponentOfOne_of_mem_nhds_one_of_subset
    (range_normedExp_mem_nhds_one L)
    (Set.range_subset_iff.mpr normedExp_mem_connectedComponentOfOne)

end LieDerivation
