/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility

/-!
# The adjoint action on units of a normed algebra

For the Lie group of units of a complete real normed algebra, the tangent adjoint action is
ordinary algebra conjugation. In finite dimensions, the same formula describes the adjoint on
left-invariant derivations under the canonical identification with the ambient algebra. We obtain
the tangent formula by differentiating exponential equivariance along a line, reusing the already
established compatibility between the abstract Lie-group exponential and the Banach-algebra
exponential.

## Main result

* `tangentAd_units`: on the tangent Lie algebra of the unit group, `tangentAd g x` is
  `g * x * g⁻¹`.
* `unitsLieAlgebraEquiv_Ad`: under the canonical identification with the ambient algebra,
  `Ad g X` is `g * X * g⁻¹`.
* `groupLieAlgebra_units_ad_apply`: the tangent Lie bracket on algebra units is the associative
  commutator.
* `groupLieAlgebraUnitsLieEquiv`: the canonical identification of the tangent Lie algebra with the
  ambient algebra, as a Lie equivalence.
* `coe_mulInvariantExp_smul_one`: the identity of the algebra
  generates the one-parameter subgroup of the positive real scalars.
* `groupLieAlgebraUnitsLieEquiv_mem_center_iff`: the centre of the tangent Lie algebra is the centre
  of the algebra.
* `unitsLieAlgebraLieEquiv`: the canonical units identification as a Lie equivalence.
* `unitsLieAlgebraEquiv_ad`: the units identification transports the abstract adjoint operator to
  the bounded commutator operator.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] TauCeti.normedAlgebraRatOfReal

section Complete

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- On the units of a complete real normed algebra, the tangent adjoint is ordinary conjugation
in the ambient algebra. -/
@[simp high]
theorem tangentAd_units (g : Rˣ) (x : R) :
    tangentAd (I := 𝓘(ℝ, R)) g (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) =
      (g : R) * x * ((g⁻¹ : Rˣ) : R) := by
  let y : R := tangentAd (I := 𝓘(ℝ, R)) g (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
  have hfun :
      (fun t : ℝ => (g : R) *
        (TauCeti.expUnitHom x (Multiplicative.ofAdd t) : R) * ((g⁻¹ : Rˣ) : R)) =
      fun t : ℝ => (TauCeti.expUnitHom y (Multiplicative.ofAdd t) : R) := by
    funext t
    have h := conj_mulInvariantIntegralCurve (I := 𝓘(ℝ, R)) g
      (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (1 : Rˣ) t
    dsimp only at h
    simp only [mul_one, mul_inv_cancel] at h
    rw [← mulInvariantOneParameterSubgroup_apply
      (I := 𝓘(ℝ, R)) (G := Rˣ) (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) t] at h
    rw [← mulInvariantOneParameterSubgroup_apply
      (I := 𝓘(ℝ, R)) (G := Rˣ)
        (tangentAd (I := 𝓘(ℝ, R)) g (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) t] at h
    -- The unit group's Lie algebra is definitionally its model space `R`; expose that
    -- identification so the bundled subgroup equalities can rewrite both sides.
    change g * mulInvariantOneParameterSubgroup
      (I := 𝓘(ℝ, R)) (G := Rˣ) (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
        (Multiplicative.ofAdd t) * g⁻¹ =
      mulInvariantOneParameterSubgroup
        (I := 𝓘(ℝ, R)) (G := Rˣ) (y : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
          (Multiplicative.ofAdd t) at h
    rw [mulInvariantOneParameterSubgroup_eq_expUnitHom,
      mulInvariantOneParameterSubgroup_eq_expUnitHom] at h
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val, y] using congrArg Units.val h
  have hx := TauCeti.hasDerivAt_expUnitHom_val_zero x
  have hy := TauCeti.hasDerivAt_expUnitHom_val_zero y
  have hconj : HasDerivAt
      (fun t : ℝ => (g : R) *
        (TauCeti.expUnitHom x (Multiplicative.ofAdd t) : R) * ((g⁻¹ : Rˣ) : R))
      ((g : R) * x * ((g⁻¹ : Rˣ) : R)) 0 :=
    (HasDerivAt.const_mul (g : R) hx).mul_const (g⁻¹ : Rˣ)
  rw [hfun] at hconj
  exact hy.unique hconj

end Complete

section FiniteDimensional

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

local instance finiteDimensionalCompleteSpaceAdjointUnits : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

/-- The Lie bracket on the tangent Lie algebra of algebra units is the associative commutator. -/
@[simp]
theorem groupLieAlgebra_units_ad_apply (x y : R) :
    (show R from LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
      (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (y : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) =
      x * y - y * x := by
  -- For units the model space, and hence `GroupLieAlgebra`, is definitionally the ambient algebra
  -- `R`; the displayed casts expose that identification to the generic tangent-adjoint theorem.
  let _ : T2Space Rˣ := ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, R) ∞
  have hgeom := hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero
    (I := 𝓘(ℝ, R)) (G := Rˣ)
    (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (y : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
  have hcurve : (fun t : ℝ => show R from tangentAd (I := 𝓘(ℝ, R))
      (mulInvariantExp (I := 𝓘(ℝ, R)) (G := Rˣ)
        (t • (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)))
      (y : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) =
      fun t : ℝ => NormedSpace.exp (t • x) * y * NormedSpace.exp (-(t • x)) := by
    funext t
    rw [tangentAd_units]
    have hexp : mulInvariantExp (I := 𝓘(ℝ, R)) (G := Rˣ)
        (t • (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) = TauCeti.expUnit (t • x) := by
      have h := DFunLike.congr_fun
        (mulInvariantOneParameterSubgroup_eq_expUnitHom (R := R) x)
        (Multiplicative.ofAdd t)
      rw [show (mulInvariantOneParameterSubgroup
        (I := 𝓘(ℝ, R)) (G := Rˣ) (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ))
          (Multiplicative.ofAdd t) =
        mulInvariantExp (I := 𝓘(ℝ, R)) (G := Rˣ)
          (t • (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) from
            mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul
              (I := 𝓘(ℝ, R)) (G := Rˣ) x t] at h
      simpa only [TauCeti.expUnitHom_apply] using h
    rw [hexp]
    simp only [TauCeti.expUnit_coe, ← TauCeti.expUnit_neg, TauCeti.expUnit_coe]
  have hexp : HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • x) * y * NormedSpace.exp (-(t • x)))
      (x * y - y * x) 0 := by
    simpa only [smul_neg] using hasDerivAt_exp_mul_const_mul_exp_neg x y
  have hgeom' : HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • x) * y * NormedSpace.exp (-(t • x)))
      (show R from LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
        (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (y : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) 0 := by
    rw [← hcurve]
    exact hgeom
  exact hgeom'.unique hexp

/-- On the units of a finite-dimensional real normed algebra, the abstract group adjoint is
ordinary conjugation in the ambient algebra. -/
@[simp high]
theorem unitsLieAlgebraEquiv_Ad (g : Rˣ)
    (X : LeftInvariantDerivation 𝓘(ℝ, R) Rˣ) :
    unitsLieAlgebraEquiv (Ad (I := 𝓘(ℝ, R)) g X) =
      (g : R) * unitsLieAlgebraEquiv X * (g⁻¹ : Rˣ) := by
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_Ad
    (I := 𝓘(ℝ, R)) g X
  -- Expose the same definitional identification with `R` to compare the general tangent-space
  -- transport theorem with the units-specific equivalence.
  have hR := congrArg
    (fun x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ ↦ show R from x) h
  have ht := tangentAd_units (R := R) g
    (show R from leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := 𝓘(ℝ, R)) (G := Rˣ)
      BoundarylessManifold.isInteriorPoint X)
  rw [ht] at hR
  simpa only [unitsLieAlgebraEquiv_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply] using hR

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical identification of the tangent Lie algebra of `Rˣ` with `R`, equipped with its
associative commutator bracket. -/
noncomputable def groupLieAlgebraUnitsLieEquiv : GroupLieAlgebra 𝓘(ℝ, R) Rˣ ≃ₗ⁅ℝ⁆ R :=
  { groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, R)) (G := Rˣ) with
    map_lie' := fun {X Y} ↦
      (groupLieAlgebra_units_ad_apply (R := R) X Y).trans
        (LieRing.of_associative_ring_bracket (A := R) X Y).symm }

/-- The tangent space of `Rˣ` at the identity is definitionally `R`, and
`groupLieAlgebraUnitsLieEquiv` is the identity map. -/
@[simp]
theorem groupLieAlgebraUnitsLieEquiv_apply (x : R) :
    groupLieAlgebraUnitsLieEquiv (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) = x :=
  (rfl)

/-- The inverse of `groupLieAlgebraUnitsLieEquiv` is the identity map as well. -/
@[simp]
theorem groupLieAlgebraUnitsLieEquiv_symm_apply (x : R) :
    groupLieAlgebraUnitsLieEquiv.symm x = (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :=
  (rfl)

/-- Forgetting the bracket, `groupLieAlgebraUnitsLieEquiv` is the identification of the tangent
space at the identity with the model space. -/
theorem groupLieAlgebraUnitsLieEquiv_toLinearEquiv :
    (groupLieAlgebraUnitsLieEquiv (R := R)).toLinearEquiv =
      groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, R)) (G := Rˣ) :=
  (rfl)

/-- The identity of `R` generates the one-parameter subgroup of the positive real scalars. -/
theorem coe_mulInvariantExp_smul_one (r : ℝ) :
    (mulInvariantExp (I := 𝓘(ℝ, R)) (G := Rˣ) (r • groupLieAlgebraUnitsLieEquiv.symm (1 : R)) : R) =
      Real.exp r • 1 := by
  rw [← map_smul, groupLieAlgebraUnitsLieEquiv_symm_apply, mulInvariantExp_eq_expUnit,
    TauCeti.expUnit_coe, NormedSpace.exp_real_smul_one]

/-- An element of the tangent Lie algebra of `Rˣ` is central if and only if it is central as an
element of the algebra `R`. -/
theorem groupLieAlgebraUnitsLieEquiv_mem_center_iff {X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ} :
    groupLieAlgebraUnitsLieEquiv X ∈ Subalgebra.center ℝ R ↔
      X ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, R) Rˣ) := by
  rw [← LieEquiv.apply_mem_center_iff groupLieAlgebraUnitsLieEquiv, Subalgebra.mem_center_iff,
    LieModule.mem_maxTrivSubmodule]
  simp only [LieRing.of_associative_ring_bracket, sub_eq_zero]

/-- Under the canonical identification with `R`, the tangent adjoint action of `Rˣ` is
conjugation. -/
theorem groupLieAlgebraUnitsLieEquiv_tangentAd (g : Rˣ) (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    groupLieAlgebraUnitsLieEquiv (tangentAd (I := 𝓘(ℝ, R)) g X) =
      (g : R) * groupLieAlgebraUnitsLieEquiv X * ((g⁻¹ : Rˣ) : R) := by
  obtain ⟨x, rfl⟩ := groupLieAlgebraUnitsLieEquiv.symm.surjective X
  rw [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply, groupLieAlgebraUnitsLieEquiv_symm_apply]
  exact (groupLieAlgebraUnitsLieEquiv_apply _).trans (tangentAd_units g x)

/-- The canonical identification of the Lie algebra of `Rˣ` with `R`, equipped with its associative
commutator bracket: the identification with the tangent Lie algebra, followed by
`groupLieAlgebraUnitsLieEquiv`. -/
noncomputable def unitsLieAlgebraLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, R) Rˣ ≃ₗ⁅ℝ⁆ R :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, R)) (G := Rˣ)
    BoundarylessManifold.isInteriorPoint).trans groupLieAlgebraUnitsLieEquiv

/-- The units Lie equivalence has the same forward map as the canonical linear equivalence. -/
@[simp]
theorem unitsLieAlgebraLieEquiv_apply (X : LeftInvariantDerivation 𝓘(ℝ, R) Rˣ) :
    unitsLieAlgebraLieEquiv X = unitsLieAlgebraEquiv X := by
  rw [unitsLieAlgebraLieEquiv, LieEquiv.trans_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply, unitsLieAlgebraEquiv_apply]
  exact groupLieAlgebraUnitsLieEquiv_apply _

/-- The inverse units Lie equivalence has the same map as the inverse canonical linear
equivalence. -/
@[simp]
theorem unitsLieAlgebraLieEquiv_symm_apply (x : R) :
    (unitsLieAlgebraLieEquiv (R := R)).symm x =
      (unitsLieAlgebraEquiv (R := R)).symm x := by
  rw [LinearEquiv.eq_symm_apply, ← unitsLieAlgebraLieEquiv_apply, LieEquiv.apply_symm_apply]

/-- Forgetting the bracket-preserving structure recovers the canonical linear equivalence. -/
@[simp]
theorem unitsLieAlgebraLieEquiv_toLinearEquiv :
    (unitsLieAlgebraLieEquiv (R := R)).toLinearEquiv = unitsLieAlgebraEquiv :=
  LinearEquiv.ext unitsLieAlgebraLieEquiv_apply

local instance finiteDimensionalLeftInvariantDerivationAdjointUnits :
    FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, R) Rˣ) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-- Conjugating the abstract adjoint operator by the units Lie-algebra identification gives the
bounded associative commutator operator. -/
@[simp]
theorem unitsLieAlgebraEquiv_ad (X : LeftInvariantDerivation 𝓘(ℝ, R) Rˣ) :
    let e := (unitsLieAlgebraEquiv (R := R)).toContinuousLinearEquiv
    e.conjContinuousAlgEquiv
        (LinearMap.toContinuousLinearMap
          (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, R) Rˣ) X)) =
      continuousCommutator ℝ (unitsLieAlgebraEquiv X) := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro Y
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    LinearMap.coe_toContinuousLinearMap']
  -- The conjugation API exposes continuous-linear maps, while the characteristic equivalence is
  -- linear; change only the wrapper so the explicit Lie-equivalence application lemmas can apply.
  change unitsLieAlgebraEquiv (LieAlgebra.ad ℝ _ X
    ((unitsLieAlgebraEquiv (R := R)).symm Y)) = continuousCommutator ℝ _ Y
  rw [LieAlgebra.ad_apply, ← unitsLieAlgebraLieEquiv_apply, ← unitsLieAlgebraLieEquiv_symm_apply,
    LieEquiv.map_lie, LieEquiv.apply_symm_apply, LieRing.of_associative_ring_bracket,
    continuousCommutator_apply, unitsLieAlgebraLieEquiv_apply]

end FiniteDimensional

end TauCeti.Lie
