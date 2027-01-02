/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hermitian.Inversion
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Measurability and derivative of inversion on self-adjoint matrices

Matrix inversion on the real space of self-adjoint matrices over `ℝ` or `ℂ`
(`TauCeti.SelfAdjointMatrix.hermInv`) is measurable, and at an invertible matrix `X` its derivative
is `H ↦ -(X⁻¹ * H * X⁻¹)`, minus the congruence by `X⁻¹`.

The proof of `hasFDerivAt_hermInv` adapts the real symmetric case
`TauCeti.hasFDerivAt_symmetricInv` from
`TauCeti/MeasureTheory/Measure/SymmetricMatrix/Inv.lean` at revision `fedcf53fffc`.

## Main results

* `TauCeti.SelfAdjointMatrix.measurable_hermInv`: inversion is measurable.
* `TauCeti.SelfAdjointMatrix.hasFDerivAt_hermInv`: the derivative of inversion.
* `TauCeti.SelfAdjointMatrix.not_continuousAt_hermInv`: inversion is not continuous at a matrix
  that is not invertible.
* `TauCeti.SelfAdjointMatrix.re_det_hermInv`: inversion inverts the real determinant.
-/

public section

open Matrix Filter Topology

namespace TauCeti.SelfAdjointMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Inversion of hermitian matrices is measurable if inversion of matrices is. -/
@[fun_prop]
theorem measurable_hermInv {F E : Type*} [Semiring F] [StarMul F] [TrivialStar F] [CommRing E]
    [StarRing E] [Module F E] [StarModule F E] [MeasurableSpace E]
    [MeasurableInv (Matrix n n E)] : Measurable (hermInv (F := F) (E := E) (n := n)) := by
  refine measurable_comap_iff.2 ?_
  simp only [Function.comp_def, coe_hermInv]
  exact measurable_inv.comp measurable_subtypeVal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Inversion inverts the real determinant of a self-adjoint matrix. -/
theorem re_det_hermInv (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    RCLike.re (hermInv X : Matrix n n 𝕜).det = (RCLike.re (X : Matrix n n 𝕜).det)⁻¹ := by
  rw [coe_hermInv, det_nonsing_inv, Ring.inverse_eq_inv',
    ← IsHermitian.ofReal_re_det (A := (X : Matrix n n 𝕜)) X.property, ← RCLike.ofReal_inv,
    RCLike.ofReal_re, RCLike.ofReal_re]

/-- Inversion is not continuous at a self-adjoint matrix that is not invertible. -/
theorem not_continuousAt_hermInv {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)}
    (hX : (X : Matrix n n 𝕜).det = 0) : ¬ContinuousAt hermInv X := by
  intro h
  -- `X + t • 1` is invertible for all small `t ≠ 0`.
  let c (t : ℝ) : selfAdjoint.submodule ℝ (Matrix n n 𝕜) := X + t • ⟨1, .one _⟩
  have hc₀ : c 0 = X := by simp [c]
  have hc : Continuous c := by fun_prop
  have hdet : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (c t : Matrix n n 𝕜).det ≠ 0 := by
    have hreal := RCLike.ofReal_injective (K := 𝕜) |>.tendsto_cofinite.mono_left
      (nhdsNE_le_cofinite 0)
    filter_upwards [hreal.eventually (-X : Matrix n n 𝕜).eventually_isUnit_det_smul_one_sub]
      with t ht
    have hct : (c t : Matrix n n 𝕜) = (t : 𝕜) • 1 - -X := by
      rw [sub_neg_eq_add, add_comm, ← RCLike.real_smul_eq_coe_smul, Submodule.coe_add,
        Submodule.coe_smul]
    rw [hct]
    exact ht.ne_zero
  have hlim : Tendsto (fun t ↦ (c t : Matrix n n 𝕜) * (hermInv (c t) : Matrix n n 𝕜)) (𝓝[≠] 0)
      (𝓝 ((X : Matrix n n 𝕜) * (hermInv X : Matrix n n 𝕜))) := by
    rw [← hc₀] at h ⊢
    exact ((continuous_subtypeVal.comp hc).tendsto 0 |>.mul
      ((continuous_subtypeVal.tendsto _).comp (h.tendsto.comp (hc.tendsto 0)))).mono_left
        nhdsWithin_le_nhds
  have hone : (X : Matrix n n 𝕜) * (hermInv X : Matrix n n 𝕜) = 1 := by
    refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
    filter_upwards [hdet] with t ht
    rw [coe_hermInv, mul_nonsing_inv _ ht.isUnit]
  have h1 := congrArg det hone
  rw [det_mul, hX, zero_mul, det_one] at h1
  exact zero_ne_one h1

open scoped Matrix.Norms.Frobenius in
/-- The derivative of inversion at an invertible self-adjoint matrix `X` is
`H ↦ -(X⁻¹ * H * X⁻¹)`, minus the congruence by `X⁻¹`. -/
theorem hasFDerivAt_hermInv {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)}
    (hX : (X : Matrix n n 𝕜).det ≠ 0) :
    HasFDerivAt hermInv
      (-(selfAdjointConjugate ℝ (X : Matrix n n 𝕜)⁻¹).toContinuousLinearMap) X := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (X : Matrix n n 𝕜)).2 hX.isUnit
  -- The ambient inversion has derivative `H ↦ -(X⁻¹ * H * X⁻¹)`.
  have hambient := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [coe_units_inv, hu] at hambient
  -- Restrict the source, and corestrict the target along the self-adjoint part, which is the
  -- identity on self-adjoint matrices.
  set ι : selfAdjoint.submodule ℝ (Matrix n n 𝕜) →L[ℝ] Matrix n n 𝕜 :=
    (selfAdjoint.submodule ℝ (Matrix n n 𝕜)).subtypeL
  -- `selfAdjointPartL` lands in the additive subgroup `selfAdjoint`. Its subtype and real
  -- module structure agree definitionally with those of the submodule, so `Subtype.ext`
  -- reduces `hπ` to the formula for the self-adjoint part.
  set π : Matrix n n 𝕜 →L[ℝ] selfAdjoint.submodule ℝ (Matrix n n 𝕜) :=
    selfAdjointPartL ℝ (Matrix n n 𝕜)
  have hπ (Y : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) : π (Y : Matrix n n 𝕜) = Y :=
    Subtype.ext (IsSelfAdjoint.coe_selfAdjointPart_apply ℝ Y.property)
  have hcomp := π.hasFDerivAt.comp X (hambient.comp X ι.hasFDerivAt)
  refine (hcomp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)).congr_of_eventuallyEq
    (.of_forall fun Y ↦ ?_)
  -- Both goals are closed up to definitional unfolding of the composite. A rewrite with
  -- `ContinuousLinearMap.comp_apply` is not possible: `ι` and `π` are continuous linear maps for
  -- the standard matrix instances (`instTopologicalSpaceMatrix`, `Matrix.addCommMonoid`,
  -- `Matrix.module`), while `ContinuousLinearMap.mulLeftRight` and `hasFDerivAt_ringInverse`
  -- use the Frobenius ones (`Matrix.frobeniusNormedSpace` and the instances it induces). The two
  -- instance paths agree definitionally but not syntactically, so the composite is not
  -- type-correct at the reducibility a rewrite uses; `exact` and `rfl` unfold it instead.
  · have h := hπ (-selfAdjointConjugate ℝ (X : Matrix n n 𝕜)⁻¹ H)
    rw [NegMemClass.coe_neg, coe_selfAdjointConjugate_apply, conjTranspose_nonsing_inv,
      IsHermitian.eq X.property] at h
    -- `h` is the goal, with the composite `π ∘L (-mulLeftRight ∘L ι)` evaluated at `H`.
    exact h
  · rw [← hπ (hermInv Y), coe_hermInv, nonsing_inv_eq_ringInverse]
    -- The two sides differ only in the instance path through which `Y` is read as a matrix.
    rfl

end TauCeti.SelfAdjointMatrix
