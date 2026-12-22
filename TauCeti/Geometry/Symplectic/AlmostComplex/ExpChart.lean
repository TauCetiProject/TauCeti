/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.StructureVariation
public import TauCeti.Geometry.Symplectic.Duality
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The exponential chart of tame and compatible complex structures

Let `J` be a linear complex structure on a finite-dimensional real normed space `V`. For an
endomorphism `A` anticommuting with `J` (an element of
`TauCeti.AlmostComplexStructure.tangentSpace`), the conjugate `J(A) = exp(A) J exp(-A)`
(`TauCeti.AlmostComplexStructure.expConj`) equals `exp(2A) J`
(`TauCeti.AlmostComplexStructure.toContinuousLinearMap_expConj_of_mem_tangentSpace`). This file
shows that `A ↦ J(A)` is a local chart of the complex structures near `J`, defined on the
anticommuting endomorphisms, and that it restricts to a chart of the compatible structures; and it
gives explicit tameness bounds on balls of the chart, uniform over compact families of tame
structures. These are the coordinates in which perturbations of almost complex structures are
written in Floer theory.

The inverse of the chart is the *exponential coordinate*
`TauCeti.AlmostComplexStructure.expCoord J J' = ½ log(-J' J)`. Near `J` it anticommutes with `J`
(`TauCeti.AlmostComplexStructure.eventually_expCoord_mem_tangentSpace`): conjugation by `J` sends
`-J' J` to its inverse `-J J'`, so it sends the logarithm to its negative, as the exponential is
injective near zero. The two maps are inverse near `J` and near `0`
(`TauCeti.AlmostComplexStructure.eventually_expConj_expCoord`,
`TauCeti.AlmostComplexStructure.eventually_expCoord_expConj`), and both are continuous there
(`TauCeti.AlmostComplexStructure.continuous_expConj`,
`TauCeti.AlmostComplexStructure.eventually_continuousAt_expCoord`).

If `ω` is a symplectic form and `J` and `J'` are `ω`-invariant, then `-J' J` is a linear
symplectomorphism, so its `ω`-transpose is its inverse. The same argument with the `ω`-transpose,
which reverses products and commutes with the exponential
(`TauCeti.SymplecticForm.leftAdjointL_exp`), shows that the exponential coordinate is
skew-adjoint for `ω`
(`TauCeti.SymplecticForm.Invariant.eventually_expCoord_mem_compatibleTangentSpace`). Conversely, the
exponential of an `ω`-skew-adjoint endomorphism is symplectic. So near `0` the chart sends an
anticommuting `A` to an `ω`-compatible structure exactly when `A` is moreover `ω`-skew-adjoint
(`TauCeti.SymplecticForm.Compatible.eventually_compatible_expConj_iff`).

Tameness needs neither skew-adjointness nor anticommutation. For every endomorphism `A`,
`exp(A) J exp(-A) - J = (exp A - 1) J exp(-A) + J (exp(-A) - 1)` has operator norm at most
`‖J‖ (exp(2 ‖A‖) - 1)`
(`TauCeti.AlmostComplexStructure.norm_toContinuousLinearMap_expConj_sub_le`).
So if `c ‖v‖² ≤ ω(v, J v)`, then

`(c - ‖ω‖ ‖J‖ (exp(2 ‖A‖) - 1)) ‖v‖² ≤ ω(v, J(A) v)`

(`TauCeti.SymplecticForm.mul_norm_sq_le_apply_expConj`), and
`ω(v, J(A) v) ≤ ‖ω‖ ‖J‖ exp(2 ‖A‖) ‖v‖²` (`TauCeti.SymplecticForm.apply_expConj_le_mul_norm_sq`).
Over a compact family of tame structures these give a single radius `δ > 0` and constants
`0 < a` and `b` with `a ‖v‖² ≤ ω(v, J(A) v) ≤ b ‖v‖²` whenever `‖A‖ ≤ δ`
(`TauCeti.SymplecticForm.exists_forall_mul_norm_sq_le_apply_expConj`).

## Main results

* `TauCeti.AlmostComplexStructure.toContinuousLinearMap_expConj_of_mem_tangentSpace`:
  `exp(A) J exp(-A) = exp(2A) J` for `A` anticommuting with `J`.
* `TauCeti.AlmostComplexStructure.expCoord`: the exponential coordinate `½ log(-J' J)`, with
  `TauCeti.AlmostComplexStructure.tendsto_expCoord` (it tends to `0` at `J`) and
  `TauCeti.AlmostComplexStructure.eventually_exp_two_smul_expCoord` (`exp (2 A) = -J' J` near `J`).
* `TauCeti.AlmostComplexStructure.eventually_expCoord_mem_tangentSpace`,
  `TauCeti.AlmostComplexStructure.eventually_expConj_expCoord`,
  `TauCeti.AlmostComplexStructure.eventually_expCoord_expConj`: the exponential coordinate inverts
  the chart near `J`.
* `TauCeti.SymplecticForm.Invariant.eventually_expCoord_mem_compatibleTangentSpace`,
  `TauCeti.SymplecticForm.Invariant.eventually_invariant_expConj_iff`,
  `TauCeti.SymplecticForm.Compatible.eventually_compatible_expConj_iff`: the compatible chart.
* `TauCeti.AlmostComplexStructure.norm_toContinuousLinearMap_expConj_sub_le`,
  `TauCeti.SymplecticForm.mul_norm_sq_le_apply_expConj`,
  `TauCeti.SymplecticForm.apply_expConj_le_mul_norm_sq`: quantified bounds on chart balls.
* `TauCeti.SymplecticForm.exists_forall_mul_norm_sq_le_apply_expConj`: uniform tameness on a ball
  of the chart over a compact family of tame structures.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (local charts of the space of compatible almost
  complex structures).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.5.
-/

public section

noncomputable section

open NormedSpace Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace AlmostComplexStructure

/-- **The chart in closed form.** For `A` anticommuting with `J`, `exp(A) J exp(-A) = exp(2A) J`
in operator-norm coordinates. -/
theorem toContinuousLinearMap_expConj_of_mem_tangentSpace {J : AlmostComplexStructure V}
    {A : V →L[ℝ] V} (hA : (A : Module.End ℝ V) ∈ J.tangentSpace) :
    LinearMap.toContinuousLinearMap (J.expConj A).toLinearMap =
      exp ((2 : ℝ) • A) * LinearMap.toContinuousLinearMap J.toLinearMap := by
  set j := LinearMap.toContinuousLinearMap J.toLinearMap
  have hjA : j * A = -(A * j) := ContinuousLinearMap.coe_injective <| by
    simpa [j] using eq_neg_of_add_eq_zero_right (mem_tangentSpace.1 hA)
  -- `j` intertwines `-A` with `A`, hence `exp (-A)` with `exp A`.
  have hsemi : SemiconjBy j (exp (-A)) (exp A) :=
    SemiconjBy.exp_right (show j * -A = A * j by rw [mul_neg, hjA, neg_neg])
  rw [toContinuousLinearMap_expConj, mul_assoc, hsemi.eq, ← mul_assoc,
    ← exp_add_of_commute (Commute.refl A), two_smul]

/-- **The chart moves `J` by at most `‖J‖ (exp(2 ‖A‖) - 1)`** in operator norm, for every
endomorphism `A`: `exp(A) J exp(-A) - J = (exp A - 1) J exp(-A) + J (exp(-A) - 1)`. -/
theorem norm_toContinuousLinearMap_expConj_sub_le (J : AlmostComplexStructure V)
    (A : V →L[ℝ] V) :
    ‖LinearMap.toContinuousLinearMap (J.expConj A).toLinearMap -
        LinearMap.toContinuousLinearMap J.toLinearMap‖ ≤
      ‖LinearMap.toContinuousLinearMap J.toLinearMap‖ * (Real.exp (2 * ‖A‖) - 1) := by
  set j := LinearMap.toContinuousLinearMap J.toLinearMap
  have h_one : ‖(1 : V →L[ℝ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h0 : 0 ≤ Real.exp ‖A‖ - 1 := by simp
  have h1 : ‖exp A - 1‖ ≤ Real.exp ‖A‖ - 1 := norm_exp_sub_one_le A
  have h2 : ‖exp (-A) - 1‖ ≤ Real.exp ‖A‖ - 1 := by simpa using norm_exp_sub_one_le (-A)
  have h3 : ‖exp (-A)‖ ≤ Real.exp ‖A‖ := by simpa using norm_exp_le_exp_norm h_one (-A)
  have hdecomp : exp A * j * exp (-A) - j = (exp A - 1) * j * exp (-A) + j * (exp (-A) - 1) := by
    noncomm_ring
  rw [toContinuousLinearMap_expConj, hdecomp]
  calc _ ≤ ‖(exp A - 1) * j * exp (-A)‖ + ‖j * (exp (-A) - 1)‖ := norm_add_le _ _
    _ ≤ (Real.exp ‖A‖ - 1) * ‖j‖ * Real.exp ‖A‖ + ‖j‖ * (Real.exp ‖A‖ - 1) := by
        gcongr
        · exact (norm_mul_le _ _).trans (by gcongr; exact (norm_mul_le _ _).trans (by gcongr))
        · exact (norm_mul_le _ _).trans (by gcongr)
    _ = ‖j‖ * (Real.exp (2 * ‖A‖) - 1) := by rw [two_mul, Real.exp_add]; ring

/-- The exponential coordinate `½ log(-J' J)` of a complex structure `J'` at `J`. Near `J` it
anticommutes with `J` (`TauCeti.AlmostComplexStructure.eventually_expCoord_mem_tangentSpace`) and
inverts the chart: `J.expConj (J.expCoord J') = J'`
(`TauCeti.AlmostComplexStructure.eventually_expConj_expCoord`). -/
def expCoord (J J' : AlmostComplexStructure V) : V →L[ℝ] V :=
  (2⁻¹ : ℝ) • log (-(LinearMap.toContinuousLinearMap J'.toLinearMap *
    LinearMap.toContinuousLinearMap J.toLinearMap))

/-- The exponential coordinate is `½ log(-J' J)`, by definition. -/
theorem expCoord_def (J J' : AlmostComplexStructure V) :
    J.expCoord J' = (2⁻¹ : ℝ) • log (-(LinearMap.toContinuousLinearMap J'.toLinearMap *
      LinearMap.toContinuousLinearMap J.toLinearMap)) :=
  (rfl)

/-- The exponential coordinate of `J` at itself is `0`. -/
@[simp]
theorem expCoord_self (J : AlmostComplexStructure V) : J.expCoord J = 0 := by
  simp [expCoord]

/-- The operator `-J' J` depends continuously on `J'`. -/
private theorem continuous_neg_mul (J : AlmostComplexStructure V) :
    Continuous fun J' : AlmostComplexStructure V ↦
      -(LinearMap.toContinuousLinearMap J'.toLinearMap *
        LinearMap.toContinuousLinearMap J.toLinearMap) :=
  (isEmbedding_toContinuousLinearMap.continuous.mul continuous_const).neg

/-- The operator `-J' J` tends to `1` as `J'` tends to `J`. -/
private theorem tendsto_neg_mul (J : AlmostComplexStructure V) :
    Tendsto (fun J' : AlmostComplexStructure V ↦ -(LinearMap.toContinuousLinearMap J'.toLinearMap *
      LinearMap.toContinuousLinearMap J.toLinearMap)) (𝓝 J) (𝓝 1) := by
  simpa using (continuous_neg_mul J).tendsto J

/-- The exponential coordinate is continuous near `J`. -/
theorem eventually_continuousAt_expCoord (J : AlmostComplexStructure V) :
    ∀ᶠ J' in 𝓝 J, ContinuousAt J.expCoord J' := by
  filter_upwards [(tendsto_neg_mul J).eventually
    (analyticAt_log_one ℚ (V →L[ℝ] V)).eventually_analyticAt] with J' hJ'
  -- The point of `hJ'` is `-(J' J)`; name the inner map so that it is not read as a negation.
  exact (ContinuousAt.comp (f := fun J' : AlmostComplexStructure V ↦
    -(LinearMap.toContinuousLinearMap J'.toLinearMap *
      LinearMap.toContinuousLinearMap J.toLinearMap)) hJ'.continuousAt
        (continuous_neg_mul J).continuousAt).const_smul (2⁻¹ : ℝ)

/-- The exponential coordinate tends to `0` at `J`: structures near `J` have small exponential
coordinates. -/
theorem tendsto_expCoord (J : AlmostComplexStructure V) :
    Tendsto J.expCoord (𝓝 J) (𝓝 0) := by
  simpa using (eventually_continuousAt_expCoord J).self_of_nhds.tendsto

/-- Twice the exponential coordinate tends to `0` at `J`. -/
private theorem tendsto_two_smul_expCoord (J : AlmostComplexStructure V) :
    Tendsto (fun J' ↦ (2 : ℝ) • J.expCoord J') (𝓝 J) (𝓝 0) := by
  simpa using (tendsto_expCoord J).const_smul (2 : ℝ)

/-- Near `J`, the exponential of twice the exponential coordinate is `-J' J`. -/
theorem eventually_exp_two_smul_expCoord (J : AlmostComplexStructure V) :
    ∀ᶠ J' in 𝓝 J, exp ((2 : ℝ) • J.expCoord J') =
      -(LinearMap.toContinuousLinearMap J'.toLinearMap *
        LinearMap.toContinuousLinearMap J.toLinearMap) := by
  filter_upwards [(tendsto_neg_mul J).eventually (eventually_exp_log _)] with J' hJ'
  rwa [expCoord_def, smul_inv_smul₀ two_ne_zero]

/-- Near `J`, the exponential of minus twice the exponential coordinate is `-J J'`, the inverse
of `-J' J`. -/
theorem eventually_exp_neg_two_smul_expCoord (J : AlmostComplexStructure V) :
    ∀ᶠ J' in 𝓝 J, exp (-((2 : ℝ) • J.expCoord J')) =
      -(LinearMap.toContinuousLinearMap J.toLinearMap *
        LinearMap.toContinuousLinearMap J'.toLinearMap) := by
  filter_upwards [eventually_exp_two_smul_expCoord J] with J' hJ'
  set X := (2 : ℝ) • J.expCoord J'
  set j := LinearMap.toContinuousLinearMap J.toLinearMap
  set j' := LinearMap.toContinuousLinearMap J'.toLinearMap
  have hinv : exp (-X) * exp X = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl X)), neg_add_cancel, exp_zero]
  have hprod : -(j' * j) * -(j * j') = 1 := by
    have hjj : j * j = -1 := J.toContinuousLinearMap_mul_self
    have hj'j' : j' * j' = -1 := J'.toContinuousLinearMap_mul_self
    calc -(j' * j) * -(j * j') = j' * (j * j) * j' := by noncomm_ring
      _ = 1 := by rw [hjj, mul_neg_one, neg_mul, hj'j', neg_neg]
  calc exp (-X) = exp (-X) * (-(j' * j) * -(j * j')) := by rw [hprod, mul_one]
    _ = exp (-X) * exp X * -(j * j') := by rw [hJ', mul_assoc]
    _ = -(j * j') := by rw [hinv, one_mul]

/-- Near `J`, a continuous linear map `f` of endomorphisms whose exponential relation
`exp (f X) = exp (-X)` holds at `X = 2 A`, for `A` the exponential coordinate, sends `A` to `-A`:
both `f X` and `-X` are close to `0`, where the exponential is injective. -/
private theorem eventually_map_expCoord_eq_neg (J : AlmostComplexStructure V)
    (f : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V) :
    ∀ᶠ J' in 𝓝 J, exp (f ((2 : ℝ) • J.expCoord J')) = exp (-((2 : ℝ) • J.expCoord J')) →
      f (J.expCoord J') = -J.expCoord J' := by
  obtain ⟨s, hs, hinj⟩ := exists_mem_nhds_injOn_exp (V →L[ℝ] V)
  have h₁ : Tendsto (fun J' ↦ f ((2 : ℝ) • J.expCoord J')) (𝓝 J) (𝓝 0) := by
    have h := (f.continuous.tendsto 0).comp (tendsto_two_smul_expCoord J)
    rwa [map_zero] at h
  have h₂ : Tendsto (fun J' ↦ -((2 : ℝ) • J.expCoord J')) (𝓝 J) (𝓝 0) := by
    simpa using (tendsto_two_smul_expCoord J).neg
  filter_upwards [h₁ hs, h₂ hs] with J' h₁ h₂ hexp
  have h : f ((2 : ℝ) • J.expCoord J') = -((2 : ℝ) • J.expCoord J') := hinj h₁ h₂ hexp
  rw [map_smul, ← smul_neg] at h
  exact smul_right_injective _ two_ne_zero h

/-- Right multiplication by `J` twice is multiplication by `-1`, so `-(X J J) = X`. -/
private theorem neg_mul_toContinuousLinearMap_mul_self (J : AlmostComplexStructure V)
    (X : V →L[ℝ] V) :
    -(X * LinearMap.toContinuousLinearMap J.toLinearMap *
      LinearMap.toContinuousLinearMap J.toLinearMap) = X := by
  rw [mul_assoc, J.toContinuousLinearMap_mul_self, mul_neg_one, neg_neg]

/-- **The exponential coordinate anticommutes with `J`** near `J`: conjugation by `J` sends
`-J' J` to its inverse, hence its logarithm to its negative. -/
theorem eventually_expCoord_mem_tangentSpace (J : AlmostComplexStructure V) :
    ∀ᶠ J' in 𝓝 J, (J.expCoord J' : Module.End ℝ V) ∈ J.tangentSpace := by
  set j := LinearMap.toContinuousLinearMap J.toLinearMap
  have hjj : j * j = -1 := J.toContinuousLinearMap_mul_self
  -- The conjugation `c Y = J Y J⁻¹ = -(J Y J)`; `J` intertwines `Y` with `c Y`.
  set c : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V := -ContinuousLinearMap.mulLeftRight ℝ _ j j
  have hc (Y : V →L[ℝ] V) : c Y = -(j * Y * j) := by
    simp only [c, _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  have hc_semi (Y : V →L[ℝ] V) : SemiconjBy j Y (c Y) := by
    simp only [SemiconjBy, hc, neg_mul, mul_assoc, hjj, mul_neg, neg_neg, mul_one]
  filter_upwards [eventually_map_expCoord_eq_neg J c, eventually_exp_two_smul_expCoord J,
    eventually_exp_neg_two_smul_expCoord J] with J' hcY h₃ h₄
  set X := (2 : ℝ) • J.expCoord J'
  set j' := LinearMap.toContinuousLinearMap J'.toLinearMap
  -- `exp (c X) = J exp X J⁻¹ = -J J' = exp (-X)`, so `c A = -A` for `A = expCoord J'`.
  have hexp : exp (c X) = exp (-X) := by
    have h := (hc_semi X).exp_right.eq
    calc exp (c X) = exp (c X) * j * -j := by
          rw [mul_neg, J.neg_mul_toContinuousLinearMap_mul_self]
      _ = -(j * -(j' * j) * j) := by rw [← h, h₃]; noncomm_ring
      _ = j * j' * (j * j) := by noncomm_ring
      _ = exp (-X) := by rw [h₄, hjj]; noncomm_ring
  set A := J.expCoord J'
  have hcA : j * A * j = A := neg_injective (hc A ▸ hcY hexp)
  -- So `J A = J A J (-J) = A (-J)`, which is the anticommutation of `A` with `J`.
  have hanti : A * j + j * A = 0 := by
    calc A * j + j * A = A * j + j * A * j * -j := by
          rw [mul_neg, J.neg_mul_toContinuousLinearMap_mul_self]
      _ = 0 := by rw [hcA, mul_neg, add_neg_cancel]
  rw [mem_tangentSpace]
  exact congrArg ContinuousLinearMap.toLinearMap hanti

/-- **The exponential coordinate inverts the chart near `J`**: `exp(A) J exp(-A) = J'` for
`A = ½ log(-J' J)`. -/
theorem eventually_expConj_expCoord (J : AlmostComplexStructure V) :
    ∀ᶠ J' in 𝓝 J, J.expConj (J.expCoord J') = J' := by
  filter_upwards [eventually_expCoord_mem_tangentSpace J, eventually_exp_two_smul_expCoord J]
    with J' hT hE
  refine isEmbedding_toContinuousLinearMap.injective ?_
  rw [toContinuousLinearMap_expConj_of_mem_tangentSpace hT, hE, neg_mul,
    neg_mul_toContinuousLinearMap_mul_self]

/-- **The chart is inverted by the exponential coordinate near `0`**: for `A` anticommuting with
`J` and close to `0`, the exponential coordinate of `exp(A) J exp(-A)` is `A`. -/
theorem eventually_expCoord_expConj (J : AlmostComplexStructure V) :
    ∀ᶠ A : V →L[ℝ] V in 𝓝 0, (A : Module.End ℝ V) ∈ J.tangentSpace →
      J.expCoord (J.expConj A) = A := by
  have htend : Tendsto (fun A : V →L[ℝ] V ↦ (2 : ℝ) • A) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul (2 : ℝ)).tendsto (0 : V →L[ℝ] V)
  filter_upwards [htend.eventually (eventually_log_exp _)] with A hA hT
  rw [expCoord_def, toContinuousLinearMap_expConj_of_mem_tangentSpace hT,
    neg_mul_toContinuousLinearMap_mul_self, hA, inv_smul_smul₀ two_ne_zero]

end AlmostComplexStructure

namespace SymplecticForm

open AlmostComplexStructure

variable {ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- **The exponential coordinate of an invariant structure is skew-adjoint**: if `ω` is invariant
under `J` and `J'`, with `J'` close to `J`, then the exponential coordinate of `J'` at `J` lies in
the compatible tangent space at `J`. -/
theorem Invariant.eventually_expCoord_mem_compatibleTangentSpace (hJ : ω.Invariant J) :
    ∀ᶠ J' in 𝓝 J, ω.Invariant J' →
      (J.expCoord J' : Module.End ℝ V) ∈ ω.compatibleTangentSpace J := by
  filter_upwards [eventually_expCoord_mem_tangentSpace J,
    eventually_map_expCoord_eq_neg J ω.leftAdjointL, eventually_exp_two_smul_expCoord J,
    eventually_exp_neg_two_smul_expCoord J] with J' hTan hTA h₃ h₄ hJ'
  set X := (2 : ℝ) • J.expCoord J'
  -- `(exp X)ᵀ = (-J' J)ᵀ = -Jᵀ J'ᵀ = -J J' = exp (-X)`, so `Aᵀ = -A` for `A = expCoord J'`.
  have hexp : exp (ω.leftAdjointL X) = exp (-X) := by
    rw [← leftAdjointL_exp, h₃, h₄, map_neg, leftAdjointL_mul, hJ.leftAdjointL_eq_neg,
      hJ'.leftAdjointL_eq_neg, neg_mul_neg]
  refine mem_compatibleTangentSpace.2 ⟨mem_tangentSpace_iff_apply.1 hTan, fun v w ↦ ?_⟩
  -- Skew-adjointness `ω (A v) w + ω v (A w) = 0`, as `ω (A v) w = -ω (Aᵀ v) w = -ω v (A w)`.
  have h : ω (J.expCoord J' v) w + ω v (J.expCoord J' w) = 0 := by
    have h := ω.apply_leftAdjointL_apply (J.expCoord J') v w
    rw [hTA hexp] at h
    simp only [_root_.neg_apply, map_neg, LinearMap.neg_apply] at h
    linarith
  simpa only [ContinuousLinearMap.coe_coe] using h

/-- **The compatible chart, invariance form.** For `ω` invariant under `J` and `A` anticommuting
with `J` and close to `0`, `ω` is invariant under `exp(A) J exp(-A)` exactly when `A` is
`ω`-skew-adjoint. -/
theorem Invariant.eventually_invariant_expConj_iff (hJ : ω.Invariant J) :
    ∀ᶠ A : V →L[ℝ] V in 𝓝 0, (A : Module.End ℝ V) ∈ J.tangentSpace →
      (ω.Invariant (J.expConj A) ↔ (A : Module.End ℝ V) ∈ ω.compatibleTangentSpace J) := by
  have htend : Tendsto J.expConj (𝓝 0) (𝓝 J) := by
    simpa using (J.continuous_expConj.tendsto 0)
  filter_upwards [htend.eventually hJ.eventually_expCoord_mem_compatibleTangentSpace,
    eventually_expCoord_expConj J] with A hcomp hcoord hT
  refine ⟨fun hA ↦ hcoord hT ▸ hcomp hA, fun hA ↦ ?_⟩
  exact hJ.expConj
    ((LinearMap.mem_skewAdjointSubmodule _).1 (compatibleTangentSpace_le_skewAdjointSubmodule hA))

/-- **The compatible chart.** For an `ω`-compatible `J` and `A` anticommuting with `J` and close
to `0`, the structure `exp(A) J exp(-A)` is `ω`-compatible exactly when `A` is
`ω`-skew-adjoint. -/
theorem Compatible.eventually_compatible_expConj_iff (hJ : ω.Compatible J) :
    ∀ᶠ A : V →L[ℝ] V in 𝓝 0, (A : Module.End ℝ V) ∈ J.tangentSpace →
      (ω.Compatible (J.expConj A) ↔ (A : Module.End ℝ V) ∈ ω.compatibleTangentSpace J) := by
  filter_upwards [hJ.invariant.eventually_invariant_expConj_iff] with A hA hT
  exact ⟨fun h ↦ (hA hT).1 h.invariant, fun h ↦ hJ.expConj
    ((LinearMap.mem_skewAdjointSubmodule _).1 (compatibleTangentSpace_le_skewAdjointSubmodule h))⟩

/-- **Quantified tameness on a ball of the chart.** If `c ‖v‖² ≤ ω(v, J v)` for every `v`, then
for every endomorphism `A`,
`(c - ‖ω‖ ‖J‖ (exp(2 ‖A‖) - 1)) ‖v‖² ≤ ω(v, exp(A) J exp(-A) v)`. The endomorphism `A` need
neither anticommute with `J` nor be `ω`-skew-adjoint. -/
theorem mul_norm_sq_le_apply_expConj {c : ℝ} (hc : ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J v))
    (A : V →L[ℝ] V) (v : V) :
    (c - ‖ω.toBilinForm.toContinuousBilinearMap‖ *
        ‖LinearMap.toContinuousLinearMap J.toLinearMap‖ * (Real.exp (2 * ‖A‖) - 1)) * ‖v‖ ^ 2 ≤
      ω v (J.expConj A v) := by
  set j := LinearMap.toContinuousLinearMap J.toLinearMap
  set D := LinearMap.toContinuousLinearMap (J.expConj A).toLinearMap - j
  set K := ‖ω.toBilinForm.toContinuousBilinearMap‖
  have hsplit : ω v (J.expConj A v) = ω v (J v) + ω v (D v) := by
    have hD : D v = J.expConj A v - J v := by simp [D, j]
    rw [hD]
    simp only [map_sub]
    ring
  have herr : |ω v (D v)| ≤ K * ‖j‖ * (Real.exp (2 * ‖A‖) - 1) * ‖v‖ ^ 2 :=
    calc |ω v (D v)| ≤ K * ‖v‖ * ‖D v‖ := ω.abs_apply_le_opNorm_mul_norm_mul_norm _ _
      _ ≤ K * ‖v‖ * (‖j‖ * (Real.exp (2 * ‖A‖) - 1) * ‖v‖) := by
          gcongr
          exact (D.le_opNorm v).trans
            (by gcongr; exact J.norm_toContinuousLinearMap_expConj_sub_le A)
      _ = K * ‖j‖ * (Real.exp (2 * ‖A‖) - 1) * ‖v‖ ^ 2 := by ring
  rw [hsplit]
  have := (abs_le.1 herr).1
  nlinarith [hc v]

/-- **Upper metric bound on the chart.** For every endomorphism `A`,
`ω(v, exp(A) J exp(-A) v) ≤ ‖ω‖ ‖J‖ exp(2 ‖A‖) ‖v‖²`. -/
theorem apply_expConj_le_mul_norm_sq (ω : SymplecticForm V) (J : AlmostComplexStructure V)
    (A : V →L[ℝ] V) (v : V) :
    ω v (J.expConj A v) ≤ ‖ω.toBilinForm.toContinuousBilinearMap‖ *
      ‖LinearMap.toContinuousLinearMap J.toLinearMap‖ * Real.exp (2 * ‖A‖) * ‖v‖ ^ 2 := by
  set j := LinearMap.toContinuousLinearMap J.toLinearMap
  set J' := LinearMap.toContinuousLinearMap (J.expConj A).toLinearMap
  set K := ‖ω.toBilinForm.toContinuousBilinearMap‖
  have hop : ‖J'‖ ≤ ‖j‖ * Real.exp (2 * ‖A‖) := by
    have h := J.norm_toContinuousLinearMap_expConj_sub_le A
    calc ‖J'‖ ≤ ‖J' - j‖ + ‖j‖ := norm_le_norm_sub_add J' j
      _ ≤ ‖j‖ * (Real.exp (2 * ‖A‖) - 1) + ‖j‖ := by gcongr
      _ = ‖j‖ * Real.exp (2 * ‖A‖) := by ring
  calc ω v (J.expConj A v) ≤ |ω v (J.expConj A v)| := le_abs_self _
    _ ≤ K * ‖v‖ * ‖J' v‖ := ω.abs_apply_le_opNorm_mul_norm_mul_norm _ _
    _ ≤ K * ‖v‖ * (‖j‖ * Real.exp (2 * ‖A‖) * ‖v‖) := by
        gcongr
        exact (J'.le_opNorm v).trans (by gcongr)
    _ = K * ‖j‖ * Real.exp (2 * ‖A‖) * ‖v‖ ^ 2 := by ring

/-- **Uniform tameness on a ball of the chart.** Let the complex structures `J x` be continuous in
the operator norm on a compact set `K` and `ω`-tame there. Then there are a radius `δ > 0` and
constants `a > 0` and `b` such that for every `x ∈ K`, every endomorphism `A` with `‖A‖ ≤ δ` and
every vector `v`, `a ‖v‖² ≤ ω(v, exp(A) J_x exp(-A) v) ≤ b ‖v‖²`. -/
theorem exists_forall_mul_norm_sq_le_apply_expConj (ω : SymplecticForm V) {X : Type*}
    [TopologicalSpace X] {J : X → AlmostComplexStructure V} {K : Set X} (hK : IsCompact K)
    (hJ : ContinuousOn (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) K)
    (hJt : ∀ x ∈ K, ω.Tames (J x)) :
    ∃ δ > 0, ∃ a > 0, ∃ b, ∀ x ∈ K, ∀ A : V →L[ℝ] V, ‖A‖ ≤ δ → ∀ v,
      a * ‖v‖ ^ 2 ≤ ω v ((J x).expConj A v) ∧ ω v ((J x).expConj A v) ≤ b * ‖v‖ ^ 2 := by
  obtain ⟨a, ha, b, -, hlow⟩ := ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm hK hJ hJt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJ
  set C := ‖ω.toBilinForm.toContinuousBilinearMap‖ * max M 0
  -- Choose `δ` with `C (exp(2 δ) - 1) ≤ a / 2`, which is possible as the left side tends to `0`.
  have htend : Tendsto (fun δ : ℝ ↦ C * (Real.exp (2 * δ) - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun δ : ℝ ↦ C * (Real.exp (2 * δ) - 1) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδC, hδ⟩ := ((htend.eventually (ge_mem_nhds (half_pos ha))).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, a / 2, half_pos ha, C * Real.exp (2 * δ), fun x hx A hAδ v ↦ ⟨?_, ?_⟩⟩
  all_goals have hjx : ‖LinearMap.toContinuousLinearMap (J x).toLinearMap‖ ≤ max M 0 :=
    (hM x hx).trans (le_max_left _ _)
  · have hcoef : ‖ω.toBilinForm.toContinuousBilinearMap‖ *
        ‖LinearMap.toContinuousLinearMap (J x).toLinearMap‖ * (Real.exp (2 * ‖A‖) - 1) ≤
          a / 2 := by
      refine le_trans ?_ hδC
      have h0 : 0 ≤ Real.exp (2 * ‖A‖) - 1 := by simp
      calc _ ≤ ‖ω.toBilinForm.toContinuousBilinearMap‖ * max M 0 * (Real.exp (2 * ‖A‖) - 1) := by
            gcongr
        _ ≤ C * (Real.exp (2 * δ) - 1) := by gcongr
    have h := mul_norm_sq_le_apply_expConj (fun w ↦ by simpa using (hlow x hx w).1) A v
    nlinarith [sq_nonneg ‖v‖]
  · refine (apply_expConj_le_mul_norm_sq ω (J x) A v).trans ?_
    gcongr
    exact mul_le_mul_of_nonneg_left hjx (by positivity)

end SymplecticForm

end TauCeti
