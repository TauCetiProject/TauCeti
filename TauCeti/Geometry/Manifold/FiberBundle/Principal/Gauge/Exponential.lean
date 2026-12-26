/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AffineExponential
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative

/-!
# Exponential gauge transformations of a connection

Let `P → B` be a smooth principal `G`-bundle, `A` a connection form on `P` and `ξ` a section of the
adjoint bundle, a tensorial zero-form with values in the Lie algebra `𝔤`. This file computes the
gauge transform of `A` by `exp ξ` in closed form,

`(Φ_{exp ξ}^* A)(v) = A(v) + ψ([·, ξ(x)]) (d_A ξ (v))`, `ψ(T) = (exp T - 1) / T = ∑ (n + 1)!⁻¹ Tⁿ`,

for a tangent vector `v` at `x`, where `d_A ξ = dξ + [A, ξ]`. In other words `Φ_{exp ξ}^* A (v)` is
the image of `A(v)` under the time-one flow of the affine vector field `a ↦ dξ(v) + [a, ξ(x)]` on
`𝔤` (`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_mulInvariantExp_apply`).

Indeed `Φ_{exp((t + s) ξ)} = Φ_{exp(t ξ)} ∘ Φ_{exp(s ξ)}`, so the velocity `d_A ξ` of
`t ↦ Φ_{exp(t ξ)}^* A` at `t = 0`
(`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`), applied to the
connection form `A_t = Φ_{exp(t ξ)}^* A`, shows that `t ↦ A_t(v)` is an integral curve of that
vector field. This needs no formula for the differential of the exponential map of `G`.

## Main results

* `IsConnectionForm.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul_of_isAdTensorialForm`: the
  velocity of `t ↦ Φ_{exp(t ξ)}^* A` at every time.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_mulInvariantExp_smul_apply`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_mulInvariantExp_apply`: the closed
  formula for `Φ_{exp(t ξ)}^* A` and for `Φ_{exp ξ}^* A`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3.1 and §4.2.1 (the action of gauge transformations on connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G]
  {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} {β : EG →L[ℝ] EG →L[ℝ] EG}

omit [PrincipalBundle G P] in
variable (A ξ) in
/-- The curve `t ↦ Φ_{exp(t ξ)}^* A` of forms through `A`, for the maps `x ↦ x · exp(t ξ(x))`. -/
private def expGaugeOrbit (t : ℝ) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  SmoothForm.mpullback
    (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val y 0 : GroupLieAlgebra IG G))
    (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp) A

/-- The curve `t ↦ Φ_{exp(t ξ)}^* A` starts at `A`. -/
private theorem expGaugeOrbit_zero : expGaugeOrbit A ξ 0 = A := by
  rw [expGaugeOrbit, SmoothForm.mpullback_congr _ contMDiff_id
    ((congrArg gaugeMap (funext fun y ↦ ?_)).trans gaugeMap_one) A, SmoothForm.mpullback_id,
    LinearMap.id_apply]
  -- `exp(0 X) = 1`, stated in the Lie algebra rather than in the fibres of the trivial bundle where
  -- the values of `ξ` live.
  exact (congrArg _ (zero_smul ℝ (ξ.val y 0 : GroupLieAlgebra IG G))).trans mulInvariantExp_zero

/-- The curve `t ↦ Φ_{exp(t ξ)}^* A` is the orbit of a one-parameter group: by the law
`exp((t + s) X) = exp(t X) exp(s X)`, its value at `t + s` is `Φ_{exp(s ξ)}^*` of its value at
`t`. -/
private theorem expGaugeOrbit_add (hξ : IsAdTensorialForm ξ) (t s : ℝ) :
    expGaugeOrbit A ξ (t + s) = expGaugeOrbit (expGaugeOrbit A ξ t) ξ s := by
  refine (SmoothForm.mpullback_congr _ (contMDiff_gaugeMap
    ((t • ξ).contMDiff_apply_zero.mulInvariantExp.mul
      (s • ξ).contMDiff_apply_zero.mulInvariantExp))
    (congrArg gaugeMap (funext fun y ↦ ?_)) A).trans
    (mpullback_gaugeMap_mul (mulInvariantExp_mem_gaugeGroup (hξ.smul t))
      (s • ξ).contMDiff_apply_zero.mulInvariantExp A)
  exact mulInvariantExp_add_smul (I := IG) (G := G) (ξ.val y 0 : GroupLieAlgebra IG G) t s

/-- **The velocity of the gauge orbit along `exp(t ξ)` at every time**: the curve
`t ↦ (Φ_{exp(t ξ)}^* A)(v)` has derivative `d_{A_t} ξ (v)` at `t`, for the connection form
`A_t = Φ_{exp(t ξ)}^* A`. -/
theorem hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul_of_isAdTensorialForm
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hξ : IsAdTensorialForm ξ) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (r • ξ.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap (r • ξ).contMDiff_apply_zero.mulInvariantExp) A).val x ![v])
      ((gaugeCovariantDeriv β (SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp) A) ξ).val x ![v]) t := by
  -- The velocity at `s = 0` of `s ↦ Φ_{exp(s ξ)}^* A_t`, which is the curve shifted by `t`.
  have h := PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul hβ
    (hA.mpullback_gaugeMap (mulInvariantExp_mem_gaugeGroup (hξ.smul t))) ξ x v
  have hshift : HasDerivAt (fun s : ℝ ↦ (expGaugeOrbit A ξ (t + s)).val x ![v])
      ((gaugeCovariantDeriv β (expGaugeOrbit A ξ t) ξ).val x ![v]) (t - t) := by
    rw [sub_self]
    refine h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    -- The curve of `h` is `expGaugeOrbit (expGaugeOrbit A ξ t) ξ`, with its definition unfolded.
    change (expGaugeOrbit A ξ (t + s)).val x ![v] =
      (expGaugeOrbit (expGaugeOrbit A ξ t) ξ s).val x ![v]
    rw [expGaugeOrbit_add hξ]
  exact (hshift.comp_sub_const t t).congr_of_eventuallyEq
    (.of_forall fun r ↦ by simp only [add_sub_cancel, expGaugeOrbit])

/-- **The gauge transform by `exp(t ξ)` in closed form.** For a connection form `A` and a section
`ξ` of the adjoint bundle, `(Φ_{exp(t ξ)}^* A)(v)` is the image of `A(v)` under the time-`t` flow of
the affine vector field `a ↦ dξ(v) + [a, ξ(x)]` on the Lie algebra. -/
theorem mpullback_gaugeMap_mulInvariantExp_smul_apply
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hξ : IsAdTensorialForm ξ) (t : ℝ) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    (SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp) A).val x ![v] =
      ContinuousLinearMap.affineExp (t • β.flip (ξ.val x 0)) (t • mextDeriv ξ.val x ![v])
        (A.val x ![v]) := by
  have := FiniteDimensional.completeSpace ℝ EG
  have h := ContinuousLinearMap.eq_affineExp_smul_of_hasDerivAt (T := β.flip (ξ.val x 0))
    (b := mextDeriv ξ.val x ![v]) (y := fun r ↦ (expGaugeOrbit A ξ r).val x ![v])
    (fun r ↦ (hA.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul_of_isAdTensorialForm hβ hξ x v
      r).congr_deriv (gaugeCovariantDeriv_val β _ ξ x ![v])) t
  rw [expGaugeOrbit_zero] at h
  simpa only [expGaugeOrbit] using h

/-- **The gauge transform by `exp ξ` in closed form.** For a connection form `A` and a section `ξ`
of the adjoint bundle, `(Φ_{exp ξ}^* A)(v)` is the image of `A(v)` under the time-one flow of the
affine vector field `a ↦ dξ(v) + [a, ξ(x)]` on the Lie algebra. -/
theorem mpullback_gaugeMap_mulInvariantExp_apply
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hξ : IsAdTensorialForm ξ) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    (SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (ξ.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap ξ.contMDiff_apply_zero.mulInvariantExp) A).val x ![v] =
      ContinuousLinearMap.affineExp (β.flip (ξ.val x 0)) (mextDeriv ξ.val x ![v])
        (A.val x ![v]) := by
  have h := hA.mpullback_gaugeMap_mulInvariantExp_smul_apply hβ hξ 1 x v
  rw [one_smul ℝ (β.flip (ξ.val x 0)), one_smul ℝ (mextDeriv ξ.val x ![v])] at h
  refine (congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 ↦ φ.val x ![v])
    (SmoothForm.mpullback_congr _ _ (congrArg gaugeMap (funext fun y ↦ congrArg _ ?_)) A)).trans h
  exact (one_smul ℝ (ξ.val y 0 : GroupLieAlgebra IG G)).symm

end IsConnectionForm

end TauCeti.PrincipalBundle
