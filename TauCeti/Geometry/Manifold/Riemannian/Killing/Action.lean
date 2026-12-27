/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Lie.FundamentalVectorField.Exponential
import TauCeti.Geometry.Lie.FundamentalVectorField.Linearization
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Related
import TauCeti.Geometry.Manifold.Riemannian.Killing.Bracket
import TauCeti.Geometry.Manifold.Riemannian.Killing.Converse
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve

/-!
# The Killing fields of an isometric action

Let a Lie group `G` act smoothly and by isometries on a Riemannian manifold `M`. The fundamental
vector field `ξ_M` of every `ξ` in the Lie algebra is a Killing field, and its flow is
`x ↦ exp(t ξ) • x`. This file relates the Levi-Civita connection of `M` to that flow.

* The differential of `exp(t ξ)` carries `∇ξ_M` at `x` to `∇ξ_M` at `exp(t ξ) • x`. So the orbit
  `t ↦ exp(t ξ) • x` is a geodesic as soon as `∇_{ξ_M} ξ_M = 0` at the single point `x`.
* The field `t ↦ d(exp(t ξ))_x v` along this orbit has covariant derivative
  `∇_{d(exp(t ξ)) v} ξ_M`. So if `∇ξ_M = 0` at `x`, then the differentials of `exp(t ξ)` are the
  parallel transport along the orbit.
* If `∇ξ_M`, `∇η_M` and `∇ζ_M` vanish at `x`, then the curvature tensor there is
  `R(ξ_M, η_M) ζ_M = -⁅⁅ξ, η⁆, ζ⁆_M`.

On a symmetric space, the last two hypotheses hold at a point for all infinitesimal transvections
there.

## Main results

* `TauCeti.Manifold.isKillingField_fundamentalVectorField`: fundamental vector fields of an
  isometric action are Killing fields.
* `TauCeti.Manifold.isGeodesicCurve_mulInvariantExp_smul_smul`: the geodesic orbits.
* `TauCeti.Manifold.alongCurve_mfderiv_mulInvariantExp_smul_smul`: the covariant derivative of
  `t ↦ d(exp(t ξ))_x v`, and
  `TauCeti.Manifold.alongCurve_mfderiv_mulInvariantExp_smul_smul_eq_zero` when `∇ξ_M = 0` at `x`.
* `TauCeti.Manifold.curvatureTensor_fundamentalVectorField`: the curvature tensor in terms of the
  Lie bracket.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]

namespace Manifold

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] [IsManifold I' ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M ↦ TangentSpace I' x)]
  (hm : ∀ (g : G) (x : M) (v w : TangentSpace I' x),
    inner ℝ (mfderiv I' I' (g • ·) x v) (mfderiv I' I' (g • ·) x w) = inner ℝ v w)

include hm

/-- **The fundamental vector fields of an isometric action are Killing fields.** -/
theorem isKillingField_fundamentalVectorField (ξ : GroupLieAlgebra I G) :
    IsKillingField I' (fundamentalVectorField (M := M) I' ξ) := by
  have : ContMDiffSMul I I' 2 G M := ContMDiffSMul.of_le (M := M) (by simp : (2 : ℕ∞ω) ≤ ∞)
  refine isKillingField_of_eventually_norm_mfderiv_flowOf
    (contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp) ξ)
    fun x u ↦ Eventually.of_forall fun t ↦ ?_
  have hflow : flowOf (fundamentalVectorField (M := M) I' ξ) t =
      fun y ↦ mulInvariantExp (I := I) (t • ξ) • y :=
    funext fun y ↦ flowOf_fundamentalVectorField ξ t y
  rw [hflow, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hm]

/-- The differential of `exp(t ξ)` carries `∇_v ξ_M` to `∇_{d(exp(t ξ)) v} ξ_M`. -/
theorem mfderiv_mulInvariantExp_smul_smul_leviCivitaConnection (ξ : GroupLieAlgebra I G) (t : ℝ)
    (x : M) (v : TangentSpace I' x) :
    mfderiv I' I' (fun y : M ↦ mulInvariantExp (I := I) (t • ξ) • y) x
        (leviCivitaConnection I' M (fundamentalVectorField I' ξ) x v) =
      leviCivitaConnection I' M (fundamentalVectorField I' ξ)
        (mulInvariantExp (I := I) (t • ξ) • x)
        (mfderiv I' I' (fun y : M ↦ mulInvariantExp (I := I) (t • ξ) • y) x v) := by
  have : ContMDiffConstSMul I' ∞ G M := ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := I) g⟩
  have hf := (RiemannianIsometry.constSMul (I := I') (M := M) (mulInvariantExp (I := I) (t • ξ))
    (hm _)).isLocalRiemannianIsometry
  rw [RiemannianIsometry.coe_constSMul] at hf
  exact hf.mfderiv_leviCivitaConnection_of_mfderiv_eq
    (mfderiv_mulInvariantExp_smul_smul_fundamentalVectorField ξ t)
    ((isKillingField_fundamentalVectorField hm ξ).contMDiff.mdifferentiable (by simp) _) v

/-- **Geodesic orbits of an isometric action**: if `∇_{ξ_M} ξ_M = 0` at `x`, then
`t ↦ exp(t ξ) • x` is a geodesic. -/
theorem isGeodesicCurve_mulInvariantExp_smul_smul {ξ : GroupLieAlgebra I G} {x : M}
    (h : leviCivitaConnection I' M (fundamentalVectorField I' ξ) x
      (fundamentalVectorField I' ξ x) = 0) :
    IsGeodesicCurve I' (fun t : ℝ ↦ mulInvariantExp (I := I) (t • ξ) • x) := by
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hX := (isKillingField_fundamentalVectorField hm ξ).contMDiff
  have hγ := isMIntegralCurve_mulInvariantExp_smul_smul (I := I) (I' := I') ξ x
  have hvel (t : ℝ) : curveVelocity I' (fun t : ℝ ↦ mulInvariantExp (I := I) (t • ξ) • x) t =
      fundamentalVectorField I' ξ (mulInvariantExp (I := I) (t • ξ) • x) :=
    (isMIntegralCurve_iff_curveVelocity_eq.1 hγ t).2
  refine isGeodesicCurve_iff.2 ⟨(contMDiff_of_isMIntegralCurve hγ hX).of_le (by simp), fun t ↦ ?_⟩
  rw [acceleration_def, funext hvel, alongCurve_pullback _ _ _ (hγ t)
    (hX.mdifferentiable (by simp) _), ← mfderiv_mulInvariantExp_smul_smul_fundamentalVectorField,
    ← mfderiv_mulInvariantExp_smul_smul_leviCivitaConnection hm, h, map_zero]

/-- **The covariant derivative of `t ↦ d(exp(t ξ))_x v`** along the orbit `t ↦ exp(t ξ) • x` is
`∇_{d(exp(t ξ)) v} ξ_M`. -/
theorem alongCurve_mfderiv_mulInvariantExp_smul_smul (ξ : GroupLieAlgebra I G) (x : M)
    (v : TangentSpace I' x) (t : ℝ) :
    alongCurve (leviCivitaConnection I' M) (fun t : ℝ ↦ mulInvariantExp (I := I) (t • ξ) • x)
        (fun t ↦ mfderiv I' I' (fun y : M ↦ mulInvariantExp (I := I) (t • ξ) • y) x v) t =
      leviCivitaConnection I' M (fundamentalVectorField I' ξ)
        (mulInvariantExp (I := I) (t • ξ) • x)
        (mfderiv I' I' (fun y : M ↦ mulInvariantExp (I := I) (t • ξ) • y) x v) := by
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) (by simp : (1 : ℕ∞ω) ≤ ∞)
  have : ContMDiffSMul I I' 2 G M := ContMDiffSMul.of_le (M := M) (by simp : (2 : ℕ∞ω) ≤ ∞)
  have : IsManifold I' 2 M := .of_le (n := ∞) (by simp)
  obtain ⟨c, rfl, hc, rfl⟩ := exists_contMDiff_curveVelocity_eq (n := 2) x
    BoundarylessManifold.isInteriorPoint v 0
  have hsmul (g : G) : MDifferentiable I' I' (fun y : M ↦ g • y) :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := 1) g).mdifferentiable one_ne_zero
  have hvel (s : ℝ) : curveVelocity I' (fun r ↦ mulInvariantExp (I := I) (s • ξ) • c r) 0 =
      mfderiv I' I' (fun y : M ↦ mulInvariantExp (I := I) (s • ξ) • y) (c 0)
        (curveVelocity I' c 0) :=
    curveVelocity_map (hsmul _ _) (hc.mdifferentiable (by simp) 0)
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I' 2
      (fun z : ℝ × ℝ ↦ mulInvariantExp (I := I) (z.2 • ξ) • c z.1) := by
    have h₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 fun z : ℝ × ℝ ↦ mulInvariantExp (I := I) (z.2 • ξ) :=
      ((contMDiff_mulInvariantExp_smul ξ).of_le (by simp)).comp contDiff_snd.contMDiff
    exact h₁.smul (hc.comp contDiff_fst.contMDiff)
  have h := (leviCivitaConnection I' M).alongCurve_curveVelocity_eq_covariantDerivative
    (F := fun r s ↦ mulInvariantExp (I := I) (s • ξ) • c r) (q := 0) (t := t)
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I'))
    hF.contMDiffAt
    ((isKillingField_fundamentalVectorField hm ξ).contMDiff.mdifferentiable (by simp) _)
    (Eventually.of_forall fun r ↦ (isMIntegralCurve_iff_curveVelocity_eq.1
      (isMIntegralCurve_mulInvariantExp_smul_smul (I := I) (I' := I') ξ (c r)) t).2)
  rw [funext hvel, hvel] at h
  exact h

/-- **The exponential flow is parallel along its geodesic orbits**: if `∇ξ_M = 0` at `x`, then the
field `t ↦ d(exp(t ξ))_x v` along `t ↦ exp(t ξ) • x` is parallel, for every `v`. -/
theorem alongCurve_mfderiv_mulInvariantExp_smul_smul_eq_zero {ξ : GroupLieAlgebra I G} {x : M}
    (h : leviCivitaConnection I' M (fundamentalVectorField I' ξ) x = 0) (v : TangentSpace I' x)
    (t : ℝ) :
    alongCurve (leviCivitaConnection I' M) (fun t : ℝ ↦ mulInvariantExp (I := I) (t • ξ) • x)
      (fun t ↦ mfderiv I' I' (fun y : M ↦ mulInvariantExp (I := I) (t • ξ) • y) x v) t = 0 := by
  rw [alongCurve_mfderiv_mulInvariantExp_smul_smul hm,
    ← mfderiv_mulInvariantExp_smul_smul_leviCivitaConnection hm, h, zero_apply, map_zero]

/-- **The curvature tensor on fundamental vector fields**: if `∇ξ_M`, `∇η_M` and `∇ζ_M` vanish at
`x`, then `R(ξ_M, η_M) ζ_M = -⁅⁅ξ, η⁆, ζ⁆_M` at `x`. -/
theorem curvatureTensor_fundamentalVectorField {ξ η ζ : GroupLieAlgebra I G} {x : M}
    (hξ : leviCivitaConnection I' M (fundamentalVectorField I' ξ) x = 0)
    (hη : leviCivitaConnection I' M (fundamentalVectorField I' η) x = 0)
    (hζ : leviCivitaConnection I' M (fundamentalVectorField I' ζ) x = 0) :
    (leviCivitaConnection I' M).curvatureTensor x (fundamentalVectorField I' ξ x)
        (fundamentalVectorField I' η x) (fundamentalVectorField I' ζ x) =
      -fundamentalVectorField I' ⁅⁅ξ, η⁆, ζ⁆ x := by
  have : ContMDiffSMul I I' (minSmoothness ℝ 2) G M :=
    ContMDiffSMul.of_le (M := M) (by simp : (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞)
  have : IsManifold I' (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  rw [(isKillingField_fundamentalVectorField hm ξ).curvatureTensor_eq_neg_mlieBracket_mlieBracket
    (isKillingField_fundamentalVectorField hm η) (isMetricCompatible_leviCivitaConnection I')
    (torsion_leviCivitaConnection_eq_zero I') hξ hη
    ((isKillingField_fundamentalVectorField hm ζ).contMDiff.mdifferentiable (by simp) x) hζ,
    mlieBracket_fundamentalVectorField, ← fundamentalVectorField_neg,
    mlieBracket_fundamentalVectorField, neg_lie, fundamentalVectorField_neg]
  simp

end Manifold

end TauCeti
