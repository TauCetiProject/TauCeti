/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Curvature
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Flat

/-!
# Brackets of horizontal lifts and the curvature of a principal connection

Let `A` be a connection form on a smooth principal `G`-bundle `π : P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`), with horizontal distribution `ker A`, curvature
`F_A = dA + ½ [A ∧ A]` (`TauCeti.gaugeCurvature`), and write `ξ♯` for the fundamental vector field
of `ξ` in the Lie algebra `𝔤` of `G`. The horizontal distribution is an Ehresmann connection on `π`
(`TauCeti.PrincipalBundle.IsConnectionForm.isEhresmannConnection`), so every vector field `X` on
`B` has a horizontal lift `X^h` (`TauCeti.IsEhresmannConnection.horizontalLiftField`). This file
proves the **horizontal-field identity**

`[X^h, Y^h] = [X, Y]^h - (F_A (X^h, Y^h))♯`

(`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_horizontalLiftField`): the curvature measures
the failure of the horizontal lift to preserve brackets, and the defect is vertical.

**The vertical part of a bracket.** If `A` is a smooth `𝔨`-valued one-form on any manifold, and
`V` and `W` are vector fields differentiable at `x` on which `A` vanishes near `x`, the invariant
formula for the exterior derivative gives `A ([V, W] x) = -dA (V x, W x)`, and on `ker A` the
curvature `F_A` is `dA`; so `A ([V, W] x) = -F_A (V x, W x)`
(`TauCeti.apply_mlieBracket_eq_neg_gaugeCurvature`). This only uses that `A` vanishes on `V` and
`W`, so it holds for any bracket `β` defining the curvature. For a connection form, this applies to
fields that are horizontal near `x`.

**The vertical part of a vector.** For a connection form, the vertical part of a tangent vector
`v` along `ker A` is the fundamental vector `(A v)♯`, that is, `v = h (dπ v) + (A v)♯` for the
horizontal lift `h` (`IsConnectionForm.rightFundamentalVectorField_apply_eq_sub_horizontalLift`,
in the namespace `TauCeti.PrincipalBundle`, proved in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Basic`).

**The two curvatures.** The curvature of the Ehresmann connection `ker A`
(`TauCeti.IsEhresmannConnection.curvature`) takes values in the vertical spaces, and is
the vertical part of the bracket of horizontal extensions. Combining the two facts above, it is
minus the fundamental vector of the curvature form on horizontal lifts,

`K_x (u, v) = -(F_A (h u, h v))♯`

(`TauCeti.PrincipalBundle.IsConnectionForm.coe_curvature_isEhresmannConnection`). Since `F_A` is
horizontal and `ξ ↦ ξ♯ x` is injective, the two curvatures vanish at the same points
(`IsConnectionForm.curvature_isEhresmannConnection_eq_zero_iff_gaugeCurvature_val_eq_zero`). The
global version
(`IsConnectionForm.curvature_isEhresmannConnection_eq_zero_iff_gaugeCurvature_eq_zero`) chains the
two existing characterisations of flatness by involutivity of `ker A`. The
horizontal-field identity is the Ehresmann-level formula `K (X, Y) = [X^h, Y^h] - [X, Y]^h`
(`TauCeti.IsEhresmannConnection.coe_curvature_eq_mlieBracket_horizontalLiftField_sub`) read
through this comparison.

## Main results

* `TauCeti.apply_mlieBracket_eq_neg_gaugeCurvature`: `A ([V, W]) = -F_A (V, W)` for vector fields
  in the kernel of a one-form `A` near a point.
* `TauCeti.PrincipalBundle.IsConnectionForm.coe_curvature_isEhresmannConnection`: the curvature of
  the Ehresmann connection `ker A` is `K_x (u, v) = -(F_A (h u, h v))♯`.
* `IsConnectionForm.curvature_isEhresmannConnection_eq_zero_iff_gaugeCurvature_eq_zero`: the
  Ehresmann connection `ker A` is flat exactly when `F_A = 0`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_horizontalLiftField`: the horizontal-field
  identity `[X^h, Y^h] = [X, Y]^h - (F_A (X^h, Y^h))♯`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5, Corollary 5.3 (`ω ([X, Y]) = -2 Ω (X, Y)` for horizontal vector fields; the
  factor `2` comes from the convention `dω (X, Y) = ½ (X ω (Y) - Y ω (X) - ω ([X, Y]))` of
  Ch. I, Prop. 3.11, so with the convention used here the identity reads `A [V, W] = -F_A (V, W)`).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.2 and the proof of Theorem 11.2, p. 101 (the curvature of a principal connection as the
  vertical part of the bracket of horizontal fields).
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

section General

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨] (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨)

/-- **The value of a one-form on a bracket of fields in its kernel is minus the curvature.** If the
vector fields `V` and `W` are differentiable at `x` and the `𝔨`-valued one-form `A` vanishes on
them near `x`, then `A ([V, W] x) = -F_A (V x, W x)`, for the curvature `F_A` defined with any
bracket `β`. -/
theorem apply_mlieBracket_eq_neg_gaugeCurvature {A : SmoothForm I M 𝔨 1}
    {V W : Π y : M, TangentSpace I y} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x)
    (hVA : ∀ᶠ y in 𝓝 x, A.val y ![V y] = 0) (hWA : ∀ᶠ y in 𝓝 x, A.val y ![W y] = 0) :
    A.val x ![mlieBracket I V W x] = -(gaugeCurvature β A).val x ![V x, W x] := by
  rw [gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero β A hVA.self_of_nhds]
  exact RoughForm.apply_mlieBracket_eq_neg_mextDeriv_of_eventually_eq_zero (A.mdifferentiableAt x)
    hV hW hVA hWA

end General

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (β : EG →L[ℝ] EG →L[ℝ] EG)

namespace IsConnectionForm

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG]

/-- **The curvature of the Ehresmann connection of a connection form.** For a connection form `A`,
the curvature at `x` of the Ehresmann connection `ker A` on two tangent vectors `u` and `v` of the
base is minus the fundamental vector of the curvature form `F_A` on their horizontal lifts:
`K_x (u, v) = -(F_A (h u, h v))♯`. The curvature form may be defined with any bracket `β`, as only
its values on horizontal vectors enter. -/
theorem coe_curvature_isEhresmannConnection (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (u v : TangentSpace IB (proj G P x)) :
    (hA.isEhresmannConnection.curvature x u v : TangentSpace (IB.prod IG) x) =
      -rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG)
        ((gaugeCurvature β A).val x
          ![hA.isEhresmannConnection.horizontalLift x u,
            hA.isEhresmannConnection.horizontalLift x v]) x := by
  set hD := hA.isEhresmannConnection
  -- Extend the horizontal lifts of `u` and `v` to vector fields which are smooth and horizontal
  -- on a neighbourhood of `x`.
  obtain ⟨U, hU, hxU, V, hV, hVD, hVx⟩ :=
    hA.isContMDiffDistribution_horizontalDistribution.exists_contMDiffOn_apply_eq
      (hD.horizontalLift x u)
  obtain ⟨U', hU', hxU', W, hW, hWD, hWx⟩ :=
    hA.isContMDiffDistribution_horizontalDistribution.exists_contMDiffOn_apply_eq
      (hD.horizontalLift x v)
  have hVA : ∀ᶠ y in 𝓝 x, V y ∈ horizontalDistribution A y :=
    eventually_of_mem (hU.mem_nhds hxU) hVD
  have hWA : ∀ᶠ y in 𝓝 x, W y ∈ horizontalDistribution A y :=
    eventually_of_mem (hU'.mem_nhds hxU') hWD
  have hVd : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun y ↦ (V y : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x :=
    (hV.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hWd : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun y ↦ (W y : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x :=
    (hW.contMDiffAt (hU'.mem_nhds hxU')).mdifferentiableAt (by simp)
  -- The curvature is the vertical part of `[V, W] x`, which is `(A [V, W] x)♯`.
  have hK := hD.coe_curvature_mfderiv_apply (n := ∞) (by simp) hVd hWd hVA hWA
  rw [hVx, hWx, hD.mfderiv_horizontalLift, hD.mfderiv_horizontalLift, hD.projection_ker_apply,
    ← hA.rightFundamentalVectorField_apply_eq_sub_horizontalLift,
    apply_mlieBracket_eq_neg_gaugeCurvature β hVd hWd
      (hVA.mono fun _ ↦ mem_horizontalDistribution.1)
      (hWA.mono fun _ ↦ mem_horizontalDistribution.1), hVx, hWx] at hK
  exact hK.trans (congrFun (rightFundamentalVectorField_neg _) x)

/-- **The horizontal-field identity.** For a connection form `A` with curvature `F_A`, and vector
fields `X` and `Y` on the base differentiable at `π x`, the bracket of their horizontal lifts is
`[X^h, Y^h] x = [X, Y]^h x - (F_A (X^h x, Y^h x))♯`. The curvature form may be defined with any
bracket `β`, as only its values on horizontal vectors enter. -/
theorem mlieBracket_horizontalLiftField (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P}
    {X Y : Π b : B, TangentSpace IB b} (hX : MDiffAt (T% X) (proj G P x))
    (hY : MDiffAt (T% Y) (proj G P x)) :
    mlieBracket (IB.prod IG) (hA.isEhresmannConnection.horizontalLiftField X)
        (hA.isEhresmannConnection.horizontalLiftField Y) x =
      hA.isEhresmannConnection.horizontalLiftField (mlieBracket IB X Y) x -
        rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG)
          ((gaugeCurvature β A).val x
            ![hA.isEhresmannConnection.horizontalLiftField X x,
              hA.isEhresmannConnection.horizontalLiftField Y x]) x := by
  have h := hA.isEhresmannConnection.coe_curvature_eq_mlieBracket_horizontalLiftField_sub
    (n := ∞) (m := ∞) (by simp) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x) (by simp) hX hY
  rw [hA.coe_curvature_isEhresmannConnection β] at h
  -- `h` reads `-(F_A (X^h x, Y^h x))♯ = [X^h, Y^h] x - [X, Y]^h x`.
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← neg_inj, neg_sub,
    hA.isEhresmannConnection.horizontalLiftField_apply X x,
    hA.isEhresmannConnection.horizontalLiftField_apply Y x]
  exact h

variable [IB.Boundaryless] [IG.Boundaryless]

/-- On a connection form `A`, the curvature form `F_A` at `x` is determined by its values on
horizontal lifts: `F_A (v, w) = F_A (h (dπ v), h (dπ w))`, as it is horizontal. -/
private theorem gaugeCurvature_apply_horizontalLift_mfderiv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β A).val x
        ![hA.isEhresmannConnection.horizontalLift x (mfderiv (IB.prod IG) IB (proj G P) x v),
          hA.isEhresmannConnection.horizontalLift x (mfderiv (IB.prod IG) IB (proj G P) x w)] =
      (gaugeCurvature β A).val x ![v, w] := by
  -- The horizontal lift of `dπ v` is the horizontal part `v - (A v)♯` of `v`.
  have hh (z : TangentSpace (IB.prod IG) x) :
      (hA.isEhresmannConnection.horizontalLift x (mfderiv (IB.prod IG) IB (proj G P) x z) :
        TangentSpace (IB.prod IG) x) =
        z - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (A.val x ![z]) x := by
    rw [hA.rightFundamentalVectorField_apply_eq_sub_horizontalLift, sub_sub_cancel]
  rw [hh, hh]
  exact (gaugeCurvature_apply_sub_rightFundamentalVectorField_right hβ hA x _ _ _).trans
    (gaugeCurvature_apply_sub_rightFundamentalVectorField hβ hA x _ v w)

/-- **The two curvatures vanish at the same points.** For a connection form `A`, the curvature of
the Ehresmann connection `ker A` vanishes at `x` exactly when the curvature form `F_A` does. -/
theorem curvature_isEhresmannConnection_eq_zero_iff_gaugeCurvature_val_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) :
    hA.isEhresmannConnection.curvature x = 0 ↔ (gaugeCurvature β A).val x = 0 := by
  refine ⟨fun hK ↦ ?_, fun hF ↦ ?_⟩
  · refine ContinuousAlternatingMap.ext fun w ↦ ?_
    have h := hA.coe_curvature_isEhresmannConnection β x
      (mfderiv (IB.prod IG) IB (proj G P) x (w 0)) (mfderiv (IB.prod IG) IB (proj G P) x (w 1))
    rw [hK, LinearMap.zero_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, eq_comm,
      neg_eq_zero] at h
    rw [← FinVec.etaExpand_eq w]
    exact (gaugeCurvature_apply_horizontalLift_mfderiv β hβ hA x _ _).symm.trans
      ((rightFundamentalVectorField_eq_zero_iff x _).1 h)
  · ext u v
    rw [LinearMap.zero_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      coe_curvature_isEhresmannConnection β hA, hF, FunLike.coe_zero, Pi.zero_apply]
    exact neg_eq_zero.2 ((rightFundamentalVectorField_eq_zero_iff x _).2 rfl)

/-- **The Ehresmann connection of a connection form is flat exactly when the connection is.** For a
connection form `A`, the curvature of the Ehresmann connection `ker A` vanishes exactly when the
curvature form `F_A` does. Both are equivalent to involutivity of `ker A`
(`TauCeti.IsEhresmannConnection.isInvolutiveDistribution_iff_curvature_eq_zero` and
`TauCeti.PrincipalBundle.IsConnectionForm.isInvolutiveDistribution_horizontalDistribution_iff`). -/
theorem curvature_isEhresmannConnection_eq_zero_iff_gaugeCurvature_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    hA.isEhresmannConnection.curvature = 0 ↔ gaugeCurvature β A = 0 :=
  (hA.isEhresmannConnection.isInvolutiveDistribution_iff_curvature_eq_zero (by simp)).symm.trans
    (hA.isInvolutiveDistribution_horizontalDistribution_iff hβ)

end IsConnectionForm

end PrincipalBundle

end TauCeti
