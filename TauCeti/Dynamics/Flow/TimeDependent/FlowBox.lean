/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.Calculus.VectorField
public import TauCeti.Dynamics.Flow.Variational
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# The flow box of a time-dependent vector field

Let `v : ℝ → E → E` be a time-dependent vector field on a Banach space whose suspension
`(τ, y) ↦ (1, v τ y)` (`TauCeti.timeDependentSuspension`) is globally Lipschitz, and let `φ` be its
time-dependent flow (`TauCeti.timeDependentFlow`). For a base time `τ₀`, the map

`Ψ (τ, z) = (τ, φ(τ₀, τ) z)` (`TauCeti.timeDependentFlowBox`)

is a homeomorphism of `ℝ × E` preserving the time coordinate, with inverse
`(τ, y) ↦ (τ, φ(τ, τ₀) y)`, and it is a `C^r` diffeomorphism when `v` is jointly `C^r`
(`TauCeti.timeDependentFlowBoxDiffeomorph`).
It is the flow box of the suspension of `v`: it carries the lines `t ↦ (t, z)`, the integral curves
of the constant field `(1, 0)`, to the integral curves of `(1, v)`.

More generally, for a jointly `C¹` field `v`, the map `Ψ` carries the suspension `(1, w)` of any
time-dependent field `w` to the
suspension `(1, Ψ_* w)` of the field

`(Ψ_* w) τ y = v τ y + Dφ(τ₀, τ)(z) (w τ z)`, where `z = φ(τ, τ₀) y`

(`TauCeti.timeDependentFlowBoxPushforward`), which agrees with `v` at the points `Ψ (τ, z)` with
`w τ z = 0`. For a jointly `C¹` field `v` the differential of `Ψ` sends `(1, w τ z)` at `(τ, z)` to
`(1, (Ψ_* w) τ y)` at `Ψ (τ, z) = (τ, y)`
(`TauCeti.fderiv_timeDependentFlowBox_timeDependentSuspension`), so that `(1, Ψ_* w)` is Mathlib's
`VectorField.pullback` of `(1, w)` along `Ψ⁻¹`
(`TauCeti.timeDependentSuspension_timeDependentFlowBoxPushforward`), and the integral curves of the
suspension of `Ψ_* w` are exactly the images under `Ψ` of those of the suspension of `w`
(`TauCeti.isIntegralCurveOn_timeDependentFlowBox_comp_iff`). So a modification `w` of the
straightened field `(1, 0)` in flow-box coordinates is carried back to a modification `Ψ_* w - v` of
`v`, with the same transit behaviour, and it is `C^n` when `v` is `C^(n+1)` and `w` is `C^n`
(`TauCeti.contDiff_timeDependentFlowBoxPushforward`).

The size of that modification is controlled by the size of `w`. Jointly in `(τ, y)`, for a jointly
`C^(n+1)` field `v` and compact sets `T` of times and `B` of points, the derivatives of orders `0`
to `n` of `Ψ_* w - v` at the times of `T` are at most a constant times those of a jointly `C^n`
field `w` whose slices are supported in `B`
(`TauCeti.exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le`). The difference is
`G ∘ Ψ⁻¹` with `G (τ, x) = Dφ(τ₀, τ)(x) (w τ x)`. The derivatives of `(τ, x) ↦ Dφ(τ₀, τ)(x)` on
`T × B` (`TauCeti.contDiff_fderiv_timeDependentFlow_uncurry`), and those of `Ψ⁻¹` on `Ψ (T × B)`,
are bounded by continuity and compactness, and Leibniz' rule for `G` and the chain rule for
`G ∘ Ψ⁻¹` give the estimate. If `E` is infinite-dimensional, a continuous field supported in a
compact set is zero, so then `w = 0` and `Ψ_* w = v`; the estimate says something about nonzero `w`
only for finite-dimensional `E`.

## Main definitions

* `TauCeti.timeDependentFlowBox`: the flow box `(τ, z) ↦ (τ, φ(τ₀, τ) z)`, as a homeomorphism.
* `TauCeti.timeDependentFlowBoxDiffeomorph`: the flow box of a jointly `C^r` field, as a `C^r`
  diffeomorphism.
* `TauCeti.timeDependentFlowBoxPushforward`: the time-dependent field `Ψ_* w` whose suspension is
  the image of the suspension of `w` under the flow box, for a jointly `C¹` field `v`.

## Main results

The field `v` is jointly `C¹` in the three results on the differential, the pullback and the
integral curves.

* `TauCeti.contDiff_timeDependentFlowBox`, `TauCeti.contDiff_timeDependentFlowBox_symm`: the flow
  box and its inverse are `C^r` for a jointly `C^r` field, for every `r : ℕ∞`.
* `TauCeti.fderiv_timeDependentFlowBox_timeDependentSuspension`: the differential of the flow box
  carries the suspension of `w` to the suspension of `Ψ_* w`.
* `TauCeti.timeDependentSuspension_timeDependentFlowBoxPushforward`: the suspension of `Ψ_* w` is
  the pullback of the suspension of `w` along `Ψ⁻¹`.
* `TauCeti.isIntegralCurveOn_timeDependentFlowBox_comp_iff`: a curve is an integral curve of the
  suspension of `w` exactly when its image under the flow box is an integral curve of the
  suspension of `Ψ_* w`.
* `TauCeti.timeDependentFlowBoxPushforward_apply_of_eq_zero`: `Ψ_* w` agrees with `v` at the points
  whose flow-box coordinates are a zero of `w`.
* `TauCeti.contDiff_timeDependentFlowBoxPushforward`: `Ψ_* w` is `C^n` for a `C^(n+1)` field `v`
  and a `C^n` field `w`.
* `TauCeti.norm_timeDependentFlowBoxPushforward_sub_le`,
  `TauCeti.norm_fderiv_timeDependentFlowBoxPushforward_sub_le`: `Ψ_* w τ - v τ` and its derivative
  are bounded in terms of `w τ` and its derivative at the flow-box coordinate, the bound
  `exp (K |τ - τ₀|)` on the derivatives of the time maps, and the second derivative of `φ(τ₀, τ)`.
  The bound on the derivative is for a jointly `C²` field `v` and a differentiable slice `w τ`.
* `TauCeti.exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le`: the joint `C^n`
  size of `Ψ_* w - v` at the times of a compact set is at most a constant times that of a jointly
  `C^n` field `w` with slices supported in a fixed compact set, for a jointly `C^(n+1)` field `v`.
  Such a field `w` can be nonzero only if `E` is finite-dimensional.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.22 (flow-box coordinates) and Theorem 9.48 (time-dependent flows).
-/

public section

noncomputable section

open Set Function
open scoped NNReal Manifold ContDiff Nat Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}
  {v : ℝ → E → E} (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ)

/-- The **flow box** of a time-dependent field `v` based at the time `τ₀`: the time-preserving
homeomorphism `(τ, z) ↦ (τ, φ(τ₀, τ) z)` of `ℝ × E`, where `φ` is the time-dependent flow of `v`.
It carries the line `t ↦ (t, z)` to the integral curve of the suspension of `v` through
`(τ₀, z)`. -/
def timeDependentFlowBox (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ) :
    ℝ × E ≃ₜ ℝ × E where
  toFun p := (p.1, timeDependentFlow v hv τ₀ p.1 p.2)
  invFun p := (p.1, timeDependentFlow v hv p.1 τ₀ p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk <| (continuous_timeDependentFlow v hv).comp
    (by fun_prop : Continuous fun p : ℝ × E ↦ ((τ₀, p.1), p.2))
  continuous_invFun := continuous_fst.prodMk <| (continuous_timeDependentFlow v hv).comp
    (by fun_prop : Continuous fun p : ℝ × E ↦ ((p.1, τ₀), p.2))

@[simp]
theorem timeDependentFlowBox_apply (p : ℝ × E) :
    timeDependentFlowBox hv τ₀ p = (p.1, timeDependentFlow v hv τ₀ p.1 p.2) :=
  (rfl)

@[simp]
theorem timeDependentFlowBox_symm_apply (p : ℝ × E) :
    (timeDependentFlowBox hv τ₀).symm p = (p.1, timeDependentFlow v hv p.1 τ₀ p.2) :=
  (rfl)

/-- The flow box is the identity on the slice `{τ₀} × E` of its base time. -/
theorem timeDependentFlowBox_base (z : E) : timeDependentFlowBox hv τ₀ (τ₀, z) = (τ₀, z) := by
  simp

/-- The flow box of a jointly `C^r` time-dependent field is `C^r`, for every `r : ℕ∞`. -/
theorem contDiff_timeDependentFlowBox {r : ℕ∞}
    (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ r (timeDependentFlowBox hv τ₀) := by
  have h : ⇑(timeDependentFlowBox hv τ₀) =
      fun p : ℝ × E ↦ (p.1, timeDependentFlow v hv τ₀ p.1 p.2) :=
    funext (timeDependentFlowBox_apply hv τ₀)
  rw [h]
  exact contDiff_fst.prodMk <| (contDiff_timeDependentFlow hv hvs).comp
    (by fun_prop : ContDiff ℝ r fun p : ℝ × E ↦ ((τ₀, p.1), p.2))

/-- The inverse of the flow box of a jointly `C^r` time-dependent field is `C^r`, for every
`r : ℕ∞`. -/
theorem contDiff_timeDependentFlowBox_symm {r : ℕ∞}
    (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ r (timeDependentFlowBox hv τ₀).symm := by
  have h : ⇑(timeDependentFlowBox hv τ₀).symm =
      fun p : ℝ × E ↦ (p.1, timeDependentFlow v hv p.1 τ₀ p.2) :=
    funext (timeDependentFlowBox_symm_apply hv τ₀)
  rw [h]
  exact contDiff_fst.prodMk <| (contDiff_timeDependentFlow hv hvs).comp
    (by fun_prop : ContDiff ℝ r fun p : ℝ × E ↦ ((p.1, τ₀), p.2))

/-- The flow box of a jointly `C^r` time-dependent field, as a `C^r` diffeomorphism of `ℝ × E`. -/
def timeDependentFlowBoxDiffeomorph (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ)
    {r : ℕ∞} (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2) :
    (ℝ × E) ≃ₘ^r⟮𝓘(ℝ, ℝ × E), 𝓘(ℝ, ℝ × E)⟯ ℝ × E where
  toEquiv := (timeDependentFlowBox hv τ₀).toEquiv
  contMDiff_toFun := (contDiff_timeDependentFlowBox hv τ₀ hvs).contMDiff
  contMDiff_invFun := (contDiff_timeDependentFlowBox_symm hv τ₀ hvs).contMDiff

@[simp]
theorem coe_timeDependentFlowBoxDiffeomorph {r : ℕ∞}
    (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2) :
    ⇑(timeDependentFlowBoxDiffeomorph hv τ₀ hvs) = timeDependentFlowBox hv τ₀ :=
  (rfl)

@[simp]
theorem coe_timeDependentFlowBoxDiffeomorph_symm {r : ℕ∞}
    (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2) :
    ⇑(timeDependentFlowBoxDiffeomorph hv τ₀ hvs).symm = (timeDependentFlowBox hv τ₀).symm :=
  (rfl)

/-- The **pushforward of a time-dependent field `w` by the flow box** of `v` based at `τ₀`:

`(Ψ_* w) τ y = v τ y + Dφ(τ₀, τ)(z) (w τ z)`, where `z = φ(τ, τ₀) y`.

For a jointly `C¹` field `v`, its suspension `(1, Ψ_* w)` is the image of the suspension `(1, w)`
under the flow box `Ψ`. -/
def timeDependentFlowBoxPushforward (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ)
    (w : ℝ → E → E) : ℝ → E → E := fun τ y ↦
  v τ y + fderiv ℝ (timeDependentFlow v hv τ₀ τ) (timeDependentFlow v hv τ τ₀ y)
    (w τ (timeDependentFlow v hv τ τ₀ y))

theorem timeDependentFlowBoxPushforward_apply (w : ℝ → E → E) (τ : ℝ) (y : E) :
    timeDependentFlowBoxPushforward hv τ₀ w τ y =
      v τ y + fderiv ℝ (timeDependentFlow v hv τ₀ τ) (timeDependentFlow v hv τ τ₀ y)
        (w τ (timeDependentFlow v hv τ τ₀ y)) :=
  (rfl)

/-- The pushforward read in flow-box coordinates: at `y = φ(τ₀, τ) z` it is
`v τ y + Dφ(τ₀, τ)(z) (w τ z)`. -/
@[simp]
theorem timeDependentFlowBoxPushforward_apply_timeDependentFlow (w : ℝ → E → E) (τ : ℝ) (z : E) :
    timeDependentFlowBoxPushforward hv τ₀ w τ (timeDependentFlow v hv τ₀ τ z) =
      v τ (timeDependentFlow v hv τ₀ τ z) +
        fderiv ℝ (timeDependentFlow v hv τ₀ τ) z (w τ z) := by
  simp [timeDependentFlowBoxPushforward_apply]

/-- The pushforward of `w` agrees with `v` at the points whose flow-box coordinates are a zero
of `w`. -/
theorem timeDependentFlowBoxPushforward_apply_of_eq_zero {w : ℝ → E → E} {τ : ℝ} {y : E}
    (hw : w τ (timeDependentFlow v hv τ τ₀ y) = 0) :
    timeDependentFlowBoxPushforward hv τ₀ w τ y = v τ y := by
  simp [timeDependentFlowBoxPushforward_apply, hw]

/-- The pushforward of `w` agrees with `v` at every time at which `w` vanishes identically. -/
theorem timeDependentFlowBoxPushforward_of_eq_zero {w : ℝ → E → E} {τ : ℝ} (hw : w τ = 0) :
    timeDependentFlowBoxPushforward hv τ₀ w τ = v τ :=
  funext fun _ ↦ timeDependentFlowBoxPushforward_apply_of_eq_zero hv τ₀ (by simp [hw])

/-- The pushforward of the zero field, the field of the straightened flow `(1, 0)`, is `v`. -/
@[simp]
theorem timeDependentFlowBoxPushforward_zero :
    timeDependentFlowBoxPushforward hv τ₀ (fun _ _ ↦ 0) = v :=
  funext fun _ ↦ timeDependentFlowBoxPushforward_of_eq_zero hv τ₀ rfl

/-- The pushforward of a `C^n` field `w` by the flow box of a jointly `C^(n+1)` field `v` is
jointly `C^n`, for every `n : ℕ∞`. -/
theorem contDiff_timeDependentFlowBoxPushforward (n : ℕ∞) {w : ℝ → E → E}
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2)
    (hws : ContDiff ℝ n fun p : ℝ × E ↦ w p.1 p.2) :
    ContDiff ℝ n fun p : ℝ × E ↦ timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 := by
  have hvn : ContDiff ℝ n fun p : ℝ × E ↦ v p.1 p.2 := hvs.of_le le_self_add
  -- The flow-box coordinate `z = φ(τ, τ₀) y` and the derivative `Dφ(τ₀, τ)` there.
  have hz : ContDiff ℝ n fun p : ℝ × E ↦ timeDependentFlow v hv p.1 τ₀ p.2 :=
    (contDiff_timeDependentFlow hv hvn).comp
      (by fun_prop : ContDiff ℝ n fun p : ℝ × E ↦ ((p.1, τ₀), p.2))
  have hD : ContDiff ℝ n fun p : ℝ × E ↦
      fderiv ℝ (timeDependentFlow v hv τ₀ p.1) (timeDependentFlow v hv p.1 τ₀ p.2) :=
    (contDiff_fderiv_timeDependentFlow_uncurry hv n hvs τ₀).comp (contDiff_fst.prodMk hz)
  simp only [timeDependentFlowBoxPushforward_apply]
  exact hvn.add (hD.clm_apply (hws.comp (contDiff_fst.prodMk hz)))

variable {hv τ₀}

/-- **The differential of the flow box carries the suspension of `w` to that of its
pushforward.** For a jointly `C¹` field `v`, the differential of the flow box at `p` sends
`(1, w p.1 p.2)` to `(1, (Ψ_* w) τ y)` at `Ψ p = (τ, y)`. -/
theorem fderiv_timeDependentFlowBox_timeDependentSuspension
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (w : ℝ → E → E) (p : ℝ × E) :
    fderiv ℝ (timeDependentFlowBox hv τ₀) p (timeDependentSuspension w p) =
      timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)
        (timeDependentFlowBox hv τ₀ p) := by
  obtain ⟨τ, z⟩ := p
  -- The second component `F (t, x) = φ(τ₀, t) x` of the flow box is differentiable.
  set F : ℝ × E → E := fun q ↦ timeDependentFlow v hv τ₀ q.1 q.2
  have hF : DifferentiableAt ℝ F (τ, z) :=
    ((contDiff_timeDependentFlow hv (r := 1) (by simpa using hvs)).comp
      (by fun_prop : ContDiff ℝ 1 fun q : ℝ × E ↦ ((τ₀, q.1), q.2))).differentiable
      one_ne_zero _
  -- Its partial derivative in time is the field, ...
  have htime : fderiv ℝ F (τ, z) (1, 0) = v τ (timeDependentFlow v hv τ₀ τ z) := by
    have h := hF.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ z))
    exact h.unique (hasDerivAt_timeDependentFlow v hv τ₀ τ z)
  -- ... and its partial derivative in space is the derivative of the time-`τ` map.
  have hspace (u : E) : fderiv ℝ F (τ, z) (0, u) =
      fderiv ℝ (timeDependentFlow v hv τ₀ τ) z u := by
    have h := hF.hasFDerivAt.comp z ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))
    rw [← h.unique (differentiable_timeDependentFlow hv hvs τ₀ τ z).hasFDerivAt]
    simp
  have hΨ : ⇑(timeDependentFlowBox hv τ₀) = fun q : ℝ × E ↦ (q.1, F q) :=
    funext (timeDependentFlowBox_apply hv τ₀)
  have hdecomp : ((1 : ℝ), w τ z) = (1, 0) + (0, w τ z) := by simp
  rw [hΨ, DifferentiableAt.fderiv_prodMk differentiableAt_fst hF]
  simp only [timeDependentSuspension_apply, ContinuousLinearMap.prod_apply, fderiv_fst,
    ContinuousLinearMap.coe_fst']
  rw [hdecomp, map_add, htime, hspace, timeDependentFlowBoxPushforward_apply_timeDependentFlow]

/-- **The suspension of the pushforward is the pullback along the inverse flow box**: for a
jointly `C¹` field `v`, `(1, Ψ_* w)` is the vector field `VectorField.pullback ℝ Ψ⁻¹ (1, w)`, the
image of `(1, w)` under the diffeomorphism `Ψ`. -/
theorem timeDependentSuspension_timeDependentFlowBoxPushforward
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (w : ℝ → E → E) :
    timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w) =
      VectorField.pullback ℝ (timeDependentFlowBox hv τ₀).symm (timeDependentSuspension w) := by
  funext q
  obtain ⟨p, rfl⟩ := (timeDependentFlowBox hv τ₀).surjective q
  set D := timeDependentFlowBoxDiffeomorph hv τ₀ (r := 1) (by simpa using hvs)
  have hd := D.differentiable one_ne_zero p
  have hds := D.symm.differentiable one_ne_zero (D p)
  simp only [D, coe_timeDependentFlowBoxDiffeomorph, coe_timeDependentFlowBoxDiffeomorph_symm]
    at hd hds
  have h := (timeDependentFlowBox hv τ₀).toOpenPartialHomeomorph.vectorFieldPullback_symm_apply
    (timeDependentSuspension w) (mem_univ p) hd hds
  simp only [Homeomorph.toOpenPartialHomeomorph_apply,
    Homeomorph.toOpenPartialHomeomorph_symm_apply] at h
  rw [h, fderiv_timeDependentFlowBox_timeDependentSuspension hvs]

/-- **The flow box carries the integral curves of the suspension of `w` to those of its
pushforward, and no others.** For a jointly `C¹` field `v`, a curve `γ` is an integral curve of
`(1, w)` on `s` exactly when `Ψ ∘ γ` is an integral curve of `(1, Ψ_* w)` on `s`. -/
theorem isIntegralCurveOn_timeDependentFlowBox_comp_iff
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {w : ℝ → E → E} {γ : ℝ → ℝ × E}
    {s : Set ℝ} :
    IsIntegralCurveOn (timeDependentFlowBox hv τ₀ ∘ γ)
        (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s ↔
      IsIntegralCurveOn γ (fun _ ↦ timeDependentSuspension w) s := by
  set D := timeDependentFlowBoxDiffeomorph hv τ₀ (r := 1) (by simpa using hvs)
  have hXY (p : ℝ × E) : mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) D p (timeDependentSuspension w p) =
      timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w) (D p) := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_timeDependentFlowBox_timeDependentSuspension hvs w p
  exact isMIntegralCurveOn_iff_isIntegralCurveOn.symm.trans <|
    (D.isMIntegralCurveOn_comp_iff (by simp) hXY).trans isMIntegralCurveOn_iff_isIntegralCurveOn

/-- For a jointly `C¹` field `v`, the image under the flow box of an integral curve of the
suspension of `w` is an integral curve of the suspension of its pushforward. -/
theorem _root_.IsIntegralCurveOn.timeDependentFlowBox_comp
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2)
    {w : ℝ → E → E} {γ : ℝ → ℝ × E} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ timeDependentSuspension w) s) :
    IsIntegralCurveOn (timeDependentFlowBox hv τ₀ ∘ γ)
      (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s :=
  (isIntegralCurveOn_timeDependentFlowBox_comp_iff hvs).2 hγ

/-- For a jointly `C¹` field `v`, the image under the inverse flow box of an integral curve of the
suspension of the pushforward of `w` is an integral curve of the suspension of `w`. -/
theorem _root_.IsIntegralCurveOn.timeDependentFlowBox_symm_comp
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {w : ℝ → E → E} {η : ℝ → ℝ × E} {s : Set ℝ}
    (hη : IsIntegralCurveOn η
      (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s) :
    IsIntegralCurveOn ((timeDependentFlowBox hv τ₀).symm ∘ η)
      (fun _ ↦ timeDependentSuspension w) s := by
  rw [← isIntegralCurveOn_timeDependentFlowBox_comp_iff hvs, ← comp_assoc,
    (timeDependentFlowBox hv τ₀).self_comp_symm, id_comp]
  exact hη

/-- **Size of a flow-box pushforward**: the pushforward of `w` differs from `v` at `(τ, y)` by at
most `exp (K |τ - τ₀|) ‖w τ z‖`, where `z = φ(τ, τ₀) y` is the flow-box coordinate of `y`. -/
theorem norm_timeDependentFlowBoxPushforward_sub_le (w : ℝ → E → E) (τ : ℝ) (y : E) :
    ‖timeDependentFlowBoxPushforward hv τ₀ w τ y - v τ y‖ ≤
      Real.exp (K * |τ - τ₀|) * ‖w τ (timeDependentFlow v hv τ τ₀ y)‖ := by
  rw [timeDependentFlowBoxPushforward_apply, add_sub_cancel_left]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_timeDependentFlow_le v hv τ₀ τ _) (norm_nonneg _))

/-- **Derivative of a flow-box pushforward**: for a jointly `C²` field `v` and a field `w τ` which
is differentiable in space, the derivative of `Ψ_* w τ - v τ` at `y` has norm at most
`exp (K |τ - τ₀|) (exp (K |τ - τ₀|) ‖D(w τ)(z)‖ + ‖D²φ(τ₀, τ)(z)‖ ‖w τ z‖)`, where
`z = φ(τ, τ₀) y` is the flow-box coordinate of `y`. -/
theorem norm_fderiv_timeDependentFlowBoxPushforward_sub_le
    (hvs : ContDiff ℝ 2 fun p : ℝ × E ↦ v p.1 p.2) {w : ℝ → E → E} {τ : ℝ}
    (hw : Differentiable ℝ (w τ)) (y : E) :
    ‖fderiv ℝ (fun y ↦ timeDependentFlowBoxPushforward hv τ₀ w τ y - v τ y) y‖ ≤
      Real.exp (K * |τ - τ₀|) * (Real.exp (K * |τ - τ₀|) *
        ‖fderiv ℝ (w τ) (timeDependentFlow v hv τ τ₀ y)‖ +
        ‖fderiv ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) (timeDependentFlow v hv τ τ₀ y)‖ *
          ‖w τ (timeDependentFlow v hv τ τ₀ y)‖) := by
  set z := timeDependentFlow v hv τ τ₀ y
  -- `Ψ_* w τ - v τ = G ∘ φ(τ, τ₀)` for `G x = Dφ(τ₀, τ)(x) (w τ x)`.
  have hsub : (fun y ↦ timeDependentFlowBoxPushforward hv τ₀ w τ y - v τ y) =
      (fun x ↦ fderiv ℝ (timeDependentFlow v hv τ₀ τ) x (w τ x)) ∘
        timeDependentFlow v hv τ τ₀ := by
    funext y
    simp [timeDependentFlowBoxPushforward_apply]
  have hA : Differentiable ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) :=
    ((contDiff_timeDependentFlow_apply hv (r := 2) (by simpa using hvs) τ₀ τ).fderiv_right
      (m := 1) le_rfl).differentiable one_ne_zero
  have hφ := differentiable_timeDependentFlow hv (hvs.of_le (by norm_num)) τ τ₀ y
  rw [hsub, fderiv_comp y ((hA z).clm_apply (hw z)) hφ, fderiv_clm_apply (hA z) (hw z), mul_comm]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_
    (norm_fderiv_timeDependentFlow_le v hv τ τ₀ y |>.trans_eq (by rw [abs_sub_comm]))
    (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_timeDependentFlow_le v hv τ₀ τ z) (norm_nonneg _)))
    ?_)
  calc ‖(fderiv ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) z).flip (w τ z)‖
      ≤ ‖(fderiv ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) z).flip‖ * ‖w τ z‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [ContinuousLinearMap.opNorm_flip]

/-- **The flow-box pushforward is `C^n`-continuous at the zero field, jointly in the time and the
point.** Let `v` be jointly `C^(n+1)`, let `T` be a compact set of times and `B` a compact subset
of `E`. There is a constant `C` such that, for every jointly `C^n` field `w` whose slices are
supported in `B` and whose derivatives of orders `0` to `n` in `(τ, z)` are bounded by `ε` at the
times of `T`, the derivatives of orders `0` to `n` in `(τ, y)` of the difference
`(Ψ_* w) τ y - v τ y` are bounded by `C ε` at the times of `T`. If `E` is infinite-dimensional, the
condition on the supports forces `w = 0`, and the difference is zero. -/
theorem exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le {n : ℕ}
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) {T : Set ℝ} (hT : IsCompact T)
    {B : Set E} (hB : IsCompact B) :
    ∃ C, 0 ≤ C ∧ ∀ {w : ℝ → E → E} {ε : ℝ}, ContDiff ℝ n (fun p : ℝ × E ↦ w p.1 p.2) →
      (∀ τ, support (w τ) ⊆ B) →
      (∀ τ ∈ T, ∀ z, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p : ℝ × E ↦ w p.1 p.2) (τ, z)‖ ≤ ε) →
      ∀ τ ∈ T, ∀ y, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun p : ℝ × E ↦
        timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 - v p.1 p.2) (τ, y)‖ ≤ C * ε := by
  -- The derivatives of `(τ, x) ↦ Dφ(τ₀, τ)(x)` on `T × B` and of `Ψ⁻¹` on `Ψ (T × B)` are bounded.
  have hDφ := contDiff_fderiv_timeDependentFlow_uncurry hv n hvs τ₀
  have hΦc : ContDiff ℝ n (timeDependentFlowBox hv τ₀).symm :=
    contDiff_timeDependentFlowBox_symm hv τ₀ (r := n) (hvs.of_le le_self_add)
  obtain ⟨A, -, hA⟩ := hDφ.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    (hT.prod hB) (subset_univ _)
  obtain ⟨D, -, hD⟩ := hΦc.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    ((hT.prod hB).image (timeDependentFlowBox hv τ₀).continuous) (subset_univ _)
  refine ⟨n ! * (2 ^ n * |A|) * max 1 D ^ n, by positivity, ?_⟩
  intro w ε hw hsupp hε τ hτ y j hj
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε τ hτ y 0 (Nat.zero_le n))
  set z := timeDependentFlow v hv τ τ₀ y
  -- The difference is `G ∘ Ψ⁻¹` with `G (τ, x) = Dφ(τ₀, τ)(x) (w τ x)`, both `C^n`.
  set G : ℝ × E → E := fun p ↦ fderiv ℝ (timeDependentFlow v hv τ₀ p.1) p.2 (w p.1 p.2)
  have hG : ContDiff ℝ n G := hDφ.clm_apply hw
  have hfun : (fun p : ℝ × E ↦ timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 - v p.1 p.2) =
      G ∘ (timeDependentFlowBox hv τ₀).symm := by
    funext p
    simp [timeDependentFlowBoxPushforward_apply, G]
  by_cases hz : z ∈ B
  · -- Leibniz' rule bounds the derivatives of `G` at `Ψ⁻¹ (τ, y) = (τ, z)`.
    have hΨy : (timeDependentFlowBox hv τ₀).symm (τ, y) = (τ, z) := by simp [z]
    have hGz : ∀ k ≤ n,
        ‖iteratedFDeriv ℝ k G ((timeDependentFlowBox hv τ₀).symm (τ, y))‖ ≤ 2 ^ n * (|A| * ε) := by
      intro k hk
      rw [hΨy]
      refine ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
        ContinuousLinearMap.norm_id_le hDφ hw
        (fun i hi ↦ (hA i hi (τ, z) ⟨hτ, hz⟩).trans (le_abs_self _)) (fun i hi ↦ hε τ hτ z i hi)
        hk).trans ?_
      gcongr
      norm_num
    -- The chain rule through `Ψ⁻¹`, whose derivatives are bounded at `(τ, y) = Ψ (τ, z)`.
    have hy : timeDependentFlowBox hv τ₀ (τ, z) = (τ, y) := by simp [z]
    rw [hfun]
    refine (norm_iteratedFDeriv_comp_le_factorial_mul_pow hG hΦc hj (τ, y) (le_max_left 1 D)
      hGz fun k _ hk ↦ hy ▸ (hD k hk _ ⟨(τ, z), ⟨hτ, hz⟩, rfl⟩).trans (le_max_right _ _)).trans_eq
        (by ring)
  · -- Off `φ(τ₀, τ) B` the difference vanishes near `(τ, y)`, since `w` vanishes off `B`.
    have hopen : IsOpen ((fun p : ℝ × E ↦ timeDependentFlow v hv p.1 τ₀ p.2) ⁻¹' Bᶜ) :=
      hB.isClosed.isOpen_compl.preimage ((continuous_snd.comp hΦc.continuous).congr fun _ ↦ by simp)
    have hev : (fun p : ℝ × E ↦ timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 - v p.1 p.2)
        =ᶠ[𝓝 (τ, y)] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hz] with p hp
      have hw0 : w p.1 (timeDependentFlow v hv p.1 τ₀ p.2) = 0 :=
        notMem_support.1 fun hs ↦ hp (hsupp p.1 hs)
      simp [timeDependentFlowBoxPushforward_apply, hw0]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, norm_zero]
    positivity

end TauCeti
