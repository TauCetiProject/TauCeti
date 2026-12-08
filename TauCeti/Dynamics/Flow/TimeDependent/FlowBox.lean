/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Dynamics.Flow.Variational
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

/-!
# The flow box of a time-dependent vector field

Let `v : ℝ → E → E` be a time-dependent vector field on a Banach space whose suspension
`(τ, y) ↦ (1, v τ y)` (`TauCeti.timeDependentSuspension`) is globally Lipschitz, and let `φ` be its
time-dependent flow (`TauCeti.timeDependentFlow`). For a base time `τ₀`, the map

`Ψ (τ, z) = (τ, φ(τ₀, τ) z)` (`TauCeti.timeDependentFlowBox`)

is a homeomorphism of `ℝ × E` preserving the time coordinate, with inverse
`(τ, y) ↦ (τ, φ(τ, τ₀) y)`, and it is a `C^(n+1)` diffeomorphism when `v` is jointly `C^(n+1)`
(`TauCeti.timeDependentFlowBoxDiffeomorph`).
It is the flow box of the suspension of `v`: it carries the lines `t ↦ (t, z)`, the integral curves
of the constant field `(1, 0)`, to the integral curves of `(1, v)`.

More generally, `Ψ` carries the suspension `(1, w)` of any time-dependent field `w` to the
suspension `(1, Ψ_* w)` of the field

`(Ψ_* w) τ y = v τ y + Dφ(τ₀, τ)(z) (w τ z)`, where `z = φ(τ, τ₀) y`

(`TauCeti.timeDependentFlowBoxPushforward`), which agrees with `v` wherever `w` vanishes. For a
jointly `C¹` field `v` the differential of `Ψ` sends `(1, w τ z)` at `(τ, z)` to
`(1, (Ψ_* w) τ y)` at `Ψ (τ, z) = (τ, y)`
(`TauCeti.fderiv_timeDependentFlowBox_timeDependentSuspension`), so that `(1, Ψ_* w)` is Mathlib's
`VectorField.pullback` of `(1, w)` along `Ψ⁻¹`
(`TauCeti.timeDependentSuspension_timeDependentFlowBoxPushforward`), and the integral
curves of the suspension of `Ψ_* w` are exactly the images under `Ψ` of those of the suspension of
`w` (`TauCeti.isIntegralCurveOn_timeDependentFlowBox_comp_iff`). So a modification `w` of the
straightened field `(1, 0)` in flow-box coordinates is carried back to a modification `Ψ_* w - v`
of `v`, with the same transit behaviour, and it is `C^n` when `v` is `C^(n+1)` and `w` is `C^n`
(`TauCeti.contDiff_timeDependentFlowBoxPushforward`).

## Main definitions

* `TauCeti.timeDependentFlowBox`: the flow box `(τ, z) ↦ (τ, φ(τ₀, τ) z)`, as a homeomorphism.
* `TauCeti.timeDependentFlowBoxDiffeomorph`: the flow box of a jointly `C^(n+1)` field, as a
  `C^(n+1)` diffeomorphism.
* `TauCeti.timeDependentFlowBoxPushforward`: the time-dependent field `Ψ_* w` whose suspension is
  the image of the suspension of `w` under the flow box.

## Main results

* `TauCeti.contDiff_timeDependentFlowBox`, `TauCeti.contDiff_timeDependentFlowBox_symm`: the flow
  box and its inverse are `C^(n+1)` for a jointly `C^(n+1)` field.
* `TauCeti.fderiv_timeDependentFlowBox_timeDependentSuspension`: the differential of the flow box
  carries the suspension of `w` to the suspension of `Ψ_* w`.
* `TauCeti.timeDependentSuspension_timeDependentFlowBoxPushforward`: the suspension of `Ψ_* w` is
  the pullback of the suspension of `w` along `Ψ⁻¹`.
* `TauCeti.isIntegralCurveOn_timeDependentFlowBox_comp_iff`: a curve is an integral curve of the
  suspension of `w` exactly when its image under the flow box is an integral curve of the
  suspension of `Ψ_* w`.
* `TauCeti.timeDependentFlowBoxPushforward_apply_of_eq_zero`: `Ψ_* w` agrees with `v` where `w`
  vanishes.
* `TauCeti.contDiff_timeDependentFlowBoxPushforward`: `Ψ_* w` is `C^n` for a `C^(n+1)` field `v`
  and a `C^n` field `w`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.22 (flow-box coordinates) and Theorem 9.48 (time-dependent flows).
-/

public section

noncomputable section

open Set Function
open scoped NNReal Manifold ContDiff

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

/-- The flow box of a jointly `C^(n+1)` time-dependent field is `C^(n+1)`. -/
theorem contDiff_timeDependentFlowBox (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ (n + 1) (timeDependentFlowBox hv τ₀) := by
  have h : ⇑(timeDependentFlowBox hv τ₀) =
      fun p : ℝ × E ↦ (p.1, timeDependentFlow v hv τ₀ p.1 p.2) :=
    funext (timeDependentFlowBox_apply hv τ₀)
  rw [h]
  exact contDiff_fst.prodMk <| (contDiff_timeDependentFlow hv n hvs).comp
    (by fun_prop : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ ((τ₀, p.1), p.2))

/-- The inverse of the flow box of a jointly `C^(n+1)` time-dependent field is `C^(n+1)`. -/
theorem contDiff_timeDependentFlowBox_symm (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ (n + 1) (timeDependentFlowBox hv τ₀).symm := by
  have h : ⇑(timeDependentFlowBox hv τ₀).symm =
      fun p : ℝ × E ↦ (p.1, timeDependentFlow v hv p.1 τ₀ p.2) :=
    funext (timeDependentFlowBox_symm_apply hv τ₀)
  rw [h]
  exact contDiff_fst.prodMk <| (contDiff_timeDependentFlow hv n hvs).comp
    (by fun_prop : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ ((p.1, τ₀), p.2))

/-- The flow box of a jointly `C^(n+1)` time-dependent field, as a `C^(n+1)` diffeomorphism of
`ℝ × E`. -/
def timeDependentFlowBoxDiffeomorph (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ)
    (n : ℕ) (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    (ℝ × E) ≃ₘ^(n + 1)⟮𝓘(ℝ, ℝ × E), 𝓘(ℝ, ℝ × E)⟯ ℝ × E where
  toEquiv := (timeDependentFlowBox hv τ₀).toEquiv
  contMDiff_toFun := (contDiff_timeDependentFlowBox hv τ₀ n hvs).contMDiff
  contMDiff_invFun := (contDiff_timeDependentFlowBox_symm hv τ₀ n hvs).contMDiff

@[simp]
theorem coe_timeDependentFlowBoxDiffeomorph (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ⇑(timeDependentFlowBoxDiffeomorph hv τ₀ n hvs) = timeDependentFlowBox hv τ₀ :=
  (rfl)

@[simp]
theorem coe_timeDependentFlowBoxDiffeomorph_symm (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ⇑(timeDependentFlowBoxDiffeomorph hv τ₀ n hvs).symm = (timeDependentFlowBox hv τ₀).symm :=
  (rfl)

/-- The **pushforward of a time-dependent field `w` by the flow box** of `v` based at `τ₀`:

`(Ψ_* w) τ y = v τ y + Dφ(τ₀, τ)(z) (w τ z)`, where `z = φ(τ, τ₀) y`.

Its suspension `(1, Ψ_* w)` is the image of the suspension `(1, w)` under the flow box `Ψ`. -/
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
jointly `C^n`. -/
theorem contDiff_timeDependentFlowBoxPushforward (n : ℕ) {w : ℝ → E → E}
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2)
    (hws : ContDiff ℝ n fun p : ℝ × E ↦ w p.1 p.2) :
    ContDiff ℝ n fun p : ℝ × E ↦ timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 := by
  have hφ := contDiff_timeDependentFlow hv n hvs
  -- The flow-box coordinate `z = φ(τ, τ₀) y` and the derivative `Dφ(τ₀, τ)` there.
  have hz : ContDiff ℝ n fun p : ℝ × E ↦ timeDependentFlow v hv p.1 τ₀ p.2 :=
    (hφ.comp (by fun_prop : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ ((p.1, τ₀), p.2))).of_le
      (by exact_mod_cast Nat.le_succ n)
  have hD : ContDiff ℝ n fun p : ℝ × E ↦
      fderiv ℝ (timeDependentFlow v hv τ₀ p.1) (timeDependentFlow v hv p.1 τ₀ p.2) :=
    ContDiff.fderiv (f := fun (p : ℝ × E) (z : E) ↦ timeDependentFlow v hv τ₀ p.1 z)
      (hφ.comp (by fun_prop : ContDiff ℝ (n + 1) fun q : (ℝ × E) × E ↦ ((τ₀, q.1.1), q.2))) hz
      le_rfl
  simp only [timeDependentFlowBoxPushforward_apply]
  exact (hvs.of_le (by exact_mod_cast Nat.le_succ n)).add
    (hD.clm_apply (hws.comp (contDiff_fst.prodMk hz)))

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
    ((contDiff_timeDependentFlow hv 0 (by simpa using hvs)).comp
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
  set D := timeDependentFlowBoxDiffeomorph hv τ₀ 0 (by simpa using hvs)
  have h₁ := D.fderiv_symm_comp_fderiv one_ne_zero (D.symm q)
  have h₂ := D.fderiv_comp_fderiv_symm one_ne_zero q
  rw [Diffeomorph.apply_symm_apply] at h₁
  simp only [D, coe_timeDependentFlowBoxDiffeomorph, coe_timeDependentFlowBoxDiffeomorph_symm]
    at h₁ h₂
  let M : (ℝ × E) ≃L[ℝ] ℝ × E := .ofContinuousLinearMap
    (fderiv ℝ (timeDependentFlowBox hv τ₀).symm q)
    (fderiv ℝ (timeDependentFlowBox hv τ₀) ((timeDependentFlowBox hv τ₀).symm q)) h₁ h₂
  rw [VectorField.pullback_eq_of_fderiv_eq (M := M)
      (ContinuousLinearMap.ext fun _ ↦ by simp [M]),
    ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    fderiv_timeDependentFlowBox_timeDependentSuspension hvs, Homeomorph.apply_symm_apply]

/-- **The flow box carries the integral curves of the suspension of `w` to those of its
pushforward, and no others.** For a jointly `C¹` field `v`, a curve `γ` is an integral curve of
`(1, w)` on `s` exactly when `Ψ ∘ γ` is an integral curve of `(1, Ψ_* w)` on `s`. -/
theorem isIntegralCurveOn_timeDependentFlowBox_comp_iff
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {w : ℝ → E → E} {γ : ℝ → ℝ × E}
    {s : Set ℝ} :
    IsIntegralCurveOn (timeDependentFlowBox hv τ₀ ∘ γ)
        (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s ↔
      IsIntegralCurveOn γ (fun _ ↦ timeDependentSuspension w) s := by
  set D := timeDependentFlowBoxDiffeomorph hv τ₀ 0 (by simpa using hvs)
  refine ⟨fun hγ t ht ↦ ?_, fun hγ t ht ↦ ?_⟩
  · -- Pull back along the inverse: `γ = Ψ⁻¹ ∘ (Ψ ∘ γ)`.
    have hinv := D.fderiv_symm_comp_fderiv one_ne_zero (γ t)
    have h := (D.symm.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    simp only [D, coe_timeDependentFlowBoxDiffeomorph,
      coe_timeDependentFlowBoxDiffeomorph_symm] at hinv h
    -- The inverse differential sends `(1, Ψ_* w)` at `Ψ (γ t)` back to `(1, w)` at `γ t`.
    have hback := DFunLike.congr_fun hinv (timeDependentSuspension w (γ t))
    rw [ContinuousLinearMap.comp_apply, fderiv_timeDependentFlowBox_timeDependentSuspension hvs,
      ContinuousLinearMap.id_apply] at hback
    simpa only [← comp_assoc, Homeomorph.symm_comp_self, id_comp, comp_apply, hback] using h
  · have h := (D.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    simp only [D, coe_timeDependentFlowBoxDiffeomorph] at h
    rwa [fderiv_timeDependentFlowBox_timeDependentSuspension hvs] at h

/-- The image under the flow box of an integral curve of the suspension of `w` is an integral
curve of the suspension of its pushforward. -/
theorem IsIntegralCurveOn.timeDependentFlowBox_comp (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2)
    {w : ℝ → E → E} {γ : ℝ → ℝ × E} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ timeDependentSuspension w) s) :
    IsIntegralCurveOn (timeDependentFlowBox hv τ₀ ∘ γ)
      (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s :=
  (isIntegralCurveOn_timeDependentFlowBox_comp_iff hvs).2 hγ

/-- The image under the inverse flow box of an integral curve of the suspension of the pushforward
of `w` is an integral curve of the suspension of `w`. -/
theorem IsIntegralCurveOn.timeDependentFlowBox_symm_comp
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {w : ℝ → E → E} {η : ℝ → ℝ × E} {s : Set ℝ}
    (hη : IsIntegralCurveOn η
      (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s) :
    IsIntegralCurveOn ((timeDependentFlowBox hv τ₀).symm ∘ η)
      (fun _ ↦ timeDependentSuspension w) s := by
  rw [← isIntegralCurveOn_timeDependentFlowBox_comp_iff hvs, ← comp_assoc,
    (timeDependentFlowBox hv τ₀).self_comp_symm, id_comp]
  exact hη

end TauCeti
