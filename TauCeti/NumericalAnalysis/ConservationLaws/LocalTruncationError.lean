/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.NumericalAnalysis.ConservationLaws.OrderBarrier
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.AffineProfile
import TauCeti.Analysis.Calculus.Deriv.Stencil
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.PDE.ConservationLaws.ClassicalSolution

/-!
# The local truncation error of a conservative scheme

Let `F` be a numerical flux of stencil `(p, q)` consistent with `f`, let `μ` be the mesh ratio,
and let `H = TauCeti.schemeMap p q F μ` be the conservative update as a function of the
`p + q + 2` values of its stencil. For a classical solution `u` of `∂ₜu + ∂ₓf(u) = 0`, written
`∂ₜu + f'(u) ∂ₓu = 0`, the one-step defect at `(t, x)` is

`u(t + μ Δx, x) - H (u(t, x + (i - p - 1) Δx))ᵢ`,

the error of one step of the scheme started from the exact values on the stencil. If `u` is of
class `C³` at `(t, x)` and `F` is of class `C³` at the constant state `u(t, x)`, the defect is
`-(Δx² / 2) ∂ₓ(β(u) ∂ₓu) + O(Δx³)` as `Δx → 0`, where `β = TauCeti.hhlBeta p q F μ f` is the
Harten–Hyman–Lax coefficient. This is the expansion behind the Harten–Hyman–Lax theorem that
monotone schemes are at most first-order accurate: the leading term is a diffusion term whose
coefficient `β` is nonnegative for a monotone scheme (`TauCeti.hhlBeta_nonneg`) and vanishes on an
interval of states only when the flux is affine there with an integer CFL number
(`TauCeti.affine_of_hhlBeta_eq_zero`).

## Main results

* `TauCeti.isBigO_hhl_defect_of_contDiffAt`: the one-step defect at `(t, x)` is
  `-(Δx² / 2) ∂ₓ(β(u) ∂ₓu) + O(Δx³)`, for `u` a `C³` solution near `(t, x)`.
* `TauCeti.isBigO_hhl_defect`: the same expansion at every point, for `u` a `C³` solution on the
  whole plane.

## Implementation notes

The sum of the defect and `(Δx² / 2) ∂ₓ(β(u) ∂ₓu)` is a function of `Δx` that is `C³` at `0` and
vanishes there, so by Taylor's theorem it suffices that its first two derivatives vanish at
`Δx = 0`; the derivatives of the flux terms along the stencil come from
`TauCeti.hasDerivAt_comp_pi_const_add_mul` and `TauCeti.hasDerivAt_fderiv_comp_pi_const_add_mul`.
The first-order terms cancel by consistency and the equation. The second-order terms include the
term `∂ₓ(β(u) ∂ₓu)` coming from the `β` correction, written out in terms of the derivatives of `F`
by `TauCeti.hhlBeta_eq_fderiv`. With the time derivative `∂ₜ²u = ∂ₓ(f'(u)² ∂ₓu)` of a classical
solution (`TauCeti.deriv_deriv_time_eq_of_conservationLaw`) and the conservation form of `H`, which
makes the second derivative of `H` at a constant state a difference of two second derivatives of
`F` at the same point, all second-order terms cancel except the antisymmetric part of the second
derivative of `F`, which vanishes.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, (3.34)–(3.41), pp. 112–114.
* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of Conservation
  Laws*, 2nd ed., Springer, 2021, Chapter IV, Proposition 1.2, p. 219.
-/

public section

open Filter Set Topology Asymptotics

namespace TauCeti

variable {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ : ℝ} {f : ℝ → ℝ}

/-- The scheme map on the samples `v (x + (i - p - 1) Δx)` of a function `v` at the stencil points
is `v x - μ (F (v (x + (i - p) Δx))ᵢ - F (v (x + (i - p - 1) Δx))ᵢ)`. -/
private theorem schemeMap_stencil (v : ℝ → ℝ) (x Δx : ℝ) :
    schemeMap p q F μ (fun i ↦ v (x + ((i : ℝ) - (p + 1)) * Δx)) =
      v x - μ * ((F fun i ↦ v (x + ((i : ℝ) - p) * Δx)) -
        F fun i ↦ v (x + ((i : ℝ) - (p + 1)) * Δx)) := by
  simp only [schemeMap_def, Fin.val_succ, Fin.val_castSucc]
  push_cast
  have h : (fun i : Fin (p + q + 1) ↦ v (x + ((i : ℝ) + 1 - (p + 1)) * Δx)) =
      fun i : Fin (p + q + 1) ↦ v (x + ((i : ℝ) - p) * Δx) := funext fun i ↦ by ring_nf
  rw [h, sub_self, zero_mul, add_zero]

/-- If `v` is `C²` at `x` and `F` is `C²` at the constant state `v x`, then for `s` near `0` the
flux `F` is differentiable at the samples `(v (x + aᵢ s))ᵢ` and `v` at each sample point. -/
private theorem eventually_differentiableAt_samples {v : ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ 2 F fun _ ↦ v x) (hv : ContDiffAt ℝ 2 v x) (a : Fin (p + q + 1) → ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (fun i ↦ v (x + a i * s)) ∧
      ∀ i, DifferentiableAt ℝ v (x + a i * s) := by
  have hl (i) : Tendsto (fun s ↦ x + a i * s) (𝓝 0) (𝓝 x) :=
    (by fun_prop : Continuous fun s ↦ x + a i * s).tendsto' 0 x (by simp)
  exact ((tendsto_pi_nhds.2 fun i ↦ hv.continuousAt.tendsto.comp (hl i)).eventually
    (hF.eventually_differentiableAt (by norm_num))).and
      (eventually_all.2 fun i ↦ (hl i).eventually (hv.eventually_differentiableAt (by norm_num)))

/-- The function
`s ↦ u (t + μ s) x - u t x + μ (F (u t (x + oᵢ s))ᵢ - F (u t (x + eᵢ s))ᵢ) + s² / 2 · C` is as
smooth at `0` as `u` at `(t, x)` and `F` at the constant state `u t x`. -/
private theorem contDiffAt_defect {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hF : ContDiffAt ℝ n F fun _ ↦ u t x) (hu : ContDiffAt ℝ n (Function.uncurry u) (t, x))
    (C : ℝ) (o e : Fin (p + q + 1) → ℝ) :
    ContDiffAt ℝ n (fun s ↦ u (t + μ * s) x - u t x +
      μ * ((F fun i ↦ u t (x + o i * s)) - F fun i ↦ u t (x + e i * s)) + s ^ 2 / 2 * C) 0 := by
  have hsamp (a : Fin (p + q + 1) → ℝ) :
      ContDiffAt ℝ n (fun s ↦ F fun i ↦ u t (x + a i * s)) 0 :=
    ContDiffAt.comp (0 : ℝ) (by simpa using hF) (contDiffAt_pi.2 fun i ↦
      ContDiffAt.comp (0 : ℝ) (f := fun s ↦ (t, x + a i * s)) (by simpa using hu) (by fun_prop))
  have htime : ContDiffAt ℝ n (fun s ↦ u (t + μ * s) x) 0 :=
    ContDiffAt.comp (0 : ℝ) (f := fun s ↦ (t + μ * s, x)) (by simpa using hu) (by fun_prop)
  exact ((htime.sub contDiffAt_const).add
    (contDiffAt_const.mul ((hsamp o).sub (hsamp e)))).add (by fun_prop)

/-- The first two derivatives at `0` of
`s ↦ u (t + μ s) x - u t x + μ (F (u t (x + oᵢ s))ᵢ - F (u t (x + eᵢ s))ᵢ) + s² / 2 · C`. -/
private theorem deriv_defect {u : ℝ → ℝ → ℝ} {t x : ℝ} (hF : ContDiffAt ℝ 2 F fun _ ↦ u t x)
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (C : ℝ) (o e : Fin (p + q + 1) → ℝ) :
    deriv (fun s ↦ u (t + μ * s) x - u t x +
        μ * ((F fun i ↦ u t (x + o i * s)) - F fun i ↦ u t (x + e i * s)) + s ^ 2 / 2 * C) 0 =
      μ * deriv (fun s ↦ u s x) t + μ * (fderiv ℝ F (fun _ ↦ u t x) (deriv (u t) x • o) -
        fderiv ℝ F (fun _ ↦ u t x) (deriv (u t) x • e)) ∧
    deriv (deriv fun s ↦ u (t + μ * s) x - u t x +
        μ * ((F fun i ↦ u t (x + o i * s)) - F fun i ↦ u t (x + e i * s)) + s ^ 2 / 2 * C) 0 =
      μ * (μ * deriv (deriv fun s ↦ u s x) t) +
        μ * ((fderiv ℝ (fderiv ℝ F) (fun _ ↦ u t x) (deriv (u t) x • o) (deriv (u t) x • o) +
            fderiv ℝ F (fun _ ↦ u t x) (deriv (deriv (u t)) x • fun i ↦ o i ^ 2)) -
          (fderiv ℝ (fderiv ℝ F) (fun _ ↦ u t x) (deriv (u t) x • e) (deriv (u t) x • e) +
            fderiv ℝ F (fun _ ↦ u t x) (deriv (deriv (u t)) x • fun i ↦ e i ^ 2))) + C := by
  have hv : ContDiffAt ℝ 2 (u t) x := hu.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hw : ContDiffAt ℝ 2 (fun s ↦ u s x) t := hu.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hv1 := hv.eventually_differentiableAt (by norm_num)
  have hd (a : Fin (p + q + 1) → ℝ) := eventually_differentiableAt_samples hF hv a
  have hwd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s ↦ u s x) (t + μ * s) :=
    ((by fun_prop : Continuous fun s ↦ t + μ * s).tendsto' 0 t (by simp)).eventually
      (hw.eventually_differentiableAt (by norm_num))
  have hg1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ u (t + μ * s) x - u t x +
        μ * ((F fun i ↦ u t (x + o i * s)) - F fun i ↦ u t (x + e i * s)) + s ^ 2 / 2 * C)
      (μ * deriv (fun s ↦ u s x) (t + μ * s) +
        μ * ((fderiv ℝ F (fun i ↦ u t (x + o i * s)) fun i ↦ o i • deriv (u t) (x + o i * s)) -
          fderiv ℝ F (fun i ↦ u t (x + e i * s)) fun i ↦ e i • deriv (u t) (x + e i * s)) +
        s * C) s := by
    filter_upwards [hwd, hd o, hd e] with s hws hos hes
    have ho1 := hasDerivAt_comp_pi_const_add_mul hos.1 hos.2
    have he1 := hasDerivAt_comp_pi_const_add_mul hes.1 hes.2
    have h := ((hws.hasDerivAt.comp_const_add_mul.sub_const (u t x)).add
      ((ho1.sub he1).const_mul μ)).add (((hasDerivAt_pow 2 s).div_const 2).mul_const C)
    convert h using 1
    simp only [smul_eq_mul]
    ring
  have h0 (a : Fin (p + q + 1) → ℝ) : (fun i ↦ u t (x + a i * 0)) = fun _ ↦ u t x := by simp
  have h1 (a : Fin (p + q + 1) → ℝ) :
      (fun i ↦ a i • deriv (u t) (x + a i * 0)) = deriv (u t) x • a := by
    funext i
    simp [mul_comm]
  have h1' (a : Fin (p + q + 1) → ℝ) : (fun i ↦ a i • deriv (u t) x) = deriv (u t) x • a := by
    funext i
    simp [mul_comm]
  have h2 (a : Fin (p + q + 1) → ℝ) :
      (fun i ↦ a i ^ 2 • deriv (deriv (u t)) x) = deriv (deriv (u t)) x • fun i ↦ a i ^ 2 := by
    funext i
    simp [mul_comm]
  refine ⟨by rw [hg1.self_of_nhds.deriv, h0, h0, h1, h1]; simp, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (hg1.mono fun _ hs ↦ hs.deriv)]
  have hd2 (a : Fin (p + q + 1) → ℝ) := hasDerivAt_fderiv_comp_pi_const_add_mul (o := a)
    hF hv1 hv.differentiableAt_deriv_two
  have hw' : DifferentiableAt ℝ (deriv fun s ↦ u s x) (t + μ * 0) := by
    simpa using hw.differentiableAt_deriv_two
  have h := ((hw'.hasDerivAt.comp_const_add_mul.const_mul μ).add
    (((hd2 o).sub (hd2 e)).const_mul μ)).add ((hasDerivAt_id' 0).mul_const C)
  rw [h1', h1', h2, h2] at h
  convert h.deriv using 1
  simp only [mul_zero, add_zero, one_mul, smul_eq_mul]

/-- The derivative of `y ↦ β(v y) v'(y)`, which is `∂ₓ(β(u) ∂ₓu)` for `v = u t`, in terms of the
first two derivatives of the flux `F` at the constant state `v x`. -/
private theorem deriv_hhlBeta_comp_mul_deriv {v : ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ 2 F fun _ ↦ v x) (hcons : IsConsistentFlux F f) (hv : ContDiffAt ℝ 2 v x) :
    deriv (fun y ↦ hhlBeta p q F μ f (v y) * deriv v y) x =
      (-(μ * fderiv ℝ (fderiv ℝ F) (fun _ ↦ v x) (deriv v x • fun _ ↦ 1)
          fun i ↦ 2 * ((i : ℝ) - p) - 1) -
        μ ^ 2 * (2 * deriv f (v x) * (deriv (deriv f) (v x) * deriv v x))) * deriv v x +
      (-(μ * fderiv ℝ F (fun _ ↦ v x) fun i ↦ 2 * ((i : ℝ) - p) - 1) -
        μ ^ 2 * deriv f (v x) ^ 2) * deriv (deriv v) x := by
  have hv1 := hv.differentiableAt (by norm_num)
  have hconst : HasDerivAt (fun y ↦ fun _ : Fin (p + q + 1) ↦ v y)
      (deriv v x • fun _ ↦ (1 : ℝ)) x :=
    hasDerivAt_pi.2 fun _ ↦ by simpa using hv1.hasDerivAt
  have hβ : (fun y ↦ hhlBeta p q F μ f (v y) * deriv v y) =ᶠ[𝓝 x]
      fun y ↦ (-(μ * fderiv ℝ F (fun _ ↦ v y) fun i ↦ 2 * ((i : ℝ) - p) - 1) -
        μ ^ 2 * deriv f (v y) ^ 2) * deriv v y :=
    (hconst.continuousAt.eventually (hF.eventually_differentiableAt (by norm_num))).mono
      fun y hy ↦ by simp only [hhlBeta_eq_fderiv hy]
  have hDF := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt x hconst
  have hDFW := hDF.clm_apply (hasDerivAt_const x fun i : Fin (p + q + 1) ↦ 2 * ((i : ℝ) - p) - 1)
  rw [map_zero, add_zero] at hDFW
  have hfv := (hcons.contDiffAt hF).differentiableAt_deriv_two.hasDerivAt.comp x hv1.hasDerivAt
  rw [hβ.deriv_eq]
  refine ((((hDFW.const_mul μ).neg.sub ((hfv.pow 2).const_mul (μ ^ 2))).mul
    hv.differentiableAt_deriv_two.hasDerivAt).deriv).trans ?_
  norm_num

/-- **Harten–Hyman–Lax, the defect, at a point.** Let `F` be a numerical flux of stencil `(p, q)`
consistent with `f`, and let `u` be of class `C³` at `(t, x)` and solve `∂ₜu + f'(u) ∂ₓu = 0` near
`(t, x)`, with `F` of class `C³` at the constant state `u(t, x)`. Then the one-step defect of the
conservative scheme with mesh ratio `μ`, the exact solution after one time step `μ Δx` minus the
scheme map applied to the exact values on the stencil, is `-(Δx² / 2) ∂ₓ(β(u) ∂ₓu) + O(Δx³)` at
`(t, x)` as `Δx → 0`, with `β` the Harten–Hyman–Lax coefficient `TauCeti.hhlBeta p q F μ f`.

The hypotheses are local, so this applies to solutions that exist only for `t > 0` or up to the
formation of a shock. -/
theorem isBigO_hhl_defect_of_contDiffAt {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hF : ContDiffAt ℝ 3 F fun _ ↦ u t x) (hcons : IsConsistentFlux F f)
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t, x))
    (hsol : ∀ᶠ z in 𝓝 (t, x),
      deriv (fun s ↦ u s z.2) z.1 + deriv f (u z.1 z.2) * deriv (u z.1) z.2 = 0) :
    (fun Δx : ℝ ↦ u (t + μ * Δx) x -
        schemeMap p q F μ (fun i ↦ u t (x + ((i : ℝ) - (p + 1)) * Δx)) +
        Δx ^ 2 / 2 * deriv (fun y ↦ hhlBeta p q F μ f (u t y) * deriv (u t) y) x)
      =O[𝓝 0] fun Δx ↦ Δx ^ 3 := by
  set C := deriv (fun y ↦ hhlBeta p q F μ f (u t y) * deriv (u t) y) x with hC
  simp only [schemeMap_stencil]
  -- by Taylor's theorem it suffices that the first two derivatives vanish at `0`
  set g : ℝ → ℝ := fun s ↦ u (t + μ * s) x - u t x +
      μ * ((F fun i ↦ u t (x + ((i : ℝ) - p) * s)) - F fun i ↦ u t (x + ((i : ℝ) - (p + 1)) * s)) +
        s ^ 2 / 2 * C with hg
  have hF2 : ContDiffAt ℝ 2 F fun _ ↦ u t x := hF.of_le (by norm_num)
  have hu2 := hu.of_le (m := 2) (by norm_num)
  have hv : ContDiffAt ℝ 3 (u t) x := hu.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hg3 : ContDiffAt ℝ 3 g 0 := contDiffAt_defect hF hu C _ _
  suffices h : deriv g 0 = 0 ∧ deriv (deriv g) 0 = 0 by
    have hT := taylor_isBigO (n := 2) convex_univ hg3.contDiffWithinAt (x₀ := 0)
    rw [nhdsWithin_univ] at hT
    refine (hT.congr_left fun s ↦ ?_).congr_right fun s ↦ by simp
    rw [taylorWithinEval_univ_two, h.1, h.2]
    simp only [hg, mul_zero, add_zero, sub_self, zero_mul]
    ring
  obtain ⟨hd1, hd2⟩ := deriv_defect (μ := μ) hF2 hu2 C
    (fun i ↦ (i : ℝ) - p) (fun i ↦ (i : ℝ) - (p + 1))
  rw [hg]
  -- the offsets of the two flux arguments differ by the vector of ones
  have hoe : (fun i : Fin (p + q + 1) ↦ (i : ℝ) - p) =
      (fun i : Fin (p + q + 1) ↦ (i : ℝ) - (p + 1)) + fun _ ↦ 1 :=
    funext fun i ↦ by simp only [Pi.add_apply]; ring
  constructor
  · -- the first-order terms cancel by the equation and consistency
    rw [hd1, ← map_sub, ← smul_sub, hoe, add_sub_cancel_left, map_smul, smul_eq_mul,
      ← (hcons.hasDerivAt (hF.differentiableAt (by norm_num))).deriv]
    linear_combination μ * hsol.self_of_nhds
  · -- the second-order terms cancel by `∂ₜ²u = ∂ₓ(f'(u)² ∂ₓu)` and the symmetry of `D²F`
    have hsym := hF2.isSymmSndFDerivAt (by simp)
      (fun i : Fin (p + q + 1) ↦ (i : ℝ) - (p + 1)) fun _ ↦ 1
    have hW : (fun i : Fin (p + q + 1) ↦ 2 * ((i : ℝ) - p) - 1) =
        (2 : ℝ) • (fun i : Fin (p + q + 1) ↦ (i : ℝ) - (p + 1)) + fun _ ↦ 1 :=
      funext fun i ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have ho2 : (fun i : Fin (p + q + 1) ↦ ((i : ℝ) - p) ^ 2) =
        (fun i : Fin (p + q + 1) ↦ ((i : ℝ) - (p + 1)) ^ 2) +
          (2 : ℝ) • (fun i : Fin (p + q + 1) ↦ (i : ℝ) - (p + 1)) + fun _ ↦ 1 :=
      funext fun i ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hPDE : deriv (deriv fun s ↦ u s x) t =
        2 * deriv f (u t x) * deriv (deriv f) (u t x) * deriv (u t) x ^ 2 +
          deriv f (u t x) ^ 2 * deriv (deriv (u t)) x :=
      deriv_deriv_time_eq_of_conservationLaw (U := Function.uncurry u)
        (hcons.contDiffAt hF2).differentiableAt_deriv_two hu2 hsol
    rw [hd2, hPDE, hC,
      deriv_hhlBeta_comp_mul_deriv hF2 hcons (hv.of_le (by norm_num)), ho2,
      hW, hoe]
    simp only [smul_add, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    linear_combination μ * deriv (u t) x ^ 2 * hsym

/-- **Harten–Hyman–Lax, the defect.** The expansion `TauCeti.isBigO_hhl_defect_of_contDiffAt` at
every point `(t, x)`, for a `C³` numerical flux `F` consistent with `f` and a solution `u` of
`∂ₜu + f'(u) ∂ₓu = 0` that is of class `C³` on the whole plane. For a solution defined only for
some times, use the local statement. -/
theorem isBigO_hhl_defect (hF : ContDiff ℝ 3 F) (hcons : IsConsistentFlux F f) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hsol : ∀ t x, deriv (fun s ↦ u s x) t + deriv f (u t x) * deriv (u t) x = 0) (t x : ℝ) :
    (fun Δx : ℝ ↦ u (t + μ * Δx) x -
        schemeMap p q F μ (fun i ↦ u t (x + ((i : ℝ) - (p + 1)) * Δx)) +
        Δx ^ 2 / 2 * deriv (fun y ↦ hhlBeta p q F μ f (u t y) * deriv (u t) y) x)
      =O[𝓝 0] fun Δx ↦ Δx ^ 3 :=
  isBigO_hhl_defect_of_contDiffAt hF.contDiffAt hcons hu.contDiffAt
    (.of_forall fun z ↦ hsol z.1 z.2)

end TauCeti
