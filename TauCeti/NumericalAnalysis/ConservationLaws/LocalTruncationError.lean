/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.NumericalAnalysis.ConservationLaws.OrderBarrier
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# The local truncation error of a conservative scheme

Let `F` be a numerical flux of stencil `(p, q)` consistent with `f`, let `μ` be the mesh ratio,
and let `H = TauCeti.schemeMap p q F μ` be the conservative update as a function of the
`p + q + 2` values of its stencil. For a classical solution `u` of `∂ₜu + ∂ₓf(u) = 0`, written
`∂ₜu + f'(u) ∂ₓu = 0`, the one-step defect at `(t, x)` is

`u(t + μ Δx, x) - H (u(t, x + (i - p - 1) Δx))ᵢ`,

the error of one step of the scheme started from the exact values on the stencil. If `F` and `u`
are of class `C³`, the defect is `-(Δx² / 2) ∂ₓ(β(u) ∂ₓu) + O(Δx³)` as `Δx → 0`, where
`β = TauCeti.hhlBeta p q F μ f` is the Harten–Hyman–Lax coefficient. This is the expansion behind
the Harten–Hyman–Lax theorem that monotone schemes are at most first-order accurate: the leading
term is a diffusion term whose coefficient `β` is nonnegative for a monotone scheme
(`TauCeti.hhlBeta_nonneg`) and vanishes on an interval of states only when the flux is affine there
with an integer CFL number (`TauCeti.affine_of_hhlBeta_eq_zero`).

## Main results

* `TauCeti.isBigO_hhl_defect`: the one-step defect is `-(Δx² / 2) ∂ₓ(β(u) ∂ₓu) + O(Δx³)`.

## Implementation notes

The defect is a `C³` function of `Δx` vanishing at `0`, so by Taylor's theorem it suffices that its
first two derivatives vanish at `Δx = 0`. The first-order terms cancel by consistency and the
equation. In the second-order terms, the time derivative `∂ₜ²u = ∂ₓ(f'(u)² ∂ₓu)` of a classical
solution and the conservation form of `H`, which makes the second derivative of `H` at a constant
state a difference of two second derivatives of `F` at the same point, leave only the
antisymmetric part of the second derivative of `F`, which vanishes.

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

/-- A classical solution `U (t, x)` of `∂ₜU + f'(U) ∂ₓU = 0` satisfies `∂ₜ²U = ∂ₓ(f'(U)² ∂ₓU)`,
written out as `∂ₜ²U = 2 f'(U) f''(U) (∂ₓU)² + f'(U)² ∂ₓ²U`. -/
private theorem deriv_deriv_eq_of_transport (hf : ContDiff ℝ 2 f) {U : ℝ × ℝ → ℝ}
    (hU : ContDiff ℝ 2 U)
    (hsol : ∀ t x, deriv (fun s ↦ U (s, x)) t + deriv f (U (t, x)) * deriv (fun y ↦ U (t, y)) x = 0)
    (t x : ℝ) :
    deriv (deriv fun s ↦ U (s, x)) t =
      2 * deriv f (U (t, x)) * deriv (deriv f) (U (t, x)) * deriv (fun y ↦ U (t, y)) x ^ 2 +
        deriv f (U (t, x)) ^ 2 * deriv (deriv fun y ↦ U (t, y)) x := by
  have hU1 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hDU : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hf' (v : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) v) v :=
    (((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2.differentiable (by norm_num) v).hasDerivAt
  -- the partial derivatives in time and space as derivatives of `U`
  have hpt (s y : ℝ) : HasDerivAt (fun r : ℝ ↦ (r, y)) ((1 : ℝ), (0 : ℝ)) s :=
    HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s y)
  have hpx (s y : ℝ) : HasDerivAt (fun r : ℝ ↦ (s, r)) ((0 : ℝ), (1 : ℝ)) y :=
    HasDerivAt.prodMk (hasDerivAt_const y s) (hasDerivAt_id' y)
  have ht (s y : ℝ) : HasDerivAt (fun r ↦ U (r, y)) (fderiv ℝ U (s, y) (1, 0)) s :=
    (hU1 (s, y)).hasFDerivAt.comp_hasDerivAt s (hpt s y)
  have hx (s y : ℝ) : HasDerivAt (fun r ↦ U (s, r)) (fderiv ℝ U (s, y) (0, 1)) y :=
    (hU1 (s, y)).hasFDerivAt.comp_hasDerivAt y (hpx s y)
  have htt (e : ℝ × ℝ) : HasDerivAt (fun r ↦ fderiv ℝ U (r, x) e)
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) e) t := by
    have h := (hDU (t, x)).hasFDerivAt.comp_hasDerivAt t (hpt t x)
    simpa using h.clm_apply (hasDerivAt_const t e)
  have hxx (e : ℝ × ℝ) : HasDerivAt (fun y ↦ fderiv ℝ U (t, y) e)
      (fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) e) x := by
    have h := (hDU (t, x)).hasFDerivAt.comp_hasDerivAt x (hpx t x)
    simpa using h.clm_apply (hasDerivAt_const x e)
  -- the equation, with the time derivative solved for
  have hsol' (s y : ℝ) :
      fderiv ℝ U (s, y) (1, 0) = -(deriv f (U (s, y)) * fderiv ℝ U (s, y) (0, 1)) := by
    rw [← (ht s y).deriv, ← (hx s y).deriv]
    linarith [hsol s y]
  -- differentiate the equation in time
  have hdt : HasDerivAt (fun r ↦ -(deriv f (U (r, x)) * fderiv ℝ U (r, x) (0, 1)))
      (-(deriv (deriv f) (U (t, x)) * fderiv ℝ U (t, x) (1, 0) * fderiv ℝ U (t, x) (0, 1) +
        deriv f (U (t, x)) * fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, 1))) t :=
    (((hf' _).comp t (ht t x)).mul (htt (0, 1))).neg
  have hdx : HasDerivAt (fun y ↦ -(deriv f (U (t, y)) * fderiv ℝ U (t, y) (0, 1)))
      (-(deriv (deriv f) (U (t, x)) * fderiv ℝ U (t, x) (0, 1) * fderiv ℝ U (t, x) (0, 1) +
        deriv f (U (t, x)) * fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (0, 1))) x :=
    (((hf' _).comp x (hx t x)).mul (hxx (0, 1))).neg
  -- the mixed partial derivative, computed by differentiating the equation in space
  have hmixed : fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (1, 0) =
      -(deriv (deriv f) (U (t, x)) * fderiv ℝ U (t, x) (0, 1) * fderiv ℝ U (t, x) (0, 1) +
        deriv f (U (t, x)) * fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (0, 1)) := by
    refine (hxx (1, 0)).unique ?_
    rwa [show (fun y ↦ fderiv ℝ U (t, y) (1, 0)) = _ from funext fun y ↦ hsol' t y]
  have hw : deriv (fun s ↦ U (s, x)) = fun r ↦ -(deriv f (U (r, x)) * fderiv ℝ U (r, x) (0, 1)) :=
    funext fun r ↦ (ht r x).deriv.trans (hsol' r x)
  have hv : deriv (fun y ↦ U (t, y)) = fun y ↦ fderiv ℝ U (t, y) (0, 1) :=
    funext fun y ↦ (hx t y).deriv
  -- the mixed partial derivatives agree
  rw [hw, hdt.deriv, hv, (hxx (0, 1)).deriv,
    hU.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1), hmixed, hsol']
  ring

/-- The derivative of `s ↦ φ (a + b s)`. -/
private theorem hasDerivAt_comp_const_add_mul {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (a b s : ℝ) :
    HasDerivAt (fun s ↦ φ (a + b * s)) (b * deriv φ (a + b * s)) s := by
  have h := (hφ (a + b * s)).hasDerivAt.comp s (((hasDerivAt_id' s).const_mul b).const_add a)
  rw [mul_one, mul_comm] at h
  exact h

/-- Derivatives of `s ↦ Φ (v (x + oᵢ s))ᵢ`: the first derivative everywhere, and the derivative of
the first derivative at `s = 0`, which is `D²Φ (v' x • o, v' x • o) + DΦ (v'' x • o²)` at the
constant state `v x`. -/
private theorem hasDerivAt_comp_stencil {ι : Type*} [Fintype ι] {Φ : (ι → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (x : ℝ) (o : ι → ℝ) :
    (∀ s, HasDerivAt (fun s ↦ Φ fun i ↦ v (x + o i * s))
      (fderiv ℝ Φ (fun i ↦ v (x + o i * s)) fun i ↦ o i * deriv v (x + o i * s)) s) ∧
    HasDerivAt (fun s ↦ fderiv ℝ Φ (fun i ↦ v (x + o i * s)) fun i ↦ o i * deriv v (x + o i * s))
      (fderiv ℝ (fderiv ℝ Φ) (fun _ ↦ v x) (deriv v x • o) (deriv v x • o) +
        fderiv ℝ Φ (fun _ ↦ v x) (deriv (deriv v) x • fun i ↦ o i ^ 2)) 0 := by
  have hv' : Differentiable ℝ (deriv v) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hv).2.2.differentiable (by norm_num)
  have hc (s : ℝ) : HasDerivAt (fun s ↦ fun i ↦ v (x + o i * s))
      (fun i ↦ o i * deriv v (x + o i * s)) s :=
    hasDerivAt_pi.2 fun i ↦
      hasDerivAt_comp_const_add_mul (hv.differentiable (by norm_num)) x (o i) s
  have hc' : HasDerivAt (fun s ↦ fun i ↦ o i * deriv v (x + o i * s))
      (deriv (deriv v) x • fun i ↦ o i ^ 2) 0 :=
    hasDerivAt_pi.2 fun i ↦ by
      convert (hasDerivAt_comp_const_add_mul hv' x (o i) 0).const_mul (o i) using 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
      ring
  refine ⟨fun s ↦ (hΦ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hc s), ?_⟩
  have hD := ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    _).hasFDerivAt.comp_hasDerivAt 0 (hc 0)
  have h := hD.clm_apply hc'
  have h0 : (fun i ↦ v (x + o i * 0)) = fun _ ↦ v x := by simp
  have h1 : (fun i ↦ o i * deriv v (x + o i * 0)) = deriv v x • o := by
    funext i
    simp [mul_comm]
  simpa only [Function.comp_def, h0, h1] using h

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

/-- The first two derivatives at `0` of
`s ↦ u (t + μ s) x - u t x + μ (F (u t (x + oᵢ s))ᵢ - F (u t (x + eᵢ s))ᵢ) + s² / 2 · C`. -/
private theorem deriv_defect (hF : ContDiff ℝ 2 F) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x C : ℝ) (o e : Fin (p + q + 1) → ℝ) :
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
  have hv : ContDiff ℝ 2 (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hw : ContDiff ℝ 2 (fun s ↦ u s x) := hu.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨ho1, ho2⟩ := hasDerivAt_comp_stencil hF hv x o
  obtain ⟨he1, he2⟩ := hasDerivAt_comp_stencil hF hv x e
  have hg1 (s : ℝ) : HasDerivAt (fun s ↦ u (t + μ * s) x - u t x +
        μ * ((F fun i ↦ u t (x + o i * s)) - F fun i ↦ u t (x + e i * s)) + s ^ 2 / 2 * C)
      (μ * deriv (fun s ↦ u s x) (t + μ * s) +
        μ * ((fderiv ℝ F (fun i ↦ u t (x + o i * s)) fun i ↦ o i * deriv (u t) (x + o i * s)) -
          fderiv ℝ F (fun i ↦ u t (x + e i * s)) fun i ↦ e i * deriv (u t) (x + e i * s)) +
        s * C) s := by
    have h := (((hasDerivAt_comp_const_add_mul (hw.differentiable (by norm_num)) t μ s).sub_const
      (u t x)).add (((ho1 s).sub (he1 s)).const_mul μ)).add
        (((hasDerivAt_pow 2 s).div_const 2).mul_const C)
    convert h using 1
    ring
  have hw2 : Differentiable ℝ (deriv fun s ↦ u s x) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hw).2.2.differentiable (by norm_num)
  have h0 (a : Fin (p + q + 1) → ℝ) : (fun i ↦ u t (x + a i * 0)) = fun _ ↦ u t x := by simp
  have h1 (a : Fin (p + q + 1) → ℝ) :
      (fun i ↦ a i * deriv (u t) (x + a i * 0)) = deriv (u t) x • a := by
    funext i
    simp [mul_comm]
  refine ⟨by rw [(hg1 0).deriv, h0, h0, h1, h1]; simp, ?_⟩
  rw [show deriv _ = _ from funext fun s ↦ (hg1 s).deriv]
  have h := (((hasDerivAt_comp_const_add_mul hw2 t μ 0).const_mul μ).add
    ((ho2.sub he2).const_mul μ)).add
    ((hasDerivAt_id' 0).mul_const C)
  convert h.deriv using 1
  simp only [mul_zero, add_zero, one_mul]

/-- The derivative of `y ↦ β(v y) v'(y)`, which is `∂ₓ(β(u) ∂ₓu)` for `v = u t`, in terms of the
first two derivatives of the flux `F` at the constant state `v x`. -/
private theorem deriv_hhlBeta_comp_mul_deriv (hF : ContDiff ℝ 2 F) (hcons : IsConsistentFlux F f)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (x : ℝ) :
    deriv (fun y ↦ hhlBeta p q F μ f (v y) * deriv v y) x =
      (-(μ * fderiv ℝ (fderiv ℝ F) (fun _ ↦ v x) (deriv v x • fun _ ↦ 1)
          fun i ↦ 2 * ((i : ℝ) - p) - 1) -
        μ ^ 2 * (2 * deriv f (v x) * (deriv (deriv f) (v x) * deriv v x))) * deriv v x +
      (-(μ * fderiv ℝ F (fun _ ↦ v x) fun i ↦ 2 * ((i : ℝ) - p) - 1) -
        μ ^ 2 * deriv f (v x) ^ 2) * deriv (deriv v) x := by
  have hd {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (y : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) y) y :=
    (((contDiff_succ_iff_deriv (n := 1)).1 hφ).2.2.differentiable (by norm_num) y).hasDerivAt
  have hβ : (fun y ↦ hhlBeta p q F μ f (v y) * deriv v y) =
      fun y ↦ (-(μ * fderiv ℝ F (fun _ ↦ v y) fun i ↦ 2 * ((i : ℝ) - p) - 1) -
        μ ^ 2 * deriv f (v y) ^ 2) * deriv v y :=
    funext fun y ↦ by rw [hhlBeta_eq_fderiv (hF.differentiable (by norm_num) _)]
  have hconst : HasDerivAt (fun y ↦ fun _ : Fin (p + q + 1) ↦ v y)
      (deriv v x • fun _ ↦ (1 : ℝ)) x :=
    hasDerivAt_pi.2 fun _ ↦ by simpa using (hv.differentiable (by norm_num) x).hasDerivAt
  have hDF := ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    _).hasFDerivAt.comp_hasDerivAt x hconst
  have hDFW := hDF.clm_apply (hasDerivAt_const x fun i : Fin (p + q + 1) ↦ 2 * ((i : ℝ) - p) - 1)
  rw [map_zero, add_zero] at hDFW
  have hfv := (hd (hcons.contDiff hF) (v x)).comp x (hv.differentiable (by norm_num) x).hasDerivAt
  rw [hβ]
  refine ((((hDFW.const_mul μ).neg.sub ((hfv.pow 2).const_mul (μ ^ 2))).mul
    (hd hv x)).deriv).trans ?_
  norm_num

/-- **Harten–Hyman–Lax, the defect.** Let `F` be a `C³` numerical flux of stencil `(p, q)`
consistent with `f`, and `u` a `C³` classical solution of `∂ₜu + f'(u) ∂ₓu = 0`. At each point
`(t, x)`, the one-step defect of the conservative scheme with mesh ratio `μ`, the exact solution
after one time step `μ Δx` minus the scheme map applied to the exact values on the stencil, is
`-(Δx² / 2) ∂ₓ(β(u) ∂ₓu) + O(Δx³)` as `Δx → 0`, with `β` the Harten–Hyman–Lax coefficient
`TauCeti.hhlBeta p q F μ f`. -/
theorem isBigO_hhl_defect (hF : ContDiff ℝ 3 F) (hcons : IsConsistentFlux F f) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hsol : ∀ t x, deriv (fun s ↦ u s x) t + deriv f (u t x) * deriv (u t) x = 0) (t x : ℝ) :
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
  have hv : ContDiff ℝ 3 (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hg3 : ContDiff ℝ 3 g := by fun_prop
  suffices h : deriv g 0 = 0 ∧ deriv (deriv g) 0 = 0 by
    have hT := taylor_isBigO (n := 2) convex_univ hg3.contDiffWithinAt (x₀ := 0)
    rw [nhdsWithin_univ] at hT
    refine (hT.congr_left fun s ↦ ?_).congr_right fun s ↦ by simp
    rw [taylorWithinEval_univ_two, h.1, h.2]
    simp only [hg, mul_zero, add_zero, sub_self, zero_mul]
    ring
  obtain ⟨hd1, hd2⟩ := deriv_defect (μ := μ) (hF.of_le (by norm_num)) (hu.of_le (by norm_num))
    t x C (fun i ↦ (i : ℝ) - p) (fun i ↦ (i : ℝ) - (p + 1))
  rw [hg]
  -- the offsets of the two flux arguments differ by the vector of ones
  have hoe : (fun i : Fin (p + q + 1) ↦ (i : ℝ) - p) =
      (fun i : Fin (p + q + 1) ↦ (i : ℝ) - (p + 1)) + fun _ ↦ 1 :=
    funext fun i ↦ by simp only [Pi.add_apply]; ring
  constructor
  · -- the first-order terms cancel by the equation and consistency
    rw [hd1, ← map_sub, ← smul_sub, hoe, add_sub_cancel_left, map_smul, smul_eq_mul,
      ← (hcons.hasDerivAt (hF.differentiable (by norm_num) _)).deriv]
    linear_combination μ * hsol t x
  · -- the second-order terms cancel by `∂ₜ²u = ∂ₓ(f'(u)² ∂ₓu)` and the symmetry of `D²F`
    have hsym := ((hF.of_le (by norm_num) : ContDiff ℝ 2 F).contDiffAt.isSymmSndFDerivAt
      (x := fun _ ↦ u t x) (by simp)) (fun i : Fin (p + q + 1) ↦ (i : ℝ) - (p + 1)) fun _ ↦ 1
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
      deriv_deriv_eq_of_transport (U := Function.uncurry u)
        ((hcons.contDiff hF).of_le (by norm_num)) (hu.of_le (by norm_num)) hsol t x
    rw [hd2, hPDE, hC,
      deriv_hhlBeta_comp_mul_deriv (hF.of_le (by norm_num)) hcons (hv.of_le (by norm_num)), ho2,
      hW, hoe]
    simp only [smul_add, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    linear_combination μ * deriv (u t) x ^ 2 * hsym

end TauCeti
