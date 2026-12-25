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

The sum of the defect and `(Δx² / 2) ∂ₓ(β(u) ∂ₓu)` is a `C³` function of `Δx` vanishing at `0`,
so by Taylor's theorem it suffices that its first two derivatives vanish at `Δx = 0`; the
derivatives of the flux terms along the stencil come from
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
  have hv1 : Differentiable ℝ (u t) := hv.differentiable (by norm_num)
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hg1 (s : ℝ) : HasDerivAt (fun s ↦ u (t + μ * s) x - u t x +
        μ * ((F fun i ↦ u t (x + o i * s)) - F fun i ↦ u t (x + e i * s)) + s ^ 2 / 2 * C)
      (μ * deriv (fun s ↦ u s x) (t + μ * s) +
        μ * ((fderiv ℝ F (fun i ↦ u t (x + o i * s)) fun i ↦ o i • deriv (u t) (x + o i * s)) -
          fderiv ℝ F (fun i ↦ u t (x + e i * s)) fun i ↦ e i • deriv (u t) (x + e i * s)) +
        s * C) s := by
    have hw1 := (hw.differentiable (by norm_num) (t + μ * s)).hasDerivAt.comp_const_add_mul
    have ho1 := hasDerivAt_comp_pi_const_add_mul (x := x) (o := o) (s := s) (hF1 _) fun _ ↦ hv1 _
    have he1 := hasDerivAt_comp_pi_const_add_mul (x := x) (o := e) (s := s) (hF1 _) fun _ ↦ hv1 _
    have h := ((hw1.sub_const (u t x)).add ((ho1.sub he1).const_mul μ)).add
      (((hasDerivAt_pow 2 s).div_const 2).mul_const C)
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
  refine ⟨by rw [(hg1 0).deriv, h0, h0, h1, h1]; simp, ?_⟩
  rw [show deriv _ = _ from funext fun s ↦ (hg1 s).deriv]
  have hd2 (a : Fin (p + q + 1) → ℝ) := hasDerivAt_fderiv_comp_pi_const_add_mul (o := a)
    hF.contDiffAt (.of_forall hv1) (hv.differentiable_deriv_two x)
  have h := (((((hw.differentiable_deriv_two (t + μ * 0)).hasDerivAt.comp_const_add_mul).const_mul
    μ).add (((hd2 o).sub (hd2 e)).const_mul μ)).add ((hasDerivAt_id' 0).mul_const C))
  rw [h1', h1', h2, h2] at h
  convert h.deriv using 1
  simp only [mul_zero, add_zero, one_mul, smul_eq_mul]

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
  have hfv := ((hcons.contDiff hF).differentiable_deriv_two (v x)).hasDerivAt.comp x
    (hv.differentiable (by norm_num) x).hasDerivAt
  rw [hβ]
  refine ((((hDFW.const_mul μ).neg.sub ((hfv.pow 2).const_mul (μ ^ 2))).mul
    (hv.differentiable_deriv_two x).hasDerivAt).deriv).trans ?_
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
      deriv_deriv_time_eq_of_conservationLaw (U := Function.uncurry u)
        (((hcons.contDiff hF).of_le (by norm_num)).differentiable_deriv_two _)
        (hu.of_le (by norm_num)).contDiffAt (.of_forall fun z ↦ hsol z.1 z.2)
    rw [hd2, hPDE, hC,
      deriv_hhlBeta_comp_mul_deriv (hF.of_le (by norm_num)) hcons (hv.of_le (by norm_num)), ho2,
      hW, hoe]
    simp only [smul_add, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    linear_combination μ * deriv (u t) x ^ 2 * hsym

end TauCeti
