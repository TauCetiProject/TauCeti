/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Velocity.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.Laplacian.DerivativeDecay.Linear
import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay
import TauCeti.Analysis.PDE.Vortex.FramedGauge.GaugeLaplacian
import TauCeti.Analysis.PDE.Vortex.FramedGauge.WindowBound
import TauCeti.Analysis.PDE.Vortex.ModulusBound
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# Exponential decay of the gauge velocity and the kernel fields of the normalized plane vortices

For `c ∈ ℂᵐ`, `m ≥ 1`, let `y_c` be the normalized plane vortex whose zero divisor has the
symmetric coordinates `c` (`TauCeti.Vortex.normalizedVortex`). Its velocity in a direction
`v ∈ ℂᵐ` splits as `∂_v y_c = E⁻¹ v + d₀ u_c(v)` into a kernel field of the gauge-fixed operator and
an infinitesimal gauge transformation, whose phase is the gauge velocity `u_c(v)`
(`TauCeti.Vortex.gaugeVelocity`,
`TauCeti.Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity`).
It is jointly smooth in `(c, v, z)` (`TauCeti.Vortex.contDiff_gaugeVelocity_uncurry`). This file
proves that it decays exponentially at every rate below the vacuum mass `1 / 2`, with all its joint
derivatives in `(c, v, z)`, uniformly over every bounded window of divisor coordinates and
directions, collisions of zeros included: for every rate `κ < 1 / 2`,

`‖Dⁿ u_c(v)(z)‖ ≤ K exp (-κ |z|)` for `‖(c, v)‖ ≤ r` and all `z ∈ ℂ`

(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_gaugeVelocity_le_mul_exp`). Along a moving
divisor `σ`, the gauge velocities of `∂_s σ` and `∂_t σ` are the coefficients of the gauge part of
the defect of the moving vortices and of Taubes's first fast correction
(`TauCeti.SeibergWitten.gaugeVelocityCorrection`), so these bounds are the pointwise input for the
decay of that correction; its decay along `σ` also needs bounds on `σ` and its derivatives.

**The equation.** The gauge velocity solves the gauge Laplacian equation
`d₀* d₀ u = -Δ u + (|α|² / 4) u = d₀* ∂_v y_c` (`TauCeti.Vortex.gaugeAdjoint_gaugeDirection`,
`TauCeti.Vortex.gaugeAdjoint_gaugeDirection_gaugeVelocity`). Written as
`Δ_z u = V u + Φ` in the variables `((c, v), z)`, its potential `V = |α|² / 4` tends to `1 / 4`,
and its forcing `Φ = -d₀* ∂_v y_c` is computed from the velocity field
`((c, v), z) ↦ ∂_v y_c(z)`. Since the reference field `x_ref` does not depend on `c`, that velocity
field is the derivative of `(c, z) ↦ y_c(z) - x_ref(z)` in the direction `(v, 0)`, whose joint
derivatives all decay like `exp (-κ |z|)` uniformly over bounded windows
(`TauCeti.Vortex.`
`exists_norm_iteratedFDeriv_uncurry_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded`),
so the velocity field decays in the same way
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_fderiv_normalizedVortex_le_mul_exp`).
The coordinates of `y_c` have bounded joint derivatives
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded`), so every
joint derivative of `V` is bounded and every joint derivative of `Φ` decays.

**The decay.** Outside a disc that is uniform over the window, `V ≥ a²` for a rate `κ < a < 1 / 2`,
since the roots of the monic polynomials stay in a fixed disc
(`TauCeti.Vortex.exists_forall_lt_normSq_of_forall_mem_norm_le`). The forced exterior comparison
principle (`TauCeti.norm_le_mul_exp_add_div_mul_exp_of_norm_laplacian_sub_smul_le`), with the
supremum of `u` on a sphere bounded by compactness and `u → 0` at infinity
(`TauCeti.Vortex.tendsto_gaugeVelocity`), makes `u` itself decay uniformly. The estimate for all
joint derivatives of families of solutions of linear screened equations
(`TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_exp_of_laplacian_eq_smul_add`) then gives the
decay of every joint derivative outside the disc, and smoothness bounds them on the compact rest
(`TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_exp_of_le_norm`).

**The kernel fields.** The kernel field `E_c⁻¹ v = ∂_v y_c - d₀ u_c(v)`
(`TauCeti.Vortex.normalizedVortexKernelEquiv`) is the velocity minus the infinitesimal gauge
transformation of the gauge velocity, whose coordinates are `-∂_s u`, `-∂_t u`, `-u y₃` and `u y₂`.
The partial derivatives of `u` in `z` are joint derivatives of one more order, and the coordinates
of `y_c` have bounded joint derivatives, so the kernel fields decay in the same way: for every rate
`κ < 1 / 2`,

`‖Dⁿ (E_c⁻¹ v)(z)‖ ≤ K exp (-κ |z|)` for `‖(c, v)‖ ≤ r` and all `z ∈ ℂ`

(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortexKernelEquiv_symm_le_mul_exp`).
Along a moving divisor `σ`, the kernel field with divisor coordinates `∂_s σ + i ∂_t σ` is the slow
defect of the corrected moving vortices, so these bounds are the pointwise input for its
square-integrability.

## Main results

* `TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_gaugeVelocity_le_mul_exp`: uniform
  exponential decay of all joint derivatives of the gauge velocity of the normalized vortices
  over bounded windows.
* `TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_fderiv_normalizedVortex_le_mul_exp`: the
  same for the velocity `∂_v y_c` of the normalized vortices.
* `TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortexKernelEquiv_symm_le_mul_exp`:
  the same for the kernel fields `E_c⁻¹ v`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Asymptotics Complex Filter Metric Set Topology InnerProductSpace Laplacian
open TauCeti.Polynomial
open scoped ContDiff

namespace TauCeti.Vortex

variable {m : ℕ}

/-! ### The velocity field of the normalized vortices -/

/-- The projection `((c, v), z) ↦ (c, z)`. -/
private def coeffPointL (m : ℕ) : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ →L[ℝ] (Fin m → ℂ) × ℂ :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

/-- The projection `((c, v), z) ↦ v`. -/
private def directionL (m : ℕ) : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ →L[ℝ] (Fin m → ℂ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

@[simp]
private theorem coeffPointL_apply (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    coeffPointL m w = (w.1.1, w.2) :=
  rfl

@[simp]
private theorem directionL_apply (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    directionL m w = w.1.2 :=
  rfl

private theorem norm_coeffPointL_le : ‖coeffPointL m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simp only [coeffPointL_apply, Prod.norm_def, one_mul]
    exact max_le_max (norm_fst_le w.1) le_rfl

/-- The difference `y_c(z) - x_ref(z)` of the normalized vortex and a reference field, which does
not depend on `c`. -/
private def vortexDefect (m : ℕ) (q : (Fin m → ℂ) × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  normalizedVortex q.1 q.2 - referenceField default m q.2

private theorem contDiff_vortexDefect : ContDiff ℝ ∞ (vortexDefect m) :=
  contDiff_normalizedVortex_uncurry.sub ((contDiff_referenceField default m).comp contDiff_snd)

/-- Restriction of a linear map on `ℂᵐ × ℂ` to the first factor. -/
private def restrictCoeffL (m : ℕ) :
    ((Fin m → ℂ) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ]
      (Fin m → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearMap.compL ℝ (Fin m → ℂ) ((Fin m → ℂ) × ℂ) (EuclideanSpace ℝ (Fin 4))).flip
    (ContinuousLinearMap.inl ℝ (Fin m → ℂ) ℂ)

@[simp]
private theorem restrictCoeffL_apply_apply (T : (Fin m → ℂ) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (v : Fin m → ℂ) : restrictCoeffL m T v = T (v, 0) :=
  rfl

/-- **The velocity field** `((c, v), z) ↦ ∂_v y_c(z)` of the normalized vortices, written through
the joint derivative of `vortexDefect` (`fderiv_normalizedVortex_eq_velocityField`). -/
private def velocityField (m : ℕ) (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  restrictCoeffL m (fderiv ℝ (vortexDefect m) (coeffPointL m w)) (directionL m w)

private theorem contDiff_velocityField : ContDiff ℝ ∞ (velocityField m) :=
  (restrictCoeffL m).isBoundedBilinearMap.contDiff.comp
    ((((contDiff_vortexDefect).fderiv_right (m := ∞) le_rfl).comp
      (coeffPointL m).contDiff).prodMk (directionL m).contDiff)

/-- The velocity `∂_v y_c(z)` of the normalized vortices is the velocity field. -/
private theorem fderiv_normalizedVortex_eq_velocityField (c v : Fin m → ℂ) (z : ℂ) :
    fderiv ℝ (fun c' ↦ normalizedVortex c' z) c v = velocityField m ((c, v), z) := by
  have hsplit : (fun c' ↦ normalizedVortex c' z) =
      fun c' ↦ vortexDefect m (c', z) + referenceField default m z := by
    funext c'
    simp [vortexDefect]
  have hd : DifferentiableAt ℝ (vortexDefect m) (c, z) :=
    contDiff_vortexDefect.differentiable (by simp) _
  rw [hsplit, fderiv_add_const, fderiv_slice_left hd]
  simp [velocityField]

/-! ### The gauge Laplacian equation of the gauge velocity -/

/-- The gauge velocity as a function of `((c, v), z)`. -/
private def gaugeVelocityField (hm : 0 < m) (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) : ℝ :=
  gaugeVelocity hm w.1.1 w.1.2 w.2

private theorem contDiff_gaugeVelocityField (hm : 0 < m) :
    ContDiff ℝ ∞ (gaugeVelocityField hm) :=
  (contDiff_gaugeVelocity_uncurry (hm := hm)).comp
    ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))

/-- The potential `p² + q² = |α|² / 4` of the normalized vortex `y_c`, at `((c, v), z)`. -/
private def potentialField (m : ℕ) (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) : ℝ :=
  normalizedVortex w.1.1 w.2 2 ^ 2 + normalizedVortex w.1.1 w.2 3 ^ 2

/-- The forcing `-d₀* ∂_v y_c` of the gauge Laplacian equation, through the joint derivative of
the velocity field. -/
private def forcingField (m : ℕ) (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) : ℝ :=
  -(fderiv ℝ (velocityField m) w (0, 1) 0 + fderiv ℝ (velocityField m) w (0, I) 1 +
    normalizedVortex w.1.1 w.2 2 * velocityField m w 3 -
    normalizedVortex w.1.1 w.2 3 * velocityField m w 2)

/-- **The gauge Laplacian equation.** The gauge velocity solves
`Δ_z u = (p² + q²) u - d₀* ∂_v y_c`. -/
private theorem laplacian_gaugeVelocityField (hm : 0 < m)
    (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    Δ (fun y ↦ gaugeVelocityField hm (w.1, y)) w.2 =
      potentialField m w • gaugeVelocityField hm w + forcingField m w := by
  obtain ⟨⟨c, v⟩, z⟩ := w
  have h₁ := gaugeAdjoint_gaugeDirection (normalizedVortex c)
    ((contDiff_gaugeVelocity hm c v).contDiffAt.of_le (by simp) (x := z))
  rw [gaugeAdjoint_gaugeDirection_gaugeVelocity hm c v z] at h₁
  have hvel : (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) =
      fun y ↦ velocityField m ((c, v), y) := by
    funext y
    exact fderiv_normalizedVortex_eq_velocityField c v y
  have hd : Differentiable ℝ (velocityField m) := contDiff_velocityField.differentiable (by simp)
  have hslice (i : Fin 4) (e : ℂ) : fderiv ℝ (fun y ↦ velocityField m ((c, v), y) i) z e =
      fderiv ℝ (velocityField m) ((c, v), z) (0, e) i :=
    (hd ((c, v), z)).fderiv_slice_snd_piLp_apply i e
  rw [hvel] at h₁
  rw [gaugeAdjoint_def, hslice, hslice] at h₁
  simp only [gaugeVelocityField, potentialField, forcingField, smul_eq_mul]
  linarith

/-! ### Bounds on the coefficients of the equation -/

/-- Bounds on a function of `(c, z)` over `‖c‖ ≤ s` give the same bounds on its precomposition
with `((c, v), z) ↦ (c, z)` over `‖(c, v)‖ ≤ s`, since that projection has norm at most one. -/
private theorem isBigO_iteratedFDeriv_comp_coeffPointL {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {f : (Fin m → ℂ) × ℂ → F'} (hf : ContDiff ℝ ∞ f) {s K : ℝ} {i : ℕ}
    {ρ : ℂ → ℝ} (hρ : ∀ z, 0 ≤ ρ z)
    (h : ∀ a : Fin m → ℂ, ‖a‖ ≤ s → ∀ z, ‖iteratedFDeriv ℝ i f (a, z)‖ ≤ K * ρ z) :
    iteratedFDeriv ℝ i (f ∘ coeffPointL m) =O[𝓟 {w | ‖w.1‖ ≤ s}] fun w ↦ ρ w.2 := by
  refine IsBigO.of_bound K (eventually_principal.2 fun w hw ↦ ?_)
  have hpow : ‖coeffPointL m‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_coeffPointL_le
  rw [Real.norm_of_nonneg (hρ _)]
  calc ‖iteratedFDeriv ℝ i (f ∘ coeffPointL m) w‖
      ≤ ‖iteratedFDeriv ℝ i f (coeffPointL m w)‖ * ‖coeffPointL m‖ ^ i :=
        (coeffPointL m).norm_iteratedFDeriv_comp_right_le hf w (mod_cast le_top)
    _ ≤ ‖iteratedFDeriv ℝ i f (coeffPointL m w)‖ * 1 := by gcongr
    _ ≤ K * ρ w.2 := by
        rw [mul_one]
        exact h _ ((norm_fst_le w.1).trans hw) _

/-- The direction `((c, v), z) ↦ v` has bounded derivatives over `‖(c, v)‖ ≤ s`. -/
private theorem isBigO_iteratedFDeriv_directionL {s : ℝ} (i : ℕ) :
    iteratedFDeriv ℝ i (directionL m) =O[𝓟 {w | ‖w.1‖ ≤ s}] fun _ ↦ (1 : ℝ) := by
  rcases i with _ | _ | i
  · refine IsBigO.of_bound s (eventually_principal.2 fun w hw ↦ ?_)
    rw [norm_iteratedFDeriv_zero, norm_one, mul_one, directionL_apply]
    exact (norm_snd_le w.1).trans hw
  · refine IsBigO.of_bound ‖directionL m‖ (Eventually.of_forall fun w ↦ ?_)
    rw [norm_iteratedFDeriv_one, (directionL m).fderiv, norm_one, mul_one]
  · refine IsBigO.of_bound 0 (Eventually.of_forall fun w ↦ ?_)
    -- `ContinuousLinearMap.fderiv` rewrites only the applied `fderiv ℝ (directionL m) w`, while
    -- here the derivative occurs unapplied, as the function differentiated `i + 1` more times.
    have hD : fderiv ℝ (directionL m) = fun _ ↦ directionL m :=
      funext fun _ ↦ (directionL m).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hD, iteratedFDeriv_succ_const]
    simp

/-- The difference of the normalized vortices and the reference field, in the form of
`exists_norm_iteratedFDeriv_uncurry_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded`. -/
private theorem vortexDefect_eq :
    vortexDefect m = fun q ↦ (gaugeTransform (polynomialGauge q.1)
      (polynomialVortex (monicOfCoeff q.1)) - referenceField default m) q.2 := by
  funext q
  simp [vortexDefect, normalizedVortex_def]

/-- **The velocity field decays.** Over `‖(c, v)‖ ≤ s`, every joint derivative of
`((c, v), z) ↦ ∂_v y_c(z)` is `O(exp (-κ |z|))` for `0 ≤ κ < 1 / 2`. -/
private theorem isBigO_iteratedFDeriv_velocityField (hm : 0 < m) (s : ℝ) {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : κ < 1 / 2) (i : ℕ) :
    iteratedFDeriv ℝ i (velocityField m) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
  have hDF : ∀ j ≤ i, iteratedFDeriv ℝ j (fderiv ℝ (vortexDefect m) ∘ coeffPointL m)
      =O[𝓟 {w | ‖w.1‖ ≤ s}] fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
    intro j _
    obtain ⟨K, -, hK⟩ :=
      exists_norm_iteratedFDeriv_uncurry_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded
        hm default (isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := s)) (j + 1) hκ₀ hκ
    refine isBigO_iteratedFDeriv_comp_coeffPointL (s := s) (i := j) (K := K)
      (ρ := fun z ↦ Real.exp (-(κ * ‖z‖)))
      (contDiff_vortexDefect.fderiv_right (m := ∞) le_rfl) (fun z ↦ (Real.exp_pos _).le)
      fun a ha z ↦ ?_
    rw [norm_iteratedFDeriv_fderiv, vortexDefect_eq]
    exact hK a (mem_closedBall_zero_iff.2 ha) z
  have h := (restrictCoeffL m).isBigO_iteratedFDeriv_of_bilinear
    ((contDiff_vortexDefect.fderiv_right (m := ∞) le_rfl).comp (coeffPointL m).contDiff)
    (directionL m).contDiff (n := i) (mod_cast le_top) hDF
    fun j _ ↦ isBigO_iteratedFDeriv_directionL j
  have hΨ : velocityField m = fun y ↦ restrictCoeffL m
      ((fderiv ℝ (vortexDefect m) ∘ coeffPointL m) y) (directionL m y) := rfl
  rw [hΨ]
  exact h.trans (isBigO_of_le _ fun y ↦ by rw [mul_one])

/-- **Uniform exponential decay of all joint derivatives of the velocity.** Let `m ≥ 1`. For every
radius `r`, order `n` and rate `κ < 1 / 2` there is a constant `K` such that the joint derivative of
order `n` in `(c, v, z)` of the velocity `∂_v y_c(z)` of the normalized plane vortices satisfies
`‖Dⁿ ∂_v y_c(z)‖ ≤ K exp (-κ |z|)` for all `‖(c, v)‖ ≤ r` and all `z ∈ ℂ`. -/
theorem exists_norm_iteratedFDeriv_uncurry_fderiv_normalizedVortex_le_mul_exp (hm : 0 < m)
    (r : ℝ) (n : ℕ) {κ : ℝ} (hκ : κ < 1 / 2) :
    ∃ K, ∀ p : (Fin m → ℂ) × (Fin m → ℂ), ‖p‖ ≤ r → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
        fderiv ℝ (fun c' ↦ normalizedVortex c' w.2) w.1.1 w.1.2) (p, z)‖ ≤
          K * Real.exp (-(κ * ‖z‖)) := by
  have hfun : (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
      fderiv ℝ (fun c' ↦ normalizedVortex c' w.2) w.1.1 w.1.2) = velocityField m :=
    funext fun w ↦ fderiv_normalizedVortex_eq_velocityField w.1.1 w.1.2 w.2
  obtain ⟨K, hK⟩ := (isBigO_iteratedFDeriv_velocityField hm r (le_max_right κ 0)
    (max_lt hκ (by norm_num)) n).bound
  refine ⟨max K 0, fun p hp z ↦ ?_⟩
  have h := eventually_principal.1 hK (p, z) hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rw [hfun]
  -- The rate `κ ≤ max κ 0`.
  refine h.trans ?_
  gcongr <;> exact le_max_left _ _

/-- A coordinate of the normalized vortices has bounded joint derivatives. -/
private theorem isBigO_iteratedFDeriv_normalizedVortex_coord (hm : 0 < m) (s : ℝ) (k : Fin 4)
    (i : ℕ) :
    iteratedFDeriv ℝ i (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦ normalizedVortex w.1.1 w.2 k)
      =O[𝓟 {w | ‖w.1‖ ≤ s}] fun _ ↦ (1 : ℝ) := by
  obtain ⟨B, hB⟩ := exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded hm
    (isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := s)) i
  set π : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj k with hπ
  have hY : ContDiff ℝ ∞ (π ∘ fun q : (Fin m → ℂ) × ℂ ↦ normalizedVortex q.1 q.2) :=
    π.contDiff.comp contDiff_normalizedVortex_uncurry
  have h := isBigO_iteratedFDeriv_comp_coeffPointL hY (K := ‖π‖ * B) (s := s) (i := i)
    (fun _ ↦ zero_le_one) fun a ha z ↦ by
      rw [mul_one]
      exact (π.norm_iteratedFDeriv_comp_left contDiff_normalizedVortex_uncurry.contDiffAt
        (mod_cast le_top)).trans
          (mul_le_mul_of_nonneg_left (hB a (mem_closedBall_zero_iff.2 ha) z) (norm_nonneg _))
  simpa only [hπ, Function.comp_def, coeffPointL_apply, PiLp.proj_apply] using h

private theorem contDiff_normalizedVortex_coord (k : Fin 4) :
    ContDiff ℝ ∞ (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦ normalizedVortex w.1.1 w.2 k) := by
  simpa only [Function.comp_def, coeffPointL_apply, PiLp.proj_apply] using
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp
      contDiff_normalizedVortex_uncurry).comp (coeffPointL m).contDiff

private theorem contDiff_potentialField : ContDiff ℝ ∞ (potentialField m) :=
  ((contDiff_normalizedVortex_coord 2).pow 2).add ((contDiff_normalizedVortex_coord 3).pow 2)

/-- **The potential has bounded derivatives.** -/
private theorem isBigO_iteratedFDeriv_potentialField (hm : 0 < m) (s : ℝ) (i : ℕ) :
    iteratedFDeriv ℝ i (potentialField m) =O[𝓟 {w | ‖w.1‖ ≤ s}] fun _ ↦ (1 : ℝ) := by
  have hsq (k : Fin 4) : iteratedFDeriv ℝ i
      (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
        normalizedVortex w.1.1 w.2 k * normalizedVortex w.1.1 w.2 k)
      =O[𝓟 {w | ‖w.1‖ ≤ s}] fun _ ↦ (1 : ℝ) := by
    simpa using (contDiff_normalizedVortex_coord k).isBigO_iteratedFDeriv_mul
      (contDiff_normalizedVortex_coord k) (n := i) (mod_cast le_top)
      (fun j _ ↦ isBigO_iteratedFDeriv_normalizedVortex_coord hm s k j)
      (fun j _ ↦ isBigO_iteratedFDeriv_normalizedVortex_coord hm s k j)
  have hV : potentialField m = fun w ↦ normalizedVortex w.1.1 w.2 2 * normalizedVortex w.1.1 w.2 2 +
      normalizedVortex w.1.1 w.2 3 * normalizedVortex w.1.1 w.2 3 := by
    funext w
    simp [potentialField, sq]
  rw [hV]
  exact ((contDiff_normalizedVortex_coord 2).mul
    (contDiff_normalizedVortex_coord 2)).isBigO_iteratedFDeriv_add
      ((contDiff_normalizedVortex_coord 3).mul (contDiff_normalizedVortex_coord 3))
      (mod_cast le_top) (hsq 2) (hsq 3)

/-- A coordinate of the velocity field decays with its derivatives. -/
private theorem isBigO_iteratedFDeriv_velocityField_coord (hm : 0 < m) (s : ℝ) {κ : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ : κ < 1 / 2) (k : Fin 4) (i : ℕ) :
    iteratedFDeriv ℝ i (fun w ↦ velocityField m w k) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
  simpa only [PiLp.proj_apply] using
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).isBigO_iteratedFDeriv_comp_left
      contDiff_velocityField (mod_cast le_top) (isBigO_iteratedFDeriv_velocityField hm s hκ₀ hκ i)

/-- A coordinate of the derivative of the velocity field in a fixed direction decays with its
derivatives. -/
private theorem isBigO_iteratedFDeriv_fderiv_velocityField_apply (hm : 0 < m) (s : ℝ) {κ : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ : κ < 1 / 2) (e : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) (k : Fin 4) (i : ℕ) :
    iteratedFDeriv ℝ i (fun w ↦ fderiv ℝ (velocityField m) w e k) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
  set L : (((Fin m → ℂ) × (Fin m → ℂ)) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) e) with hL
  simpa only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    PiLp.proj_apply] using
    L.isBigO_iteratedFDeriv_comp_left (contDiff_velocityField.fderiv_right (m := ∞) le_rfl)
      (mod_cast le_top) ((isBigO_of_le _ fun w ↦ norm_iteratedFDeriv_fderiv.le).trans
        (isBigO_iteratedFDeriv_velocityField hm s hκ₀ hκ (i + 1)))

private theorem contDiff_fderiv_velocityField_apply (e : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ)
    (k : Fin 4) : ContDiff ℝ ∞ (fun w ↦ fderiv ℝ (velocityField m) w e k) := by
  simpa only [Function.comp_def, PiLp.proj_apply] using
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp
      ((contDiff_velocityField.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)

private theorem contDiff_velocityField_coord (k : Fin 4) :
    ContDiff ℝ ∞ (fun w ↦ velocityField m w k) := by
  simpa only [Function.comp_def, PiLp.proj_apply] using
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp contDiff_velocityField

/-- The direction `(0, 1)` of the point. -/
private abbrev pointDir₁ (m : ℕ) : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ := (0, 1)

/-- The direction `(0, i)` of the point. -/
private abbrev pointDirI (m : ℕ) : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ := (0, I)

private theorem forcingField_eq : forcingField m = -fun w ↦
    fderiv ℝ (velocityField m) w (pointDir₁ m) 0 + fderiv ℝ (velocityField m) w (pointDirI m) 1 +
      normalizedVortex w.1.1 w.2 2 * velocityField m w 3 -
      normalizedVortex w.1.1 w.2 3 * velocityField m w 2 :=
  rfl

private theorem contDiff_forcingField : ContDiff ℝ ∞ (forcingField m) := by
  rw [forcingField_eq]
  exact ((((contDiff_fderiv_velocityField_apply (pointDir₁ m) 0).add
    (contDiff_fderiv_velocityField_apply (pointDirI m) 1)).add
      ((contDiff_normalizedVortex_coord 2).mul (contDiff_velocityField_coord 3))).sub
        ((contDiff_normalizedVortex_coord 3).mul (contDiff_velocityField_coord 2))).neg

/-- **The forcing decays.** Over `‖(c, v)‖ ≤ s`, every joint derivative of the forcing
`-d₀* ∂_v y_c` of the gauge Laplacian equation is `O(exp (-κ |z|))` for `0 ≤ κ < 1 / 2`. -/
private theorem isBigO_iteratedFDeriv_forcingField (hm : 0 < m) (s : ℝ) {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : κ < 1 / 2) (i : ℕ) :
    iteratedFDeriv ℝ i (forcingField m) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
  set l : Filter (((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) := 𝓟 {w | ‖w.1‖ ≤ s}
  set ρ : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ := fun w ↦ Real.exp (-(κ * ‖w.2‖))
  set f₁ : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ :=
    fun w ↦ fderiv ℝ (velocityField m) w (pointDir₁ m) 0
  set f₂ : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ :=
    fun w ↦ fderiv ℝ (velocityField m) w (pointDirI m) 1
  set f₃ : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ :=
    fun w ↦ normalizedVortex w.1.1 w.2 2 * velocityField m w 3
  set f₄ : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ :=
    fun w ↦ normalizedVortex w.1.1 w.2 3 * velocityField m w 2
  have hc₁ : ContDiff ℝ ∞ f₁ := contDiff_fderiv_velocityField_apply (pointDir₁ m) 0
  have hc₂ : ContDiff ℝ ∞ f₂ := contDiff_fderiv_velocityField_apply (pointDirI m) 1
  have hc₃ : ContDiff ℝ ∞ f₃ :=
    (contDiff_normalizedVortex_coord 2).mul (contDiff_velocityField_coord 3)
  have hc₄ : ContDiff ℝ ∞ f₄ :=
    (contDiff_normalizedVortex_coord 3).mul (contDiff_velocityField_coord 2)
  have hprod (k k' : Fin 4) : iteratedFDeriv ℝ i
      (fun w ↦ normalizedVortex w.1.1 w.2 k * velocityField m w k') =O[l] ρ := by
    have h := (contDiff_normalizedVortex_coord k).isBigO_iteratedFDeriv_mul
      (contDiff_velocityField_coord k') (n := i) (mod_cast le_top)
      (fun j _ ↦ isBigO_iteratedFDeriv_normalizedVortex_coord hm s k j)
      (fun j _ ↦ isBigO_iteratedFDeriv_velocityField_coord hm s hκ₀ hκ k' j)
    exact h.trans (isBigO_of_le _ fun w ↦ by rw [one_mul])
  have h₁ : iteratedFDeriv ℝ i f₁ =O[l] ρ :=
    isBigO_iteratedFDeriv_fderiv_velocityField_apply hm s hκ₀ hκ (pointDir₁ m) 0 i
  have h₂ : iteratedFDeriv ℝ i f₂ =O[l] ρ :=
    isBigO_iteratedFDeriv_fderiv_velocityField_apply hm s hκ₀ hκ (pointDirI m) 1 i
  have h₁₂ : iteratedFDeriv ℝ i (fun w ↦ f₁ w + f₂ w) =O[l] ρ :=
    hc₁.isBigO_iteratedFDeriv_add hc₂ (mod_cast le_top) h₁ h₂
  have h₁₂₃ : iteratedFDeriv ℝ i (fun w ↦ f₁ w + f₂ w + f₃ w) =O[l] ρ :=
    (hc₁.add hc₂).isBigO_iteratedFDeriv_add hc₃ (mod_cast le_top) h₁₂ (hprod 2 3)
  have hsum : iteratedFDeriv ℝ i (fun w ↦ f₁ w + f₂ w + f₃ w - f₄ w) =O[l] ρ :=
    ((hc₁.add hc₂).add hc₃).isBigO_iteratedFDeriv_sub hc₄ (mod_cast le_top) h₁₂₃ (hprod 3 2)
  refine (isBigO_of_le _ fun w ↦ (le_of_eq ?_)).trans hsum
  rw [forcingField_eq, iteratedFDeriv_neg_apply, norm_neg]

/-! ### Decay of the gauge velocity -/

/-- **The gauge velocity decays, uniformly over a window.** If the potential is at least `a²` at
distance more than `R` and the forcing is at most `B exp (-κ |z|)`, with `0 < κ < a`, then the
gauge velocity is at most a constant times `exp (-κ |z|)` at distance at least `R`, uniformly over
`‖(c, v)‖ ≤ s`: the forced exterior comparison principle applies to each gauge velocity, which
tends to zero at infinity, with its supremum on the sphere of radius `R` bounded by compactness. -/
private theorem exists_norm_gaugeVelocityField_le_mul_exp (hm : 0 < m) {s a κ R B : ℝ}
    (hκ : 0 < κ) (hκa : κ < a) (hR : 0 < R)
    (hVa : ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ s → R < ‖w.2‖ →
      a ^ 2 ≤ potentialField m w)
    (hΦ : ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ s →
      ‖forcingField m w‖ ≤ B * Real.exp (-(κ * ‖w.2‖))) :
    ∃ K, ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ s → R ≤ ‖w.2‖ →
      ‖gaugeVelocityField hm w‖ ≤ K * Real.exp (-(κ * ‖w.2‖)) := by
  -- A bound on the sphere of radius `R`, uniform over the window.
  have hcpt : IsCompact (closedBall (0 : (Fin m → ℂ) × (Fin m → ℂ)) s ×ˢ sphere (0 : ℂ) R) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
    (contDiff_gaugeVelocityField hm).continuous.continuousOn
  have hB₀ : 0 ≤ max B 0 := le_max_right _ _
  refine ⟨max M 0 * Real.exp (κ * R) + max B 0 / (a ^ 2 - κ ^ 2), fun w hw₁ hw₂ ↦ ?_⟩
  obtain ⟨p, z⟩ := w
  have h := norm_le_mul_exp_add_div_mul_exp_of_norm_laplacian_sub_smul_le
    (D := fun y ↦ gaugeVelocityField hm (p, y)) (V := fun y ↦ potentialField m (p, y))
    (M := max M 0) (B := max B 0) hR hκ hκa (le_max_right _ _) hB₀
    (fun y _ ↦ ((contDiff_gaugeVelocityField hm).comp (contDiff_prodMk_right p)).contDiffAt.of_le
      (by simp))
    (fun y hy ↦ hVa (p, y) hw₁ hy)
    (fun y _ ↦ by
      rw [laplacian_gaugeVelocityField hm (p, y), add_sub_cancel_left]
      exact (hΦ (p, y) hw₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    (fun y hy ↦ (hM (p, y) ⟨mem_closedBall_zero_iff.2 hw₁, mem_sphere_zero_iff_norm.2 hy⟩).trans
      (le_max_left _ _))
    (tendsto_gaugeVelocity hm p.1 p.2) hw₂
  refine h.trans (le_of_eq ?_)
  rw [exp_neg_mul_sub]
  ring

/-- **The potential is screening outside a disc.** For `0 ≤ a < 1 / 2` there is a radius
outside which the potential `|α|² / 4` of the normalized vortices exceeds `a²`, uniformly over
`‖(c, v)‖ ≤ s`, since the roots of the monic polynomials have norm less than `s + 1`. -/
private theorem exists_forall_sq_le_potentialField (hm : 0 < m) (s : ℝ) {a : ℝ} (ha₀ : 0 ≤ a)
    (ha : a < 1 / 2) :
    ∃ R, ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ s → R < ‖w.2‖ →
      a ^ 2 ≤ potentialField m w := by
  obtain ⟨R, hR⟩ := exists_forall_lt_normSq_of_forall_mem_norm_le m (s + 1) (θ := 4 * a ^ 2)
    (by nlinarith)
  refine ⟨R, fun w hw₁ hw₂ ↦ ?_⟩
  obtain ⟨hx, hsol, hframe, hD⟩ := gaugeTransform_polynomialGauge_polynomialVortex_spec hm w.1.1
  rw [← normalizedVortex_def] at hx hsol hframe hD
  have h := hR _ _ hx hsol hframe hD (fun b hb ↦ ?_) w.2 hw₂
  · simp only [potentialField]
    linarith
  have := norm_lt_of_isRoot_monicOfCoeff w.1.1 (_root_.Polynomial.isRoot_of_mem_roots hb)
  linarith [norm_fst_le w.1]

/-- **Uniform exponential decay of all joint derivatives of the gauge velocity.** Let `m ≥ 1`.
For every radius `r`, order `n` and rate `κ < 1 / 2` there is a constant `K` such that the joint
derivative of order `n` in `(c, v, z)` of the gauge velocity `u_c(v)(z)` of the normalized plane
vortices (`TauCeti.Vortex.gaugeVelocity`) satisfies
`‖Dⁿ u_c(v)(z)‖ ≤ K exp (-κ |z|)` for all `‖(c, v)‖ ≤ r` and all `z ∈ ℂ`. -/
theorem exists_norm_iteratedFDeriv_uncurry_gaugeVelocity_le_mul_exp (hm : 0 < m) (r : ℝ) (n : ℕ)
    {κ : ℝ} (hκ : κ < 1 / 2) :
    ∃ K, ∀ p : (Fin m → ℂ) × (Fin m → ℂ), ‖p‖ ≤ r → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
        gaugeVelocity hm w.1.1 w.1.2 w.2) (p, z)‖ ≤ K * Real.exp (-(κ * ‖z‖)) := by
  -- A positive rate `κ' ≥ κ` below `1 / 2`, and a screening mass `a` between them.
  set κ' := max κ (1 / 4)
  have hκ'₀ : 0 < κ' := lt_max_of_lt_right (by norm_num)
  have hκ' : κ' < 1 / 2 := max_lt hκ (by norm_num)
  set a := (κ' + 1 / 2) / 2
  obtain ⟨hκa, ha⟩ : κ' < a ∧ a < 1 / 2 := by simp only [a]; constructor <;> linarith
  -- Outside the disc of radius `R₀` the potential exceeds `a²` over the window `‖(c, v)‖ ≤ r + 1`.
  obtain ⟨R, hR⟩ := exists_forall_sq_le_potentialField hm (r + 1) (hκ'₀.trans hκa).le ha
  set R₀ := max R 1
  have hVa : ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ r + 1 → R₀ < ‖w.2‖ →
      a ^ 2 ≤ potentialField m w := fun w hw₁ hw₂ ↦
    hR w hw₁ (lt_of_le_of_lt (le_max_left R 1) hw₂)
  -- Explicit bounds on the window `‖(c, v)‖ ≤ r + 1`.
  have hbound {ρ : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ} {F' : Type} [NormedAddCommGroup F']
      {f : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → F'} (h : f =O[𝓟 {w | ‖w.1‖ ≤ r + 1}] ρ) :
      ∃ K, ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ r + 1 → ‖f w‖ ≤ K * ‖ρ w‖ := by
    obtain ⟨K, hK⟩ := h.bound
    exact ⟨K, fun w hw ↦ eventually_principal.1 hK w hw⟩
  have hρ (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
      ‖Real.exp (-(κ' * ‖w.2‖))‖ = Real.exp (-(κ' * ‖w.2‖)) :=
    Real.norm_of_nonneg (Real.exp_pos _).le
  obtain ⟨B₀, hB₀⟩ := hbound (isBigO_iteratedFDeriv_forcingField hm (r + 1) hκ'₀.le hκ' 0)
  obtain ⟨Kg, hKg⟩ := exists_norm_gaugeVelocityField_le_mul_exp hm (s := r + 1) (B := B₀)
    hκ'₀ hκa (lt_of_lt_of_le one_pos (le_max_right R 1)) hVa fun w hw ↦ by
      have := hB₀ w hw
      rwa [norm_iteratedFDeriv_zero, hρ] at this
  -- The decay of all derivatives outside the disc.
  obtain ⟨C, R', hCR⟩ := exists_forall_norm_iteratedFDeriv_le_mul_exp_of_laplacian_eq_smul_add
    (g := gaugeVelocityField hm) (V := potentialField m) (Φ := forcingField m) (r := r)
    (r₁ := r + 1) (R₀ := R₀) hκ'₀ hκa (by linarith)
    (fun w _ _ ↦ (contDiff_gaugeVelocityField hm).contDiffAt)
    (fun w _ _ ↦ contDiff_potentialField.contDiffAt)
    (fun w _ _ ↦ contDiff_forcingField.contDiffAt)
    (fun w _ _ ↦ laplacian_gaugeVelocityField hm w)
    (fun w hw₁ hw₂ ↦ hVa w hw₁.le hw₂)
    (fun i ↦ by
      obtain ⟨B, hB⟩ := hbound (isBigO_iteratedFDeriv_potentialField hm (r + 1) i)
      exact ⟨B, fun w hw₁ _ ↦ by simpa using hB w hw₁.le⟩)
    (fun i ↦ by
      obtain ⟨K, hK⟩ := hbound (isBigO_iteratedFDeriv_forcingField hm (r + 1) hκ'₀.le hκ' i)
      exact ⟨K, fun w hw₁ _ ↦ by simpa [hρ] using hK w hw₁.le⟩)
    ⟨Kg, fun w hw₁ hw₂ ↦ hKg w hw₁.le hw₂.le⟩ n
  -- The compact part of the window, and the rate `κ ≤ κ'`.
  obtain ⟨K, hK⟩ := exists_forall_norm_iteratedFDeriv_le_mul_exp_of_le_norm
    ((contDiff_gaugeVelocityField hm).of_le (mod_cast le_top)) hκ'₀.le
    fun w hw₁ hw₂ ↦ hCR w hw₁ hw₂ n le_rfl
  refine ⟨max K 0, fun p hp z ↦ (hK (p, z) hp).trans ?_⟩
  gcongr <;> exact le_max_left _ _

/-! ### Decay of the kernel fields -/

/-- The gauge velocity decays with its derivatives, over every window `‖(c, v)‖ ≤ s`. -/
private theorem isBigO_iteratedFDeriv_gaugeVelocityField (hm : 0 < m) (s : ℝ) {κ : ℝ}
    (hκ : κ < 1 / 2) (i : ℕ) :
    iteratedFDeriv ℝ i (gaugeVelocityField hm) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_uncurry_gaugeVelocity_le_mul_exp hm s i hκ
  refine IsBigO.of_bound K (eventually_principal.2 fun w hw ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hK w.1 hw w.2

private theorem contDiff_fderiv_gaugeVelocityField_apply (hm : 0 < m)
    (e : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    ContDiff ℝ ∞ (fun w ↦ fderiv ℝ (gaugeVelocityField hm) w e) :=
  ((contDiff_gaugeVelocityField hm).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- A derivative of the gauge velocity in a fixed direction decays with its derivatives. -/
private theorem isBigO_iteratedFDeriv_fderiv_gaugeVelocityField_apply (hm : 0 < m) (s : ℝ)
    {κ : ℝ} (hκ : κ < 1 / 2) (e : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) (i : ℕ) :
    iteratedFDeriv ℝ i (fun w ↦ fderiv ℝ (gaugeVelocityField hm) w e) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
  simpa only [ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ ℝ e).isBigO_iteratedFDeriv_comp_left
      ((contDiff_gaugeVelocityField hm).fderiv_right (m := ∞) le_rfl) (mod_cast le_top)
      ((isBigO_of_le _ fun w ↦ norm_iteratedFDeriv_fderiv.le).trans
        (isBigO_iteratedFDeriv_gaugeVelocityField hm s hκ (i + 1)))

/-- The four coordinates of `-d₀ u_c(v)` at `z`, as a function of `((c, v), z)`: the partial
derivatives of the gauge velocity in `z`, read on its joint derivative in the directions `(0, 1)`
and `(0, i)`, and the products `u y₃` and `-u y₂` with the section of `y_c`. -/
private def gaugePartField (hm : 0 < m) (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  fderiv ℝ (gaugeVelocityField hm) w (pointDir₁ m) • EuclideanSpace.single 0 1 +
    fderiv ℝ (gaugeVelocityField hm) w (pointDirI m) • EuclideanSpace.single 1 1 +
    (gaugeVelocityField hm w * normalizedVortex w.1.1 w.2 3) • EuclideanSpace.single 2 1 -
    (gaugeVelocityField hm w * normalizedVortex w.1.1 w.2 2) • EuclideanSpace.single 3 1

private theorem contDiff_gaugePartField (hm : 0 < m) : ContDiff ℝ ∞ (gaugePartField hm) :=
  ((((contDiff_fderiv_gaugeVelocityField_apply hm (pointDir₁ m)).smul contDiff_const).add
    ((contDiff_fderiv_gaugeVelocityField_apply hm (pointDirI m)).smul contDiff_const)).add
      (((contDiff_gaugeVelocityField hm).mul (contDiff_normalizedVortex_coord 3)).smul
        contDiff_const)).sub
    (((contDiff_gaugeVelocityField hm).mul (contDiff_normalizedVortex_coord 2)).smul
      contDiff_const)

/-- **The gauge part decays.** Over `‖(c, v)‖ ≤ s`, every joint derivative of the coordinates of
`-d₀ u_c(v)` is `O(exp (-κ |z|))` for `κ < 1 / 2`. -/
private theorem isBigO_iteratedFDeriv_gaugePartField (hm : 0 < m) (s : ℝ) {κ : ℝ}
    (hκ : κ < 1 / 2) (i : ℕ) :
    iteratedFDeriv ℝ i (gaugePartField hm) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
  set l : Filter (((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) := 𝓟 {w | ‖w.1‖ ≤ s}
  set ρ : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ := fun w ↦ Real.exp (-(κ * ‖w.2‖))
  -- A decaying scalar times a fixed basis vector decays.
  have hsmul {g : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
      (h : iteratedFDeriv ℝ i g =O[l] ρ) (k : Fin 4) :
      iteratedFDeriv ℝ i (fun w ↦ g w • EuclideanSpace.single k (1 : ℝ)) =O[l] ρ := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single k (1 : ℝ))).isBigO_iteratedFDeriv_comp_left hg (mod_cast le_top) h
  have hprod (k : Fin 4) : iteratedFDeriv ℝ i
      (fun w ↦ gaugeVelocityField hm w * normalizedVortex w.1.1 w.2 k) =O[l] ρ :=
    ((contDiff_gaugeVelocityField hm).isBigO_iteratedFDeriv_mul
      (contDiff_normalizedVortex_coord k) (n := i) (mod_cast le_top)
      (fun j _ ↦ isBigO_iteratedFDeriv_gaugeVelocityField hm s hκ j)
      (fun j _ ↦ isBigO_iteratedFDeriv_normalizedVortex_coord hm s k j)).trans
        (isBigO_of_le _ fun w ↦ by rw [mul_one])
  have hg₁ := contDiff_fderiv_gaugeVelocityField_apply hm (pointDir₁ m)
  have hg₂ := contDiff_fderiv_gaugeVelocityField_apply hm (pointDirI m)
  have hg₃ := (contDiff_gaugeVelocityField hm).mul (contDiff_normalizedVortex_coord 3)
  have hg₄ := (contDiff_gaugeVelocityField hm).mul (contDiff_normalizedVortex_coord 2)
  have hc {g : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (k : Fin 4) :
      ContDiff ℝ ∞ fun w ↦ g w • EuclideanSpace.single k (1 : ℝ) :=
    hg.smul contDiff_const
  have h₁₂ := (hc hg₁ 0).isBigO_iteratedFDeriv_add (hc hg₂ 1) (mod_cast le_top)
    (hsmul hg₁ (isBigO_iteratedFDeriv_fderiv_gaugeVelocityField_apply hm s hκ (pointDir₁ m) i) 0)
    (hsmul hg₂ (isBigO_iteratedFDeriv_fderiv_gaugeVelocityField_apply hm s hκ (pointDirI m) i) 1)
  have h₁₂₃ := ((hc hg₁ 0).add (hc hg₂ 1)).isBigO_iteratedFDeriv_add (hc hg₃ 2) (mod_cast le_top)
    h₁₂ (hsmul hg₃ (hprod 3) 2)
  exact (((hc hg₁ 0).add (hc hg₂ 1)).add (hc hg₃ 2)).isBigO_iteratedFDeriv_sub
    (hc hg₄ 3) (mod_cast le_top) h₁₂₃ (hsmul hg₄ (hprod 2) 3)

/-- **The kernel fields in coordinates.** The kernel field `E_c⁻¹ v = ∂_v y_c - d₀ u_c(v)` at `z` is
the velocity field plus the coordinates `gaugePartField` of `-d₀ u_c(v)`. -/
private theorem normalizedVortexKernelEquiv_symm_apply_eq (hm : 0 < m)
    (w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    ((normalizedVortexKernelEquiv hm w.1.1).symm w.1.2 : ℂ → EuclideanSpace ℝ (Fin 4)) w.2 =
      velocityField m w + gaugePartField hm w := by
  obtain ⟨⟨c, v⟩, z⟩ := w
  have hd : DifferentiableAt ℝ (gaugeVelocityField hm) ((c, v), z) :=
    (contDiff_gaugeVelocityField hm).differentiable (by simp) _
  have hslice (e : ℂ) : fderiv ℝ (gaugeVelocity hm c v) z e =
      fderiv ℝ (gaugeVelocityField hm) ((c, v), z) (0, e) :=
    congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L e) hd.hasFDerivAt_slice_snd.fderiv
  have h := congrFun (fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm c v) z
  rw [fderiv_normalizedVortex_eq_velocityField, Pi.add_apply] at h
  rw [eq_sub_of_add_eq h.symm]
  ext i
  fin_cases i <;>
    simp [gaugeDirection_apply_zero, gaugeDirection_apply_one, gaugeDirection_apply_two,
      gaugeDirection_apply_three, hslice, gaugeVelocityField, gaugePartField, sub_eq_add_neg]

/-- **The kernel fields decay.** Over `‖(c, v)‖ ≤ s`, every joint derivative of
`((c, v), z) ↦ (E_c⁻¹ v)(z)` is `O(exp (-κ |z|))` for `0 ≤ κ < 1 / 2`. -/
private theorem isBigO_iteratedFDeriv_normalizedVortexKernelEquiv_symm (hm : 0 < m) (s : ℝ)
    {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ : κ < 1 / 2) (i : ℕ) :
    iteratedFDeriv ℝ i (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
      ((normalizedVortexKernelEquiv hm w.1.1).symm w.1.2 : ℂ → EuclideanSpace ℝ (Fin 4)) w.2)
      =O[𝓟 {w | ‖w.1‖ ≤ s}] fun w ↦ Real.exp (-(κ * ‖w.2‖)) := by
  rw [funext (normalizedVortexKernelEquiv_symm_apply_eq hm)]
  exact contDiff_velocityField.isBigO_iteratedFDeriv_add (contDiff_gaugePartField hm)
    (mod_cast le_top) (isBigO_iteratedFDeriv_velocityField hm s hκ₀ hκ i)
    (isBigO_iteratedFDeriv_gaugePartField hm s hκ i)

/-- **Uniform exponential decay of all joint derivatives of the kernel fields.** Let `m ≥ 1`. For
every radius `r`, order `n` and rate `κ < 1 / 2` there is a constant `K` such that the joint
derivative of order `n` in `(c, v, z)` of the kernel field `E_c⁻¹ v` of the gauge-fixed operator at
the normalized vortex `y_c` (`TauCeti.Vortex.normalizedVortexKernelEquiv`) satisfies
`‖Dⁿ (E_c⁻¹ v)(z)‖ ≤ K exp (-κ |z|)` for all `‖(c, v)‖ ≤ r` and all `z ∈ ℂ`, collisions of zeros
included. -/
theorem exists_norm_iteratedFDeriv_uncurry_normalizedVortexKernelEquiv_symm_le_mul_exp
    (hm : 0 < m) (r : ℝ) (n : ℕ) {κ : ℝ} (hκ : κ < 1 / 2) :
    ∃ K, ∀ p : (Fin m → ℂ) × (Fin m → ℂ), ‖p‖ ≤ r → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
        ((normalizedVortexKernelEquiv hm w.1.1).symm w.1.2 : ℂ → EuclideanSpace ℝ (Fin 4)) w.2)
          (p, z)‖ ≤ K * Real.exp (-(κ * ‖z‖)) := by
  obtain ⟨K, hK⟩ := (isBigO_iteratedFDeriv_normalizedVortexKernelEquiv_symm hm r
    (le_max_right κ 0) (max_lt hκ (by norm_num)) n).bound
  refine ⟨max K 0, fun p hp z ↦ ?_⟩
  have h := eventually_principal.1 hK (p, z) hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h
  -- The rate `κ ≤ max κ 0`.
  refine h.trans ?_
  gcongr <;> exact le_max_left _ _

end TauCeti.Vortex
