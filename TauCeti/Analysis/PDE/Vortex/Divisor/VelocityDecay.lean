/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Velocity
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.Laplacian.DerivativeDecay.Linear
import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.Analysis.PDE.Vortex.FramedGauge.GaugeLaplacian
import TauCeti.Analysis.PDE.Vortex.FramedGauge.WindowBound
import TauCeti.Analysis.PDE.Vortex.ModulusBound
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# Exponential decay of the gauge velocity of the normalized plane vortices

For `c ∈ ℂᵐ`, `m ≥ 1`, let `y_c` be the normalized plane vortex whose zero divisor has the
symmetric coordinates `c` (`TauCeti.Vortex.normalizedVortex`). Its velocity in a direction
`v ∈ ℂᵐ` splits as `∂_v y_c = E⁻¹ v + d₀ u_c(v)` into a kernel field of the gauge-fixed operator and
an infinitesimal gauge transformation, whose phase is the gauge velocity `u_c(v)`
(`TauCeti.Vortex.gaugeVelocity`,
`TauCeti.Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity`).
It is jointly smooth in `(c, v, z)` (`TauCeti.Vortex.contDiff_gaugeVelocity_uncurry`). This file
proves that it decays exponentially at every rate below the vacuum mass `1 / 2`, with all its joint
derivatives in `(c, v, z)`, uniformly over every bounded window of divisor coordinates and
directions, collisions of zeros included:

`‖Dⁿ u_c(v)(z)‖ ≤ K exp (-c |z|)` for `‖(c, v)‖ ≤ r` and all `z ∈ ℂ`

(`TauCeti.Vortex.exists_norm_iteratedFDeriv_gaugeVelocity_le_mul_exp`). Along a moving divisor
`σ`, the gauge velocities of `∂_s σ` and `∂_t σ` are the coefficients of the gauge part of the
defect of the moving vortices and of Taubes's first fast correction
(`TauCeti.SeibergWitten.gaugeVelocityCorrection`), so this is the decay of that correction.

**The equation.** The gauge velocity solves the gauge Laplacian equation
`d₀* d₀ u = -Δ u + (|α|² / 4) u = d₀* ∂_v y_c` (`TauCeti.Vortex.gaugeAdjoint_gaugeDirection`,
`TauCeti.Vortex.gaugeAdjoint_gaugeDirection_gaugeVelocity`). Written as
`Δ_z u = V u + Φ` in the variables `((c, v), z)`, its potential `V = |α|² / 4` tends to `1 / 4`,
and its forcing `Φ = -d₀* ∂_v y_c` is computed from the velocity field
`((c, v), z) ↦ ∂_v y_c(z)`. Since the reference field `x_ref` does not depend on `c`, that velocity
field is the derivative of `(c, z) ↦ y_c(z) - x_ref(z)` in the direction `(v, 0)`, whose joint
derivatives all decay like `exp (-c |z|)` uniformly over bounded windows
(`TauCeti.Vortex.`
`exists_norm_iteratedFDeriv_uncurry_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded`).
The coordinates of `y_c` have bounded joint derivatives
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded`), so every
joint derivative of `V` is bounded and every joint derivative of `Φ` decays.

**The decay.** Outside a disc that is uniform over the window, `V ≥ a²` for a rate `c < a < 1 / 2`,
since the roots of the monic polynomials stay in a fixed disc
(`TauCeti.Vortex.exists_forall_lt_normSq_of_forall_mem_norm_le`). The forced exterior comparison
principle (`TauCeti.norm_le_mul_exp_add_div_mul_exp_of_norm_laplacian_sub_smul_le`), with the
supremum of `u` on a sphere bounded by compactness and `u → 0` at infinity
(`TauCeti.Vortex.tendsto_gaugeVelocity`), makes `u` itself decay uniformly. The estimate for all
joint derivatives of families of solutions of linear screened equations
(`TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_exp_of_laplacian_eq_smul_add`) then gives the
decay of every joint derivative outside the disc, and smoothness bounds them on the compact rest.

## Main results

* `TauCeti.Vortex.exists_norm_iteratedFDeriv_gaugeVelocity_le_mul_exp`: uniform exponential decay
  of all joint derivatives of the gauge velocity of the normalized vortices over bounded windows.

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

/-- The `z`-derivatives of a coordinate of a jointly differentiable family `f` are its joint
derivative in the direction `(0, e)`. -/
private theorem fderiv_slice_apply {f : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hf : Differentiable ℝ f) (p : (Fin m → ℂ) × (Fin m → ℂ)) (z e : ℂ) (i : Fin 4) :
    fderiv ℝ (fun y ↦ f (p, y) i) z e = fderiv ℝ f (p, z) (0, e) i := by
  set π : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := π.hasFDerivAt.comp z ((hf (p, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z))
  rw [show (fun y ↦ f (p, y) i) = π ∘ f ∘ Prod.mk p from rfl, h.fderiv]
  rfl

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
  rw [hvel] at h₁
  rw [gaugeAdjoint_def, fderiv_slice_apply hd, fderiv_slice_apply hd] at h₁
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
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (directionL m) = fun _ ↦ directionL m from
        funext fun _ ↦ (directionL m).fderiv, iteratedFDeriv_succ_const]
    simp

/-- The difference of the normalized vortices and the reference field, in the form of
`exists_norm_iteratedFDeriv_uncurry_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded`. -/
private theorem vortexDefect_eq :
    vortexDefect m = fun q ↦ (gaugeTransform (polynomialGauge q.1)
      (polynomialVortex (monicOfCoeff q.1)) - referenceField default m) q.2 := by
  funext q
  simp [vortexDefect, normalizedVortex_def]

/-- **The velocity field decays.** Over `‖(c, v)‖ ≤ s`, every joint derivative of
`((c, v), z) ↦ ∂_v y_c(z)` is `O(exp (-c |z|))` for `0 ≤ c < 1 / 2`. -/
private theorem isBigO_iteratedFDeriv_velocityField (hm : 0 < m) (s : ℝ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) (i : ℕ) :
    iteratedFDeriv ℝ i (velocityField m) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(c * ‖w.2‖)) := by
  have hDF : ∀ j ≤ i, iteratedFDeriv ℝ j (fderiv ℝ (vortexDefect m) ∘ coeffPointL m)
      =O[𝓟 {w | ‖w.1‖ ≤ s}] fun w ↦ Real.exp (-(c * ‖w.2‖)) := by
    intro j _
    obtain ⟨K, -, hK⟩ :=
      exists_norm_iteratedFDeriv_uncurry_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded
        hm default (isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := s)) (j + 1) hc₀ hc
    refine isBigO_iteratedFDeriv_comp_coeffPointL (s := s) (i := j) (K := K)
      (ρ := fun z ↦ Real.exp (-(c * ‖z‖)))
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

/-- A coordinate of the normalized vortices has bounded joint derivatives. -/
private theorem isBigO_iteratedFDeriv_normalizedVortex_coord (hm : 0 < m) (s : ℝ) (k : Fin 4)
    (i : ℕ) :
    iteratedFDeriv ℝ i (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦ normalizedVortex w.1.1 w.2 k)
      =O[𝓟 {w | ‖w.1‖ ≤ s}] fun _ ↦ (1 : ℝ) := by
  obtain ⟨B, hB⟩ := exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded hm
    (isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := s)) i
  set π : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hY : ContDiff ℝ ∞ (π ∘ fun q : (Fin m → ℂ) × ℂ ↦ normalizedVortex q.1 q.2) :=
    π.contDiff.comp contDiff_normalizedVortex_uncurry
  have h := isBigO_iteratedFDeriv_comp_coeffPointL hY (K := ‖π‖ * B) (s := s) (i := i)
    (fun _ ↦ zero_le_one) fun a ha z ↦ by
      rw [mul_one]
      exact (π.norm_iteratedFDeriv_comp_left contDiff_normalizedVortex_uncurry.contDiffAt
        (mod_cast le_top)).trans
          (mul_le_mul_of_nonneg_left (hB a (mem_closedBall_zero_iff.2 ha) z) (norm_nonneg _))
  exact h

private theorem contDiff_normalizedVortex_coord (k : Fin 4) :
    ContDiff ℝ ∞ (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦ normalizedVortex w.1.1 w.2 k) :=
  ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp
    contDiff_normalizedVortex_uncurry).comp (coeffPointL m).contDiff

/-- Derivatives of a product, from those of its factors. -/
private theorem isBigO_iteratedFDeriv_mul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : W → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {l : Filter W} {ρ₁ ρ₂ : W → ℝ}
    {i : ℕ} (hfi : ∀ j ≤ i, iteratedFDeriv ℝ j f =O[l] ρ₁)
    (hgi : ∀ j ≤ i, iteratedFDeriv ℝ j g =O[l] ρ₂) :
    iteratedFDeriv ℝ i (fun w ↦ f w * g w) =O[l] fun w ↦ ρ₁ w * ρ₂ w := by
  simpa using (ContinuousLinearMap.mul ℝ ℝ).isBigO_iteratedFDeriv_of_bilinear hf hg
    (n := i) (mod_cast le_top) hfi hgi

/-- Derivatives of a sum, from those of its terms. -/
private theorem isBigO_iteratedFDeriv_add {W F' : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f g : W → F'}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {l : Filter W} {ρ : W → ℝ} {i : ℕ}
    (hfi : iteratedFDeriv ℝ i f =O[l] ρ) (hgi : iteratedFDeriv ℝ i g =O[l] ρ) :
    iteratedFDeriv ℝ i (fun w ↦ f w + g w) =O[l] ρ := by
  refine (isBigO_of_le _ fun w ↦ (le_of_eq ?_)).trans (hfi.add hgi)
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le (mod_cast le_top))
    (hg.contDiffAt.of_le (mod_cast le_top))]

/-- Derivatives of a difference, from those of its terms. -/
private theorem isBigO_iteratedFDeriv_sub {W F' : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f g : W → F'}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {l : Filter W} {ρ : W → ℝ} {i : ℕ}
    (hfi : iteratedFDeriv ℝ i f =O[l] ρ) (hgi : iteratedFDeriv ℝ i g =O[l] ρ) :
    iteratedFDeriv ℝ i (fun w ↦ f w - g w) =O[l] ρ := by
  refine (isBigO_of_le _ fun w ↦ (le_of_eq ?_)).trans (hfi.sub hgi)
  rw [fun_iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (mod_cast le_top))
    (hg.contDiffAt.of_le (mod_cast le_top))]

private theorem contDiff_potentialField : ContDiff ℝ ∞ (potentialField m) :=
  ((contDiff_normalizedVortex_coord 2).pow 2).add ((contDiff_normalizedVortex_coord 3).pow 2)

/-- **The potential has bounded derivatives.** -/
private theorem isBigO_iteratedFDeriv_potentialField (hm : 0 < m) (s : ℝ) (i : ℕ) :
    iteratedFDeriv ℝ i (potentialField m) =O[𝓟 {w | ‖w.1‖ ≤ s}] fun _ ↦ (1 : ℝ) := by
  have hsq (k : Fin 4) : iteratedFDeriv ℝ i
      (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
        normalizedVortex w.1.1 w.2 k * normalizedVortex w.1.1 w.2 k)
      =O[𝓟 {w | ‖w.1‖ ≤ s}] fun _ ↦ (1 : ℝ) := by
    simpa using isBigO_iteratedFDeriv_mul (contDiff_normalizedVortex_coord k)
      (contDiff_normalizedVortex_coord k)
      (fun j _ ↦ isBigO_iteratedFDeriv_normalizedVortex_coord hm s k j)
      (fun j _ ↦ isBigO_iteratedFDeriv_normalizedVortex_coord hm s k j)
  have hV : potentialField m = fun w ↦ normalizedVortex w.1.1 w.2 2 * normalizedVortex w.1.1 w.2 2 +
      normalizedVortex w.1.1 w.2 3 * normalizedVortex w.1.1 w.2 3 := by
    funext w
    simp [potentialField, sq]
  rw [hV]
  exact isBigO_iteratedFDeriv_add ((contDiff_normalizedVortex_coord 2).mul
    (contDiff_normalizedVortex_coord 2)) ((contDiff_normalizedVortex_coord 3).mul
    (contDiff_normalizedVortex_coord 3)) (hsq 2) (hsq 3)

/-- A coordinate of the velocity field decays with its derivatives. -/
private theorem isBigO_iteratedFDeriv_velocityField_coord (hm : 0 < m) (s : ℝ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c < 1 / 2) (k : Fin 4) (i : ℕ) :
    iteratedFDeriv ℝ i (fun w ↦ velocityField m w k) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(c * ‖w.2‖)) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).isBigO_iteratedFDeriv_comp_left
    contDiff_velocityField (mod_cast le_top) (isBigO_iteratedFDeriv_velocityField hm s hc₀ hc i)

/-- A coordinate of the derivative of the velocity field in a fixed direction decays with its
derivatives. -/
private theorem isBigO_iteratedFDeriv_fderiv_velocityField_apply (hm : 0 < m) (s : ℝ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c < 1 / 2) (e : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) (k : Fin 4) (i : ℕ) :
    iteratedFDeriv ℝ i (fun w ↦ fderiv ℝ (velocityField m) w e k) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(c * ‖w.2‖)) := by
  set L : (((Fin m → ℂ) × (Fin m → ℂ)) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) e)
  exact L.isBigO_iteratedFDeriv_comp_left (contDiff_velocityField.fderiv_right (m := ∞) le_rfl)
    (mod_cast le_top) ((isBigO_of_le _ fun w ↦ norm_iteratedFDeriv_fderiv.le).trans
      (isBigO_iteratedFDeriv_velocityField hm s hc₀ hc (i + 1)))

private theorem contDiff_fderiv_velocityField_apply (e : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ)
    (k : Fin 4) : ContDiff ℝ ∞ (fun w ↦ fderiv ℝ (velocityField m) w e k) :=
  ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp
    ((contDiff_velocityField.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const))

private theorem contDiff_velocityField_coord (k : Fin 4) :
    ContDiff ℝ ∞ (fun w ↦ velocityField m w k) :=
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
`-d₀* ∂_v y_c` of the gauge Laplacian equation is `O(exp (-c |z|))` for `0 ≤ c < 1 / 2`. -/
private theorem isBigO_iteratedFDeriv_forcingField (hm : 0 < m) (s : ℝ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) (i : ℕ) :
    iteratedFDeriv ℝ i (forcingField m) =O[𝓟 {w | ‖w.1‖ ≤ s}]
      fun w ↦ Real.exp (-(c * ‖w.2‖)) := by
  set l : Filter (((Fin m → ℂ) × (Fin m → ℂ)) × ℂ) := 𝓟 {w | ‖w.1‖ ≤ s}
  set ρ : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ := fun w ↦ Real.exp (-(c * ‖w.2‖))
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
    have h := isBigO_iteratedFDeriv_mul (contDiff_normalizedVortex_coord k)
      (contDiff_velocityField_coord k') (i := i)
      (fun j _ ↦ isBigO_iteratedFDeriv_normalizedVortex_coord hm s k j)
      (fun j _ ↦ isBigO_iteratedFDeriv_velocityField_coord hm s hc₀ hc k' j)
    exact h.trans (isBigO_of_le _ fun w ↦ by rw [one_mul])
  have h₁ : iteratedFDeriv ℝ i f₁ =O[l] ρ :=
    isBigO_iteratedFDeriv_fderiv_velocityField_apply hm s hc₀ hc (pointDir₁ m) 0 i
  have h₂ : iteratedFDeriv ℝ i f₂ =O[l] ρ :=
    isBigO_iteratedFDeriv_fderiv_velocityField_apply hm s hc₀ hc (pointDirI m) 1 i
  have h₁₂ : iteratedFDeriv ℝ i (fun w ↦ f₁ w + f₂ w) =O[l] ρ :=
    isBigO_iteratedFDeriv_add hc₁ hc₂ h₁ h₂
  have h₁₂₃ : iteratedFDeriv ℝ i (fun w ↦ f₁ w + f₂ w + f₃ w) =O[l] ρ :=
    isBigO_iteratedFDeriv_add (hc₁.add hc₂) hc₃ h₁₂ (hprod 2 3)
  have hsum : iteratedFDeriv ℝ i (fun w ↦ f₁ w + f₂ w + f₃ w - f₄ w) =O[l] ρ :=
    isBigO_iteratedFDeriv_sub ((hc₁.add hc₂).add hc₃) hc₄ h₁₂₃ (hprod 3 2)
  refine (isBigO_of_le _ fun w ↦ (le_of_eq ?_)).trans hsum
  rw [forcingField_eq, iteratedFDeriv_neg_apply, norm_neg]

/-! ### Decay of the gauge velocity -/

/-- **The gauge velocity decays, uniformly over a window.** If the potential is at least `a²` at
distance more than `R` and the forcing is at most `B exp (-c |z|)`, with `0 < c < a`, then the
gauge velocity is at most a constant times `exp (-c |z|)` at distance at least `R`, uniformly over
`‖(c, v)‖ ≤ s`: the forced exterior comparison principle applies to each gauge velocity, which
tends to zero at infinity, with its supremum on the sphere of radius `R` bounded by compactness. -/
private theorem exists_norm_gaugeVelocityField_le_mul_exp (hm : 0 < m) {s a c R B : ℝ}
    (hc : 0 < c) (hca : c < a) (hR : 0 < R)
    (hVa : ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ s → R < ‖w.2‖ →
      a ^ 2 ≤ potentialField m w)
    (hΦ : ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ s →
      ‖forcingField m w‖ ≤ B * Real.exp (-(c * ‖w.2‖))) :
    ∃ K, ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ s → R ≤ ‖w.2‖ →
      ‖gaugeVelocityField hm w‖ ≤ K * Real.exp (-(c * ‖w.2‖)) := by
  -- A bound on the sphere of radius `R`, uniform over the window.
  have hcpt : IsCompact (closedBall (0 : (Fin m → ℂ) × (Fin m → ℂ)) s ×ˢ sphere (0 : ℂ) R) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
    (contDiff_gaugeVelocityField hm).continuous.continuousOn
  have hB₀ : 0 ≤ max B 0 := le_max_right _ _
  refine ⟨max M 0 * Real.exp (c * R) + max B 0 / (a ^ 2 - c ^ 2), fun w hw₁ hw₂ ↦ ?_⟩
  obtain ⟨p, z⟩ := w
  have h := norm_le_mul_exp_add_div_mul_exp_of_norm_laplacian_sub_smul_le
    (D := fun y ↦ gaugeVelocityField hm (p, y)) (V := fun y ↦ potentialField m (p, y))
    (M := max M 0) (B := max B 0) hR hc hca (le_max_right _ _) hB₀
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

/-- **A bound outside a disc extends to the whole window.** If the `n`-th derivative of a smooth
function is at most `C exp (-c |z|)` for `‖(c, v)‖ ≤ r` and `|z| ≥ R'`, then it is at most a
constant times `exp (-c |z|)` for `‖(c, v)‖ ≤ r` and all `z`, since it is bounded on the compact
rest of the window. -/
private theorem exists_norm_iteratedFDeriv_le_mul_exp_of_le_norm {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → F'}
    (hf : ContDiff ℝ ∞ f) {n : ℕ} {r c C R' : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ r → R' ≤ ‖w.2‖ →
      ‖iteratedFDeriv ℝ n f w‖ ≤ C * Real.exp (-(c * ‖w.2‖))) :
    ∃ K, ∀ w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ, ‖w.1‖ ≤ r →
      ‖iteratedFDeriv ℝ n f w‖ ≤ K * Real.exp (-(c * ‖w.2‖)) := by
  have hcpt : IsCompact (closedBall (0 : (Fin m → ℂ) × (Fin m → ℂ)) r ×ˢ closedBall (0 : ℂ) R') :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
    ((hf.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).continuousOn)
  refine ⟨max C 0 + max M 0 * Real.exp (c * R'), fun w hw ↦ ?_⟩
  rcases le_or_gt R' ‖w.2‖ with hz | hz
  · exact (h w hw hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (le_add_of_nonneg_right (by positivity))) (Real.exp_pos _).le)
  · have hMz := hM w ⟨mem_closedBall_zero_iff.2 hw, mem_closedBall_zero_iff.2 hz.le⟩
    have h1 : 1 ≤ Real.exp (c * R') * Real.exp (-(c * ‖w.2‖)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [hz.le]
    calc ‖iteratedFDeriv ℝ n f w‖ ≤ max M 0 * 1 := by
          rw [mul_one]; exact hMz.trans (le_max_left _ _)
      _ ≤ max M 0 * (Real.exp (c * R') * Real.exp (-(c * ‖w.2‖))) := by gcongr
      _ ≤ _ := by
          rw [← mul_assoc, add_mul]
          exact le_add_of_nonneg_left (by positivity)

/-- **Uniform exponential decay of all joint derivatives of the gauge velocity.** Let `m ≥ 1`.
For every radius `r`, order `n` and rate `c < 1 / 2` there is a constant `K` such that the joint
derivative of order `n` in `(c, v, z)` of the gauge velocity `u_c(v)(z)` of the normalized plane
vortices (`TauCeti.Vortex.gaugeVelocity`) satisfies
`‖Dⁿ u_c(v)(z)‖ ≤ K exp (-c |z|)` for all `‖(c, v)‖ ≤ r` and all `z ∈ ℂ`. -/
theorem exists_norm_iteratedFDeriv_gaugeVelocity_le_mul_exp (hm : 0 < m) (r : ℝ) (n : ℕ)
    {c : ℝ} (hc : c < 1 / 2) :
    ∃ K, ∀ p : (Fin m → ℂ) × (Fin m → ℂ), ‖p‖ ≤ r → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
        gaugeVelocity hm w.1.1 w.1.2 w.2) (p, z)‖ ≤ K * Real.exp (-(c * ‖z‖)) := by
  -- A positive rate `c' ≥ c` below `1 / 2`, and a screening mass `a` between them.
  set c' := max c (1 / 4)
  have hc'₀ : 0 < c' := lt_max_of_lt_right (by norm_num)
  have hc' : c' < 1 / 2 := max_lt hc (by norm_num)
  set a := (c' + 1 / 2) / 2
  have hca : c' < a := by simp only [a]; linarith
  have ha : a < 1 / 2 := by simp only [a]; linarith
  -- Outside the disc of radius `R₀` the potential exceeds `a²` over the window `‖(c, v)‖ ≤ r + 1`.
  obtain ⟨R, hR⟩ := exists_forall_sq_le_potentialField hm (r + 1) (hc'₀.trans hca).le ha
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
      ‖Real.exp (-(c' * ‖w.2‖))‖ = Real.exp (-(c' * ‖w.2‖)) :=
    Real.norm_of_nonneg (Real.exp_pos _).le
  obtain ⟨B₀, hB₀⟩ := hbound (isBigO_iteratedFDeriv_forcingField hm (r + 1) hc'₀.le hc' 0)
  obtain ⟨Kg, hKg⟩ := exists_norm_gaugeVelocityField_le_mul_exp hm (s := r + 1) (B := B₀)
    hc'₀ hca (lt_of_lt_of_le one_pos (le_max_right R 1)) hVa fun w hw ↦ by
      have := hB₀ w hw
      rwa [norm_iteratedFDeriv_zero, hρ] at this
  -- The decay of all derivatives outside the disc.
  obtain ⟨C, R', hCR⟩ := exists_forall_norm_iteratedFDeriv_le_mul_exp_of_laplacian_eq_smul_add
    (g := gaugeVelocityField hm) (V := potentialField m) (Φ := forcingField m) (r := r)
    (r₁ := r + 1) (R₀ := R₀) hc'₀ hca (by linarith)
    (fun w _ _ ↦ (contDiff_gaugeVelocityField hm).contDiffAt)
    (fun w _ _ ↦ contDiff_potentialField.contDiffAt)
    (fun w _ _ ↦ contDiff_forcingField.contDiffAt)
    (fun w _ _ ↦ laplacian_gaugeVelocityField hm w)
    (fun w hw₁ hw₂ ↦ hVa w hw₁.le hw₂)
    (fun i ↦ by
      obtain ⟨B, hB⟩ := hbound (isBigO_iteratedFDeriv_potentialField hm (r + 1) i)
      exact ⟨B, fun w hw₁ _ ↦ by simpa using hB w hw₁.le⟩)
    (fun i ↦ by
      obtain ⟨K, hK⟩ := hbound (isBigO_iteratedFDeriv_forcingField hm (r + 1) hc'₀.le hc' i)
      exact ⟨K, fun w hw₁ _ ↦ by simpa [hρ] using hK w hw₁.le⟩)
    ⟨Kg, fun w hw₁ hw₂ ↦ hKg w hw₁.le hw₂.le⟩ n
  -- The compact part of the window, and the rate `c ≤ c'`.
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_le_mul_exp_of_le_norm
    (contDiff_gaugeVelocityField hm) hc'₀.le fun w hw₁ hw₂ ↦ hCR w hw₁ hw₂ n le_rfl
  refine ⟨max K 0, fun p hp z ↦ (hK (p, z) hp).trans ?_⟩
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))) (Real.exp_pos _).le
    (le_max_right _ _)

end TauCeti.Vortex
