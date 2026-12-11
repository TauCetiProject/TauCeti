/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.PDE.Viscosity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Smooth test functions for viscosity solutions

On a finite-dimensional real normed space `V`, the viscosity subsolutions of `F(x, u, Du) = 0` in
an open set `Ω` among the functions `u` upper semicontinuous on `Ω` are already detected by test
functions `φ` that are `C^∞` on `V` and touch `u` from above at `x₀` with a strict local maximum
of `u - φ`, provided `F` is lower semicontinuous; symmetrically for supersolutions, lower
semicontinuous `u` and upper semicontinuous `F`.

By the differential form, it suffices to show `F(x₀, u(x₀), p) ≤ 0` for `p ∈ D⁺u(x₀)`. On a small
closed Euclidean ball `K` around `x₀`, the function `u` lies below
`u(x₀) + p(z - x₀) + η |z - x₀|`, so subtracting the paraboloid
`ψ z = p(z - x₀) + (2η / r) |z - x₀|²` makes `u - ψ` smaller on the boundary sphere than at the
centre. A maximum point `y` of the upper semicontinuous function `u - ψ` on the compact set `K`
is therefore interior, and `ψ + |z - y|²`, shifted by a constant, is a `C^∞` function touching `u`
strictly from above at `y`, with derivative within `4 ‖toEuclidean‖ η` of `p`. As `η` and the
radius tend to `0`, the points `(y, u(y), Dφ(y))` tend to `(x₀, u(x₀), p)`, and lower
semicontinuity of `F` passes the inequality to the limit.

## Main statements

* `TauCeti.isViscositySubsolution_iff_forall_contDiff_infty` and
  `TauCeti.isViscositySupersolution_iff_forall_contDiff_infty`: `C^∞` test functions on `V` with
  strict contact give the same subsolutions among upper semicontinuous functions, and the same
  supersolutions among lower semicontinuous functions.

Adapted from PDEAtlas (https://github.com/lean-dojo/PDEAtlas, commit `69b65dd`, Apache-2.0):
`exists_contDiff_upper_contact` and `le_zero_of_contDiff_upper_contacts` in
`PDE/Analysis/Calculus/SmoothContact.lean`, applied in
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/SmoothTests.lean`.

## References

* M. G. Crandall, L. C. Evans, P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), §1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : V → ℝ → (V →L[ℝ] ℝ) → ℝ} {Ω : Set V} {u : V → ℝ}

private theorem mem_euclideanClosedBall_iff_norm {z x : V} {r : ℝ} :
    z ∈ Euclidean.closedBall x r ↔ ‖toEuclidean z - toEuclidean x‖ ≤ r := by
  rw [Euclidean.closedBall_eq_preimage, mem_preimage, mem_closedBall_iff_norm]

private theorem mem_euclideanBall_iff_norm {z x : V} {r : ℝ} :
    z ∈ Euclidean.ball x r ↔ ‖toEuclidean z - toEuclidean x‖ < r := by
  rw [Euclidean.ball_eq_preimage, mem_preimage, mem_ball_iff_norm]

/-- For `p ∈ D⁺u(x₀)` and `u` upper semicontinuous on an open set `Ω ∋ x₀`, the estimates used
below hold on a closed Euclidean ball around `x₀`. -/
private theorem exists_closedBall_estimates (hΩ : IsOpen Ω) (hu : UpperSemicontinuousOn u Ω)
    {x₀ : V} (hx₀ : x₀ ∈ Ω) {p : V →L[ℝ] ℝ} (hp : p ∈ frechetSuperdifferential u x₀) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ r > 0, ∀ z ∈ Euclidean.closedBall x₀ r, z ∈ Ω ∧
      u z ≤ u x₀ + p (z - x₀) + η * ‖toEuclidean z - toEuclidean x₀‖ ∧
      u z < u x₀ + δ ∧ dist z x₀ < δ ∧ -δ < p (z - x₀) := by
  set b := ‖((toEuclidean (E := V)).symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V)‖
  have hN (z : V) : ‖z - x₀‖ ≤ (b + 1) * ‖toEuclidean z - toEuclidean x₀‖ :=
    calc ‖z - x₀‖
        = ‖((toEuclidean (E := V)).symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V)
            (toEuclidean z - toEuclidean x₀)‖ := by simp
      _ ≤ b * ‖toEuclidean z - toEuclidean x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (b + 1) * ‖toEuclidean z - toEuclidean x₀‖ := by gcongr; linarith
  have hc : ∀ᶠ z in 𝓝 x₀, u z < u x₀ + δ := by
    have := hu x₀ hx₀ (u x₀ + δ) (by linarith)
    rwa [hΩ.nhdsWithin_eq hx₀] at this
  have hpc : Tendsto (fun z ↦ p (z - x₀)) (𝓝 x₀) (𝓝 0) :=
    (p.continuous.comp (continuous_id.sub continuous_const)).tendsto' x₀ 0 (by simp)
  refine Euclidean.nhds_basis_closedBall.eventually_iff.1 ?_
  filter_upwards [hΩ.mem_nhds hx₀, mem_frechetSuperdifferential_iff.1 hp (η / (b + 1))
    (by positivity), hc, Metric.ball_mem_nhds x₀ hδ, hpc (Ioi_mem_nhds (neg_lt_zero.2 hδ))]
    with z hzΩ hzp hzc hzd hzpc
  refine ⟨hzΩ, hzp.trans ?_, hzc, hzd, hzpc⟩
  calc u x₀ + p (z - x₀) + η / (b + 1) * ‖z - x₀‖
      ≤ u x₀ + p (z - x₀) + η / (b + 1) * ((b + 1) * ‖toEuclidean z - toEuclidean x₀‖) := by
        gcongr; exact hN z
    _ = u x₀ + p (z - x₀) + η * ‖toEuclidean z - toEuclidean x₀‖ := by
        rw [← mul_assoc, div_mul_cancel₀ η (by positivity)]

/-- If `u` is upper semicontinuous on the closed Euclidean ball `K` of radius `r` around `x₀` and
lies below `u x₀ + p (z - x₀) + η ‖z - x₀‖` on `K`, then `u - ψ` attains its maximum over `K`
inside the open ball, for the paraboloid `ψ z = p (z - x₀) + (2η / r) ‖z - x₀‖²`; norms are taken
in `toEuclidean`. -/
private theorem exists_isMaxOn_sub_paraboloid {x₀ : V} {p : V →L[ℝ] ℝ} {η r : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hu : UpperSemicontinuousOn u (Euclidean.closedBall x₀ r))
    (hup : ∀ z ∈ Euclidean.closedBall x₀ r,
      u z ≤ u x₀ + p (z - x₀) + η * ‖toEuclidean z - toEuclidean x₀‖) :
    ∃ y ∈ Euclidean.closedBall x₀ r, ‖toEuclidean y - toEuclidean x₀‖ < r ∧
      IsMaxOn (fun z ↦ u z + -(p (z - x₀) + 2 * η / r * ‖toEuclidean z - toEuclidean x₀‖ ^ 2))
        (Euclidean.closedBall x₀ r) y := by
  have hx₀K : x₀ ∈ Euclidean.closedBall x₀ r :=
    Euclidean.ball_subset_closedBall (Euclidean.mem_ball_self hr)
  have hψ : Continuous fun z ↦ -(p (z - x₀) + 2 * η / r * ‖toEuclidean z - toEuclidean x₀‖ ^ 2) :=
    ((p.continuous.comp (continuous_id.sub continuous_const)).add (continuous_const.mul
      ((toEuclidean.continuous.sub continuous_const).norm.pow 2))).neg
  obtain ⟨y, hyK, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨x₀, hx₀K⟩
    Euclidean.isCompact_closedBall (hu.add (hψ.upperSemicontinuous.upperSemicontinuousOn _))
  refine ⟨y, hyK, (mem_euclideanClosedBall_iff_norm.1 hyK).lt_of_ne fun hyr ↦ ?_, hmax⟩
  -- On the boundary sphere `u - ψ ≤ u x₀ - η r < u x₀`, the value at the centre.
  have h₀ := hmax hx₀K
  have h₁ := hup y hyK
  simp only [sub_self, map_zero, norm_zero, mem_ofPred_eq, hyr] at h₀ h₁
  have : 2 * η / r * r ^ 2 = 2 * η * r := by field_simp
  linarith [mul_pos hη hr]

/-- If `y` maximizes `u - ψ` over a neighbourhood of `y`, then `ψ + ‖· - y‖²`, shifted by a
constant, lies strictly above `u` at every `z ≠ y` near `y`; the norm is taken in `toEuclidean`. -/
private theorem eventually_lt_of_isMaxOn {ψ : V → ℝ} {K : Set V} {y : V} (hK : K ∈ 𝓝 y)
    (hmax : IsMaxOn (fun z ↦ u z + -ψ z) K y) :
    ∀ᶠ z in 𝓝[≠] y, u z < ψ z + ‖toEuclidean z - toEuclidean y‖ ^ 2 + (u y - ψ y) := by
  filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with z hz hzy
  have h₁ : u z + -ψ z ≤ u y + -ψ y := hmax hz
  have h₂ : 0 < ‖toEuclidean z - toEuclidean y‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (toEuclidean.injective.ne hzy))) 2
  linarith

/-- The derivative at `y` of `p (· - x₀) + c ‖· - x₀‖² + ‖· - y‖²`, plus a constant, lies within
`2 c ‖toEuclidean‖ ‖y - x₀‖` of `p`; the norms of points are taken in `toEuclidean`. -/
private theorem norm_fderiv_paraboloid_sub_le (p : V →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) (x₀ y : V)
    (k : ℝ) :
    ‖fderiv ℝ (fun z ↦ p (z - x₀) + c * ‖toEuclidean z - toEuclidean x₀‖ ^ 2 +
      ‖toEuclidean z - toEuclidean y‖ ^ 2 + k) y - p‖ ≤
      2 * c * (‖toEuclidean y - toEuclidean x₀‖ *
        ‖(toEuclidean (E := V) : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))‖) := by
  set E := (toEuclidean (E := V) : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))
  have h₁ : HasFDerivAt (fun z ↦ toEuclidean z - toEuclidean x₀) E y :=
    toEuclidean.hasFDerivAt.sub_const _
  have h₂ : HasFDerivAt (fun z ↦ toEuclidean z - toEuclidean y) E y :=
    toEuclidean.hasFDerivAt.sub_const _
  have hD : HasFDerivAt (fun z ↦ p (z - x₀) + c * ‖toEuclidean z - toEuclidean x₀‖ ^ 2 +
      ‖toEuclidean z - toEuclidean y‖ ^ 2 + k)
      (p + (2 * c) • (innerSL ℝ (toEuclidean y - toEuclidean x₀)).comp E) y :=
    ((((p.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).add
      (h₁.norm_sq.const_mul c)).add h₂.norm_sq).add_const _).congr_fderiv (by
        ext h
        simp only [ContinuousLinearMap.comp_id, map_sub, ContinuousLinearMap.sub_comp, sub_self,
          map_zero, ContinuousLinearMap.zero_comp, nsmul_zero, add_zero, add_apply, smul_apply,
          sub_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply, nsmul_eq_mul,
          Nat.cast_ofNat, smul_eq_mul, add_right_inj]
        ring)
  rw [hD.fderiv, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hc)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hc)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])

/-- An element `p` of `D⁺u(x₀)`, for `u` upper semicontinuous on an open set `Ω ∋ x₀`, is the limit
of derivatives of `C^∞` functions touching `u` strictly from above at points `y → x₀` of `Ω` with
`u y → u x₀`. -/
private theorem exists_contDiff_infty_near (hΩ : IsOpen Ω) (hu : UpperSemicontinuousOn u Ω)
    {x₀ : V} (hx₀ : x₀ ∈ Ω) {p : V →L[ℝ] ℝ} (hp : p ∈ frechetSuperdifferential u x₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ y ∈ Ω, dist y x₀ < δ ∧ |u y - u x₀| < δ ∧ ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ φ y = u y ∧
      (∀ᶠ z in 𝓝[≠] y, u z < φ z) ∧ ‖fderiv ℝ φ y - p‖ < δ := by
  set a := ‖(toEuclidean (E := V) : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))‖
  set η := δ / (4 * (a + 1))
  have hη : 0 < η := by positivity
  obtain ⟨r, hr, hrK⟩ := exists_closedBall_estimates hΩ hu hx₀ hp hη hδ
  obtain ⟨y, hyK, hyr, hmax⟩ := exists_isMaxOn_sub_paraboloid hη hr
    (hu.mono fun z hz ↦ (hrK z hz).1) fun z hz ↦ (hrK z hz).2.1
  obtain ⟨hyΩ, -, hyδ, hyd, hyp⟩ := hrK y hyK
  set c := 2 * η / r
  have hc : 0 ≤ c := by positivity
  set ψ : V → ℝ := fun z ↦ p (z - x₀) + c * ‖toEuclidean z - toEuclidean x₀‖ ^ 2
  have hψ : ContDiff ℝ ∞ ψ := (p.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (contDiff_const.mul ((toEuclidean.contDiff.sub contDiff_const).norm_sq ℝ))
  have hy₀ : u x₀ + -ψ x₀ ≤ u y + -ψ y :=
    hmax (Euclidean.ball_subset_closedBall (Euclidean.mem_ball_self hr))
  have hψ₀ : ψ x₀ = 0 := by simp [ψ]
  have hψy : p (y - x₀) ≤ ψ y := le_add_of_nonneg_right (by positivity)
  refine ⟨y, hyΩ, hyd, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩,
    fun z ↦ ψ z + ‖toEuclidean z - toEuclidean y‖ ^ 2 + (u y - ψ y),
    (hψ.add ((toEuclidean.contDiff.sub contDiff_const).norm_sq ℝ)).add contDiff_const,
    by simp, eventually_lt_of_isMaxOn (Filter.mem_of_superset (Euclidean.isOpen_ball.mem_nhds
      (mem_euclideanBall_iff_norm.2 hyr))
      Euclidean.ball_subset_closedBall) hmax,
    (norm_fderiv_paraboloid_sub_le p hc x₀ y _).trans_lt ?_⟩
  have ha : a + 1 ≠ 0 := by positivity
  have h4 : 4 * η * (a + 1) = δ := by
    simp only [η]
    field_simp
  calc 2 * c * (‖toEuclidean y - toEuclidean x₀‖ * a) ≤ 2 * c * (r * a) := by gcongr
    _ = 4 * η * a := by
        simp only [c]
        field_simp
        ring
    _ < δ := by linarith

/-- **`C^∞` test functions for subsolutions**: on a finite-dimensional space, for `Ω` open, `u`
upper semicontinuous on `Ω` and `F` lower semicontinuous on `Ω × ℝ × V*`, the function `u` is a
viscosity subsolution of `F = 0` in `Ω` exactly when `F(x₀, u(x₀), Dφ(x₀)) ≤ 0` for every
`x₀ ∈ Ω` and every `φ` of class `C^∞` on `V` with `φ x₀ = u x₀` and `u x < φ x` for `x ≠ x₀` near
`x₀`. -/
theorem isViscositySubsolution_iff_forall_contDiff_infty (hΩ : IsOpen Ω)
    (hu : UpperSemicontinuousOn u Ω)
    (hF : LowerSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ univ)) :
    IsViscositySubsolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ ∞ φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, u x < φ x) → F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0 := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦ isViscositySubsolution_iff_forall_contDiff.1 h hx₀
    (hφ.of_le (by exact_mod_cast le_top)) hφu hlt, fun h ↦ ?_⟩
  refine (isViscositySubsolution_iff_forall_mem_frechetSuperdifferential F Ω u).2
    fun x₀ hx₀ p hp ↦ not_lt.1 fun hpos ↦ ?_
  -- `F` stays positive near `(x₀, u x₀, p)`.
  have hev := hF (x₀, u x₀, p) ⟨hx₀, mem_univ _⟩ 0 hpos
  rw [nhdsWithin_eq_nhds.2 ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)] at hev
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨y, hyΩ, hyd, huy, φ, hφ, hφu, hlt, hφp⟩ := exists_contDiff_infty_near hΩ hu hx₀ hp hδ
  have hpos' : 0 < F y (u y) (fderiv ℝ φ y) := hδF (y := (y, u y, fderiv ℝ φ y)) <| by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm (fderiv ℝ φ y)]
    exact max_lt hyd (max_lt huy hφp)
  exact (h hyΩ hφ hφu hlt).not_gt hpos'

/-- **`C^∞` test functions for supersolutions**: on a finite-dimensional space, for `Ω` open, `u`
lower semicontinuous on `Ω` and `F` upper semicontinuous on `Ω × ℝ × V*`, the function `u` is a
viscosity supersolution of `F = 0` in `Ω` exactly when `0 ≤ F(x₀, u(x₀), Dφ(x₀))` for every
`x₀ ∈ Ω` and every `φ` of class `C^∞` on `V` with `φ x₀ = u x₀` and `φ x < u x` for `x ≠ x₀` near
`x₀`. -/
theorem isViscositySupersolution_iff_forall_contDiff_infty (hΩ : IsOpen Ω)
    (hu : LowerSemicontinuousOn u Ω)
    (hF : UpperSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ univ)) :
    IsViscositySupersolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ ∞ φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, φ x < u x) → 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀) := by
  have hG : LowerSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ -F q.1 (-q.2.1) (-q.2.2))
      (Ω ×ˢ univ) :=
    (hF.comp (t := Ω ×ˢ univ) (continuous_fst.prodMk (continuous_snd.fst.neg.prodMk
      continuous_snd.snd.neg)).continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩).neg
  rw [← isViscositySubsolution_neg_iff, isViscositySubsolution_iff_forall_contDiff_infty
    (F := fun x r P ↦ -F x (-r) (-P)) (u := fun x ↦ -u x) hΩ hu.neg hG]
  refine ⟨fun h x₀ hx₀ φ hφ hφu hlt ↦ ?_, fun h x₀ hx₀ φ hφ hφu hlt ↦ ?_⟩
  · have := h hx₀ hφ.neg (by simp [hφu]) (hlt.mono fun x hx ↦ by simpa using hx)
    simp only [fderiv_fun_neg, neg_neg] at this
    linarith
  · have := h hx₀ hφ.neg (by simp [hφu]) (hlt.mono fun x hx ↦ neg_lt.1 hx)
    simp only [fderiv_fun_neg] at this
    simp only [neg_neg]
    linarith

end TauCeti
