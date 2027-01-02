/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bôcher's theorem on isolated singularities of harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n`. **Bôcher's theorem**
(`TauCeti.bocher`) describes the isolated singularities of harmonic functions that are bounded
below. For `n ≥ 3`, if `s` is a neighbourhood of `a` and `u` is harmonic on `s \ {a}` and bounded
below near `a`, then `u x = v x + b ‖x - a‖ ^ (2 - n)` with `v` harmonic on `s` and `b ≥ 0`. A lower
bound is needed: `-‖x - a‖ ^ (2 - n)` is not of this form. The coefficient `b` and the function `v`
are determined by `u` (`TauCeti.eq_and_eventuallyEq_of_add_mul_norm_rpow_eq`). It follows that a
nonnegative harmonic function on `E \ {a}` is `α + β ‖x - a‖ ^ (2 - n)` with `α, β ≥ 0`
(`TauCeti.exists_eq_add_mul_norm_rpow_of_harmonicOnNhd_compl_singleton`).

The file also proves two results on a function `u` harmonic on a punctured ball `B_R(x₀) ∖ {x₀}`.

* **Harnack ratios on spheres.** If `n ≥ 2`, there is `c > 0`, depending only on `E`, such that
  every nonnegative harmonic `u` on `B_R(x₀) ∖ {x₀}` satisfies `c u(y) ≤ u(x)` whenever
  `0 < ‖x - x₀‖ = ‖y - x₀‖ ≤ R / 2`
  (`TauCeti.harnack_inequality_sphere_of_harmonicOnNhd_ball_sdiff_singleton`).
* **Spherical means.** Let `μ` be an additive Haar measure on `E`. For `n ≠ 2` the integral of `u`
  over the sphere of radius `s` about `x₀`, against the surface measure `μ.toSphere` of the unit
  sphere `S`, has the form `α + β s ^ (2 - n)` for `0 < s < R`
  (`InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow`).

## The argument

For the Harnack ratio, Harnack's inequality on the compact sphere `‖x‖ = 1 / 2` inside the
connected punctured unit ball (`IsCompact.harnack_inequality`) gives a constant `C` valid for all
nonnegative harmonic functions; it applies to the functions `z ↦ u (x₀ + l z)`, `0 < l ≤ R`, which
carries it to every sphere `‖x - x₀‖ = l / 2`.

For Bôcher's theorem, take a ball `B_r(a)` whose closure lies in `s`, let `P` be the harmonic
function on it with the values of `u` on its sphere, and put
`g(x) = ‖x - a‖ ^ (2 - n) - r ^ (2 - n)`. Then `w = u - P` and `g` are harmonic on the punctured
ball and zero on the sphere, and `w ≥ 0`, by the maximum principle with an exceptional point,
because `w` is bounded below near `a`. Let `b ≥ 0`
be the largest number with `b g ≤ w`. For `ε > 0` the inequality `ε g ≤ w - b g` fails, and by the
same maximum principle it fails at points `y` arbitrarily near `a`. By the Harnack ratio
`c (w - b g) ≤ ε g` on the sphere through `y`, hence also outside that sphere, by the maximum
principle on an annulus. So `c (w - b g) ≤ ε g` on the whole punctured ball for every `ε > 0`, and
`w = b g`. The source compares `w` with its spherical means instead; they are not used here.

For the spherical means, let `x₀ = 0`; the general case follows by translation. The source
differentiates the spherical mean in the radius; here no derivative in the radius is taken. A `C¹`
vector field `V` that is divergence free on `B_R ∖ {0}` has the same flux
`Φ_V(s) = s ^ (n - 1) ∫_{θ ∈ S} ⟪V (s θ), θ⟫` through all the spheres `‖x‖ = s`, `0 < s < R`
(`TauCeti.flux_sphere_eq_of_trace_fderiv_eq_zero`).
Apply this to the two fields of Green's second identity, `∇u` and
`u ∇g - g ∇u` with `g(x) = ‖x‖ ^ (2 - n)`, which are divergence free because `Δu = 0` and
`Δg = 0` away from the origin. With `F(s) = ∫_{θ ∈ S} u (s θ)`, the second flux is
`(2 - n) F(s) - s ^ (2 - n) Φ_{∇u}(s)`; both fluxes are constant, so
`F(s) = α + β s ^ (2 - n)`.

## Main results

* `TauCeti.bocher`: **Bôcher's theorem**.
* `TauCeti.eq_and_eventuallyEq_of_add_mul_norm_rpow_eq`: uniqueness of the decomposition in Bôcher's
  theorem.
* `TauCeti.exists_eq_add_mul_norm_rpow_of_harmonicOnNhd_compl_singleton`: the nonnegative harmonic
  functions on the complement of a point.
* `TauCeti.harnack_inequality_sphere_of_harmonicOnNhd_ball_sdiff_singleton`: Harnack's inequality
  on the spheres about the puncture.
* `InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow`: the spherical
  integrals of a function harmonic on a punctured ball are `α + β s ^ (2 - n)`.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd edition, Springer GTM 137,
  2001, Theorem 3.9, Lemmas 3.10–3.12 and Corollary 3.14, pp. 50–54, and Theorem 9.9, p. 197.
-/

public section

open MeasureTheory Metric Set Module InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Gradient Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace TauCeti

/-- The field `u ∇g - g ∇u` of Green's second identity for `g = ‖x‖ ^ (2 - n)`, written as
`(2 - n) u(x) ‖x‖ ^ (-n) x - ‖x‖ ^ (2 - n) ∇u(x)`, where `n` is the dimension of `E`. -/
private noncomputable def greenField (u : E → ℝ) (x : E) : E :=
  ((2 - finrank ℝ E : ℝ) * u x) • (‖x‖ ^ (-(finrank ℝ E : ℝ)) • x) -
    ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) • ∇ u x

/-- Away from the origin, the Green field of a `C²` function is `C¹`. -/
private theorem contDiffAt_greenField {u : E → ℝ} {x : E} (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (greenField u) x := by
  unfold greenField
  exact ((contDiffAt_const.mul (hu.of_le one_le_two)).smul
    ((contDiffAt_norm_rpow_of_ne _ hx).smul contDiffAt_id)).sub
      ((contDiffAt_norm_rpow_of_ne _ hx).smul (hu.gradient_right (m := 1) le_rfl))

/-- The Green field of `u` is divergence free where `u` is `C²` with `Δu = 0`, away from the
origin. -/
private theorem trace_fderiv_greenField_eq_zero {u : E → ℝ} {x : E} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u x) (hΔ : Δ u x = 0) :
    LinearMap.trace ℝ E (fderiv ℝ (greenField u) x : E →ₗ[ℝ] E) = 0 := by
  have hdu : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have hχ : DifferentiableAt ℝ (fun y ↦ (2 - (finrank ℝ E : ℝ)) * u y) x := hdu.const_mul _
  have hφ : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ)) • y) x :=
    (hasFDerivAt_norm_rpow_smul_self_of_ne _ hx).differentiableAt
  have hg : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ (2 - (finrank ℝ E : ℝ))) x :=
    (hasFDerivAt_norm_rpow_of_ne _ hx).differentiableAt
  have hgu : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  -- The field `‖y‖ ^ (-n) y` is divergence free, so only the derivative of `u` contributes.
  have hdiv : LinearMap.trace ℝ E
      (fderiv ℝ (fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ)) • y) x : E →ₗ[ℝ] E) = 0 := by
    rw [fderiv_norm_rpow_smul_self_of_ne _ hx, trace_rpow_smul_id_add_smulRight]
    ring
  have h₁ : LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ((2 - finrank ℝ E : ℝ) * u y) •
      (‖y‖ ^ (-(finrank ℝ E : ℝ)) • y)) x : E →ₗ[ℝ] E) =
        (2 - finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ)) * ⟪∇ u x, x⟫ := by
    rw [trace_fderiv_smul hχ hφ, hdiv, fderiv_const_mul hdu]
    simp only [smul_apply, map_smul, inner_gradient_left, smul_eq_mul]
    ring
  -- The field `∇u` is divergence free, so only the derivative of `‖y‖ ^ (2 - n)` contributes.
  have h₂ : LinearMap.trace ℝ E
      (fderiv ℝ (fun y ↦ ‖y‖ ^ (2 - (finrank ℝ E : ℝ)) • ∇ u y) x : E →ₗ[ℝ] E) =
        (2 - finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ)) * ⟪∇ u x, x⟫ := by
    rw [trace_fderiv_smul hg hgu, ← laplacian_eq_trace_fderiv_gradient, hΔ,
      TauCeti.fderiv_norm_rpow]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sub_sub_cancel_left, mul_zero,
      zero_add, real_inner_comm]
  unfold greenField
  rw [fderiv_fun_sub (hχ.fun_smul hφ) (hg.fun_smul hgu), ContinuousLinearMap.toLinearMap_sub,
    map_sub, h₁, h₂, sub_self]

/-- **Harnack's inequality on the spheres about a puncture.** Let `E` have dimension at least `2`.
There is a constant `c > 0`, depending only on `E`, such that for every centre `x₀` and radius `R`,
every function `u` harmonic and nonnegative on `ball x₀ R \ {x₀}` satisfies `c u(y) ≤ u(x)`
whenever `0 < ‖x - x₀‖ = ‖y - x₀‖` and `2 ‖x - x₀‖ ≤ R`. -/
theorem harnack_inequality_sphere_of_harmonicOnNhd_ball_sdiff_singleton (hE : 1 < finrank ℝ E) :
    ∃ c > 0, ∀ {x₀ : E} {R : ℝ} {u : E → ℝ}, HarmonicOnNhd u (ball x₀ R \ {x₀}) →
      (∀ z ∈ ball x₀ R \ {x₀}, 0 ≤ u z) →
        ∀ {x y : E}, x ≠ x₀ → ‖x - x₀‖ = ‖y - x₀‖ → 2 * ‖x - x₀‖ ≤ R → c * u y ≤ u x := by
  have hU : IsOpen (ball (0 : E) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hK : sphere (0 : E) 2⁻¹ ⊆ ball 0 1 \ {0} := fun z hz ↦
    ⟨sphere_subset_ball (by norm_num) hz, fun h ↦ by
      rw [mem_singleton_iff.1 h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz⟩
  obtain ⟨C, hC, h⟩ := (isCompact_sphere (0 : E) 2⁻¹).harnack_inequality hU
    (isConnected_ball_sdiff_singleton (Module.lt_rank_of_lt_finrank hE) 0 one_pos).isPreconnected
    hK
  refine ⟨(C + 1)⁻¹, by positivity, fun {x₀ R u} hu hu0 {x y} hx hxy hxR ↦ ?_⟩
  have hx0 : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  -- `w z = u (x₀ + l z)`, `l = 2 ‖x - x₀‖`, is harmonic and nonnegative on `ball 0 1 \ {0}`
  set l : ℝ := 2 * ‖x - x₀‖ with hl
  have hl0 : 0 < l := by positivity
  have hsub {z : E} (hz : z ∈ ball (0 : E) 1 \ {0}) : x₀ + l • z ∈ ball x₀ R \ {x₀} := by
    refine ⟨?_, fun h ↦ hz.2 ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0.le]
      exact (mul_lt_of_lt_one_right hl0 (mem_ball_zero_iff.1 hz.1)).trans_le hxR
    · exact (smul_eq_zero.1 (add_eq_left.1 (mem_singleton_iff.1 h))).resolve_left hl0.ne'
  have hw : HarmonicOnNhd (fun z ↦ u (x₀ + l • z)) (ball 0 1 \ {0}) :=
    ((harmonicOnNhd_comp_const_add_smul_iff x₀ hl0.ne').2 hu).mono fun z hz ↦ hsub hz
  have hmem {z : E} (hz : ‖z - x₀‖ = ‖x - x₀‖) : l⁻¹ • (z - x₀) ∈ sphere (0 : E) 2⁻¹ := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hz, norm_inv, Real.norm_of_nonneg hl0.le, hl]
    field_simp
  have key := h _ hw (fun z hz ↦ hu0 _ (hsub hz)) _ (hmem hxy.symm) _ (hmem rfl)
  simp only [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul, add_sub_cancel] at key
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [hu0 x ⟨mem_ball_iff_norm.2 (by linarith), hx⟩]

/-- `h` is harmonic on `ball a r \ {a}`, continuous up to `sphere a r`, and zero there. -/
private structure IsHarmonicZeroOnSphere (a : E) (r : ℝ) (h : E → ℝ) : Prop where
  harmonicOnNhd : HarmonicOnNhd h (ball a r \ {a})
  continuousOn : ContinuousOn h (closedBall a r \ {a})
  eq_zero : ∀ x ∈ sphere a r, h x = 0

variable {a : E} {r : ℝ} {g h w : E → ℝ}

private theorem IsHarmonicZeroOnSphere.sub (hw : IsHarmonicZeroOnSphere a r w)
    (hg : IsHarmonicZeroOnSphere a r g) : IsHarmonicZeroOnSphere a r (w - g) where
  harmonicOnNhd := hw.harmonicOnNhd.sub hg.harmonicOnNhd
  continuousOn := hw.continuousOn.sub hg.continuousOn
  eq_zero x hx := by simp [hw.eq_zero x hx, hg.eq_zero x hx]

private theorem IsHarmonicZeroOnSphere.const_smul (hw : IsHarmonicZeroOnSphere a r w) (t : ℝ) :
    IsHarmonicZeroOnSphere a r (t • w) where
  harmonicOnNhd := hw.harmonicOnNhd.const_smul
  continuousOn := hw.continuousOn.const_smul t
  eq_zero x hx := by simp [hw.eq_zero x hx]

/-- **The minimum principle on a punctured ball.** In dimension at least two, a function harmonic on
`ball a r \ {a}` with boundary values `0` is nonnegative if it is bounded below near `a`. -/
private theorem IsHarmonicZeroOnSphere.nonneg_of_isBoundedUnder (hh : IsHarmonicZeroOnSphere a r h)
    (hE : 2 ≤ finrank ℝ E) (hr : 0 < r) (hb : IsBoundedUnder (· ≥ ·) (𝓝[≠] a) h) :
    ∀ x ∈ ball a r \ {a}, 0 ≤ h x := by
  borelize E
  intro x hx
  have hc := hh.continuousOn
  rw [← closure_ball a hr.ne'] at hc
  refine (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier_of_isBoundedUnder
    (u := fun _ ↦ 0) hE isOpen_ball isBounded_ball continuousOn_const
    hh.harmonicOnNhd.neg.subharmonicOn hc ?_
    (fun y hy _ ↦ (hh.eq_zero y (frontier_ball a hr.ne' ▸ hy)).ge) x ⟨subset_closure hx.1, hx.2⟩
  obtain ⟨m, hm⟩ := hb
  refine ⟨-m, ?_⟩
  rw [eventually_map] at hm ⊢
  filter_upwards [hm.filter_mono (nhdsWithin_mono a (sdiff_subset_compl _ _))] with y hy
  simpa using hy

/-- **The minimum principle on an annulus.** A function harmonic on `ball a r \ {a}` with boundary
values `0` that is nonnegative on a sphere about `a` is nonnegative outside that sphere. -/
private theorem IsHarmonicZeroOnSphere.nonneg_of_nonneg_sphere (hh : IsHarmonicZeroOnSphere a r h)
    {ρ : ℝ} (hρ : 0 < ρ) (hρs : ∀ x ∈ sphere a ρ, 0 ≤ h x) :
    ∀ x ∈ ball a r, ρ ≤ dist x a → 0 ≤ h x := by
  intro x hx hxρ
  rcases hxρ.eq_or_lt with hxρ | hxρ
  · exact hρs x hxρ.symm
  borelize E
  have : Nontrivial E := ⟨x, a, dist_pos.1 (hρ.trans hxρ)⟩
  set U : Set E := ball a r ∩ (closedBall a ρ)ᶜ
  have hUo : IsOpen U := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hcl : closure U ⊆ closedBall a r ∩ {y | ρ ≤ dist y a} :=
    closure_minimal (fun y hy ↦ ⟨ball_subset_closedBall hy.1,
      le_of_not_ge fun h' ↦ hy.2 (mem_closedBall.2 h')⟩)
      (isClosed_closedBall.inter
        (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have hsub : closure U ⊆ closedBall a r \ {a} := fun y hy ↦
    ⟨(hcl hy).1, dist_pos.1 (hρ.trans_le (hcl hy).2)⟩
  refine (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier (u := fun _ ↦ 0) hUo
    (isBounded_ball.subset inter_subset_left) continuousOn_const
    (hh.harmonicOnNhd.mono fun y hy ↦ ⟨hy.1, (hsub (subset_closure hy)).2⟩)
    (hh.continuousOn.mono hsub) (fun y hy ↦ ?_) x
    (subset_closure ⟨hx, fun h' ↦ hxρ.not_ge (mem_closedBall.1 h')⟩)
  rw [hUo.frontier_eq] at hy
  obtain ⟨hyr, hyρ⟩ := hcl hy.1
  rcases (mem_closedBall.1 hyr).eq_or_lt with h' | h'
  · exact (hh.eq_zero y h').ge
  · exact hρs y (le_antisymm (not_lt.1 fun h'' ↦ hy.2 ⟨h', fun h₃ ↦ h''.not_ge h₃⟩) hyρ)

/-- The function `‖x - a‖ ^ (2 - n) - r ^ (2 - n)`, where `n` is the dimension: for `n ≥ 3` it is
harmonic and positive on `ball a r \ {a}`, zero on the sphere, and has a pole at `a`. -/
private noncomputable def radialPole (a : E) (r : ℝ) (x : E) : ℝ :=
  ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) - r ^ (2 - finrank ℝ E : ℝ)

private theorem isHarmonicZeroOnSphere_radialPole :
    IsHarmonicZeroOnSphere a r (radialPole a r) := by
  have hh : HarmonicOnNhd (radialPole a r) {a}ᶜ :=
    (harmonicOnNhd_norm_sub_rpow_two_sub_finrank a).sub (harmonicOnNhd_const _)
  exact ⟨hh.mono (sdiff_subset_compl _ _), hh.continuousOn.mono (sdiff_subset_compl _ _),
    fun x hx ↦ by rw [radialPole, ← dist_eq_norm, mem_sphere.1 hx, sub_self]⟩

omit [FiniteDimensional ℝ E] in
private theorem radialPole_pos (hE : 3 ≤ finrank ℝ E) {x : E} (hx : x ∈ ball a r \ {a}) :
    0 < radialPole a r x := by
  have hE' : (3 : ℝ) ≤ finrank ℝ E := mod_cast hE
  exact sub_pos.2 <| Real.rpow_lt_rpow_of_neg (norm_pos_iff.2 (sub_ne_zero.2 hx.2))
    (mem_ball_iff_norm.1 hx.1) (by linarith)

/-- There is `c > 0`, depending only on `E`, such that a nonnegative harmonic function `w` on
`ball a r \ {a}` with boundary values `0` either dominates `ε (‖x - a‖ ^ (2 - n) - r ^ (2 - n))`
or is at most `c⁻¹ ε (‖x - a‖ ^ (2 - n) - r ^ (2 - n))`. -/
private theorem exists_forall_mul_radialPole_le_or (hE : 3 ≤ finrank ℝ E) :
    ∃ c > 0, ∀ {a : E} {r : ℝ} {w : E → ℝ}, 0 < r → IsHarmonicZeroOnSphere a r w →
      (∀ x ∈ ball a r \ {a}, 0 ≤ w x) → ∀ ε : ℝ,
        (∀ x ∈ ball a r \ {a}, ε * radialPole a r x ≤ w x) ∨
          ∀ x ∈ ball a r \ {a}, c * w x ≤ ε * radialPole a r x := by
  obtain ⟨c, hc, hharnack⟩ :=
    harnack_inequality_sphere_of_harmonicOnNhd_ball_sdiff_singleton (E := E) (by omega)
  refine ⟨c, hc, fun {a r w} hr hw hw0 ε ↦ or_iff_not_imp_left.2 fun hε x hx ↦ ?_⟩
  -- As `w` does not dominate `ε g`, there are points `y` arbitrarily near `a` with `w y < ε g y`.
  obtain ⟨y, hya, hyx, hyr, hy⟩ : ∃ y, y ≠ a ∧ dist y a ≤ dist x a ∧ dist y a ≤ r / 2 ∧
      w y < ε * radialPole a r y := by
    by_contra! hcon
    refine hε fun z hz ↦ sub_nonneg.1 <|
      (hw.sub (isHarmonicZeroOnSphere_radialPole.const_smul ε)).nonneg_of_isBoundedUnder
        (by omega) hr ⟨0, eventually_map.2 ?_⟩ z hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds a (lt_min (dist_pos.2 hx.2) (half_pos hr)))] with y hy hy'
    have hy' := le_min_iff.1 (mem_closedBall.1 hy')
    exact sub_nonneg.2 (hcon y hy hy'.1 hy'.2)
  -- By Harnack's inequality `c w ≤ ε g` on the sphere through `y`, hence also outside it.
  refine sub_nonneg.1 <| ((isHarmonicZeroOnSphere_radialPole.const_smul ε).sub
    (hw.const_smul c)).nonneg_of_nonneg_sphere (dist_pos.2 hya) (fun z hz ↦ ?_) x hx.1 hyx
  have hzy : ‖y - a‖ = ‖z - a‖ := by rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.1 hz]
  refine sub_nonneg.2 ((hharnack hw.harmonicOnNhd hw0 hya hzy ?_).trans ?_)
  · rw [← dist_eq_norm]
    linarith
  · simpa only [Pi.smul_apply, smul_eq_mul, radialPole, hzy] using hy.le

/-- A nonnegative harmonic function on `ball a r \ {a}` with boundary values `0` on the sphere is a
nonnegative multiple of `‖x - a‖ ^ (2 - n) - r ^ (2 - n)`, where `n ≥ 3` is the dimension. -/
private theorem IsHarmonicZeroOnSphere.exists_eq_mul_radialPole (hw : IsHarmonicZeroOnSphere a r w)
    (hE : 3 ≤ finrank ℝ E) (hr : 0 < r) (hw0 : ∀ x ∈ ball a r \ {a}, 0 ≤ w x) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ ball a r \ {a}, w x = b * radialPole a r x := by
  obtain ⟨c, hc, h⟩ := exists_forall_mul_radialPole_le_or hE
  have := (isConnected_ball_sdiff_singleton (Module.lt_rank_of_lt_finrank (by omega)) a
    hr).nonempty.to_subtype
  -- `b` is the largest `t` with `t g ≤ w`.
  set b : ℝ := ⨅ x : ↥(ball a r \ {a}), w x / radialPole a r x
  have h0 (x : ↥(ball a r \ {a})) : 0 ≤ w x / radialPole a r x :=
    div_nonneg (hw0 x x.property) (radialPole_pos hE x.property).le
  have hbw : ∀ x ∈ ball a r \ {a}, b * radialPole a r x ≤ w x := fun x hx ↦
    (le_div_iff₀ (radialPole_pos hE hx)).1 (ciInf_le ⟨0, forall_mem_range.2 h0⟩ ⟨x, hx⟩)
  refine ⟨b, le_ciInf h0, fun x hx ↦ le_antisymm (sub_nonpos.1 ?_) (hbw x hx)⟩
  -- `w - b g` dominates no positive multiple of `g`, so it is below every positive multiple of `g`.
  have key (ε : ℝ) (hε : 0 < ε) : c * (w x - b * radialPole a r x) ≤ ε * radialPole a r x := by
    refine ((h hr (hw.sub (isHarmonicZeroOnSphere_radialPole.const_smul b))
      (fun y hy ↦ sub_nonneg.2 (hbw y hy)) ε).resolve_left fun hcon ↦ ?_) x hx
    have hle : b + ε ≤ b := le_ciInf fun y ↦ (le_div_iff₀ (radialPole_pos hE y.property)).2 <| by
      rw [add_mul]
      exact add_le_of_le_sub_left (hcon y y.property)
    linarith
  refine nonpos_of_mul_nonpos_right (le_of_forall_pos_le_add fun δ hδ ↦ ?_) hc
  simpa [div_mul_cancel₀ _ (radialPole_pos hE hx).ne'] using
    key _ (div_pos hδ (radialPole_pos hE hx))

/-- **Bôcher's theorem.** Let `E` have dimension `n ≥ 3`, let `s` be a neighbourhood of `a`, and let
`u` be harmonic on `s \ {a}` and bounded below near `a`; for instance, `u` may be positive near `a`.
Then `u x = v x + b ‖x - a‖ ^ (2 - n)` on `s \ {a}` for a function `v` harmonic on `s` and a real
number `b ≥ 0`. -/
theorem bocher (hE : 3 ≤ finrank ℝ E) {s : Set E} (hs : s ∈ 𝓝 a) {u : E → ℝ}
    (hu : HarmonicOnNhd u (s \ {a})) (hb : IsBoundedUnder (· ≥ ·) (𝓝[≠] a) u) :
    ∃ (v : E → ℝ) (b : ℝ), HarmonicOnNhd v s ∧ 0 ≤ b ∧
      ∀ x ∈ s \ {a}, u x = v x + b * ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) := by
  classical
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  have huc : ContinuousOn u (closedBall a r \ {a}) :=
    hu.continuousOn.mono (sdiff_subset_sdiff_left hrs)
  obtain ⟨P, hP, hPc, hPs⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (huc.mono fun x hx ↦ ⟨sphere_subset_closedBall hx, ne_of_mem_sphere hx hr.ne'⟩)
  have hPa : Tendsto P (𝓝[≠] a) (𝓝 (P a)) :=
    (hP a (mem_ball_self hr)).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hw : IsHarmonicZeroOnSphere a r (u - P) :=
    ⟨(hu.mono (sdiff_subset_sdiff_left (ball_subset_closedBall.trans hrs))).sub
      (hP.mono sdiff_subset), huc.sub (hPc.mono sdiff_subset),
      fun x hx ↦ sub_eq_zero.2 (hPs hx).symm⟩
  obtain ⟨b, hb0, hb⟩ := hw.exists_eq_mul_radialPole hE hr <|
    hw.nonneg_of_isBoundedUnder (by omega) hr <| by
      simpa only [sub_eq_add_neg, Pi.add_def, Pi.neg_apply] using
        isBoundedUnder_ge_add hb hPa.neg.isBoundedUnder_ge
  -- `u - b ‖x - a‖ ^ (2 - n)` agrees with `P - b r ^ (2 - n)` near `a`, so it extends across `a`.
  refine ⟨_, b, harmonicOnNhd_update_of_tendsto (by omega) hs
    (hu.sub (((harmonicOnNhd_norm_sub_rpow_two_sub_finrank a).mono
      (sdiff_subset_compl s {a})).const_smul (c := b)))
    ((hPa.sub_const (b * r ^ (2 - finrank ℝ E : ℝ))).congr' ?_), hb0, fun x hx ↦ ?_⟩
  · filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds a hr) {a}] with x hx
    have := hb x hx
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, radialPole] at this ⊢
    linarith
  · rw [Function.update_of_ne hx.2]
    simp

omit [FiniteDimensional ℝ E] in
/-- **Uniqueness in Bôcher's theorem.** In dimension `n ≥ 3`, a function has at most one
representation `v x + b ‖x - a‖ ^ (2 - n)` near `a`, `x ≠ a`, with `v` continuous at `a`: the
coefficient `b` is determined, and so is `v` near `a`. -/
theorem eq_and_eventuallyEq_of_add_mul_norm_rpow_eq (hE : 3 ≤ finrank ℝ E) {v w : E → ℝ} {b c : ℝ}
    (hv : ContinuousAt v a) (hw : ContinuousAt w a)
    (h : ∀ᶠ x in 𝓝[≠] a, v x + b * ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) =
      w x + c * ‖x - a‖ ^ (2 - finrank ℝ E : ℝ)) : b = c ∧ v =ᶠ[𝓝 a] w := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : (𝓝[≠] a).NeBot := Module.punctured_nhds_neBot ℝ E a
  have hE' : (3 : ℝ) ≤ finrank ℝ E := mod_cast hE
  have hv' := hv.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have hw' := hw.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  -- `b - c = (w x - v x) ‖x - a‖ ^ (n - 2)` tends to `0`.
  have hpow : Tendsto (fun x ↦ ‖x - a‖ ^ (finrank ℝ E - 2 : ℝ)) (𝓝[≠] a) (𝓝 0) := by
    have := ((tendsto_norm_sub_self a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))).rpow_const
      (p := (finrank ℝ E - 2 : ℝ)) (.inr (by linarith))
    rwa [Real.zero_rpow (by linarith)] at this
  have hlim : Tendsto (fun _ ↦ b - c) (𝓝[≠] a) (𝓝 0) := by
    have := (hw'.sub hv').mul hpow
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with x hx hxa
    have hpos : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
    have hone : ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) * ‖x - a‖ ^ (finrank ℝ E - 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hpos, sub_add_sub_cancel', sub_self, Real.rpow_zero]
    linear_combination (b - c) * hone - ‖x - a‖ ^ (finrank ℝ E - 2 : ℝ) * hx
  have hbc : b = c := sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hlim)
  subst hbc
  have hvw : v =ᶠ[𝓝[≠] a] w := h.mono fun x hx ↦ add_right_cancel hx
  refine ⟨rfl, ?_⟩
  have hva : v a = w a := tendsto_nhds_unique (hv'.congr' hvw) hw'
  filter_upwards [eventually_nhdsWithin_iff.1 hvw] with x hx
  rcases eq_or_ne x a with rfl | hxa
  exacts [hva, hx hxa]

/-- **Nonnegative harmonic functions on the punctured space.** In dimension `n ≥ 3`, a nonnegative
harmonic function on the complement of a point `a` is `α + β ‖x - a‖ ^ (2 - n)` with `α, β ≥ 0`. -/
theorem exists_eq_add_mul_norm_rpow_of_harmonicOnNhd_compl_singleton (hE : 3 ≤ finrank ℝ E)
    {u : E → ℝ} (hu : HarmonicOnNhd u {a}ᶜ) (hu0 : ∀ x, x ≠ a → 0 ≤ u x) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      ∀ x, x ≠ a → u x = α + β * ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hE' : (3 : ℝ) ≤ finrank ℝ E := mod_cast hE
  obtain ⟨v, β, hv, hβ, h⟩ := bocher hE univ_mem (compl_eq_univ_sdiff ({a} : Set E) ▸ hu)
    ⟨0, eventually_map.2 (eventually_mem_nhdsWithin.mono hu0)⟩
  simp only [← compl_eq_univ_sdiff, mem_compl_singleton_iff] at h
  -- `v` is bounded below: near `a` by continuity, and elsewhere since `v ≥ -β ‖x - a‖ ^ (2 - n)`.
  obtain ⟨m, hm⟩ := (isCompact_closedBall a 1).bddBelow_image
    (hv.continuousOn.mono (subset_univ _))
  obtain ⟨α, hα⟩ := hv.exists_const_forall_eq_of_bddBelow ⟨min m (-β), forall_mem_range.2 fun x ↦ by
    rcases le_or_gt ‖x - a‖ 1 with hx | hx
    · exact (min_le_left _ _).trans (hm (mem_image_of_mem v (mem_closedBall_iff_norm.2 hx)))
    · have hxa : x ≠ a := sub_ne_zero.1 (norm_pos_iff.1 (one_pos.trans hx))
      have := mul_le_of_le_one_right hβ
        (Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith : (2 - finrank ℝ E : ℝ) ≤ 0))
      linarith [min_le_right m (-β), hu0 x hxa, h x hxa]⟩
  refine ⟨α, β, ?_, hβ, fun x hx ↦ by rw [h x hx, hα]⟩
  -- Let `x → ∞` in `0 ≤ u x = α + β ‖x - a‖ ^ (2 - n)`.
  have ht : Tendsto (fun x : E ↦ α + β * ‖x - a‖ ^ (2 - finrank ℝ E : ℝ)) (Bornology.cobounded E)
      (𝓝 α) := by
    simpa using (((tendsto_norm_rpow_cobounded (by linarith : (2 - finrank ℝ E : ℝ) < 0)).comp
      (tendsto_sub_const_cobounded a)).const_mul β).const_add α
  refine ge_of_tendsto ht ?_
  filter_upwards [Bornology.eventually_ne_cobounded a] with x hx
  rw [← hα x, ← h x hx]
  exact hu0 x hx

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The flux `s ^ (n - 1) ∫_{θ ∈ S} ⟪V (s θ), θ⟫ dμ.toSphere` of the field `V` through the sphere
of radius `s` about the origin, where `n` is the dimension of `E` and `S` is the unit sphere. -/
private noncomputable def sphereFlux (μ : Measure E) (V : E → E) (s : ℝ) : ℝ :=
  s ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (s • (θ : E)), θ⟫ ∂μ.toSphere

/-- `TauCeti.flux_sphere_eq_of_trace_fderiv_eq_zero` at the origin, in terms of `sphereFlux`. -/
private theorem sphereFlux_eq_of_trace_fderiv_eq_zero {R : ℝ} {V : E → E}
    (hV : ∀ x ∈ ball (0 : E) R \ {0}, ContDiffAt ℝ 1 V x)
    (hdiv : ∀ x ∈ ball (0 : E) R \ {0}, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) = 0)
    {s t : ℝ} (hs : s ∈ Ioo 0 R) (ht : t ∈ Ioo 0 R) : sphereFlux μ V s = sphereFlux μ V t := by
  simpa only [sphereFlux, zero_add] using
    flux_sphere_eq_of_trace_fderiv_eq_zero (μ := μ) 0 hV hdiv hs ht

/-- The flux of the Green field of `u` through the sphere of radius `s > 0` is `(2 - n)` times the
spherical integral of `u` minus `s ^ (2 - n)` times the flux of `∇u`. -/
private theorem sphereFlux_greenField [Nontrivial E] {u : E → ℝ} {s : ℝ} (hs : 0 < s)
    (hu : ∀ θ : sphere (0 : E) 1, ContinuousAt u (s • (θ : E)))
    (hgu : ∀ θ : sphere (0 : E) 1, ContinuousAt (∇ u) (s • (θ : E))) :
    sphereFlux μ (greenField u) s =
      (2 - finrank ℝ E : ℝ) * ∫ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere -
        s ^ (2 - (finrank ℝ E : ℝ)) * sphereFlux μ (∇ u) s := by
  have hf : Continuous fun θ : sphere (0 : E) 1 ↦ s • (θ : E) :=
    continuous_const.smul continuous_subtypeVal
  have i₁ : Integrable (fun θ : sphere (0 : E) 1 ↦ u (s • (θ : E))) μ.toSphere :=
    (continuous_iff_continuousAt.2 fun θ ↦ (hu θ).comp (f := fun θ : sphere (0 : E) 1 ↦ s • (θ : E))
      hf.continuousAt).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₂ : Integrable (fun θ : sphere (0 : E) 1 ↦ ⟪∇ u (s • (θ : E)), θ⟫) μ.toSphere :=
    (continuous_iff_continuousAt.2 fun θ ↦ ((hgu θ).comp
      (f := fun θ : sphere (0 : E) 1 ↦ s • (θ : E)) hf.continuousAt).inner
        continuous_subtypeVal.continuousAt).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs1 : s ^ (finrank ℝ E - 1) * s ^ (-(finrank ℝ E : ℝ)) * s = 1 := by
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel Module.finrank_pos, Real.rpow_neg hs.le,
      Real.rpow_natCast, mul_inv_cancel₀ (pow_pos hs _).ne']
  simp only [sphereFlux, greenField, norm_smul_of_mem_sphere hs.le, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
  rw [integral_sub ((i₁.const_mul _).mul_const _) (i₂.const_mul _), integral_mul_const,
    integral_const_mul, integral_const_mul]
  linear_combination (2 - finrank ℝ E : ℝ) *
    (∫ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere) * hs1

/-- The case `x₀ = 0` of `exists_integral_toSphere_eq_add_mul_rpow`. -/
private theorem exists_integral_toSphere_eq_add_mul_rpow_zero (hn : finrank ℝ E ≠ 2)
    {u : E → ℝ} {R : ℝ} (hu : HarmonicOnNhd u (ball (0 : E) R \ {0})) :
    ∃ α β : ℝ, ∀ s ∈ Ioo 0 R,
      ∫ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere =
        α + β * s ^ (2 - (finrank ℝ E : ℝ)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, 0, fun s _ ↦ by simp [integral_of_isEmpty]⟩
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, 0, fun s hs ↦ absurd (hs.1.trans hs.2) hR.not_gt⟩
  have h2 : (2 - finrank ℝ E : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn.symm)
  have hmem {s : ℝ} (hs : s ∈ Ioo 0 R) (θ : sphere (0 : E) 1) : s • (θ : E) ∈ ball 0 R \ {0} := by
    refine ⟨mem_ball_zero_iff.2 ?_, fun h ↦ ?_⟩
    · rw [norm_smul_of_mem_sphere hs.1.le]; exact hs.2
    · have := norm_smul_of_mem_sphere hs.1.le θ
      rw [mem_singleton_iff.1 h, norm_zero] at this
      exact hs.1.ne this
  have hR2 : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have hgrad (x : E) (hx : x ∈ ball (0 : E) R \ {0}) : ContDiffAt ℝ 1 (∇ u) x :=
    (hu x hx).1.gradient_right (m := 1) le_rfl
  -- the fluxes of `∇u` and of the Green field are constant
  refine ⟨sphereFlux μ (greenField u) (R / 2) / (2 - finrank ℝ E : ℝ),
    sphereFlux μ (∇ u) (R / 2) / (2 - finrank ℝ E : ℝ), fun s hs ↦ ?_⟩
  have e₁ : sphereFlux μ (∇ u) s = sphereFlux μ (∇ u) (R / 2) :=
    sphereFlux_eq_of_trace_fderiv_eq_zero hgrad (fun x hx ↦ by
      rw [← laplacian_eq_trace_fderiv_gradient]; exact (hu x hx).2.self_of_nhds) hs hR2
  have e₂ : sphereFlux μ (greenField u) s = sphereFlux μ (greenField u) (R / 2) :=
    sphereFlux_eq_of_trace_fderiv_eq_zero (fun x hx ↦ contDiffAt_greenField hx.2 (hu x hx).1)
      (fun x hx ↦ trace_fderiv_greenField_eq_zero hx.2 (hu x hx).1 (hu x hx).2.self_of_nhds) hs hR2
  have h := sphereFlux_greenField (μ := μ) hs.1
    (fun θ ↦ (hu _ (hmem hs θ)).1.continuousAt) fun θ ↦ (hgrad _ (hmem hs θ)).continuousAt
  rw [e₁, e₂] at h
  field_simp
  linear_combination -h

/-- **Spherical integrals on a punctured ball.** Let `E` have dimension `n ≠ 2`. If `u` is harmonic
on `ball x₀ R \ {x₀}`, there are reals `α`, `β` with
`∫_{θ ∈ S} u (x₀ + s θ) dμ.toSphere = α + β s ^ (2 - n)` for every `0 < s < R`, where `S` is the
unit sphere with the surface measure `μ.toSphere`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow
    (hn : finrank ℝ E ≠ 2) {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R \ {x₀})) :
    ∃ α β : ℝ, ∀ s ∈ Ioo 0 R,
      ∫ θ : sphere (0 : E) 1, u (x₀ + s • (θ : E)) ∂μ.toSphere =
        α + β * s ^ (2 - (finrank ℝ E : ℝ)) := by
  have hpre : (· + x₀) ⁻¹' (ball x₀ R \ {x₀}) = ball (0 : E) R \ {0} := by
    ext y
    simp
  have h := exists_integral_toSphere_eq_add_mul_rpow_zero (μ := μ) hn
    (hpre ▸ (harmonicOnNhd_comp_add_right_iff x₀).2 hu)
  simpa only [add_comm x₀] using h

end TauCeti
