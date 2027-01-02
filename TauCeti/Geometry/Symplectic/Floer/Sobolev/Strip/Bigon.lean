/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.IndexOne
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.MovingBoundary
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds

/-!
# Regularity of holomorphic bigons

Let `u` be a holomorphic function on a strip `-ε < Im z < 1 + ε` whose derivative satisfies
`c m ≤ |u'| ≤ C m` with `m(z) = exp (min (θ₁ Re z) (-θ₂ Re z))` and `θ₁, θ₂ ∈ (0, π)`. On the
closed strip `0 ≤ Im z ≤ 1` it has limits at both ends, and runs between the curves `s ↦ u(s)` and
`s ↦ u(s + i)`. These are the asymptotics of a conformal parametrization of a bigon whose sides
meet at the angles `θ₁` at `-∞` and `θ₂` at `∞`. For a bigon in `ℂ` with analytic corners
(`TauCeti.HasAnalyticCornerAt`) they are derived in
`TauCeti.Analysis.Complex.Conformal.Strip.CornerAsymptotics`, and regularity follows in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Embedded.Bigon`. The linearization of the
Cauchy–Riemann equation at `u`, with the boundary lines constrained to these curves, is
`ξ ↦ ∂s ξ + i ∂t ξ` on sections with `ξ (s, 0) ∈ ℝ u'(s)` and `ξ (s, 1) ∈ ℝ u'(s + i)`.

This file proves that it is onto from `W^{1,2}` to `L²`, so that `u` is regular, and that its kernel
is the line spanned by `u'`, the tangent of the translations of the strip. No perturbation of the
standard complex structure is needed.

The derivative `u'` is a holomorphic corner frame of `ℂ` with one member, whose rates are `θ₁` at
`-∞` and `-θ₂` at `∞`. It is therefore an index-one frame, and the results are those of
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.IndexOne`.

For `θ ∈ (0, π)` the function `u(z) = tanh (θ z / 2)` parametrizes the lens with corners `-1` and
`1`, bounded by the segment between them and by the circular arc through `i tan (θ / 2)`, which
meets the segment at the angle `θ`. It satisfies the hypotheses with `θ₁ = θ₂ = θ`.

## Main results

In the namespace `TauCeti.StripSobolev`:

* `isHolomorphicCornerFrame_deriv`: the derivative of a holomorphic bigon is a corner frame.
* `hasIndexOneFrame_deriv`: it is an index-one frame.
* `surjective_movingCauchyRiemann_deriv`: the linearization at a holomorphic bigon is onto.
* `finrank_ker_movingCauchyRiemann_deriv`: its kernel has dimension one.
* `exists_ker_movingCauchyRiemann_deriv_eq_span`: its kernel is spanned by `u'`.
* `exists_bounds_deriv_tanh`, `surjective_movingCauchyRiemann_tanh`,
  `finrank_ker_movingCauchyRiemann_tanh`: the lens.

## References

* V. de Silva, J. Robbin and D. Salamon, *Combinatorial Floer homology*, Mem. Amer. Math. Soc.
  **230** (2014), no. 1080 (smooth lunes and the Fredholm operator of a strip in a surface).
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3 (embedded bigons).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

section Holomorphic

variable {u : ℂ → ℂ} {ε θ₁ θ₂ c C : ℝ} (hε : 0 < ε) (hθ₁ : θ₁ ∈ Ioo 0 π) (hθ₂ : θ₂ ∈ Ioo 0 π)
  (hu : DifferentiableOn ℂ u (Complex.im ⁻¹' Ioo (-ε) (1 + ε))) (hc : 0 < c)
  (hlow : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
    c * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) ≤ ‖deriv u z‖)
  (hup : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
    ‖deriv u z‖ ≤ C * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))))

include hε hu hc hlow hup in
/-- **The frame of a holomorphic bigon.** Let `ε > 0` and `-θ₂ ≤ θ₁`, as for positive angles. The
derivative of a holomorphic function `u` on the strip `-ε < Im z < 1 + ε`, with `|u'|` comparable
there to `exp (min (θ₁ Re z) (-θ₂ Re z))`, is a holomorphic corner frame of `ℂ` with one member,
whose rates are `θ₁` at `-∞` and `-θ₂` at `∞`. -/
theorem isHolomorphicCornerFrame_deriv (hθ : -θ₂ ≤ θ₁) :
    IsHolomorphicCornerFrame (fun _ : Fin 1 ↦ deriv u) (fun _ ↦ θ₁) (fun _ ↦ -θ₂) ε := by
  have hexp (s : ℝ) : cornerExponent θ₁ (-θ₂) s = min (θ₁ * s) (-(θ₂ * s)) := by
    rw [cornerExponent_eq_min hθ, neg_mul]
  refine ⟨hε, fun _ ↦ hu.deriv (isOpen_Ioo.preimage Complex.continuous_im), by simp, c, hc, C,
    fun z hz ↦ ⟨fun x i ↦ ?_, fun _ ↦ hexp z.re ▸ hup z hz⟩⟩
  rw [Fintype.sum_unique, Subsingleton.elim i default, norm_smul, mul_comm, hexp]
  exact mul_le_mul_of_nonneg_left (hlow z hz) (norm_nonneg _)

include hε hθ₁ hθ₂ hu hc hlow hup

/-- **The index-one frame of a holomorphic bigon.** Let `u` be holomorphic on the strip
`-ε < Im z < 1 + ε`, with `|u'|` comparable there to `exp (min (θ₁ Re z) (-θ₂ Re z))`, where
`θ₁, θ₂ ∈ (0, π)`, as for a bigon with corners of these angles. Then `u'` is an index-one frame of
`u` for the boundary conditions tangent to the curves `s ↦ u(s)` and `s ↦ u(s + i)`. -/
theorem hasIndexOneFrame_deriv :
    HasIndexOneFrame u (fun s ↦ ℝ ∙ deriv u s) fun s ↦ ℝ ∙ deriv u (s + Complex.I) :=
  ⟨1, ε, fun _ ↦ deriv u, fun _ ↦ θ₁, fun _ ↦ -θ₂, 0,
    isHolomorphicCornerFrame_deriv hε hu hc hlow hup (by linarith [hθ₁.1, hθ₂.1]), hu,
    fun _ _ ↦ rfl, fun _ ↦ hθ₁, ⟨neg_lt_neg hθ₂.2, neg_lt_zero.2 hθ₂.1⟩,
    fun i hi ↦ absurd (Subsingleton.elim i 0) hi, fun _ ↦ by rw [range_const],
    fun _ ↦ by rw [range_const]⟩

/-- **Holomorphic bigons are regular.** Let `u` be holomorphic on the strip `-ε < Im z < 1 + ε`,
with `|u'|` comparable there to `exp (min (θ₁ Re z) (-θ₂ Re z))`, where `θ₁, θ₂ ∈ (0, π)`, as
for a bigon with corners of these angles. Then the linearization `∂s + i ∂t` at `u`, on `W^{1,2}`
sections of `0 ≤ Im z ≤ 1` with boundary values tangent to the curves `s ↦ u(s)` and
`s ↦ u(s + i)`, is onto `L²`. -/
theorem surjective_movingCauchyRiemann_deriv :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ)
      (fun s ↦ ℝ ∙ deriv u s) fun s ↦ ℝ ∙ deriv u (s + Complex.I)) :=
  (hasIndexOneFrame_deriv hε hθ₁ hθ₂ hu hc hlow hup).surjective_movingCauchyRiemann

/-- **The linearization at a holomorphic bigon has a one-dimensional kernel**, under the hypotheses
of `TauCeti.StripSobolev.surjective_movingCauchyRiemann_deriv`. -/
theorem finrank_ker_movingCauchyRiemann_deriv :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ)
      (fun s ↦ ℝ ∙ deriv u s)
      fun s ↦ ℝ ∙ deriv u (s + Complex.I)).ker = 1 :=
  (hasIndexOneFrame_deriv hε hθ₁ hθ₂ hu hc hlow hup).finrank_ker_movingCauchyRiemann

/-- **The kernel of the linearization at a holomorphic bigon is spanned by `u'`**, the tangent of
the translations of the strip, under the hypotheses of
`TauCeti.StripSobolev.surjective_movingCauchyRiemann_deriv`. -/
theorem exists_ker_movingCauchyRiemann_deriv_eq_span :
    ∃ x : jetClosure 2 (movingTestSection (fun s : ℝ ↦ ℝ ∙ deriv u s)
        fun s : ℝ ↦ ℝ ∙ deriv u (s + Complex.I)),
      (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ) _ _).ker = ℝ ∙ x ∧
      (fun z ↦ ((x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).1) =ᵐ[stripMeasure]
        fun z ↦ deriv u (z.1 + z.2 * Complex.I) :=
  (hasIndexOneFrame_deriv hε hθ₁ hθ₂ hu hc hlow hup).exists_ker_movingCauchyRiemann_eq_span

end Holomorphic

/-! ### The lens -/

section Lens

variable {θ : ℝ}

/-- For equal angles, the corner weight is `exp (-θ |s|)`. -/
private theorem min_mul_neg_mul (hθ : 0 < θ) (s : ℝ) : min (θ * s) (-(θ * s)) = -(θ * |s|) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, min_eq_right (by nlinarith)]
  · rw [abs_of_nonpos hs, min_eq_left (by nlinarith)]
    ring

/-- **The lens is a holomorphic bigon.** For `θ ∈ (0, π)` the function `z ↦ tanh (θ z / 2)`, which
parametrizes a lens with two corners of angle `θ`, satisfies the hypotheses of
`TauCeti.StripSobolev.surjective_movingCauchyRiemann_deriv` with `θ₁ = θ₂ = θ`. -/
theorem exists_bounds_deriv_tanh (hθ : θ ∈ Ioo 0 π) :
    ∃ ε > 0, ∃ c > 0, ∃ C : ℝ,
      DifferentiableOn ℂ (fun z ↦ Complex.tanh (θ / 2 * z)) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
      ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
        c * rexp (min (θ * z.re) (-(θ * z.re))) ≤
            ‖deriv (fun z ↦ Complex.tanh (θ / 2 * z)) z‖ ∧
          ‖deriv (fun z ↦ Complex.tanh (θ / 2 * z)) z‖ ≤
            C * rexp (min (θ * z.re) (-(θ * z.re))) := by
  obtain ⟨hθ₀, hθπ⟩ := hθ
  -- On the wider strip the imaginary part of `θ z / 2` stays in `[-y, y]` with `y < π / 2`.
  set y := (π + θ) / 4
  have hy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by simp only [y]; linarith, by simp only [y]; linarith⟩
  set ε := (π - θ) / (2 * θ)
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hθε : θ / 2 * (1 + ε) = y := by
    simp only [ε, y]
    field_simp
    ring
  have hre (z : ℂ) : (θ / 2 * z : ℂ).re = θ / 2 * z.re := by simp
  have him (z : ℂ) : (θ / 2 * z : ℂ).im = θ / 2 * z.im := by simp
  have hexp (z : ℂ) : rexp (min (θ * z.re) (-(θ * z.re))) = (rexp |(θ / 2 * z : ℂ).re| ^ 2)⁻¹ := by
    rw [min_mul_neg_mul hθ₀, ← exp_natCast_mul, ← exp_neg, hre, abs_mul,
      abs_of_pos (half_pos hθ₀)]
    congr 1
    push_cast
    ring
  have hcosh (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
      cos y / 2 * rexp |(θ / 2 * z : ℂ).re| ≤ ‖Complex.cosh (θ / 2 * z)‖ := by
    refine Complex.cos_div_two_mul_exp_abs_re_le_norm_cosh (by simp only [y]; linarith) ?_
    rw [him, ← hθε, abs_mul, abs_of_pos (half_pos hθ₀)]
    gcongr
    exact abs_le.2 ⟨by linarith [hz.1], hz.2.le⟩
  have hderiv (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
      HasDerivAt (fun z ↦ Complex.tanh (θ / 2 * z)) (θ / 2 / Complex.cosh (θ / 2 * z) ^ 2) z := by
    have hne : Complex.cosh (θ / 2 * z) ≠ 0 :=
      norm_pos_iff.1 ((mul_pos (half_pos hy) (exp_pos _)).trans_le (hcosh z hz))
    have h := (Complex.hasDerivAt_tanh _ hne).comp z ((hasDerivAt_id z).const_mul (θ / 2 : ℂ))
    refine h.congr_deriv ?_
    ring
  refine ⟨ε, hε, θ / 2, half_pos hθ₀, θ / 2 / (cos y / 2) ^ 2,
    fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
  have hn : ‖(θ / 2 : ℂ)‖ = θ / 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_real,
      norm_of_nonneg (half_pos hθ₀).le]
  rw [(hderiv z hz).deriv, norm_div, norm_pow, hn, hexp]
  have hpos : 0 < cos y / 2 * rexp |(θ / 2 * z : ℂ).re| := by positivity
  constructor
  · rw [← div_eq_mul_inv]
    gcongr
    · exact pow_pos (hpos.trans_le (hcosh z hz)) 2
    · exact Complex.norm_cosh_le_exp_abs_re _
  · calc θ / 2 / ‖Complex.cosh (θ / 2 * z)‖ ^ 2 ≤
          θ / 2 / (cos y / 2 * rexp |(θ / 2 * z : ℂ).re|) ^ 2 := by
          gcongr
          exact hcosh z hz
      _ = θ / 2 / (cos y / 2) ^ 2 * (rexp |(θ / 2 * z : ℂ).re| ^ 2)⁻¹ := by ring

/-- **The lens is regular**: the linearization of the Cauchy–Riemann equation at the strip
`z ↦ tanh (θ z / 2)`, for `θ ∈ (0, π)`, is onto. -/
theorem surjective_movingCauchyRiemann_tanh (hθ : θ ∈ Ioo 0 π) :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ)
      (fun s ↦ ℝ ∙ deriv (fun z ↦ Complex.tanh (θ / 2 * z)) s)
      fun s ↦ ℝ ∙ deriv (fun z ↦ Complex.tanh (θ / 2 * z)) (s + Complex.I)) := by
  obtain ⟨ε, hε, c, hc, C, hu, hb⟩ := exists_bounds_deriv_tanh hθ
  exact surjective_movingCauchyRiemann_deriv hε hθ hθ hu hc (fun z hz ↦ (hb z hz).1)
    fun z hz ↦ (hb z hz).2

/-- The linearization of the Cauchy–Riemann equation at the lens `z ↦ tanh (θ z / 2)`, for
`θ ∈ (0, π)`, has a one-dimensional kernel. -/
theorem finrank_ker_movingCauchyRiemann_tanh (hθ : θ ∈ Ioo 0 π) :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ)
      (fun s ↦ ℝ ∙ deriv (fun z ↦ Complex.tanh (θ / 2 * z)) s)
      fun s ↦ ℝ ∙ deriv (fun z ↦ Complex.tanh (θ / 2 * z)) (s + Complex.I)).ker = 1 := by
  obtain ⟨ε, hε, c, hc, C, hu, hb⟩ := exists_bounds_deriv_tanh hθ
  exact finrank_ker_movingCauchyRiemann_deriv hε hθ hθ hu hc (fun z hz ↦ (hb z hz).1)
    fun z hz ↦ (hb z hz).2

end Lens

end TauCeti.StripSobolev
