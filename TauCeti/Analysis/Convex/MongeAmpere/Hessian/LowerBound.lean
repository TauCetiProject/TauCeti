/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Decomposition
import TauCeti.Analysis.Convex.MongeAmpere.Hessian.Section
import TauCeti.Analysis.Convex.MongeAmpere.Vitali
import TauCeti.Analysis.InnerProductSpace.Positive.Determinant
import TauCeti.Analysis.InnerProductSpace.Positive.Trace
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lower bounds for the Hessian of a Monge–Ampère solution

Let `u` be convex and differentiable on an open set `Ω`, with `λ μ ≤ MA_u` there. By Alexandrov's
theorem the gradient of `u` is differentiable at almost every point; its derivative `D(∇ u)` is a
positive operator that gives the second-order expansion of `u`, and the density `det D(∇ u)` of the
Monge–Ampère measure is at least `λ`.

If moreover `MA_u ≤ Λ μ`, this bounds `D(∇ u)` itself from below. Let `T` be an affine equivalence
that maps the section `S(x, 2h)` onto a set lying between two fixed balls. In the coordinates `T`
the Hessian of `u / h` has bounded integral over `S(x, h)`, by
`MeasureTheory.Measure.exists_forall_setLIntegral_ofReal_fderiv_fderiv_le_and_totalVariationOn_le`,
while its determinant is bounded below by a constant, by the equation and the volume estimate for
sections. A positive operator with bounded trace and determinant bounded below is uniformly
elliptic. So in these coordinates the Hessian of `u / h` is comparable with the identity outside a
set of small measure, and in the original coordinates its norm is at least a multiple of
`‖T.linear‖²` there.

This is the nondegeneracy that makes the Hessian satisfy a reverse Hölder inequality on sections:
the quantity `h ‖T.linear‖²`, which bounds the average of `‖D²u‖` over a section from above, also
bounds `‖D²u‖` from below on a fixed proportion of each smaller section.

## Main statements

* `TauCeti.ae_isPositive_fderiv_gradient_and_le_det`: positivity, the lower bound `λ ≤ det D(∇ u)`
  and the second-order expansion at almost every point;
* `Measure.exists_forall_measure_convexSection_le_two_mul_measure_inter_le_norm_fderiv_gradient`:
  the lower bound for the Hessian on at least half of the section `S(x, 2h / K)`;
* `Measure.exists_forall_setLIntegral_enorm_fderiv_gradient_le_and_totalVariationOn_le`:
  the integral of the Hessian and the variation of the gradient on `S(x, h)` are controlled by the
  part of the smaller section `S(x, 2h / K)` where the Hessian is large.

## References

* G. De Philippis, A. Figalli and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. 357 (2013), 11–22.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, §2.
-/

public section

namespace MeasureTheory.Measure

open TauCeti Set Module Metric InnerProductSpace TopologicalSpace Filter Asymptotics
open scoped ENNReal NNReal Topology Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

variable {μ} in
/-- **The pointwise Hessian of a Monge–Ampère subsolution.** Let `u` be convex on the open set `Ω`,
with `λ μ ≤ MA_u` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, and let `u` be
differentiable on the open set `U ⊆ Ω`. At almost every point `x` of `U` the gradient of `u` is
differentiable, its derivative `A = D(∇ u)(x)` is a positive operator with `λ ≤ det A`, and
`u y = u x + ⟪∇ u x, y - x⟫ + ⟪A (y - x), y - x⟫ / 2 + o(‖y - x‖ ^ 2)`. -/
theorem _root_.TauCeti.ae_isPositive_fderiv_gradient_and_le_det {Ω U : Set E}
    [DecidablePred (· ∈ Ω)] {u : E → ℝ} {lam : ℝ≥0} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hd : DifferentiableOn ℝ u U) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)) :
    ∀ᵐ x ∂μ, x ∈ U → (fderiv ℝ (∇ u) x).IsPositive ∧ lam ≤ (fderiv ℝ (∇ u) x).det ∧
      DifferentiableAt ℝ (∇ u) x ∧
      (fun y => u y - u x - ⟪∇ u x, y - x⟫_ℝ - ⟪fderiv ℝ (∇ u) x (y - x), y - x⟫_ℝ / 2)
        =o[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
  set f : E → EReal := fun y => if y ∈ Ω then (u y : EReal) else ⊤
  have hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hu
  have hbot (x) : f x ≠ ⊥ := ite_ne_bot x
  filter_upwards [ae_existsUnique_isPositive_isLittleO_subdifferentialNhds (μ := μ) hf hbot]
    with x hx hxU
  have hfu (y) (hy : y ∈ Ω) : (f y).toReal = u y := by simp [f, hy]
  have heq (y) (hy : y ∈ U) : (fun y => (f y).toReal) =ᶠ[𝓝 y] u :=
    eventually_of_mem (hΩ.mem_nhds (hUΩ hy)) hfu
  obtain ⟨A, ⟨hA, hexp⟩, -⟩ := hx (by simp [f, hUΩ hxU])
  have hne := eventually_nonempty_subdifferential hf hbot (x := x)
    (eventually_of_mem (hΩ.mem_nhds (hUΩ hxU)) fun y hy => by simp [f, hy])
  -- The derivative of the subdifferential is the classical derivative of the gradient.
  have hgrad : HasFDerivAt (∇ u) A x := by
    have h := hasFDerivWithinAt_gradient_toReal_of_isLittleO_subdifferentialNhds (t := U)
      (fun y hy => gradient_toReal_mem_subdifferential hf hbot (by simp [f, hUΩ hy])
        ((heq y hy).differentiableAt_iff.2 (hd.differentiableAt (hU.mem_nhds hy)))) hexp
    exact (h.hasFDerivAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hxU) fun y hy => (heq y hy).gradient_eq.symm)
  rw [hgrad.fderiv]
  refine ⟨hA, ?_, hgrad.differentiableAt, ?_⟩
  · -- The determinant is the density of the Monge–Ampère measure.
    have hlim := tendsto_mongeAmpereMeasure_closedBall_div μ hf hbot
      (mem_interior_iff_mem_nhds.2 (eventually_of_mem (hΩ.mem_nhds (hUΩ hxU))
        fun y hy => by simp [f, hy])) hexp
    have hle : (lam : ℝ≥0∞) ≤ ENNReal.ofReal A.det := by
      refine ge_of_tendsto hlim ?_
      obtain ⟨ρ, hρ, hρΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds (hUΩ hxU))
      filter_upwards [Ioc_mem_nhdsGT hρ] with r hr
      rw [ENNReal.le_div_iff_mul_le (.inl (measure_closedBall_pos μ x hr.1).ne')
        (.inl measure_closedBall_lt_top.ne)]
      have h := hlo (closedBall x r)
      rwa [_root_.smul_apply, Measure.restrict_eq_self _
        ((closedBall_subset_closedBall hr.2).trans hρΩ), smul_eq_mul] at h
    exact (ENNReal.ofReal_le_ofReal_iff hA.det_nonneg).1 (by rwa [ENNReal.ofReal_coe_nnreal])
  · have hT := isLittleO_of_isLittleO_subdifferentialNhds hne hexp
    refine hT.congr' ?_ EventuallyEq.rfl
    filter_upwards [heq x hxU] with y hy
    rw [hy, (heq x hxU).gradient_eq, (heq x hxU).eq_of_nhds]

/-- The Jacobian of a map normalizing a section of height `H` is at most a multiple of
`(λ / H ^ n) ^ (1 / 2)`. -/
private theorem exists_det_sq_mul_pow_le [Nontrivial E] (κ : ℝ≥0) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ)
      (H : ℝ) (lam Lam : ℝ≥0) (T : E ≃ᵃ[ℝ] E), 0 < H → IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω →
      Bornology.IsBounded (convexSection Ω u x ℓ H) → closure (convexSection Ω u x ℓ H) ⊆ Ω →
      Lam ≤ κ * lam →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict Ω →
      T '' convexSection Ω u x ℓ H ⊆ ball 0 1 →
      (T.linear.toContinuousLinearEquiv : E →L[ℝ] E).det ^ 2 * H ^ finrank ℝ E ≤ Q * lam := by
  obtain ⟨C, hC⟩ := exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure μ (E := E)
  refine ⟨C * κ * μ.real (ball (0 : E) 1) ^ 2, by positivity,
    fun Ω _ u x ℓ H lam Lam T hH hΩ hu hx hSb hSΩ hκ hhi hT => ?_⟩
  set S := convexSection Ω u x ℓ H
  set d := (T.linear.toContinuousLinearEquiv : E →L[ℝ] E).det
  have hSfin : μ S ≠ ⊤ := hSb.measure_lt_top.ne
  have hMA : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) S ≤ Lam * μ S :=
    (hhi S).trans_eq (by rw [_root_.smul_apply, Measure.restrict_eq_self _ convexSection_subset,
      smul_eq_mul])
  have hvol : H ^ finrank ℝ E ≤ C * κ * lam * μ.real S ^ 2 := by
    have h1 : ENNReal.ofReal (H ^ finrank ℝ E) ≤ C * μ S * (Lam * μ S) := by
      rw [ENNReal.ofReal_pow hH.le]
      exact (hC Ω u x ℓ H hΩ hu hx hSb hSΩ).trans (by gcongr)
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] at h2
    have hκ' : (Lam : ℝ) ≤ κ * lam := by exact_mod_cast hκ
    calc H ^ finrank ℝ E ≤ C * μ.real S * (Lam * μ.real S) := h2
      _ ≤ C * μ.real S * (κ * lam * μ.real S) := by gcongr
      _ = C * κ * lam * μ.real S ^ 2 := by ring
  have hd : d = LinearMap.det (T.linear : E →ₗ[ℝ] E) := by
    simp [d, ContinuousLinearMap.det]
  have hdet : |d| * μ.real S ≤ μ.real (ball (0 : E) 1) := by
    have h1 := measure_mono (μ := μ) hT
    rw [Measure.addHaar_image_affineEquiv, ← hd] at h1
    have h2 := ENNReal.toReal_mono measure_ball_lt_top.ne h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  calc d ^ 2 * H ^ finrank ℝ E ≤ d ^ 2 * (C * κ * lam * μ.real S ^ 2) := by gcongr
    _ = C * κ * lam * (|d| * μ.real S) ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ C * κ * lam * μ.real (ball (0 : E) 1) ^ 2 := by gcongr
    _ = C * κ * μ.real (ball (0 : E) 1) ^ 2 * lam := by ring

variable {μ} in
/-- The doubling property of sections with a constant depending only on a bound for `Λ / λ`. -/
private theorem exists_measure_convexSection_le_mul (κ K : ℝ≥0) (hK : 1 ≤ K) :
    ∃ G : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ)
      (H : ℝ) (lam Lam : ℝ≥0), IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω →
      (∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) → Bornology.IsBounded (convexSection Ω u x ℓ H) →
      closure (convexSection Ω u x ℓ H) ⊆ Ω → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      μ (convexSection Ω u x ℓ H) ≤ G * μ (convexSection Ω u x ℓ (H / K)) := by
  obtain ⟨C, hC⟩ := exists_measure_convexSection_le_sqrt_mul μ (E := E)
  refine ⟨NNReal.sqrt (C * K ^ finrank ℝ E * κ), fun Ω _ u x ℓ H lam Lam hΩ hu hx hℓ hSb hSΩ
    hlam hκ hlo hhi => ?_⟩
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hK).ne'
  have hKH : (K : ℝ) * (H / K) = H := mul_div_cancel₀ _ hK0
  have h := hC Ω u x ℓ (H / K) K lam Lam hΩ hu hx hℓ hK (by rwa [hKH]) (by rwa [hKH]) hlam hlo hhi
  rw [hKH] at h
  have hratio : C * K ^ finrank ℝ E * Lam / lam ≤ C * K ^ finrank ℝ E * κ := by
    rw [mul_div_assoc]
    gcongr
    exact (div_le_iff₀ hlam).2 hκ
  exact h.trans (by gcongr)

omit [μ.IsAddHaarMeasure] in
variable {μ} in
/-- The integral of the trace of the Hessian in the coordinates `T`, from the bounds in each
direction. -/
private theorem lintegral_sum_ofReal_fderiv_fderiv_le {u : E → ℝ} {S S₂ : Set E} {T : E ≃ᵃ[ℝ] E}
    {M G : ℝ≥0} {h : ℝ} (hM : ∀ e, ∫⁻ y in S, ENNReal.ofReal (fderiv ℝ (fderiv ℝ u) y e e) ∂μ ≤
      ENNReal.ofReal (M * h * ‖T.linear e‖ ^ 2) * μ S₂) (hG : μ S₂ ≤ G * μ S) :
    2 * ∫⁻ y in S, ∑ i, ENNReal.ofReal (fderiv ℝ (fderiv ℝ u) y
        (T.linear.toContinuousLinearEquiv.symm (stdOrthonormalBasis ℝ E i))
        (T.linear.toContinuousLinearEquiv.symm (stdOrthonormalBasis ℝ E i))) ∂μ ≤
      (finrank ℝ E * M * G + 1 : ℝ≥0) * ENNReal.ofReal (2 * h) * μ S := by
  have hterm (i) : ∫⁻ y in S, ENNReal.ofReal (fderiv ℝ (fderiv ℝ u) y
      (T.linear.toContinuousLinearEquiv.symm (stdOrthonormalBasis ℝ E i))
      (T.linear.toContinuousLinearEquiv.symm (stdOrthonormalBasis ℝ E i))) ∂μ ≤
        M * ENNReal.ofReal h * (G * μ S) := by
    refine (hM _).trans ?_
    rw [LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.apply_symm_apply,
      (stdOrthonormalBasis ℝ E).norm_eq_one i, one_pow, mul_one,
      ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
  rw [lintegral_finsetSum _ fun i _ =>
    (measurable_fderiv_fderiv_apply_const ℝ u _ _).ennreal_ofReal]
  calc _ ≤ 2 * ∑ _i : Fin (finrank ℝ E), M * ENNReal.ofReal h * (G * μ S) := by
        gcongr with i
        exact hterm i
    _ = (finrank ℝ E * M * G : ℝ≥0) * ENNReal.ofReal (2 * h) * μ S := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_fin]
        push_cast
        ring
    _ ≤ _ := by gcongr; exact le_self_add

/-- **The Hessian is large on half of every smaller section.** For every `κ`, `r > 0` and `K ≥ 2`
there is a constant `c > 0`, depending only on `E`, `μ`, `κ`, `r` and `K`, with the following
property. Let `u` be convex on an open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère
measure of `u` extended by `⊤` off `Ω`, where `0 < λ` and `Λ ≤ κ λ`. Let `ℓ` be a supporting slope
of `u` at `x ∈ Ω` and `h > 0`, let the section `S(x, 2h)` be bounded with closure inside `Ω`, let
`u` be differentiable on it, and let the affine equivalence `T` satisfy
`B(0, r) ⊆ T '' S(x, 2h) ⊆ B(0, 1)`. Then the points `y` of the smaller section `S(x, 2h / K)` with
`c h ‖T.linear‖² ≤ ‖D(∇ u)(y)‖` form a set of measure at least `μ(S(x, 2h / K)) / 2`. -/
theorem exists_forall_measure_convexSection_le_two_mul_measure_inter_le_norm_fderiv_gradient
    (κ : ℝ≥0) {r : ℝ} (hr : 0 < r) {K : ℝ≥0} (hK : 2 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ)
      (h : ℝ) (lam Lam : ℝ≥0) (T : E ≃ᵃ[ℝ] E), 0 < h → IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω →
      (∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) →
      Bornology.IsBounded (convexSection Ω u x ℓ (2 * h)) →
      closure (convexSection Ω u x ℓ (2 * h)) ⊆ Ω → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      DifferentiableOn ℝ u (convexSection Ω u x ℓ (2 * h)) →
      ball 0 r ⊆ T '' convexSection Ω u x ℓ (2 * h) →
      T '' convexSection Ω u x ℓ (2 * h) ⊆ ball 0 1 →
      μ (convexSection Ω u x ℓ (2 * h / K)) ≤ 2 * μ (convexSection Ω u x ℓ (2 * h / K) ∩
        {y | c * h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 ≤
          ‖fderiv ℝ (∇ u) y‖}) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, one_pos, fun Ω _ u x ℓ h lam Lam T _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    have h0 (A : E →L[ℝ] E) : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    simp only [h0]
    simpa using le_mul_of_one_le_left (zero_le (a := μ (convexSection Ω u x ℓ (2 * h / K))))
      one_le_two
  obtain ⟨M, hM⟩ :=
    μ.exists_forall_setLIntegral_ofReal_fderiv_fderiv_le_and_totalVariationOn_le κ hr
  obtain ⟨G, hG⟩ := exists_measure_convexSection_le_mul (μ := μ) κ K (one_le_two.trans hK)
  obtain ⟨Q, hQ0, hQ⟩ := exists_det_sq_mul_pow_le μ (E := E) κ
  set n := finrank ℝ E
  set Z : ℝ≥0 := n * M * G + 1
  refine ⟨(Q * Z ^ (n - 1) + 1)⁻¹, by positivity, fun Ω _ u x ℓ h lam Lam T hh hΩ hu hx hℓ hSb hSΩ
    hlam hκ hlo hhi hd hrT hT1 => ?_⟩
  have h2h : 0 < 2 * h := by positivity
  have hK0 : (0 : ℝ) < K := by exact_mod_cast two_pos.trans_le hK
  have hKh : 2 * h / K ≤ h := by
    rw [div_le_iff₀ hK0, mul_comm]
    gcongr
    exact_mod_cast hK
  set L : E ≃L[ℝ] E := T.linear.toContinuousLinearEquiv
  have hint := lintegral_sum_ofReal_fderiv_fderiv_le (μ := μ)
    (fun e => (lintegral_mono_set (convexSection_mono_height hKh)).trans
      ((hM Ω u x ℓ h lam Lam T ⟨_, hu.isOpen_convexSection hΩ⟩ hh hΩ hu hℓ hSb hSΩ hlam hκ hlo hhi
        hd hrT hT1 rfl).1 e))
    (hG Ω u x ℓ (2 * h) lam Lam hΩ hu hx hℓ hSb hSΩ hlam hκ hlo hhi)
  refine measure_le_two_mul_measure_inter_of_two_mul_setLIntegral_le
    (measure_mono (convexSection_mono_height (hKh.trans (by linarith)))|>.trans_lt
      hSb.measure_lt_top).ne
    (Finset.measurable_sum _ fun i _ =>
      (measurable_fderiv_fderiv_apply_const ℝ u _ _).ennreal_ofReal).aemeasurable
    (mul_ne_zero (ENNReal.coe_ne_zero.2 (by positivity)) (ENNReal.ofReal_pos.2 h2h).ne')
    (by finiteness) hint ?_
  filter_upwards [ae_isPositive_fderiv_gradient_and_le_det hΩ hu (hu.isOpen_convexSection hΩ)
    convexSection_subset hd hlo] with y hy hyS hlt
  obtain ⟨hA, hdet, -⟩ := hy (convexSection_mono_height (hKh.trans (by linarith)) hyS)
  simp only [← inner_hessianOperator_left, ← fderiv_gradient] at hlt
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hA.inner_nonneg_left _,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Z.coe_nonneg] at hlt
  have key := hA.mul_norm_sq_le_of_sum_inner_le L (stdOrthonormalBasis ℝ E)
    (NNReal.coe_pos.2 hlam) h2h hdet
    (hQ Ω u x ℓ (2 * h) lam Lam T h2h hΩ hu hx hSb hSΩ hκ hhi hT1)
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlt.le)
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (fderiv ℝ (∇ u) y), mul_nonneg hh.le (sq_nonneg ‖(L : E →L[ℝ] E)‖)]

/-- **The average of the Hessian over a section is controlled by the set where it is large.** For
every `κ`, `r > 0` and `K ≥ 2` there are constants `B` and `c > 0`, depending only on `E`, `μ`, `κ`,
`r` and `K`, with the following property. Let `u` be convex on an open set `Ω`, with
`λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, where
`0 < λ` and `Λ ≤ κ λ`. Let `ℓ` be a supporting slope of `u` at `x ∈ Ω` and `h > 0`, let the section
`S(x, 2h)` be bounded with closure inside `Ω`, let `u` be differentiable on it, and let the affine
equivalence `T` satisfy `B(0, r) ⊆ T '' S(x, 2h) ⊆ B(0, 1)`. Put `a = h ‖T.linear‖²` and let `P` be
the set of the points `y` of `S(x, 2h / K)` with `c a ≤ ‖D(∇ u)(y)‖`. Then `B a μ(P)` bounds both
the integral of `‖D(∇ u)‖` over `S(x, h)` and the total variation on `S(x, h)` of every derivative
`∂_e u` with `‖e‖ ≤ 1`. -/
theorem exists_forall_setLIntegral_enorm_fderiv_gradient_le_and_totalVariationOn_le
    (κ : ℝ≥0) {r : ℝ} (hr : 0 < r) {K : ℝ≥0} (hK : 2 ≤ K) :
    ∃ (B : ℝ≥0) (c : ℝ), 0 < c ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E)
      (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ) (lam Lam : ℝ≥0) (T : E ≃ᵃ[ℝ] E) (W : Opens E), 0 < h → IsOpen Ω →
      ConvexOn ℝ Ω u → x ∈ Ω → (∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) →
      Bornology.IsBounded (convexSection Ω u x ℓ (2 * h)) →
      closure (convexSection Ω u x ℓ (2 * h)) ⊆ Ω → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      DifferentiableOn ℝ u (convexSection Ω u x ℓ (2 * h)) →
      ball 0 r ⊆ T '' convexSection Ω u x ℓ (2 * h) →
      T '' convexSection Ω u x ℓ (2 * h) ⊆ ball 0 1 → (W : Set E) = convexSection Ω u x ℓ h →
      ∀ a : ℝ, a = h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 →
      ∫⁻ y in convexSection Ω u x ℓ h, ‖fderiv ℝ (∇ u) y‖ₑ ∂μ ≤ B * ENNReal.ofReal a *
        μ (convexSection Ω u x ℓ (2 * h / K) ∩ {y | c * a ≤ ‖fderiv ℝ (∇ u) y‖}) ∧
      ∀ e, ‖e‖ ≤ 1 → totalVariationOn μ W (fun y => fderiv ℝ u y e) ≤ B * ENNReal.ofReal a *
        μ (convexSection Ω u x ℓ (2 * h / K) ∩ {y | c * a ≤ ‖fderiv ℝ (∇ u) y‖}) := by
  obtain ⟨M, hM⟩ :=
    μ.exists_forall_setLIntegral_ofReal_fderiv_fderiv_le_and_totalVariationOn_le κ hr
  obtain ⟨G, hG⟩ := exists_measure_convexSection_le_mul (μ := μ) κ K (one_le_two.trans hK)
  obtain ⟨c, hc, hhalf⟩ :=
    μ.exists_forall_measure_convexSection_le_two_mul_measure_inter_le_norm_fderiv_gradient κ hr hK
  set n := finrank ℝ E
  refine ⟨2 * (n + 1) * M * G, c, hc, fun Ω _ u x ℓ h lam Lam T W hh hΩ hu hx hℓ hSb hSΩ hlam hκ
    hlo hhi hd hrT hT1 hW a ha => ?_⟩
  obtain ⟨hM1, hM2⟩ := hM Ω u x ℓ h lam Lam T W hh hΩ hu hℓ hSb hSΩ hlam hκ hlo hhi hd hrT hT1 hW
  have hhalf' := hhalf Ω u x ℓ h lam Lam T hh hΩ hu hx hℓ hSb hSΩ hlam hκ hlo hhi hd hrT hT1
  have hG' := hG Ω u x ℓ (2 * h) lam Lam hΩ hu hx hℓ hSb hSΩ hlam hκ hlo hhi
  simp only [mul_assoc c, ← ha] at hhalf'
  set N := ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖
  set P := convexSection Ω u x ℓ (2 * h / K) ∩ {y | c * a ≤ ‖fderiv ℝ (∇ u) y‖}
  have hS2 : μ (convexSection Ω u x ℓ (2 * h)) ≤ 2 * G * μ P :=
    hG'.trans ((mul_le_mul_right hhalf' _).trans_eq (by ring))
  have hofReal : ENNReal.ofReal (M * h * N ^ 2) = M * ENNReal.ofReal a := by
    rw [mul_assoc, ← ha, ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine ⟨?_, fun e he => ?_⟩
  · calc ∫⁻ y in convexSection Ω u x ℓ h, ‖fderiv ℝ (∇ u) y‖ₑ ∂μ
        ≤ ∫⁻ y in convexSection Ω u x ℓ h, ∑ i, ENNReal.ofReal (fderiv ℝ (fderiv ℝ u) y
            (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)) ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_iff' (hW ▸ W.isOpen.measurableSet)).2 ?_)
          filter_upwards [ae_isPositive_fderiv_gradient_and_le_det hΩ hu
            (hu.isOpen_convexSection hΩ) convexSection_subset hd hlo] with y hy hyS
          have hA := (hy (convexSection_mono_height (by linarith) hyS)).1
          simp only [← inner_hessianOperator_left, ← fderiv_gradient]
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hA.inner_nonneg_left _, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hA.norm_le_sum_re_inner (stdOrthonormalBasis ℝ E))
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal (M * h * N ^ 2) * μ (convexSection Ω u x ℓ (2 * h)) := by
          rw [lintegral_finsetSum _ fun i _ =>
            (measurable_fderiv_fderiv_apply_const ℝ u _ _).ennreal_ofReal]
          refine Finset.sum_le_sum fun i _ => (hM1 _).trans ?_
          gcongr
          simpa using (T.linear.toContinuousLinearEquiv : E →L[ℝ] E).le_opNorm
            (stdOrthonormalBasis ℝ E i)
      _ ≤ n * (M * ENNReal.ofReal a * (2 * G * μ P)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hofReal]
          gcongr
      _ ≤ (n + 1) * (M * ENNReal.ofReal a * (2 * G * μ P)) := by gcongr; exact le_self_add
      _ = _ := by push_cast; ring
  · calc totalVariationOn μ W (fun y => fderiv ℝ u y e)
        ≤ M * ENNReal.ofReal a * (2 * G * μ P) := (hM2 e he).trans (by rw [hofReal]; gcongr)
      _ ≤ (n + 1) * (M * ENNReal.ofReal a * (2 * G * μ P)) :=
          le_mul_of_one_le_left zero_le le_add_self
      _ = _ := by push_cast; ring

end MeasureTheory.Measure
