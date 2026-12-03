/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Conformal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.CentredBall.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Conformal changes of the flat metric on the closed ball `D(c, R)`

Let `E` be a real inner product space of dimension `n + 1`, `c ∈ E`, `R > 0` and
`D(c, R) = {x | ‖x - c‖² ≤ R²}` the closed ball with its flat metric `g`
(`TauCeti.closedBallSublevelMetric`), whose boundary sphere has `II = h / R`. For a smooth
`Φ : E → ℝ` positive on `D(c, R)`, `ĝ = Φ g` is
`TauCeti.closedBallSublevelRescaledRiemannianBundle`, and the conformal law of the second
fundamental form (`Bundle.ContMDiffRiemannianMetric.boundarySecondFundamentalForm_rescale`) reads,
at a boundary point `q`, where the inward unit normal is `-(q - c) / R`,

`II^ĝ_q = √(Φ q) (R⁻¹ + (2 Φ q)⁻¹ DΦ(q)(q - c) / R) h_q`

(`TauCeti.boundarySecondFundamentalForm_closedBallSublevel_rescale`). For the rotationally
symmetric `Φ(x) = e^{2φ(|x - c|²)}` and `b(r) = r e^{φ(r²)}`
(`TauCeti.deriv_mul_exp_comp_sq`: `b′(r) = e^{φ(r²)} (1 + 2r² φ′(r²))`) this is

`II^ĝ = (b′(R) / R) h`

(`TauCeti.boundarySecondFundamentalForm_closedBallSublevel_rescale_radial`). So, for `n ≥ 1`, the
sphere `{|x - c| = R}` is strictly convex for `ĝ` exactly when `b′(R) > 0`
(`TauCeti.isStrictlyConvexAt_closedBallSublevel_rescale_radial_iff`); in particular every sphere
`{|x - c| = r}`, `0 < r ≤ 1`, is strictly convex exactly when `b′ > 0` on `(0, 1]`, the
Herglotz condition. A sphere with `b′(R) = 0` has `II^ĝ = 0`: for `φ(s) = s² - 2s` the sphere
of radius `1/√2`
(`TauCeti.boundarySecondFundamentalForm_closedBallSublevel_rescale_radial_sq_sub_two_mul_eq_zero`).

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), condition (1.1): the Herglotz
  condition in any dimension.
* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 2.5.2 and Corollary 2.5.3: the case of
  dimension two.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (c : E) {R : ℝ} (hR : 0 < R) (hn : finrank ℝ E = n + 1)
  {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ x, ‖x - c‖ ^ 2 ≤ R ^ 2 → 0 < Φ x)

/-- The Riemannian structure `ĝ = Φ g` of the closed ball `D(c, R)`: the flat metric
`TauCeti.closedBallSublevelMetric` rescaled by a smooth `Φ : E → ℝ` positive on `D(c, R)`. -/
abbrev closedBallSublevelRescaledRiemannianBundle :
    letI := closedBallSublevelChartedSpace c hR hn
    RiemannianBundle
      (fun x : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := closedBallSublevelChartedSpace c hR hn
  haveI := isManifold_closedBallSublevel c hR hn
  ⟨((closedBallSublevelMetric c hR hn).rescale (Φ ∘ Subtype.val)
    (hΦ.contMDiff.comp (contMDiff_subtypeVal_closedBallSublevel c hR hn))
    fun x ↦ hΦ_pos x x.property).toRiemannianMetric⟩

/-- The metric `ĝ = Φ g` of `TauCeti.closedBallSublevelRescaledRiemannianBundle` is smooth. -/
theorem isContMDiffRiemannianBundle_closedBallSublevelRescaled :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRescaledRiemannianBundle c hR hn hΦ hΦ_pos
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := closedBallSublevelChartedSpace c hR hn
  haveI := isManifold_closedBallSublevel c hR hn
  letI := closedBallSublevelRescaledRiemannianBundle c hR hn hΦ hΦ_pos
  ⟨_, ((closedBallSublevelMetric c hR hn).rescale (Φ ∘ Subtype.val)
    (hΦ.contMDiff.comp (contMDiff_subtypeVal_closedBallSublevel c hR hn))
    fun x ↦ hΦ_pos x x.property).contMDiff, fun _ _ _ ↦ rfl⟩

/-- **The second fundamental form of the sphere of radius `R` about `c` under a conformal change
of the flat metric.** For a smooth `Φ : E → ℝ` positive on `D(c, R)` and `ĝ = Φ g` on `D(c, R)`,
at a boundary point `q`, `II^ĝ_q = √(Φ q) (R⁻¹ + (2 Φ q)⁻¹ DΦ(q)(q - c) / R) h_q`, where `h` is
the induced metric of `g`. -/
theorem boundarySecondFundamentalForm_closedBallSublevel_rescale
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRescaledRiemannianBundle c hR hn hΦ hΦ_pos
    haveI := isContMDiffRiemannianBundle_closedBallSublevelRescaled c hR hn hΦ hΦ_pos
    boundarySecondFundamentalForm q u w) =
      √(Φ q) * (R⁻¹ + (2 * Φ q)⁻¹ * fderiv ℝ Φ q
          ((q : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) - c) / R) *
        (letI := closedBallSublevelChartedSpace c hR hn
        haveI := isManifold_closedBallSublevel c hR hn
        letI := closedBallSublevelRiemannianBundle c hR hn
        boundaryInducedForm q u w) := by
  let := closedBallSublevelChartedSpace c hR hn
  have := isManifold_closedBallSublevel c hR hn
  refine (Bundle.ContMDiffRiemannianMetric.boundarySecondFundamentalForm_rescale
    (closedBallSublevelMetric c hR hn) _ _ ENat.LEInfty.out q u w).trans ?_
  let := closedBallSublevelRiemannianBundle c hR hn
  have := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
  have hII := congrArg (fun B ↦ B u w)
    (boundarySecondFundamentalForm_closedBallSublevel_eq_inv_smul_boundaryInducedForm c hR hn q)
  simp only [LinearMap.smul_apply, smul_eq_mul] at hII
  have hd : mvfderiv (𝓡∂ (n + 1)) (Φ ∘ Subtype.val)
      (q : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) (inwardUnitNormal q) =
      -(fderiv ℝ Φ q ((q : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) - c) / R) := by
    rw [mvfderiv_comp_apply_of_differentiableAt (hΦ.differentiable (by simp) _)
      ((contMDiff_subtypeVal_closedBallSublevel c hR hn _).mdifferentiableAt (by simp)),
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      mfderiv_inwardUnitNormal_closedBallSublevel c hR hn q]
    simp only [map_neg, map_smul, smul_eq_mul]
    ring
  -- The `letI` around the unscaled metric is definitionally `closedBallSublevelRiemannianBundle`
  -- and `(closedBallSublevelMetric c hR hn).inner` is definitionally its inner product; `rw`
  -- cannot see through the `letI`-bound instances, so the right side of the conformal law is
  -- restated in terms of the instances of `D(c, R)`.
  change √(Φ q) * (boundarySecondFundamentalForm q u w -
    (2 * Φ q)⁻¹ * mvfderiv (𝓡∂ (n + 1)) (Φ ∘ Subtype.val)
      (q : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) (inwardUnitNormal q) *
      ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} →
            {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) q u,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} →
            {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) q w⟫) = _
  rw [hII, hd, ← boundaryInducedForm_apply]
  ring

/-- **Rotationally symmetric conformal factors.** If `Φ(x) = e^{2φ(|x - c|²)}` and
`b(r) = r e^{φ(r²)}`, then the sphere of radius `R` about `c` has `II^ĝ = (b′(R) / R) h` for
`ĝ = Φ g` on `D(c, R)`. -/
theorem boundarySecondFundamentalForm_closedBallSublevel_rescale_radial {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (R ^ 2)) (hΦφ : ∀ y, Φ y = Real.exp (2 * φ (‖y - c‖ ^ 2)))
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRescaledRiemannianBundle c hR hn hΦ
      fun x _ ↦ (Real.exp_pos _).trans_eq (hΦφ x).symm
    haveI := isContMDiffRiemannianBundle_closedBallSublevelRescaled c hR hn hΦ
      fun x _ ↦ (Real.exp_pos _).trans_eq (hΦφ x).symm
    boundarySecondFundamentalForm q u w) =
      deriv (fun s : ℝ ↦ s * Real.exp (φ (s ^ 2))) R / R *
        (letI := closedBallSublevelChartedSpace c hR hn
        haveI := isManifold_closedBallSublevel c hR hn
        letI := closedBallSublevelRiemannianBundle c hR hn
        boundaryInducedForm q u w) := by
  refine (boundarySecondFundamentalForm_closedBallSublevel_rescale c hR hn hΦ
    (fun x _ ↦ (Real.exp_pos _).trans_eq (hΦφ x).symm) q u w).trans ?_
  set x : E := ((q : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) : E)
  have hx : ‖x - c‖ = R := norm_sub_eq_of_mem_boundary_closedBallSublevel c hR hn q
  have hΦ' : Φ = fun y ↦ Real.exp (2 * φ (‖y - c‖ ^ 2)) := funext hΦφ
  -- The derivative of `Φ` at `x` in the radial direction `x - c`.
  have hφx : DifferentiableAt ℝ φ (‖x - c‖ ^ 2) := by rwa [hx]
  have h3 : HasFDerivAt (fun y : E ↦ Real.exp (2 * φ (‖y - c‖ ^ 2))) _ x :=
    ((hφx.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_sq_sub c x)).const_mul 2).exp
  have hD : fderiv ℝ Φ x (x - c) =
      4 * R ^ 2 * deriv φ (R ^ 2) * Real.exp (2 * φ (R ^ 2)) := by
    rw [hΦ', h3.fderiv]
    simp only [Function.comp_apply, smul_apply, coe_innerSL_apply,
      real_inner_self_eq_norm_sq, hx, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hs : √(Φ x) = Real.exp (φ (R ^ 2)) := by
    rw [hΦφ, hx, show 2 * φ (R ^ 2) = φ (R ^ 2) + φ (R ^ 2) by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hΦx : Φ x = Real.exp (2 * φ (R ^ 2)) := by rw [hΦφ, hx]
  rw [hs, hD, hΦx, deriv_mul_exp_comp_sq hφ]
  field_simp
  ring

/-- **Strict convexity of the sphere of radius `R`.** For `n ≥ 1`, `Φ(x) = e^{2φ(|x - c|²)}` and
`b(r) = r e^{φ(r²)}`, the sphere of radius `R` about `c` is strictly convex at `q` for `ĝ = Φ g`
on `D(c, R)` exactly when `b′(R) > 0`. -/
theorem isStrictlyConvexAt_closedBallSublevel_rescale_radial_iff [NeZero n] {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (R ^ 2)) (hΦφ : ∀ y, Φ y = Real.exp (2 * φ (‖y - c‖ ^ 2)))
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    (letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRescaledRiemannianBundle c hR hn hΦ
      fun x _ ↦ (Real.exp_pos _).trans_eq (hΦφ x).symm
    haveI := isContMDiffRiemannianBundle_closedBallSublevelRescaled c hR hn hΦ
      fun x _ ↦ (Real.exp_pos _).trans_eq (hΦφ x).symm
    IsStrictlyConvexAt q) ↔ 0 < deriv (fun s : ℝ ↦ s * Real.exp (φ (s ^ 2))) R := by
  let := closedBallSublevelChartedSpace c hR hn
  have := isManifold_closedBallSublevel c hR hn
  rw [← div_pos_iff_of_pos_right hR]
  have hpos : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q, u ≠ 0 →
      0 < (letI := closedBallSublevelRiemannianBundle c hR hn; boundaryInducedForm q u u) := by
    let := closedBallSublevelRiemannianBundle c hR hn
    exact fun u hu ↦ boundaryInducedForm_self_pos q hu
  have hΦ_pos : ∀ x, ‖x - c‖ ^ 2 ≤ R ^ 2 → 0 < Φ x :=
    fun x _ ↦ (Real.exp_pos _).trans_eq (hΦφ x).symm
  let := closedBallSublevelRescaledRiemannianBundle c hR hn hΦ hΦ_pos
  have := isContMDiffRiemannianBundle_closedBallSublevelRescaled c hR hn hΦ hΦ_pos
  exact isStrictlyConvexAt_iff_of_eq_mul hpos fun u ↦
    boundarySecondFundamentalForm_closedBallSublevel_rescale_radial c hR hn hΦ hφ hΦφ q u u

/-- **Check: a totally geodesic inner sphere.** For `φ(s) = s² - 2s`, `b′(r) = e^{r⁴ - 2r²}
(2r² - 1)²` vanishes at `r = 1/√2`, and the sphere of radius `1/√2` about `c` has `II^ĝ = 0` for
`ĝ = e^{2φ(|x - c|²)} g`. -/
theorem boundarySecondFundamentalForm_closedBallSublevel_rescale_radial_sq_sub_two_mul_eq_zero
    (hR' : R = 1 / √2)
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    have hN : ContDiff ℝ ∞ fun y : E ↦ ‖y - c‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
    have hΦ : ContDiff ℝ ∞
        fun y : E ↦ Real.exp (2 * ((‖y - c‖ ^ 2) ^ 2 - 2 * ‖y - c‖ ^ 2)) :=
      (contDiff_const.mul ((hN.pow 2).sub (contDiff_const.mul hN))).exp
    letI := closedBallSublevelRescaledRiemannianBundle c hR hn hΦ fun _ _ ↦ Real.exp_pos _
    haveI := isContMDiffRiemannianBundle_closedBallSublevelRescaled c hR hn hΦ
      fun _ _ ↦ Real.exp_pos _
    boundarySecondFundamentalForm q u w) = 0 := by
  have hφ : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 2 - 2 * s) (R ^ 2) := by fun_prop
  refine (boundarySecondFundamentalForm_closedBallSublevel_rescale_radial c hR hn _ hφ
    (fun _ ↦ rfl) q u w).trans ?_
  have hR2 : R ^ 2 = 1 / 2 := by rw [hR', div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have hd : deriv (fun s : ℝ ↦ s ^ 2 - 2 * s) (R ^ 2) = -1 := by
    have : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 2 * s) (↑2 * (R ^ 2) ^ (2 - 1) - 2 * 1) (R ^ 2) :=
      (hasDerivAt_pow 2 _).sub ((hasDerivAt_id' _).const_mul 2)
    rw [this.deriv, hR2]
    norm_num
  have h0 : (1 + 2 * R ^ 2 * -1 : ℝ) = 0 := by
    rw [hR2]
    norm_num
  rw [deriv_mul_exp_comp_sq hφ, hd, h0, mul_zero, zero_div, zero_mul]

end TauCeti
