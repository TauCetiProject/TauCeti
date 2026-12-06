/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Meyers
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.RieszThorin
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.HolderConjugate
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-!
# Meyers' `W^{1,p}` estimates on domains where the Laplace problem is regular

Let `Ω ⊆ ℝⁿ` be open of finite measure, and suppose that the Dirichlet problem for the Laplacian
is regular in `W^{1,s}_0(Ω)` for some `s ≥ 2`: there is `K` such that every `w ∈ H¹₀(Ω)` solving
`-Δw = -div G` weakly with `G ∈ Lˢ(Ω; ℝⁿ)` has the gradient of an element of `W^{1,s}_0(Ω)`, with
`‖∇w‖_s ≤ K ‖G‖_s`. This holds for instance on bounded `C¹` domains, for every finite `s`
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph` with
`a = 1`, and `TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`).
Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`,
not necessarily symmetric. This file proves Meyers' Theorem 1 in this setting: for the exponents
`q` with `1 / q = (1 - θ) / 2 + θ / s`, `0 < θ < 1`, such that

`(2 K) ^ θ √(1 - (λ / Λ)²) < 1`,

and their conjugates `p`, the Dirichlet problem for `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` is well posed in
`W^{1,p}_0(Ω)` and in `W^{1,q}`, with `‖∇u‖ ≤ C ‖F‖` for the explicit constant
`C = (λ / Λ²) (2 K) ^ θ / (1 - (2 K) ^ θ √(1 - (λ / Λ)²))`. Since `(2 K) ^ θ → 1` as `θ → 0`, the
condition holds for all exponents close enough to `2`, and the range shrinks to `{2}` as the
ellipticity ratio `Λ / λ` tends to infinity.

* **Above `2`.** Every `v ∈ H¹₀(Ω)` with `a(v, w) = ∫_Ω ⟪G, ∇w⟫` for every `w ∈ H¹₀(Ω)` and
  `G ∈ L^q(Ω; ℝⁿ)` has `∇v ∈ L^q(Ω)` and `‖∇v‖_q ≤ C ‖G‖_q`
  (`TauCeti.PDE.memLp_gradient_and_eLpNorm_le_of_regular_laplacian`). Only the bound
  `‖∇w‖_s ≤ K ‖G‖_s` on the Laplace solutions is needed here.
* **The test functions.** Every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` has the gradient of an element of
  `W^{1,q}_0(Ω)`, so a function solves the equation against all such `v` exactly when it solves it
  against `W^{1,q}_0(Ω)` (`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_regular_laplacian`).
* **Below `2`.** Every `u ∈ W^{1,p}_0(Ω)` with `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
  `v ∈ W^{1,q}_0(Ω)` has `‖∇u‖_p ≤ C ‖F‖_p`
  (`TauCeti.PDE.eLpNorm_gradient_le_of_regular_laplacian`), and for every `F ∈ Lᵖ(Ω; ℝⁿ)` there is
  exactly one such `u`
  (`TauCeti.PDE.existsUnique_forall_energyFormIntegral_eq_divergence_of_regular_laplacian`).

## The argument

Let `P` be the orthogonal projection of `L²(Ω; ℝⁿ)` onto the closure of the gradients of
`H¹₀(Ω)`. It sends `G` to the gradient of the `H¹₀(Ω)` solution of `-Δw = -div G`, so the
regularity hypothesis bounds it in the `Lˢ` norm by `K`, while it is a contraction on `L²`. By
the Riesz–Thorin theorem for real operators
(`ContinuousLinearMap.memLp_and_eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_of_isFiniteMeasure`),
it is bounded by `(2 K) ^ θ` in the `L^q` norm.

With `μ = Λ² / λ` and the pointwise contraction `M = 1 - a / μ` of norm at most
`√(1 - (λ / Λ)²)`, the weak form of the equation for `v` says that `μ ∇v - μ M ∇v - G` is
orthogonal to the gradients, that is `∇v = P (M ∇v) + P G / μ`. Under the smallness condition the
map `g ↦ P (M g) + P G / μ` is a contraction of `L^q(Ω; ℝⁿ)`, whose fixed point is the `L²`
solution `∇v`. Below `2` the estimate follows by duality from the one above `2` for the transposed
coefficients (`TauCeti.PDE.eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`), and
existence and uniqueness from the estimate
(`TauCeti.PDE.existsUnique_forall_setIntegral_matrixBilinearForm_eq_of_eLpNorm_gradient_le`).

These hold for solutions tested against every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)`; such a `v` satisfies
`∇v = P ∇v`. For `f` an indicator function, `P f` is the gradient of the Laplace solution, an
element of `W^{1,s}_0(Ω) ⊆ W^{1,q}_0(Ω)`. As `P` is bounded in `L^q` and the gradients of
`W^{1,q}_0(Ω)` are closed in `L^q` by the Poincaré inequality, `P` maps all of `L² ∩ L^q` into
them. So these test functions are those of `W^{1,q}_0(Ω)`, and the usual weak solutions are the
solutions above.

## References

* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa (3) **17** (1963), 189–206, Theorem 1 and
  its proof, §3.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

variable (mu Omega) in
/-- The closure in `L²(Ω; ℝⁿ)` of the gradients of `H¹₀(Ω)`. -/
private def gradientRange : Submodule ℝ (Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :=
  ((w1p0Submodule mu Omega 2).toSubmodule.map
    (W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).toLinearMap).topologicalClosure

private instance : (gradientRange mu Omega).HasOrthogonalProjection :=
  have : CompleteSpace (gradientRange mu Omega) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  .ofCompleteSpace _

private theorem gradient_mem_gradientRange (v : W1p0 mu Omega 2) :
    W1p.gradient (v : W1p mu Omega 2) ∈ gradientRange mu Omega :=
  Submodule.le_topologicalClosure _ ⟨v, v.property, rfl⟩

/-- A field orthogonal in `L²` to the gradients of `H¹₀(Ω)` is orthogonal to their closure. -/
private theorem inner_eq_zero_of_forall_setIntegral_inner_eq_zero
    {u : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)}
    (hu : ∀ w : W1p0 mu Omega 2,
      ∫ x in Omega, ⟪u x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu = 0)
    {k : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)} (hk : k ∈ gradientRange mu Omega) :
    ⟪u, k⟫_ℝ = 0 := by
  have hle : (w1p0Submodule mu Omega 2).toSubmodule.map
      (W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).toLinearMap ≤
        LinearMap.ker (innerSL ℝ u).toLinearMap := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      L2.inner_def]
    exact hu ⟨w, hw⟩
  exact Submodule.topologicalClosure_minimal _ hle (innerSL ℝ u).isClosed_ker hk

/-- The orthogonal projection onto the closure of the gradients sends `f` to the gradient of the
`H¹₀(Ω)` solution of `-Δw = -div f`. -/
private theorem starProjection_gradientRange_eq {f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)}
    {w : W1p0 mu Omega 2}
    (hw : ∀ v : W1p0 mu Omega 2,
      ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪f x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    (gradientRange mu Omega).starProjection f = W1p.gradient (w : W1p mu Omega 2) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (gradient_mem_gradientRange w)
    fun k hk => inner_eq_zero_of_forall_setIntegral_inner_eq_zero (fun v => ?_) hk
  have h1 := L2.inner_def (𝕜 := ℝ) (f - W1p.gradient (w : W1p mu Omega 2))
    (W1p.gradient (v : W1p mu Omega 2))
  rw [inner_sub_left, L2.inner_def, L2.inner_def, hw v, sub_self] at h1
  rw [← h1]


variable [DecidableEq ι]

private theorem matrixBilinearForm_one_apply_eq_inner (η ξ : EuclideanSpace ℝ ι) :
    matrixBilinearForm (1 : Matrix ι ι ℝ) η ξ = ⟪ξ, η⟫_ℝ := by
  rw [matrixBilinearForm_one_apply, real_inner_comm]
  exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm

omit [DecidableEq ι] in
/-- Every `f ∈ L²(Ω; ℝⁿ)` is sent by the projection onto the closure of the gradients to the
gradient of the `H¹₀(Ω)` solution of `-Δw = -div f`. -/
private theorem exists_starProjection_gradientRange_eq [Nonempty ι] (hfin : mu Omega ≠ ∞)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ∃ w : W1p0 mu Omega 2, (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
        ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
          ∫ x in Omega, ⟪f x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) ∧
      (gradientRange mu Omega).starProjection f = W1p.gradient (w : W1p mu Omega 2) := by
  classical
  obtain ⟨w, hw⟩ := (uniformlyEllipticOn_const_one_one (Omega : Set (EuclideanSpace ℝ ι))
    ).exists_forall_energyFormH1_eq_divergence_of_measure_ne_top aestronglyMeasurable_const hfin
    (Lp.memLp f).neg
  have hw' (v : W1p0 mu Omega 2) : ∫ x in Omega,
      ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪f x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
    have := hw v
    simp only [energyFormH1_zero_zero_eq_setIntegral, matrixBilinearForm_one_apply_eq_inner,
      Pi.neg_apply, inner_neg_left, integral_neg, neg_neg] at this
    exact this
  exact ⟨w, hw', starProjection_gradientRange_eq hw'⟩

omit [DecidableEq ι] in
/-- If the Laplace problem is regular in `W^{1,s}` with constant `K`, the projection onto the
closure of the gradients is bounded in the `Lˢ` norm. -/
private theorem eLpNorm_starProjection_gradientRange_le [Nonempty ι] (hfin : mu Omega ≠ ∞)
    {s : ℝ≥0∞} {K : ℝ≥0}
    (hLap : ∀ (w : W1p0 mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp G s (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (w : W1p mu Omega 2)) s (mu.restrict Omega) ≤
        K * eLpNorm G s (mu.restrict Omega))
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f s (mu.restrict Omega)) :
    eLpNorm ((gradientRange mu Omega).starProjection f) s (mu.restrict Omega) ≤
      K * eLpNorm f s (mu.restrict Omega) := by
  -- The `H¹₀(Ω)` solution `w` of `-Δw = -div f`.
  obtain ⟨w, hw', hPf⟩ := exists_starProjection_gradientRange_eq hfin f
  rw [hPf]
  exact hLap w f hf hw'

omit [DecidableEq ι] in
/-- By interpolation, the projection onto the closure of the gradients is bounded by `(2 K) ^ θ` in
the `L^q` norm, for `1 / q = (1 - θ) / 2 + θ / s`. -/
private theorem eLpNorm_starProjection_gradientRange_le_rpow [Nonempty ι] (hfin : mu Omega ≠ ∞)
    {s : ℝ≥0∞} (hs : 2 ≤ s) {K : ℝ≥0}
    (hLap : ∀ (w : W1p0 mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp G s (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (w : W1p mu Omega 2)) s (mu.restrict Omega) ≤
        K * eLpNorm G s (mu.restrict Omega))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {q : ℝ≥0∞}
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹) {κ : ℝ≥0}
    (hκ : (κ : ℝ) = (2 * K) ^ θ)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f q (mu.restrict Omega)) :
    eLpNorm ((gradientRange mu Omega).starProjection f) q (mu.restrict Omega) ≤
      κ * eLpNorm f q (mu.restrict Omega) := by
  have hμ : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  refine (((gradientRange mu Omega).starProjection
    |>.memLp_and_eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_of_isFiniteMeasure hs
      (eLpNorm_starProjection_gradientRange_le hfin hLap) hθ hq f hf).2).trans
    (mul_le_mul_left ?_ _)
  rw [ENNReal.coe_nnreal_eq, hκ]
  refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) ?_)
  exact Real.rpow_le_one (norm_nonneg _) (Submodule.starProjection_norm_le _) (by linarith [hθ.2])

/-! ### The coefficient operator -/

private theorem inner_toEuclideanCLM_eq_matrixBilinearForm (A : Matrix ι ι ℝ)
    (η ξ : EuclideanSpace ℝ ι) :
    ⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ⟫_ℝ = matrixBilinearForm A η ξ := by
  rw [Matrix.inner_toEuclideanCLM, matrixBilinearForm_apply]

/-- **The pointwise contraction.** For a matrix with `λ ‖ξ‖² ≤ a(ξ, ξ)` and form norm at most `Λ`,
the map `ξ ↦ ξ - (λ / Λ²) a ξ` has norm at most `√(1 - (λ / Λ)²)`. -/
private theorem norm_sub_smul_toEuclideanCLM_le {A : Matrix ι ι ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ matrixBilinearForm A ξ ξ)
    (hA : ‖matrixBilinearForm A‖ ≤ Lam) (ξ : EuclideanSpace ℝ ι) :
    ‖ξ - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ‖ ≤
      √(1 - (lam / Lam) ^ 2) * ‖ξ‖ := by
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  set y := Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ
  have h1 := hlow ξ
  rw [← inner_toEuclideanCLM_eq_matrixBilinearForm] at h1
  have h2 := (norm_toEuclideanCLM_apply_le A ξ).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg ξ))
  rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_mul (by
      rw [sub_nonneg, div_pow, div_le_one (by positivity)]
      exact pow_le_pow_left₀ hlam.le hlamLam 2),
    ← Real.sqrt_sq (norm_nonneg (ξ - _))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h3 : ‖y‖ ^ 2 ≤ Lam ^ 2 * ‖ξ‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  calc ‖ξ‖ ^ 2 - 2 * (lam / Lam ^ 2 * ⟪ξ, y⟫_ℝ) + (lam / Lam ^ 2 * ‖y‖) ^ 2
      ≤ ‖ξ‖ ^ 2 - 2 * (lam / Lam ^ 2 * (lam * ‖ξ‖ ^ 2)) +
          (lam / Lam ^ 2) ^ 2 * (Lam ^ 2 * ‖ξ‖ ^ 2) := by
        rw [mul_pow]
        gcongr
    _ = (1 - (lam / Lam) ^ 2) * ‖ξ‖ ^ 2 := by
        field_simp
        ring


/-! ### The contraction field -/

variable (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (lam Lam : ℝ) in
/-- The field `x ↦ g x - (λ / Λ²) a(x) g x`: in the weak form, `a ∇u = (Λ² / λ) (∇u - M ∇u)` for
this pointwise contraction `M`. -/
private def contractField (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  fun x => g x - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x)

section Field

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

private theorem contractField_add (g g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    contractField a lam Lam (g + g') = contractField a lam Lam g + contractField a lam Lam g' := by
  funext x
  simp only [contractField, Pi.add_apply, map_add, smul_add]
  abel

private theorem contractField_smul (c : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    contractField a lam Lam (c • g) = c • contractField a lam Lam g := by
  funext x
  simp only [contractField, Pi.smul_apply, map_smul, smul_sub, smul_comm c (lam / Lam ^ 2)]

private theorem contractField_congr_ae {ν : Measure (EuclideanSpace ℝ ι)}
    {g g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : g =ᵐ[ν] g') :
    contractField a lam Lam g =ᵐ[ν] contractField a lam Lam g' :=
  hg.mono fun x hx => by simp only [contractField, hx]

omit [mu.IsAddHaarMeasure] in
private theorem aestronglyMeasurable_contractField (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : AEStronglyMeasurable g (mu.restrict Omega)) :
    AEStronglyMeasurable (contractField a lam Lam g) (mu.restrict Omega) := by
  have hA : AEStronglyMeasurable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x))
      (mu.restrict Omega) :=
    (Matrix.continuous_uncurry_toEuclideanCLM (n := ι) (𝕜 := ℝ)).comp_aestronglyMeasurable
      (f := fun x => (a x, g x)) (ha.prodMk hg)
  exact hg.sub (hA.const_smul (lam / Lam ^ 2))

omit [mu.IsAddHaarMeasure] in
private theorem ae_norm_contractField_le
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ∀ᵐ x ∂mu.restrict Omega, ‖contractField a lam Lam g x‖ ≤ √(1 - (lam / Lam) ^ 2) * ‖g x‖ := by
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  exact norm_sub_smul_toEuclideanCLM_le h.pos h.le
    (fun ξ => by rw [matrixBilinearForm_self]; exact h.lower_bound hx ξ)
    (h.opNorm_matrixBilinearForm_le hx) (g x)

omit [mu.IsAddHaarMeasure] in
/-- The contraction field shrinks `Lʳ` norms by `√(1 - (λ / Λ)²)`. -/
private theorem eLpNorm_contractField_le
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : AEStronglyMeasurable g (mu.restrict Omega))
    (r : ℝ≥0∞) :
    eLpNorm (contractField a lam Lam g) r (mu.restrict Omega) ≤
      ENNReal.ofReal √(1 - (lam / Lam) ^ 2) * eLpNorm g r (mu.restrict Omega) :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_contractField ha hg)
    (ae_norm_contractField_le h g) r

omit [mu.IsAddHaarMeasure] in
private theorem memLp_contractField
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r : ℝ≥0∞} (hg : MemLp g r (mu.restrict Omega)) :
    MemLp (contractField a lam Lam g) r (mu.restrict Omega) :=
  (eLpNorm_contractField_le h ha hg.aestronglyMeasurable r).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

omit [mu.IsAddHaarMeasure] in
private theorem memLp_toEuclideanCLM_apply
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r : ℝ≥0∞} (hg : MemLp g r (mu.restrict Omega)) :
    MemLp (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x)) r (mu.restrict Omega) := by
  refine hg.of_le_mul (c := Lam) ((Matrix.continuous_uncurry_toEuclideanCLM (n := ι)
    (𝕜 := ℝ)).comp_aestronglyMeasurable (f := fun x => (a x, g x))
      (ha.prodMk hg.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  exact (norm_toEuclideanCLM_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right (h.opNorm_matrixBilinearForm_le hx) (norm_nonneg _))

/-- **The weak form through the projection.** If `v ∈ H¹₀(Ω)` solves
`a(v, w) = ∫_Ω ⟪G, ∇w⟫` for every `w ∈ H¹₀(Ω)`, then `∇v = P (M ∇v) + (λ / Λ²) P G`, for the
projection `P` onto the closure of the gradients and the contraction field `M`. -/
private theorem gradient_eq_starProjection_contractField_add
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {v : W1p0 mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hG : MemLp G 2 (mu.restrict Omega))
    (hv : ∀ w : W1p0 mu Omega 2, energyFormH1 a 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
      ∫ x in Omega, ⟪G x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    W1p.gradient (v : W1p mu Omega 2) =
      (gradientRange mu Omega).starProjection
          ((memLp_contractField h ha (Lp.memLp (W1p.gradient (v : W1p mu Omega 2)))).toLp _) +
        (lam / Lam ^ 2) • (gradientRange mu Omega).starProjection (hG.toLp G) := by
  set g := W1p.gradient (v : W1p mu Omega 2)
  set P := (gradientRange mu Omega).starProjection
  have hA := memLp_toEuclideanCLM_apply h ha (Lp.memLp g)
  -- `g - M g - (λ / Λ²) G` is `(λ / Λ²) (a g - G)`, which is orthogonal to the gradients.
  have hH : g - (memLp_contractField h ha (Lp.memLp g)).toLp _ - (lam / Lam ^ 2) • hG.toLp G =
      (lam / Lam ^ 2) • (hA.toLp _ - hG.toLp G) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (g - (memLp_contractField h ha (Lp.memLp g)).toLp _)
        ((lam / Lam ^ 2) • hG.toLp G),
      Lp.coeFn_sub g ((memLp_contractField h ha (Lp.memLp g)).toLp _),
      (memLp_contractField h ha (Lp.memLp g)).coeFn_toLp, Lp.coeFn_smul (lam / Lam ^ 2) (hG.toLp G),
      Lp.coeFn_smul (lam / Lam ^ 2) (hA.toLp _ - hG.toLp G), Lp.coeFn_sub (hA.toLp _) (hG.toLp G),
      hA.coeFn_toLp, hG.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, h8, h5, Pi.smul_apply, h6,
      Pi.sub_apply, h7, h8, contractField, smul_sub]
    abel
  have hperp : P ((lam / Lam ^ 2) • (hA.toLp _ - hG.toLp G)) = 0 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.zero_mem (gradientRange mu Omega)) (fun k hk => ?_)
    rw [sub_zero]
    refine inner_eq_zero_of_forall_setIntegral_inner_eq_zero (fun w => ?_) hk
    rw [← L2.inner_def, inner_smul_left, inner_sub_left, L2.inner_def, L2.inner_def]
    have h1 : ∫ x in Omega, ⟪hA.toLp _ x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu =
        energyFormH1 a 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      refine integral_congr_ae (hA.coeFn_toLp.mono fun x hx => ?_)
      dsimp only
      rw [hx, real_inner_comm, inner_toEuclideanCLM_eq_matrixBilinearForm]
    have h2 : ∫ x in Omega, ⟪hG.toLp G x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu :=
      integral_congr_ae (hG.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
    rw [h1, h2, hv w, sub_self, mul_zero]
  have hPg : P g = g := Submodule.starProjection_eq_self_iff.2 (gradient_mem_gradientRange v)
  rw [← hH, map_sub, map_sub, map_smul, hPg, sub_sub, sub_eq_zero] at hperp
  exact hperp

/-- The contraction field as an operator on `L²(Ω; ℝⁿ)`, of norm at most `√(1 - (λ / Λ)²)`. -/
private def contractFieldL (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) →L[ℝ]
      Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_contractField h ha (Lp.memLp u)).toLp _
      map_add' := fun u u' => by
        refine Lp.ext ?_
        filter_upwards [(memLp_contractField h ha (Lp.memLp (u + u'))).coeFn_toLp,
          contractField_congr_ae (a := a) (lam := lam) (Lam := Lam) (Lp.coeFn_add u u'),
          Lp.coeFn_add ((memLp_contractField h ha (Lp.memLp u)).toLp _)
            ((memLp_contractField h ha (Lp.memLp u')).toLp _),
          (memLp_contractField h ha (Lp.memLp u)).coeFn_toLp,
          (memLp_contractField h ha (Lp.memLp u')).coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, h2, contractField_add, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun c u => by
        rw [RingHom.id_apply]
        refine Lp.ext ?_
        filter_upwards [(memLp_contractField h ha (Lp.memLp (c • u))).coeFn_toLp,
          contractField_congr_ae (a := a) (lam := lam) (Lam := Lam) (Lp.coeFn_smul c u),
          Lp.coeFn_smul c ((memLp_contractField h ha (Lp.memLp u)).toLp _),
          (memLp_contractField h ha (Lp.memLp u)).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, contractField_smul, h3, Pi.smul_apply, Pi.smul_apply, h4] }
    √(1 - (lam / Lam) ^ 2) fun u => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_contractField h ha (Lp.memLp u)).coeFn_toLp,
        ae_norm_contractField_le h u] with x h1 h2
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, h1] using h2

omit [mu.IsAddHaarMeasure] in
private theorem contractFieldL_apply
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (u : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    contractFieldL h ha u = (memLp_contractField h ha (Lp.memLp u)).toLp _ :=
  (rfl)

omit [mu.IsAddHaarMeasure] in
private theorem coeFn_contractFieldL
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (u : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ⇑(contractFieldL h ha u) =ᵐ[mu.restrict Omega] contractField a lam Lam u :=
  (memLp_contractField h ha (Lp.memLp u)).coeFn_toLp

omit [mu.IsAddHaarMeasure] in
private theorem sqrt_one_sub_lt_one
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) :
    √(1 - (lam / Lam) ^ 2) < 1 := by
  have hLam : 0 < Lam := h.pos.trans_le h.le
  rw [Real.sqrt_lt' one_pos, one_pow]
  have : 0 < (lam / Lam) ^ 2 := by have := h.pos; positivity
  linarith

omit [mu.IsAddHaarMeasure] in
/-- If `T` is bounded by `κ` in the `L^q` norm on `L² ∩ L^q`, then so is `T ∘ M` by
`κ √(1 - (λ / Λ)²)`. -/
private theorem eLpNorm_apply_contractFieldL_le
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {q : ℝ≥0∞}
    {T : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) →L[ℝ]
      Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)} {κ : ℝ≥0}
    (hTq : ∀ f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega), MemLp f q (mu.restrict Omega) →
      eLpNorm (T f) q (mu.restrict Omega) ≤ κ * eLpNorm f q (mu.restrict Omega))
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f q (mu.restrict Omega)) :
    eLpNorm (T (contractFieldL h ha f)) q (mu.restrict Omega) ≤
      (κ * ⟨√(1 - (lam / Lam) ^ 2), Real.sqrt_nonneg _⟩ : ℝ≥0) *
        eLpNorm f q (mu.restrict Omega) := by
  have hM := eLpNorm_contractField_le (lam := lam) (Lam := Lam) h ha hf.aestronglyMeasurable q
  rw [← eLpNorm_congr_ae (coeFn_contractFieldL h ha f)] at hM
  refine (hTq _ (hM.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))).trans ?_
  calc (κ : ℝ≥0∞) * eLpNorm (contractFieldL h ha f) q (mu.restrict Omega)
      ≤ κ * (ENNReal.ofReal √(1 - (lam / Lam) ^ 2) * eLpNorm f q (mu.restrict Omega)) := by
        gcongr
    _ = _ := by
      -- The two proofs of `0 ≤ √(1 - (λ / Λ)²)` agree by proof irrelevance.
      rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _), ← mul_assoc, ← ENNReal.coe_mul]
      rfl

omit [mu.IsAddHaarMeasure] in
/-- For an `L²` contraction `T`, the equation `g = T (M g) + c` has at most one solution in `L²`:
`T ∘ M` has norm at most `√(1 - (λ / Λ)²) < 1`. -/
private theorem eq_of_eq_apply_contractFieldL_add
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {T : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) →L[ℝ]
      Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)} (hT1 : ‖T‖ ≤ 1)
    {g g' c : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)}
    (hg : g = T (contractFieldL h ha g) + c) (hg' : g' = T (contractFieldL h ha g') + c) :
    g = g' := by
  set A := T ∘L contractFieldL h ha
  have hAk : ‖A‖ ≤ √(1 - (lam / Lam) ^ 2) := (T.opNorm_comp_le _).trans ((mul_le_mul hT1
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  set x := g - g'
  have hx : A x = x := by
    have hA : g = A g + c := hg
    have hA' : g' = A g' + c := hg'
    simp only [x, map_sub]
    conv_rhs => rw [hA, hA']
    abel
  have hle : ‖x‖ ≤ √(1 - (lam / Lam) ^ 2) * ‖x‖ := by
    conv_lhs => rw [← hx]
    exact A.le_of_opNorm_le hAk x
  have hk1 := sqrt_one_sub_lt_one h
  have : ‖x‖ = 0 := le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

omit [mu.IsAddHaarMeasure] in
/-- **The fixed point lies in `L^q`.** Let `T` be an `L²` contraction that is bounded by `κ` in the
`L^q` norm on `L² ∩ L^q`, `q ≥ 2`, with `κ √(1 - (λ / Λ)²) < 1`. If `g ∈ L²` solves
`g = T (M g) + c` for the contraction field `M` and some `c ∈ L² ∩ L^q`, then `g ∈ L^q` with
`‖g‖_q ≤ ‖c‖_q / (1 - κ √(1 - (λ / Λ)²))`: the same equation has a solution in `L^q`, by the
contraction principle there, and it is the `L²` solution. -/
private theorem memLp_and_eLpNorm_le_of_eq_apply_contractFieldL_add
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hfin : mu Omega ≠ ∞) {q : ℝ≥0∞}
    (hq2 : 2 ≤ q) {T : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) →L[ℝ]
      Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)} (hT1 : ‖T‖ ≤ 1) {κ : ℝ≥0}
    (hTq : ∀ f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega), MemLp f q (mu.restrict Omega) →
      eLpNorm (T f) q (mu.restrict Omega) ≤ κ * eLpNorm f q (mu.restrict Omega))
    (hκ : κ * √(1 - (lam / Lam) ^ 2) < 1) {g c : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)}
    (hc : MemLp c q (mu.restrict Omega)) (hg : g = T (contractFieldL h ha g) + c) :
    MemLp g q (mu.restrict Omega) ∧ eLpNorm g q (mu.restrict Omega) ≤
      ENNReal.ofReal (1 - κ * √(1 - (lam / Lam) ^ 2))⁻¹ * eLpNorm c q (mu.restrict Omega) := by
  have hq1 : Fact (1 ≤ q) := ⟨one_le_two.trans hq2⟩
  have hμ : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  -- The contraction `u ↦ A u + c` on `L^q`, for `A = T ∘ M` read on `L^q`, and its fixed point.
  set Kq : ℝ≥0 := κ * ⟨√(1 - (lam / Lam) ^ 2), Real.sqrt_nonneg _⟩ with hKqdef
  have hA := eLpNorm_apply_contractFieldL_le h ha hTq
  let Aq := (T ∘L contractFieldL h ha).restrictExponent hq2 hA
  let Φ : Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega) →
      Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega) := fun u => Aq u + hc.toLp c
  have hKq : (Kq : ℝ) = κ * √(1 - (lam / Lam) ^ 2) :=
    hKqdef ▸ (NNReal.coe_mul _ _).trans (congrArg _ (NNReal.coe_mk _ _))
  have hΦ : ContractingWith Kq Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe, hKq]; exact hκ, LipschitzWith.of_dist_le_mul fun u u' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
    exact Aq.le_of_opNorm_le ((T ∘L contractFieldL h ha).norm_restrictExponent_le hq2 hA) _
  set u := ContractingWith.fixedPoint Φ hΦ
  have hfix : Φ u = u := ContractingWith.fixedPoint_isFixedPt (f := Φ) hΦ
  -- Read in `L²`, the fixed point solves the `L²` equation, whose solution is unique.
  have hu : Lp.ofExponentLEL ℝ _ hq2 u =
      T (contractFieldL h ha (Lp.ofExponentLEL ℝ _ hq2 u)) + c := by
    refine Lp.ext ?_
    rw [Lp.coeFn_ofExponentLEL]
    conv_lhs => rw [← hfix]
    filter_upwards [Lp.coeFn_add (Aq u) (hc.toLp c), hc.coeFn_toLp,
      (T ∘L contractFieldL h ha).coeFn_restrictExponent_ae_eq hq2 hA (Lp.ofExponentLEL ℝ _ hq2 u)
        u (by rw [Lp.coeFn_ofExponentLEL]),
      Lp.coeFn_add (T (contractFieldL h ha (Lp.ofExponentLEL ℝ _ hq2 u))) c] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, ← h3, h4, Pi.add_apply, ContinuousLinearMap.comp_apply]
  have hgu : ⇑g = ⇑u := by rw [← eq_of_eq_apply_contractFieldL_add h ha hT1 hu hg,
    Lp.coeFn_ofExponentLEL]
  refine ⟨by rw [hgu]; exact Lp.memLp u, ?_⟩
  -- The fixed point is at distance at most `‖c‖_q / (1 - κ k)` from `0`.
  have hd := hΦ.dist_le_of_fixedPoint 0 hfix
  simp only [Φ, map_zero, zero_add, dist_zero_left] at hd
  rw [hgu, ← Lp.eNorm_def, ← ofReal_norm, ← eLpNorm_congr_ae hc.coeFn_toLp, ← Lp.eNorm_def,
    ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.2 (sub_nonneg.2 hκ.le)), ← hKq]
  refine ENNReal.ofReal_le_ofReal (hd.trans_eq ?_)
  rw [div_eq_inv_mul]

end Field

/-! ### Meyers' estimate above `2` -/

omit [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- In dimension zero every vector field vanishes, so the estimates are trivial there. -/
private theorem eLpNorm_eq_zero_of_isEmpty [IsEmpty ι] {ν : Measure (EuclideanSpace ℝ ι)}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (r : ℝ≥0∞) : eLpNorm f r ν = 0 := by
  have : Subsingleton (EuclideanSpace ℝ ι) := (EuclideanSpace.equiv ι ℝ).toEquiv.subsingleton
  rw [show f = 0 from funext fun _ => Subsingleton.elim _ _, eLpNorm_zero]

/-- **Meyers' global estimate above `2` on a domain where the Laplace problem is regular.** Let
`Ω` have finite measure and suppose that the Dirichlet problem for the Laplacian is regular in
`W^{1,s}` for some `s ≥ 2`, with constant `K`: whenever `w ∈ H¹₀(Ω)` solves `-Δw = -div G` weakly,
`∫_Ω ⟪∇w, ∇v⟫ = ∫_Ω ⟪G, ∇v⟫` for every `v ∈ H¹₀(Ω)`, with `G ∈ Lˢ(Ω; ℝⁿ)`, then
`‖∇w‖_s ≤ K ‖G‖_s`. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, not
necessarily symmetric, let `0 < θ < 1` and `1 / q = (1 - θ) / 2 + θ / s`, and suppose that
`(2 K) ^ θ √(1 - (λ / Λ)²) < 1`. Then every `v ∈ H¹₀(Ω)` with `a(v, w) = ∫_Ω ⟪G, ∇w⟫` for every
`w ∈ H¹₀(Ω)` and `G ∈ L^q(Ω; ℝⁿ)` has `∇v ∈ L^q(Ω)`, with

`‖∇v‖_q ≤ (λ / Λ²) (2 K) ^ θ / (1 - (2 K) ^ θ √(1 - (λ / Λ)²)) ‖G‖_q`.

The smallness condition holds for every `θ` close enough to `0`, that is for every `q > 2` close
enough to `2`, and the admissible range shrinks to `q = 2` as `Λ / λ → ∞`. -/
theorem memLp_gradient_and_eLpNorm_le_of_regular_laplacian (hfin : mu Omega ≠ ∞) {s : ℝ≥0∞}
    (hs : 2 ≤ s) {K : ℝ≥0}
    (hLap : ∀ (w : W1p0 mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp G s (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (w : W1p mu Omega 2)) s (mu.restrict Omega) ≤
        K * eLpNorm G s (mu.restrict Omega))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {q : ℝ≥0∞} (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    (hsmall : (2 * K) ^ θ * √(1 - (lam / Lam) ^ 2) < 1) {v : W1p0 mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hG : MemLp G q (mu.restrict Omega))
    (hv : ∀ w : W1p0 mu Omega 2, energyFormH1 a 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
      ∫ x in Omega, ⟪G x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) ∧
      eLpNorm (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) ≤
        ENNReal.ofReal (lam / Lam ^ 2 * (2 * K) ^ θ /
          (1 - (2 * K) ^ θ * √(1 - (lam / Lam) ^ 2))) * eLpNorm G q (mu.restrict Omega) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [MemLp, eLpNorm_eq_zero_of_isEmpty, ENNReal.zero_lt_top, zero_le, and_self]
  have hμ : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  have hq2 : 2 ≤ q := le_trans (le_min le_rfl hs) (mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hq).1
  have hG2 : MemLp G 2 (mu.restrict Omega) := hG.mono_exponent hq2
  set P := (gradientRange mu Omega).starProjection
  -- By interpolation, `P` is bounded by `κ = (2 K) ^ θ` in the `L^q` norm.
  set κ : ℝ≥0 := ⟨(2 * K) ^ θ, by positivity⟩
  have hPq (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
      (hf : MemLp f q (mu.restrict Omega)) :
      eLpNorm (P f) q (mu.restrict Omega) ≤ κ * eLpNorm f q (mu.restrict Omega) :=
    eLpNorm_starProjection_gradientRange_le_rpow hfin hs hLap hθ hq (NNReal.coe_mk _ _) f hf
  have hPG : MemLp (P (hG2.toLp G)) q (mu.restrict Omega) :=
    (hPq _ (hG.ae_eq hG2.coeFn_toLp.symm)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (by rw [eLpNorm_congr_ae hG2.coeFn_toLp]; exact hG.eLpNorm_lt_top))
  have hcq : MemLp ((lam / Lam ^ 2) • P (hG2.toLp G)) q (mu.restrict Omega) :=
    (hPG.const_smul (lam / Lam ^ 2)).ae_eq (Lp.coeFn_smul _ _).symm
  have hgeq := gradient_eq_starProjection_contractField_add h ha hG2 hv
  rw [← contractFieldL_apply h ha] at hgeq
  obtain ⟨hmem, hle⟩ := memLp_and_eLpNorm_le_of_eq_apply_contractFieldL_add h ha hfin hq2
    (Submodule.starProjection_norm_le _) hPq hsmall hcq hgeq
  refine ⟨hmem, hle.trans ?_⟩
  -- `‖c‖_q ≤ (λ / Λ²) κ ‖G‖_q` for `c = (λ / Λ²) P G`.
  have hlam : 0 ≤ lam / Lam ^ 2 := div_nonneg h.pos.le (sq_nonneg _)
  have hc : eLpNorm ((lam / Lam ^ 2) • P (hG2.toLp G)) q (mu.restrict Omega) ≤
      ENNReal.ofReal (lam / Lam ^ 2) * (κ * eLpNorm G q (mu.restrict Omega)) := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, Real.eNorm_eq_ofReal hlam]
    gcongr
    simpa only [eLpNorm_congr_ae hG2.coeFn_toLp] using
      hPq _ (hG.ae_eq hG2.coeFn_toLp.symm)
  have hden : 0 < 1 - (2 * K) ^ θ * √(1 - (lam / Lam) ^ 2) := sub_pos.2 hsmall
  calc ENNReal.ofReal (1 - κ * √(1 - (lam / Lam) ^ 2))⁻¹ *
        eLpNorm ((lam / Lam ^ 2) • P (hG2.toLp G)) q (mu.restrict Omega)
      ≤ ENNReal.ofReal (1 - κ * √(1 - (lam / Lam) ^ 2))⁻¹ *
          (ENNReal.ofReal (lam / Lam ^ 2) * (κ * eLpNorm G q (mu.restrict Omega))) := by gcongr
    _ = _ := by
      have hκ : (κ : ℝ) = (2 * K) ^ θ := NNReal.coe_mk _ _
      have h0 : 0 ≤ (1 - κ * √(1 - (lam / Lam) ^ 2))⁻¹ := by rw [hκ]; exact inv_nonneg.2 hden.le
      rw [ENNReal.coe_nnreal_eq κ, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h0,
        ← ENNReal.ofReal_mul (mul_nonneg h0 hlam), hκ, div_eq_mul_inv]
      congr 2
      ring

/-! ### Meyers' estimate below `2` -/

/-- **The estimate below `2` against `H¹₀(Ω)` test functions.** Under the hypotheses of
`TauCeti.PDE.memLp_gradient_and_eLpNorm_le_of_regular_laplacian`, every `u ∈ W^{1,p}_0(Ω)` with
`∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` satisfies Meyers'
estimate, by duality from the estimate above `2` for the transposed coefficients. -/
private theorem eLpNorm_gradient_le_of_regular_laplacian_of_forall_memLp_gradient
    (hfin : mu Omega ≠ ∞) {s : ℝ≥0∞} (hs : 2 ≤ s) {K : ℝ≥0}
    (hLap : ∀ (w : W1p0 mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp G s (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (w : W1p mu Omega 2)) s (mu.restrict Omega) ≤
        K * eLpNorm G s (mu.restrict Omega))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    (hsmall : (2 * K) ^ θ * √(1 - (lam / Lam) ^ 2) < 1)
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p}
    (hu : ∀ v : W1p0 mu Omega 2,
      MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) →
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
        (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
      ENNReal.ofReal (lam / Lam ^ 2 * (2 * K) ^ θ /
        (1 - (2 * K) ^ θ * √(1 - (lam / Lam) ^ 2))) * eLpNorm F p (mu.restrict Omega) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [eLpNorm_eq_zero_of_isEmpty, zero_le]
  refine eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose h ha hfin
    (fun v g _ hgq hv => ?_) hu
  -- The adjoint problem `-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ` is the problem for `aᵀ` with datum `-g`.
  have hv' (w : W1p0 mu Omega 2) : energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p mu Omega 2)
      (w : W1p mu Omega 2) =
        ∫ x in Omega, ⟪(-g) x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu := by
    simp only [hv w, Pi.neg_apply, inner_neg_left, integral_neg]
  have h' := memLp_gradient_and_eLpNorm_le_of_regular_laplacian hfin hs hLap h.transpose
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha) hθ hq hsmall hgq.neg hv'
  rwa [eLpNorm_neg] at h'

omit [DecidableEq ι] in
/-- The gradients of `W^{1,q}_0(Ω)` form a closed subspace of `L^q(Ω; ℝⁿ)` when `Ω` has finite
measure: by the Poincaré inequality, gradients converging in `L^q` come from functions converging
in `W^{1,q}_0(Ω)`. -/
private theorem isClosed_gradient_w1p0Submodule [Nonempty ι] (hfin : mu Omega ≠ ∞) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    IsClosed ((((w1p0Submodule mu Omega q).toSubmodule.map
      (W1p.gradient (mu := mu) (Omega := Omega) (p := q)).toLinearMap :
        Submodule ℝ (Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega)))) :
          Set (Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega))) := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨g', hg', hlim⟩ := mem_closure_iff_seq_limit.1 hg
  choose u hu hug using hg'
  simp only [ContinuousLinearMap.coe_coe] at hug
  obtain ⟨v, hv, hlimv⟩ := W1p.exists_mem_w1p0Submodule_tendsto_of_cauchySeq_gradient hq hfin hu
    (by simpa only [hug] using hlim.cauchySeq)
  refine ⟨v, hv, tendsto_nhds_unique ((W1p.gradient.continuous.tendsto v).comp hlimv) ?_⟩
  simpa only [Function.comp_def, hug] using hlim

omit [DecidableEq ι] in
/-- **The projection lands in the gradients of `W^{1,q}_0(Ω)`.** Suppose that the `H¹₀(Ω)`
solution of `-Δw = -div G` has the gradient of an element of `W^{1,s}_0(Ω)` and
`‖∇w‖_s ≤ K ‖G‖_s` for every `G ∈ L² ∩ Lˢ`. For `1 / q = (1 - θ) / 2 + θ / s` and
`f ∈ L² ∩ L^q`, the projection of `f` onto the closure of the gradients of `H¹₀(Ω)` is then the
gradient of an element of `W^{1,q}_0(Ω)`. This holds for indicator functions of sets of finite
measure, which lie in `Lˢ ⊆ L^q`, and passes to `L^q` limits: the projection is bounded in `L^q`
and the gradients of `W^{1,q}_0(Ω)` are closed. -/
private theorem exists_gradient_ae_eq_starProjection_gradientRange [Nonempty ι]
    (hfin : mu Omega ≠ ∞) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 2 ≤ s) {K : ℝ≥0}
    (hLap : ∀ (w : W1p0 mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp G s (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∃ w' : W1p0 mu Omega s, W1p.gradient (w' : W1p mu Omega s) =ᵐ[mu.restrict Omega]
          W1p.gradient (w : W1p mu Omega 2)) ∧
        eLpNorm (W1p.gradient (w : W1p mu Omega 2)) s (mu.restrict Omega) ≤
          K * eLpNorm G s (mu.restrict Omega))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f q (mu.restrict Omega)) :
    ∃ w : W1p0 mu Omega q, W1p.gradient (w : W1p mu Omega q) =ᵐ[mu.restrict Omega]
      (gradientRange mu Omega).starProjection f := by
  have hμ : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  have hqs := mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hq
  have hq2 : 2 ≤ q := le_trans (le_min le_rfl hs) hqs.1
  have hqs' : q ≤ s := hqs.2.trans (max_le hs le_rfl)
  have hqtop : q ≠ ∞ := by
    refine ENNReal.inv_ne_zero.1 (hq ▸ (lt_of_lt_of_le ?_ le_self_add).ne')
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith [hθ.2])).ne' (by simp)
  set P := (gradientRange mu Omega).starProjection
  have hPq := eLpNorm_starProjection_gradientRange_le_rpow hfin hs
    (fun w G hG hw => (hLap w G hG hw).2) hθ hq (κ := ⟨(2 * K) ^ θ, by positivity⟩)
    (NNReal.coe_mk _ _)
  set V := (w1p0Submodule mu Omega q).toSubmodule.map
    (W1p.gradient (mu := mu) (Omega := Omega) (p := q)).toLinearMap
  -- `P`, read on `L^q`, maps every `g ∈ L^q` into `V`.
  have key : ∀ g, P.restrictExponent hq2 hPq g ∈ V := by
    refine Lp.induction hqtop (fun g => P.restrictExponent hq2 hPq g ∈ V) (fun c t ht hμt => ?_)
      (fun g g' _ _ _ hg hg' => by rw [map_add]; exact V.add_mem hg hg')
      ((isClosed_gradient_w1p0Submodule hfin hqtop).preimage (ContinuousLinearMap.continuous _))
    -- For an indicator datum the Laplace solution lies in `W^{1,s}_0(Ω) ⊆ W^{1,q}_0(Ω)`.
    obtain ⟨w, hw, hPw⟩ := exists_starProjection_gradientRange_eq hfin
      (indicatorConstLp 2 ht hμt.ne c)
    obtain ⟨⟨w', hw'⟩, -⟩ := hLap w _ ((memLp_indicator_const s ht.nullMeasurableSet c
      (Or.inr hμt.ne)).ae_eq indicatorConstLp_coeFn.symm) hw
    refine ⟨W1p.ofExponentLE hqs' w', W1p.ofExponentLE_mem_w1p0Submodule hqs' w'.property,
      Lp.ext ?_⟩
    rw [ContinuousLinearMap.coe_coe, W1p.coeFn_gradient_ofExponentLE]
    refine hw'.trans ?_
    rw [← hPw]
    refine P.coeFn_restrictExponent_ae_eq hq2 hPq _ _ (indicatorConstLp_coeFn.trans ?_)
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicatorConstLp_coeFn.symm
  obtain ⟨w, hw, hwP⟩ := key (hf.toLp f)
  rw [ContinuousLinearMap.coe_coe] at hwP
  refine ⟨⟨w, hw⟩, ?_⟩
  change ⇑(W1p.gradient w) =ᵐ[mu.restrict Omega] _
  rw [hwP]
  exact (P.coeFn_restrictExponent_ae_eq hq2 hPq f _ hf.coeFn_toLp.symm).symm


omit [DecidableEq ι] in
/-- **The `W^{1,q}_0(Ω)` test class on a domain where the Laplace problem is regular.** Let `Ω`
have finite measure, and suppose that the Dirichlet problem for the Laplacian is regular in
`W^{1,s}_0(Ω)` for some `s ≥ 2`, with constant `K`: whenever `w ∈ H¹₀(Ω)` solves `-Δw = -div G`
weakly with `G ∈ Lˢ(Ω; ℝⁿ)`, `w` has the gradient of an element of `W^{1,s}_0(Ω)` and
`‖∇w‖_s ≤ K ‖G‖_s`. Let `0 < θ < 1` and `1 / q = (1 - θ) / 2 + θ / s`. A function `u ∈ W^{1,p}(Ω)`
satisfies `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)` exactly when it satisfies
`∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)`: every such `v` has the
gradient of an element of `W^{1,q}_0(Ω)`, by interpolation between `L²` and `Lˢ`.

Regularity of the Laplace problem in `W^{1,s}_0(Ω)`, rather than only the bound on `∇w`, is needed
here. On the punctured disc `B(0, 1) \ {0}` of `ℝ²`, `H¹₀(Ω)` is `H¹₀` of the disc, so the bound
on `∇w` holds; but a smooth function compactly supported in `B(0, 1)` with value `1` at `0` lies
in `H¹₀(Ω)` with `∇v ∈ L^q` for every `q`, and not in `W^{1,q}_0(Ω)` for `q > 2`, and the two test
classes differ. -/
theorem forall_energyFormIntegral_eq_iff_of_regular_laplacian [Nonempty ι] (hfin : mu Omega ≠ ∞)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 2 ≤ s) {K : ℝ≥0}
    (hLap : ∀ (w : W1p0 mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp G s (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∃ w' : W1p0 mu Omega s, W1p.gradient (w' : W1p mu Omega s) =ᵐ[mu.restrict Omega]
          W1p.gradient (w : W1p mu Omega 2)) ∧
        eLpNorm (W1p.gradient (w : W1p mu Omega 2)) s (mu.restrict Omega) ≤
          K * eLpNorm G s (mu.restrict Omega))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : W1p mu Omega p) :
    (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u)
        (jetField (v : W1p mu Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ↔
      ∀ v : W1p0 mu Omega 2, MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient u x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  have hμ : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  have hq2 : 2 ≤ q := le_trans (le_min le_rfl hs) (mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hq).1
  -- Two test functions with the same gradient give the same equation.
  have key {r t : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ t)] (v : W1p mu Omega r) (w : W1p mu Omega t)
      (hvw : W1p.gradient v =ᵐ[mu.restrict Omega] W1p.gradient w)
      (hw : ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu) :
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu := by
    have h1 : ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu =
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂mu :=
      integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    have h2 : ∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu :=
      integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    rw [h1, h2, hw]
  simp only [energyFormIntegral_jetField_eq_setIntegral]
  refine ⟨fun hu v hvq => ?_, fun hu v => ?_⟩
  · -- `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` has the gradient `P ∇v` of an element of `W^{1,q}_0(Ω)`.
    obtain ⟨w, hw⟩ := exists_gradient_ae_eq_starProjection_gradientRange hfin hs hLap hθ hq _ hvq
    rw [Submodule.starProjection_eq_self_iff.2 (gradient_mem_gradientRange v)] at hw
    exact key _ _ hw.symm (hu w)
  · -- `v ∈ W^{1,q}_0(Ω)` lies in `H¹₀(Ω)`, with the same gradient.
    have hv2 := hu ⟨_, W1p.ofExponentLE_mem_w1p0Submodule hq2 v.property⟩
      (by rw [W1p.coeFn_gradient_ofExponentLE]; exact Lp.memLp _)
    exact key _ (W1p.ofExponentLE hq2 (v : W1p mu Omega q))
      (by rw [W1p.coeFn_gradient_ofExponentLE]) hv2

/-- **Meyers' global estimate below `2` on a domain where the Laplace problem is regular.** Let
`Ω` have finite measure, and suppose that the Dirichlet problem for the Laplacian is regular in
`W^{1,s}_0(Ω)` for some `s ≥ 2`, with constant `K`: whenever `w ∈ H¹₀(Ω)` solves `-Δw = -div G`
weakly with `G ∈ Lˢ(Ω; ℝⁿ)`, `w` has the gradient of an element of `W^{1,s}_0(Ω)` and
`‖∇w‖_s ≤ K ‖G‖_s`. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, not
necessarily symmetric, let `0 < θ < 1`, `1 / q = (1 - θ) / 2 + θ / s`, let `p` be the conjugate
exponent of `q`, and suppose that `(2 K) ^ θ √(1 - (λ / Λ)²) < 1`. Then every `u ∈ W^{1,p}_0(Ω)`
solving `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ W^{1,q}_0(Ω)` satisfies

`‖∇u‖_p ≤ (λ / Λ²) (2 K) ^ θ / (1 - (2 K) ^ θ √(1 - (λ / Λ)²)) ‖F‖_p`.

This is the a priori estimate of the `W^{1,p}` theory of the Dirichlet problem below `2`, by
duality from the estimate above `2` for the transposed coefficients
(`TauCeti.PDE.memLp_gradient_and_eLpNorm_le_of_regular_laplacian`), with the test class of
`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_regular_laplacian`. -/
theorem eLpNorm_gradient_le_of_regular_laplacian (hfin : mu Omega ≠ ∞) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs : 2 ≤ s) {K : ℝ≥0}
    (hLap : ∀ (w : W1p0 mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp G s (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∃ w' : W1p0 mu Omega s, W1p.gradient (w' : W1p mu Omega s) =ᵐ[mu.restrict Omega]
          W1p.gradient (w : W1p mu Omega 2)) ∧
        eLpNorm (W1p.gradient (w : W1p mu Omega 2)) s (mu.restrict Omega) ≤
          K * eLpNorm G s (mu.restrict Omega))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    (hsmall : (2 * K) ^ θ * √(1 - (lam / Lam) ^ 2) < 1)
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p}
    (hu : ∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (u : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) :
    eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
      ENNReal.ofReal (lam / Lam ^ 2 * (2 * K) ^ θ /
        (1 - (2 * K) ^ θ * √(1 - (lam / Lam) ^ 2))) * eLpNorm F p (mu.restrict Omega) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [eLpNorm_eq_zero_of_isEmpty, zero_le]
  exact eLpNorm_gradient_le_of_regular_laplacian_of_forall_memLp_gradient hfin hs
    (fun w G hG hw => (hLap w G hG hw).2) h ha hθ hq hsmall
    ((forall_energyFormIntegral_eq_iff_of_regular_laplacian hfin hs hLap hθ hq a F _).1 hu)

/-- **The `W^{1,p}` Dirichlet problem below `2` on a domain where the Laplace problem is
regular.** Under the hypotheses of `TauCeti.PDE.eLpNorm_gradient_le_of_regular_laplacian`, for
every `F ∈ Lᵖ(Ω; ℝⁿ)`, which need not be square integrable, the Dirichlet problem
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω` has exactly one solution `u ∈ W^{1,p}_0(Ω)` in the
sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`; its gradient obeys the estimate
of `TauCeti.PDE.eLpNorm_gradient_le_of_regular_laplacian`. This is Meyers' Theorem 1 below `2`. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_regular_laplacian [Nonempty ι]
    (hfin : mu Omega ≠ ∞) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 2 ≤ s) {K : ℝ≥0}
    (hLap : ∀ (w : W1p0 mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp G s (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, ∫ x in Omega,
          ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∃ w' : W1p0 mu Omega s, W1p.gradient (w' : W1p mu Omega s) =ᵐ[mu.restrict Omega]
          W1p.gradient (w : W1p mu Omega 2)) ∧
        eLpNorm (W1p.gradient (w : W1p mu Omega 2)) s (mu.restrict Omega) ≤
          K * eLpNorm G s (mu.restrict Omega))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    (hsmall : (2 * K) ^ θ * √(1 - (lam / Lam) ^ 2) < 1)
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : MemLp F p (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega p, ∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (u : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu := by
  have hq2 : 2 ≤ q := le_trans (le_min le_rfl hs) (mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hq).1
  have hLap₀ := fun w G hG hw => (hLap w G hG hw).2
  refine (existsUnique_congr fun u =>
    forall_energyFormIntegral_eq_iff_of_regular_laplacian hfin hs hLap hθ hq a F _).2 ?_
  exact existsUnique_forall_setIntegral_matrixBilinearForm_eq_of_eLpNorm_gradient_le
    (ENNReal.HolderConjugate.le_two hq2) hfin h ha ENNReal.ofReal_ne_top
    (fun _ _ hu => eLpNorm_gradient_le_of_regular_laplacian_of_forall_memLp_gradient hfin hs hLap₀
      h ha hθ hq hsmall hu) hF

end TauCeti.PDE
