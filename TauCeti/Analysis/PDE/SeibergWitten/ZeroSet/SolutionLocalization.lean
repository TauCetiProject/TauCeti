/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.FlatChart
public import TauCeti.Analysis.PDE.SeibergWitten.NormSqGradient
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization

import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac

/-!
# Zero localization for solutions of the large-parameter equations in a flat chart

Taubes's zero localization
(`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`) and his off-zero
bound (`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`) are proved in
a flat chart `V` for a family of fields `(b i, α i 0 u₀ + α i 1 u₁)` solving the large-parameter
equations, but they also take as hypotheses three pointwise inequalities for the canonical-line
coefficient `α = α i 0`, stated with auxiliary functions `da`, `db` and `q`: the projected
Weitzenböck inequality for `|α|²`, the gradient inequality for `|α|²` against `∂bar_a α`, and a
bound on `∂bar_a α`. This file derives all three from the equations when `u₀` is a unit spinor of
the canonical line and `u₁` a unit spinor of the complementary line, with
`da = (∑ₖ |∇_{eₖ} α|²)^(1/2)`, `db = (∑ₖ |∇_{eₖ} β|²)^(1/2)` for `β = α i 1`, and
`q = (∑ₖ |∂bar_a α (eₖ)|²)^(1/2)`.

* **The Weitzenböck inequality.** The field `χ = α u₀ + β u₁` has the components `P_α χ = α u₀`
  and `P_β χ = β u₁`, and the Dirac and curvature equations give Taubes's projected inequality
  for `|P_α χ|²` (`TauCeti.SeibergWitten.abs_neg_laplacian_norm_sq_div_two_add_le_canonical`),
  which in the coefficients reads

  `|-Δ |α|² / 2 + ∑ₖ |∇_{eₖ} α|² + (r / 4) (|α|² + |β|² - 1) |α|²|`
  `  ≤ (√2 / 2) |η| |α| (|α| + |β|)`

  (`TauCeti.SeibergWitten.`
  `abs_neg_laplacian_norm_sq_div_two_add_le_of_cliffordProjection_eq_zero`).
* **The gradient inequality** needs no equation
  (`TauCeti.SeibergWitten.two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq`).
* **The bound on `∂bar_a α`.** Clifford multiplication on the canonical line sees only the
  antilinear part of `∇_a α`, so the Dirac equation `D (α u₀) = -D (β u₁)` gives
  `|∂bar_a α| ≤ (∑ₖ |∇_{eₖ} β|²)^(1/2)`
  (`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero`, with `u₀` constant).
  Hence `q² ≤ 4 ∑ₖ |∇_{eₖ} β|²`
  (`TauCeti.SeibergWitten.sum_norm_covariantDBar_sq_le_of_sum_smul_ι_apply_eq_zero`), and Taubes's
  coarse gradient bound `|∇_a α|² + r |∇β|² ≤ C r max (1 - |α|²) 0 + C` makes `q² ≤ 8 C` once
  `r ≥ 1`.

With these, Taubes's zero localization holds for every family of solutions of the large-parameter
equations with bounded forcing, bounds in every order on the fields blown up about every centre,
Taubes's coarse bounds and his quadratic bound on the defect energy of balls, with constants
uniform over the family (`TauCeti.SeibergWitten.`
`exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero`), and so
does his off-zero bound (`TauCeti.SeibergWitten.`
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_cliffordProjection_eq_zero`). The
members of the family with `r i < 1` play no role, since the conclusions concern large `r i` only.

## Main results

* `TauCeti.SeibergWitten.abs_neg_laplacian_norm_sq_div_two_add_le_of_cliffordProjection_eq_zero`:
  Taubes's projected Weitzenböck inequality for the canonical-line coefficient.
* `TauCeti.SeibergWitten.sum_norm_covariantDBar_sq_le_of_sum_smul_ι_apply_eq_zero`: the bound
  on `∂bar_a α` by the covariant derivative of the complementary coefficient.
* `TauCeti.SeibergWitten.`
  `exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero`:
  Taubes's zero localization at every threshold `σ < 1`, uniformly over a family of solutions.
* `TauCeti.SeibergWitten.`
  `exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_cliffordProjection_eq_zero`:
  Taubes's off-zero bound, uniformly over a family of solutions.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 2 and 4.
-/

public section

open CliffordAlgebra Filter InnerProductSpace Laplacian Metric Module MeasureTheory Set
open scoped Gradient Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance instFiniteDimensionalSolutionLocalization : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {w : Fin 2 → positiveHalfSpinors o ρ}
  (hw : cliffordProjection o ρ J.kahlerForm (w 0) = w 0) (hw₁ : ‖w 0‖ = 1)
  (hw' : cliffordProjection o ρ J.kahlerForm (w 1) = 0) (hw₁' : ‖w 1‖ = 1)

/-! ### The pointwise inequalities -/

omit [FiniteDimensional ℂ W] in
/-- The flat Dirac operator of `∑ⱼ αⱼ wⱼ` for constant spinors `wⱼ` is
`∑ₖ ∑ⱼ (∇_a αⱼ)(eₖ) c(eₖ) wⱼ`. -/
private theorem flatDirac_sum_smul {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ} {x : V}
    (hα : ∀ j, DifferentiableAt ℝ (α j) x) :
    flatDirac ρ b (fun y ↦ ((∑ j, α j y • w j : positiveHalfSpinors o ρ) : W)) x =
      ∑ k, ∑ j, covariantDeriv b (α j) x (e k) • ρ (ι Q (e k)) (w j : W) := by
  have hsum : (fun y ↦ ((∑ j, α j y • w j : positiveHalfSpinors o ρ) : W)) =
      (fun y ↦ α 0 y • (w 0 : W)) + fun y ↦ α 1 y • (w 1 : W) := by
    ext y
    simp [Fin.sum_univ_two]
  rw [hsum, flatDirac_add ρ ((hα 0).smul_const _) ((hα 1).smul_const _),
    flatDirac_smul_const ρ (hα 0) _ e, flatDirac_smul_const ρ (hα 1) _ e,
    ← Finset.sum_add_distrib]
  simp [Fin.sum_univ_two]

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' in
/-- **Taubes's projected Weitzenböck inequality for the canonical-line coefficient.** Let `e` be a
positively oriented unitary frame of `V`, `J e₀ = e₁` and `J e₂ = e₃`, and let `u₀ = w 0` and
`u₁ = w 1` be unit spinors of the canonical line and of its complement. If `(b, α 0 u₀ + α 1 u₁)`
solves the Dirac equation near `x` and the large-parameter curvature equation with symplectic form
`J.kahlerForm` and forcing `η` at `x`, at a parameter `r ≥ 0`, then at `x`

`|-Δ |α 0|² / 2 + ∑ₖ |∇_{eₖ} α 0|² + (r / 4) (|α 0|² + |α 1|² - 1) |α 0|²|
  ≤ (√2 / 2) |η| |α 0| (|α 0| + |α 1|)`. -/
theorem abs_neg_laplacian_norm_sq_div_two_add_le_of_cliffordProjection_eq_zero
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ} {x : V} {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hα : ∀ j, ContDiffAt ℝ 2 (α j) x) (hb : DifferentiableAt ℝ b x) (hr : 0 ≤ r)
    (hD : ∀ᶠ y in 𝓝 x,
      ∑ k, ∑ j, covariantDeriv b (α j) y (e k) • ρ (ι Q (e k)) (w j : W) = 0)
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
        (((√r : ℝ) : ℂ) • ∑ j, α j x • w j) : ⋀[ℝ]^2 V) - η) :
    |-Δ (fun y ↦ ‖α 0 y‖ ^ 2) x / 2 + ∑ k, ‖covariantDeriv b (α 0) x (e k)‖ ^ 2 +
        r / 4 * (‖α 0 x‖ ^ 2 + ‖α 1 x‖ ^ 2 - 1) * ‖α 0 x‖ ^ 2| ≤
      √2 / 2 * ‖η‖ * ‖α 0 x‖ * (‖α 0 x‖ + ‖α 1 x‖) := by
  set χ : V → positiveHalfSpinors o ρ := fun y ↦ ∑ j, α j y • w j with hχ_def
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he
  have hω₂ : ‖J.kahlerForm‖ ^ 2 = 2 := AlmostComplexStructure.norm_kahlerForm_sq_eq_two
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)
  -- The two components of `χ` are `α 0 u₀` and `α 1 u₁`.
  have hPα (y : V) : cliffordProjection o ρ J.kahlerForm (χ y) = α 0 y • w 0 := by
    simp [hχ_def, Fin.sum_univ_two, hw, hw']
  have hPβ (y : V) : cliffordProjection o ρ (-J.kahlerForm) (χ y) = α 1 y • w 1 := by
    rw [cliffordProjection_neg_apply, hPα]
    simp [hχ_def, Fin.sum_univ_two]
  have hχ : ContDiffAt ℝ 2 χ x := ContDiffAt.sum fun j _ ↦ (hα j).smul contDiffAt_const
  -- The coefficients are differentiable near `x`, where the Dirac equation holds.
  have hαx : ∀ᶠ y in 𝓝 x, ∀ j, DifferentiableAt ℝ (α j) y := Filter.eventually_all.2 fun j ↦
    ((hα j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hD' : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0 :=
    (hD.and hαx).mono fun y hy ↦ (flatDirac_sum_smul hy.2).trans hy.1
  have hF' : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
      o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • J.kahlerForm - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η := by
    rw [hF, quadraticTwoForm_smul, Submodule.coe_smul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hr]
  have H := abs_neg_laplacian_norm_sq_div_two_add_le_canonical o hQ hkl hρ h₂ hω hω₂ hχ hb hD'
    hF' e
  have hnorm₀ (y : V) : ‖cliffordProjection o ρ J.kahlerForm (χ y)‖ = ‖α 0 y‖ := by
    rw [hPα, norm_smul, hw₁, mul_one]
  have hnorm₁ : ‖cliffordProjection o ρ (-J.kahlerForm) (χ x)‖ = ‖α 1 x‖ := by
    rw [hPβ, norm_smul, hw₁', mul_one]
  have hcov (k : Fin 4) : ‖covariantDeriv b (fun y ↦ cliffordProjection o ρ J.kahlerForm (χ y)) x
      (e k)‖ = ‖covariantDeriv b (α 0) x (e k)‖ := by
    simp_rw [hPα]
    rw [covariantDeriv_smul_const ((hα 0).differentiableAt (by norm_num)),
      norm_smul, hw₁, mul_one]
  simp_rw [hnorm₀, hnorm₁, hcov] at H
  exact H

include h₀ h₂₃ hQ hρ hw hw₁ hw₁' in
/-- **The Dirac equation bounds `∂bar_a α` by the covariant derivative of the complementary
coefficient.** Let `e` be a unitary frame of `V`, `J e₀ = e₁` and `J e₂ = e₃`, and let `u₀ = w 0`
be a unit spinor of the canonical line and `u₁ = w 1` a unit spinor. If `(b, α 0 u₀ + α 1 u₁)`
solves the Dirac equation at `x`, written in the frame, then the `J`-antilinear part of
`∇_a (α 0)` satisfies `∑ₖ |∂bar_a (α 0) (eₖ)|² ≤ 4 ∑ₖ |∇_{eₖ} (α 1)|²` at `x`. -/
theorem sum_norm_covariantDBar_sq_le_of_sum_smul_ι_apply_eq_zero
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ} {x : V}
    (hD : ∑ k, ∑ j, covariantDeriv b (α j) x (e k) • ρ (ι Q (e k)) (w j : W) = 0) :
    ∑ k, ‖covariantDBar J b (α 0) x (e k)‖ ^ 2 ≤
      4 * ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2 := by
  set L := covariantDeriv b (α 0) x
  set S := ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2
  have hdirac : ∑ k, ρ (ι Q (e k)) (L (e k) • ((w 0 : positiveHalfSpinors o ρ) : W) +
      ((0 : ℂ) • ((0 : V → positiveHalfSpinors o ρ) (e k) : W) +
        covariantDeriv b (α 1) x (e k) • (w 1 : W))) = 0 := by
    simp only [Fin.sum_univ_two] at hD
    simp only [zero_smul, zero_add, map_add, map_smul]
    exact hD
  -- The Dirac equation `∑ₖ c(eₖ) (∇_{eₖ} (α 0) u₀ + ∇_{eₖ} (α 1) u₁) = 0` bounds the antilinear
  -- part of `∇_a (α 0)` by `(∑ₖ |∇_{eₖ} (α 1) u₁|²)^(1/2)`, with no derivative of `u₀`.
  have H := norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero hQ h₀ h₂₃
    (g₁ := (InnerProductSpace.toDual ℝ V).symm (Complex.reCLM.comp L))
    (p := (InnerProductSpace.toDual ℝ V).symm (Complex.imCLM.comp L))
    (fun v ↦ by rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply])
    (fun v ↦ by rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      Complex.imCLM_apply])
    hρ hw (by rw [Submodule.norm_coe, hw₁]) (θ := 0) (by simp)
    (by simp [twoVectorAlternatingSum_def]) (u := 0) (by simp) (by simp)
    (covariantDBar_apply J b (α 0) x) 0 hdirac
  have hy (k : Fin 4) : ‖covariantDeriv b (α 1) x (e k) • (w 1 : W)‖ =
      ‖covariantDeriv b (α 1) x (e k)‖ := by
    rw [norm_smul, Submodule.norm_coe, hw₁', mul_one]
  simp_rw [hy] at H
  have hS : 0 ≤ S := by positivity
  calc ∑ k, ‖covariantDBar J b (α 0) x (e k)‖ ^ 2
      ≤ ∑ _k : Fin 4, ‖covariantDBar J b (α 0) x‖ ^ 2 := by
        gcongr with k
        simpa [e.orthonormal.1 k] using (covariantDBar J b (α 0) x).le_opNorm (e k)
    _ = 4 * ‖covariantDBar J b (α 0) x‖ ^ 2 := by simp
    _ ≤ 4 * S := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans (Real.sq_sqrt hS).le

include h₀ h₂₃ hQ hρ hw hw₁ hw₁' in
/-- With Taubes's coarse gradient bound
`∑ₖ |∇_{eₖ} (α 0)|² + r ∑ₖ |∇_{eₖ} (α 1)|² ≤ C r max (1 - |α 0|²) 0 + C` at a parameter
`r ≥ 1`, the Dirac equation gives `∑ₖ |∂bar_a (α 0) (eₖ)|² ≤ 8 C`. -/
private theorem sum_norm_covariantDBar_sq_le_eight_mul
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ} {x : V} {r C : ℝ} (hr : 1 ≤ r)
    (hD : ∑ k, ∑ j, covariantDeriv b (α j) x (e k) • ρ (ι Q (e k)) (w j : W) = 0)
    (hgrad : ∑ k, ‖covariantDeriv b (α 0) x (e k)‖ ^ 2 +
        r * ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2 ≤ C * r * max (1 - ‖α 0 x‖ ^ 2) 0 + C) :
    ∑ k, ‖covariantDBar J b (α 0) x (e k)‖ ^ 2 ≤ 8 * C := by
  have H := sum_norm_covariantDBar_sq_le_of_sum_smul_ι_apply_eq_zero h₀ h₂₃ hQ hρ hw hw₁ hw₁' hD
  have hmax : max (1 - ‖α 0 x‖ ^ 2) 0 ≤ 1 :=
    max_le (by linarith [sq_nonneg ‖α 0 x‖]) zero_le_one
  have hwp : 0 ≤ max (1 - ‖α 0 x‖ ^ 2) 0 := le_max_right _ _
  have hS₀ : 0 ≤ ∑ k, ‖covariantDeriv b (α 0) x (e k)‖ ^ 2 := by positivity
  have hS₁ : 0 ≤ ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2 := by positivity
  -- The coarse gradient bound forces `C ≥ 0`, and then `∑ₖ |∇_{eₖ} (α 1)|² ≤ 2 C`.
  have hC : 0 ≤ C := by
    have hpos : 0 < r * max (1 - ‖α 0 x‖ ^ 2) 0 + 1 := by nlinarith
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [mul_nonneg (zero_le_one.trans hr) hS₁]
  have hdb : r * ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2 ≤ r * (2 * C) := by
    have hCr : 0 ≤ C * r := mul_nonneg hC (zero_le_one.trans hr)
    linarith [mul_le_mul_of_nonneg_left hmax hCr, mul_le_mul_of_nonneg_left hr hC]
  have := le_of_mul_le_mul_left hdb (zero_lt_one.trans_le hr)
  linarith

/-! ### Uniform localization for families of solutions -/

section Uniform

variable [MeasurableSpace V] {μ : Measure V} {I : Type*}
  {h r : I → ℝ} {b : I → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : I → Fin 2 → V → ℂ}
  {η : I → V → ⋀[ℝ]^2 V} {C c₀ σ₀ : ℝ}
  (hh : ∀ i, 0 < h i) (hr : ∀ i, h i ^ 2 * r i = 1 / 2)
  (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hα : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (α i j))
  (hD : ∀ i y, ∑ k, ∑ j, covariantDeriv (b i) (α i j) y (e k) • ρ (ι Q (e k)) (w j : W) = 0)
  (hF : ∀ i y,
    (alternatingFormEquiv V 2).symm (-extDeriv (b i) y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y)) =
      (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
        (((√(r i) : ℝ) : ℂ) • ∑ j, α i j y • w j) : ⋀[ℝ]^2 V) - η i y)
  (hη : ∃ K, ∀ i y, ‖η i y‖ ≤ K)
  (hFb : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
    ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h i • b i (x + h i • z)) z‖ ≤ A)
  (hcov : ∀ m R, ∃ C, ∀ i j x, ∀ z ∈ ball (0 : V) R,
    ‖iteratedCovariantDeriv (fun z ↦ h i • b i (x + h i • z))
      (fun z ↦ α i j (x + h i • z)) m z‖ ≤ C)
  (hβ : ∀ i y, ‖α i 1 y‖ ^ 2 ≤ C / r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C / r i ^ 2)
  (hgrad : ∀ i y, ∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2 +
      r i * ∑ k, ‖covariantDeriv (b i) (α i 1) y (e k)‖ ^ 2 ≤
    C * r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C)
  (hup : ∀ i y, ‖α i 0 y‖ ^ 2 ≤ 1 + C / r i)
  (hσ₀ : 0 < σ₀)
  (hbound : ∀ i x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
    defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤ ENNReal.ofReal (C * σ ^ 2))

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hr hb hα hD hF hβ hgrad hup hbound in
/-- The hypotheses of the uniform localization theorems of
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization`, for the members of a family of
solutions at parameters `r i ≥ 1`, with the auxiliary functions
`da = (∑ₖ |∇_{eₖ} α 0|²)^(1/2)`, `db = (∑ₖ |∇_{eₖ} α 1|²)^(1/2)` and
`q = (∑ₖ |∂bar_a (α 0) (eₖ)|²)^(1/2)` and the constant `C' = max (max (8 C) (√2 K / 2)) 1`. -/
private theorem uniformLocalization_hypotheses
    (hηK : ∀ i y, ‖η i y‖ ≤ K) :
    let da : I → V → ℝ := fun i y ↦ √(∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2)
    let db : I → V → ℝ := fun i y ↦ √(∑ k, ‖covariantDeriv (b i) (α i 1) y (e k)‖ ^ 2)
    let q : I → V → ℝ := fun i y ↦ √(∑ k, ‖covariantDBar J (b i) (α i 0) y (e k)‖ ^ 2)
    let C' := max (max (8 * C) (√2 / 2 * K)) 1
    (∀ i y, -(C' * ‖α i 0 y‖ * (db i y + ‖α i 0 y‖ + ‖α i 1 y‖)) ≤
      -Δ (fun y ↦ ‖α i 0 y‖ ^ 2) y / 2 + da i y ^ 2 +
        r i / 4 * (‖α i 0 y‖ ^ 2 + ‖α i 1 y‖ ^ 2 - 1) * ‖α i 0 y‖ ^ 2) ∧
    (∀ i y, ∀ ε > 0, 2 * ‖α i 0 y‖ ^ 2 * ((1 - ε) * da i y ^ 2 -
      (2 + 18 / ε) * q i y ^ 2) ≤ ‖∇ (fun y ↦ ‖α i 0 y‖ ^ 2) y‖ ^ 2) ∧
    (∀ i y, ‖α i 1 y‖ ^ 2 ≤ C' / r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C' / r i ^ 2) ∧
    (∀ i y, da i y ^ 2 + r i * db i y ^ 2 ≤ C' * r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C') ∧
    (∀ i y, ‖α i 0 y‖ ^ 2 ≤ 1 + C' / r i) ∧
    (∀ i, 1 ≤ r i → ∀ y, q i y ^ 2 ≤ C') ∧ 1 ≤ C' ∧
    (∀ i x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤ ENNReal.ofReal (C' * σ ^ 2)) := by
  intro da db q C'
  have h8C : 8 * C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hKC : √2 / 2 * K ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  have h1C : 1 ≤ C' := le_max_right _ _
  have hCC' : C ≤ C' := by
    rcases le_total 0 C with _ | _ <;> linarith
  have hr₀ (i : I) : 0 < r i := pos_of_sq_mul_eq (hr i)
  have hsq {S : ℝ} (hS : 0 ≤ S) : √S ^ 2 = S := Real.sq_sqrt hS
  have hda (i y) : da i y ^ 2 = ∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2 :=
    hsq (by positivity)
  have hdb (i y) : db i y ^ 2 = ∑ k, ‖covariantDeriv (b i) (α i 1) y (e k)‖ ^ 2 :=
    hsq (by positivity)
  have hq (i y) : q i y ^ 2 = ∑ k, ‖covariantDBar J (b i) (α i 0) y (e k)‖ ^ 2 :=
    hsq (by positivity)
  refine ⟨fun i y ↦ ?_, fun i y ε hε ↦ ?_, fun i y ↦ ?_, fun i y ↦ ?_, fun i y ↦ ?_,
    fun i hi y ↦ ?_, h1C, ?_⟩
  · -- The projected Weitzenböck inequality, from the equations.
    have H := abs_neg_laplacian_norm_sq_div_two_add_le_of_cliffordProjection_eq_zero hkl he h₀ h₂₃
      hQ h₂ hρ hw hw₁ hw' hw₁' (fun j ↦ (hα i j).contDiffAt.of_le (by norm_num))
      ((hb i).differentiable (by norm_num)).differentiableAt (hr₀ i).le
      (.of_forall fun y ↦ hD i y) (hF i y)
    rw [hda]
    have hK : √2 / 2 * ‖η i y‖ ≤ C' :=
      (mul_le_mul_of_nonneg_left (hηK i y) (by positivity)).trans hKC
    have h₁ : 0 ≤ ‖α i 0 y‖ * (‖α i 0 y‖ + ‖α i 1 y‖) := by positivity
    have h₂' : 0 ≤ C' * ‖α i 0 y‖ * db i y :=
      mul_nonneg (mul_nonneg (zero_le_one.trans h1C) (norm_nonneg _))
        (Real.sqrt_nonneg _)
    nlinarith [neg_abs_le (-Δ (fun y ↦ ‖α i 0 y‖ ^ 2) y / 2 +
      ∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2 +
        r i / 4 * (‖α i 0 y‖ ^ 2 + ‖α i 1 y‖ ^ 2 - 1) * ‖α i 0 y‖ ^ 2),
      mul_le_mul_of_nonneg_right hK h₁]
  · -- The gradient inequality, which needs no equation.
    rw [hda, hq]
    exact two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq J
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃) e (b i)
      (((hα i 0).differentiable (by simp)).differentiableAt) hε
  · have := (hr₀ i).le
    exact (hβ i y).trans (by gcongr)
  · have := (hr₀ i).le
    rw [hda, hdb]
    exact (hgrad i y).trans (by gcongr)
  · have := (hr₀ i).le
    exact (hup i y).trans (by gcongr)
  · rw [hq]
    exact (sum_norm_covariantDBar_sq_le_eight_mul h₀ h₂₃ hQ hρ hw hw₁ hw₁' hi (hD i y)
      (hgrad i y)).trans h8C
  · exact fun i x σ h₁ h₂ ↦ (hbound i x σ h₁ h₂).trans (ENNReal.ofReal_le_ofReal (by gcongr))

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hσ₀
  hbound

/-- **Taubes's zero localization for solutions, uniformly over a family.** Let `e` be a positively
oriented unitary frame of `V`, `J e₀ = e₁` and `J e₂ = e₃`, and let `u₀ = w 0` and `u₁ = w 1` be
unit spinors of the canonical line and of its complement. Let `(b i, ∑ⱼ αᵢⱼ wⱼ)`, `i ∈ I`, be smooth
fields on `V` at parameters `r i`, with `h i > 0` and `h i ^ 2 * r i = 1 / 2`. Suppose that every
member

* solves the Dirac equation and the large-parameter curvature equation with symplectic form
  `ω = J.kahlerForm` and forcing `η i` everywhere, the forcings being bounded by one constant;
* has its fields blown up by `h i` about every centre bounded in every order on every ball, with
  bounds depending only on the order and the radius;
* satisfies Taubes's coarse bounds `|α i 1|² ≤ (C / r) max (1 - |α i 0|²) 0 + C / r²`,
  `∑ₖ |∇_{eₖ} α i 0|² + r ∑ₖ |∇_{eₖ} α i 1|² ≤ C r max (1 - |α i 0|²) 0 + C` and
  `|α i 0|² ≤ 1 + C / r`;
* satisfies Taubes's quadratic bound `E_(r i)(B_σ(x)) ≤ C σ²` on the defect energy for
  `c₀ / √(r i) ≤ σ ≤ σ₀`, about every centre `x`.

Then for every `σ < 1` there are `K > 0` and `r₀` such that, whenever `r i ≥ r₀`, every point `x`
with `|α i 0 (x)|² ≤ σ` lies within distance `K h i` of a zero of `α i 0`. Unlike
`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`, no Weitzenböck,
gradient or `∂bar` inequality is assumed: they follow from the equations. -/
theorem exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero
    [BorelSpace V] [μ.IsAddHaarMeasure] {σ : ℝ} (hσ : σ < 1) :
    ∃ K r₀, 0 < K ∧ ∀ i, r₀ ≤ r i → ∀ x, ‖α i 0 x‖ ^ 2 ≤ σ →
      ∃ z, α i 0 z = 0 ∧ dist x z ≤ K * h i := by
  obtain ⟨K, hK⟩ := hη
  obtain ⟨hW, hG, hβ', hgrad', hup', hq, hC', hbound'⟩ := uniformLocalization_hypotheses hkl he h₀
    h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' (μ := μ) hr hb hα hD hF hβ hgrad hup hbound hK
  -- The members with `r i ≥ 1` satisfy all the hypotheses of the uniform localization.
  obtain ⟨L, r₀, hL, hloc⟩ := exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le hkl he h₀ h₂₃
    hQ h₂ hρ hw hw₁ (μ := μ) (I := {i // 1 ≤ r i}) (r := fun i ↦ r i) (h := fun i ↦ h i)
    (b := fun i ↦ b i) (α := fun i ↦ α i) (η := fun i ↦ η i) (fun i ↦ hh i) (fun i ↦ hr i)
    (fun i ↦ hb i) (fun i ↦ hα i) (fun i ↦ hD i) (fun i ↦ hF i) ⟨K, fun i ↦ hK i⟩
    (fun m R ↦ (hFb m R).imp fun _ hA i ↦ hA i) (fun m R ↦ (hcov m R).imp fun _ hA i ↦ hA i)
    (fun i ↦ hW i) (fun i ↦ hG i) (fun i ↦ hβ' i) (fun i ↦ hgrad' i) (fun i ↦ hup' i)
    (fun i ↦ hq i i.property) hC' hσ₀ (fun i ↦ hbound' i) hσ
  exact ⟨L, max r₀ 1, hL, fun i hi ↦ hloc ⟨i, le_of_max_le_right hi⟩ (le_of_max_le_left hi)⟩

/-- **Taubes's off-zero bound for solutions, uniformly over a family.** Under the hypotheses of
`exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero`, there are
constants `D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point `x`
and every radius `R ≥ 2 h i` such that `α i 0` has no zero within distance less than `R` of `x`,

`max (1 - |α i 0 (x)|²) 0 ≤ D / r i + D exp (-c R / h i)`. -/
theorem exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_cliffordProjection_eq_zero
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, 2 * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      max (1 - ‖α i 0 x‖ ^ 2) 0 ≤ D / r i + D * Real.exp (-(c * R / h i)) := by
  obtain ⟨K, hK⟩ := hη
  obtain ⟨hW, hG, hβ', hgrad', hup', hq, hC', hbound'⟩ := uniformLocalization_hypotheses hkl he h₀
    h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' (μ := μ) hr hb hα hD hF hβ hgrad hup hbound hK
  -- The members with `r i ≥ 1` satisfy all the hypotheses of the uniform off-zero bound.
  obtain ⟨D, c, r₀, hD₀, hc, hoff⟩ := exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp hkl he
    h₀ h₂₃ hQ h₂ hρ hw hw₁ (μ := μ) (I := {i // 1 ≤ r i}) (r := fun i ↦ r i) (h := fun i ↦ h i)
    (b := fun i ↦ b i) (α := fun i ↦ α i) (η := fun i ↦ η i) (fun i ↦ hh i) (fun i ↦ hr i)
    (fun i ↦ hb i) (fun i ↦ hα i) (fun i ↦ hD i) (fun i ↦ hF i) ⟨K, fun i ↦ hK i⟩
    (fun m R ↦ (hFb m R).imp fun _ hA i ↦ hA i) (fun m R ↦ (hcov m R).imp fun _ hA i ↦ hA i)
    (fun i ↦ hW i) (fun i ↦ hG i) (fun i ↦ hβ' i) (fun i ↦ hgrad' i) (fun i ↦ hup' i)
    (fun i ↦ hq i i.property) hC' hσ₀ (fun i ↦ hbound' i)
  exact ⟨D, c, max r₀ 1, hD₀, hc,
    fun i hi ↦ hoff ⟨i, le_of_max_le_right hi⟩ (le_of_max_le_left hi)⟩

end Uniform

end TauCeti.SeibergWitten
