/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation

/-!
# The differentiated equation at a flat boundary

The tangential derivative of a localized Dirichlet solution has zero trace on the half-space.
Its differentiated equation has a scalar `L²` forcing, with the commutator split into the
two terms of the product rule.
-/

public section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace NNReal Gradient

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω H : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

local notation "E" => EuclideanSpace ℝ ι

private theorem exists_norm_le_mul_inner_gradient {c : E → ℝ} {B : ℝ} (hc : ContinuousOn c Ω)
    (hcB : ∀ x ∈ Ω, ‖c x‖ ≤ B) (hB : 0 ≤ B) (u : W1p μ Ω 2) {b : E} (hb : ‖b‖ = 1) :
    ∃ g : Lp ℝ 2 (μ.restrict Ω), (g : E → ℝ) =ᵐ[μ.restrict Ω]
      (fun x => c x * ⟪W1p.gradient u x, b⟫_ℝ) ∧ ‖g‖ ≤ B * ‖u‖ := by
  have hΩm := Ω.isOpen.measurableSet
  let q := (innerSL ℝ b).compLp (W1p.gradient u)
  have hq : (q : E → ℝ) =ᵐ[μ.restrict Ω] fun x => ⟪W1p.gradient u x, b⟫_ℝ := by
    filter_upwards [(innerSL ℝ b).coeFn_compLp (W1p.gradient u)] with x hx
    rw [hx, innerSL_apply_apply, real_inner_comm]
  have hqle : ‖q‖ ≤ ‖u‖ := by
    refine ((innerSL ℝ b).norm_compLp_le (W1p.gradient u)).trans ?_
    rw [innerSL_apply_norm, hb, one_mul]
    exact W1p.norm_gradient_le u
  have hg : MemLp (fun x => c x * q x) 2 (μ.restrict Ω) :=
    (memLp_top_of_bound (hc.aestronglyMeasurable hΩm) B
      ((ae_restrict_mem hΩm).mono hcB)).fun_mul (Lp.memLp q)
  refine ⟨hg.toLp _, hg.coeFn_toLp.trans (hq.mono fun x hx => congrArg (c x * ·) hx), ?_⟩
  have hgle : ‖hg.toLp (fun x => c x * q x)‖ ≤ B * ‖q‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hg.coeFn_toLp, ae_restrict_mem hΩm] with x hx hxΩ
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hcB x hxΩ) (norm_nonneg _)
  exact hgle.trans (mul_le_mul_of_nonneg_left hqle hB)

/-- The scalar forcing of the differentiated equation, expressed as the derivative of the data
plus the two terms of the principal-coefficient commutator. -/
noncomputable def differentiatedPrincipalForcing (a : E → Matrix ι ι ℝ) (τ : E)
    (g : Lp ℝ 2 (μ.restrict Ω)) (u : W1p μ Ω 2) (D : ι → W1p μ Ω 2) (x : E) : ℝ :=
  g x + ∑ i, ∑ j,
    (fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y τ) x (EuclideanSpace.basisFun ι ℝ i) *
        ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ +
      fderiv ℝ (fun y => a y i j) x τ *
        ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ)

/-- The explicit commutator has a uniform `L²` bound in terms of entrywise coefficient derivatives
through order two and the first-order norms of the derivative witnesses. -/
theorem exists_ae_eq_differentiatedPrincipalForcing_and_norm_le {M N : ℝ}
    (hM₀ : 0 ≤ M) (ha : ∀ i j, ContDiffOn ℝ 2 (fun x => a x i j) Ω)
    (hM : ∀ i j k, k ≤ 2 → ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (fun y => a y i j) x‖ ≤ M)
    (τ : E) (g : Lp ℝ 2 (μ.restrict Ω)) (u : W1p μ Ω 2) (D : ι → W1p μ Ω 2)
    (hD : ∀ j, ‖D j‖ ≤ N) :
    ∃ G : Lp ℝ 2 (μ.restrict Ω),
      (G : E → ℝ) =ᵐ[μ.restrict Ω] differentiatedPrincipalForcing a τ g u D ∧
      ‖G‖ ≤ ‖g‖ + (Fintype.card ι : ℝ) ^ 2 * (M * ‖τ‖) * (‖u‖ + N) := by
  let b := EuclideanSpace.basisFun ι ℝ
  let a₁ (i j : ι) (x : E) := fderiv ℝ (fun y => a y i j) x τ
  let a₂ (i j : ι) (x : E) := fderiv ℝ (a₁ i j) x (b i)
  have ha₁ (i j : ι) : ContDiffOn ℝ 1 (a₁ i j) Ω :=
    (ha i j).fderiv_apply_of_isOpen Ω.isOpen le_rfl τ
  have ha₂ (i j : ι) : ContinuousOn (a₂ i j) Ω :=
    ((ha₁ i j).fderiv_apply_of_isOpen Ω.isOpen (m := 0) (by simp) (b i)).continuousOn
  have h₁ (i j : ι) (x : E) (hx : x ∈ Ω) : ‖a₁ i j x‖ ≤ M * ‖τ‖ := by
    refine ((fderiv ℝ (fun y => a y i j) x).le_opNorm τ).trans ?_
    rw [← norm_iteratedFDeriv_one]
    exact mul_le_mul_of_nonneg_right (hM i j 1 (by decide) x hx) (norm_nonneg τ)
  have h₂ (i j : ι) (x : E) (hx : x ∈ Ω) : ‖a₂ i j x‖ ≤ M * ‖τ‖ := by
    have hr := (fderiv ℝ (a₁ i j) x).le_opNorm (b i)
    rw [show ‖b i‖ = 1 by simp [b], mul_one, ← norm_iteratedFDeriv_one] at hr
    refine hr.trans (((ha i j).norm_iteratedFDeriv_fderiv_apply_le (k := 1) Ω.isOpen τ le_rfl hx)
      |>.trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM i j 2 le_rfl x hx) (norm_nonneg τ)
  choose P hP hPn using fun i j => exists_norm_le_mul_inner_gradient (ha₂ i j) (h₂ i j)
    (by positivity) u
    (b := b j) (by simp [b])
  choose Q hQ hQn using fun i j => exists_norm_le_mul_inner_gradient (ha₁ i j).continuousOn
    (h₁ i j) (by positivity) (D j) (b := b i) (by simp [b])
  refine ⟨g + ∑ i, ∑ j, (P i j + Q i j), ?_, ?_⟩
  · filter_upwards [Wkp.ae_value_add_sum_eq (k := 0) g Finset.univ Finset.univ P Q
      ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hP i j).mono
        fun _ hx i _ j _ => by simpa only [Wkp.value_zero] using hx i j)
      ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hQ i j).mono
        fun _ hx i _ j _ => by simpa only [Wkp.value_zero] using hx i j)] with x hx
    simpa only [Wkp.value_zero, differentiatedPrincipalForcing, a₁, a₂, b] using hx
  · have hPQ (i j : ι) : ‖P i j + Q i j‖ ≤ (M * ‖τ‖) * (‖u‖ + N) := by
      rw [mul_add]
      exact (norm_add_le _ _).trans (add_le_add (hPn i j)
        ((hQn i j).trans (mul_le_mul_of_nonneg_left (hD j) (by positivity))))
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hPQ i j)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- The differentiated weak equation with its exact scalar forcing and `L²` bound. The vector
commutator `(∂_τ a) ∇u` contributes its divergence with a plus sign on the right-hand side of
`-div(a ∇d)`. The equality holds for all zero-boundary first-order Sobolev test functions. -/
theorem exists_energyFormH1_eq_differentiatedPrincipalForcing {M N : ℝ} (hM₀ : 0 ≤ M)
    (ha : ∀ i j, ContDiffOn ℝ 2 (fun x => a x i j) Ω)
    (hM : ∀ i j k, k ≤ 2 → ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (fun y => a y i j) x‖ ≤ M)
    {τ : E} {f g : Lp ℝ 2 (μ.restrict Ω)} {u d : W1p μ Ω 2} {D : ι → W1p μ Ω 2}
    (hu : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 u (v : W1p μ Ω 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p μ Ω 2) x ∂μ)
    (hd : HasWeakLineDerivOn μ Ω (W1p.value u) (W1p.value d) τ)
    (hD : ∀ j, HasWeakLineDerivOn μ Ω (W1p.value u) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j)) (hDn : ∀ j, ‖D j‖ ≤ N)
    (hf : HasWeakLineDerivOn μ Ω f g τ) :
    ∃ G : Lp ℝ 2 (μ.restrict Ω),
      (G : E → ℝ) =ᵐ[μ.restrict Ω] differentiatedPrincipalForcing a τ g u D ∧
      ‖G‖ ≤ ‖g‖ + (Fintype.card ι : ℝ) ^ 2 * (M * ‖τ‖) * (‖u‖ + N) ∧
      ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 d (v : W1p μ Ω 2) =
        ∫ x in Ω, G x * W1p.value (v : W1p μ Ω 2) x ∂μ := by
  obtain ⟨G, hG, hGn⟩ := exists_ae_eq_differentiatedPrincipalForcing_and_norm_le
    hM₀ ha hM τ g u D hDn
  have hcoeff := memLp_energyIntegrand_of_abs_apply_le (mu := μ) (M := M)
    (fun i j => (ha i j).continuousOn) fun i j x hx => by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM i j 0 (by decide) x hx
  have hut := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff f u).1 hu
  refine ⟨G, hG, hGn, (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    hcoeff G d).2 fun φ => ?_⟩
  change energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ μ Ω 2 φ) = _
  rw [energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn ha hut hd hD hf φ]
  exact integral_congr_ae (hG.mono fun x hx => congrArg (· * φ x) hx.symm)


variable [DecidableEq ι]

/-- If a half-space Dirichlet solution has `H¹` forcing and uniformly bounded coefficient
derivatives through order two, its tangential derivative solves a zero-boundary equation with
the exact commutator forcing. The forcing is bounded by the tangential speed times the original
forcing norm and the solution's second-order Sobolev norm. -/
theorem UniformlyEllipticOn.exists_tangentialDerivative_solution_and_norm_le
    {ν τ : E} {c₀ lam Lam M : ℝ} {K : ℝ≥0} (hν : ν ≠ 0)
    (hΩ : ∀ x, x ∈ Ω ↔ c₀ < ⟪x, ν⟫_ℝ) (hτ : ⟪τ, ν⟫_ℝ = 0)
    (hell : UniformlyEllipticOn Ω a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Ω)
    (hM₀ : 0 ≤ M) (ha : ∀ i j, ContDiffOn ℝ 2 (fun x => a x i j) Ω)
    (hM : ∀ i j k, k ≤ 2 → ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (fun y => a y i j) x‖ ≤ M)
    {F : Wkp μ Ω 2 1} {u : W1p0 μ Ω 2} (hu : IsWeakSolutionDirichlet a 0 0 (Wkp.value 1 F) u) :
    ∃ U : Wkp μ Ω 2 2, Wkp.lowerOrder 1 U = (u : W1p μ Ω 2) ∧
      ∃ (d : W1p0 μ Ω 2) (G : Lp ℝ 2 (μ.restrict Ω)),
        HasWeakLineDerivOn μ Ω (W1p.value (u : W1p μ Ω 2)) (W1p.value (d : W1p μ Ω 2)) τ ∧
        IsWeakSolutionDirichlet a 0 0 G d ∧
        (G : E → ℝ) =ᵐ[μ.restrict Ω] differentiatedPrincipalForcing a τ
          (Wkp.lineDerivL τ 0 F) (u : W1p μ Ω 2)
          (fun j => Wkp.lineDerivL (EuclideanSpace.basisFun ι ℝ j) 1 U) ∧
        ‖d‖ ≤ ‖τ‖ * ‖U‖ ∧
        ‖G‖ ≤ ‖τ‖ * (‖F‖ + 2 * (Fintype.card ι : ℝ) ^ 2 * M * ‖U‖) := by
  obtain ⟨U, hU⟩ := hell.exists_lowerOrder_eq_of_halfSpace hν hΩ hK hu
  obtain ⟨d, hd⟩ := hell.exists_hasWeakLineDerivOn_of_halfSpace hν hΩ hK hu hτ
  let D (j : ι) : W1p μ Ω 2 := Wkp.lineDerivL (EuclideanSpace.basisFun ι ℝ j) 1 U
  have hval : Wkp.value 2 U = W1p.value (u : W1p μ Ω 2) :=
    (Wkp.value_succ 1 U).trans ((Wkp.value_one (Wkp.lowerOrder 1 U)).trans
      (congrArg W1p.value hU))
  have hUD (v : E) : HasWeakLineDerivOn μ Ω (W1p.value (u : W1p μ Ω 2))
      (W1p.value (Wkp.lineDerivL v 1 U)) v := by
    have h := Wkp.hasWeakLineDerivOn_lineDerivL v 1 U
    rw [hval, Wkp.value_one (Wkp.lineDerivL v 1 U)] at h
    exact h
  have hDn (j : ι) : ‖D j‖ ≤ ‖U‖ := by
    have h : ‖D j‖ ≤ ‖EuclideanSpace.basisFun ι ℝ j‖ * ‖U‖ :=
      Wkp.norm_lineDerivL_apply_le_of_exponent_two (EuclideanSpace.basisFun ι ℝ j) 1 U
    rwa [show ‖EuclideanSpace.basisFun ι ℝ j‖ = 1 by simp, one_mul] at h
  have hF : HasWeakLineDerivOn μ Ω (Wkp.value 1 F) (Wkp.lineDerivL τ 0 F) τ := by
    simpa only [Wkp.value_zero] using Wkp.hasWeakLineDerivOn_lineDerivL τ 0 F
  obtain ⟨G, hG, hGn, heq⟩ := exists_energyFormH1_eq_differentiatedPrincipalForcing hM₀ ha hM
    ((isWeakSolutionDirichlet_iff _ _).1 hu) hd (fun j => hUD _) hDn hF
  have hdEq : (d : W1p μ Ω 2) = Wkp.lineDerivL τ 1 U :=
    W1p.ext_value (Lp.ext (hd.ae_eq (hUD τ)))
  have hdn : ‖(d : W1p μ Ω 2)‖ ≤ ‖τ‖ * ‖U‖ := by
    rw [hdEq]
    exact Wkp.norm_lineDerivL_apply_le_of_exponent_two τ 1 U
  refine ⟨U, hU, d, G, hd, (isWeakSolutionDirichlet_iff _ _).2 heq, hG, hdn, hGn.trans ?_⟩
  have hun : ‖(u : W1p μ Ω 2)‖ ≤ ‖U‖ := hU ▸ Wkp.norm_lowerOrder_le 1 U
  have hFn : ‖(Wkp.lineDerivL τ 0 F : Lp ℝ 2 (μ.restrict Ω))‖ ≤ ‖τ‖ * ‖F‖ :=
    Wkp.norm_lineDerivL_apply_le_of_exponent_two τ 0 F
  calc
    _ ≤ ‖τ‖ * ‖F‖ + (Fintype.card ι : ℝ) ^ 2 * (M * ‖τ‖) * (‖U‖ + ‖U‖) :=
      add_le_add hFn (mul_le_mul_of_nonneg_left (add_le_add hun le_rfl) (by positivity))
    _ = ‖τ‖ * (‖F‖ + 2 * (Fintype.card ι : ℝ) ^ 2 * M * ‖U‖) := by ring

/-- A smooth cutoff realizing the zero flat trace converts tangential differentiation to a
Dirichlet problem on the whole half-space. The derivative agrees with the weak tangential
derivative of the original solution wherever the cutoff is one. The scalar forcing has
the exact differentiated commutator and its `L²` norm bound on the half-space. -/
theorem exists_tangentialDerivative_solution_of_flat_cutoff {V : Opens E}
    {ν τ : E} {c₀ lam Lam M : ℝ} {K : ℝ≥0} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hτ : ⟪τ, ν⟫_ℝ = 0) (hΩH : Ω ≤ H)
    (hell : UniformlyEllipticOn H a lam Lam)
    (hK : LipschitzWith K (fun x => matrixBilinearForm (a x)))
    (hM₀ : 0 ≤ M) (ha : ∀ i j, ContDiff ℝ 2 (fun x => a x i j))
    (hM : ∀ i j k, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => a y i j) x‖ ≤ M)
    (F : Wkp μ Ω 2 1) (U : Wkp μ Ω 2 2)
    (hu : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 1 U) (v : W1p μ Ω 2) =
      ∫ x in Ω, Wkp.value 1 F x * W1p.value (v : W1p μ Ω 2) x ∂μ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ H ⊆ (Ω : Set E)) (hψV : EqOn ψ 1 V)
    {N : ℝ} (hN : 0 ≤ N) (hψN : ∀ x ∈ Ω, |ψ x| ≤ N) (hgradN : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ N)
    (hmem : W1p.contDiffSMul ψ hψ hN hψN hgradN (Wkp.firstOrder 1 U) ∈ w1p0Submodule μ Ω 2) :
    ∃ (w : W1p0 μ H 2) (Fψ : Wkp μ H 2 1) (Uψ : Wkp μ H 2 2),
      IsWeakSolutionDirichlet a 0 0 (Wkp.value 1 Fψ) w ∧
      W1p.value (w : W1p μ H 2) =ᵐ[μ.restrict H]
        (Ω : Set E).indicator (fun x => ψ x * Wkp.value 2 U x) ∧
      Wkp.lowerOrder 1 Uψ = (w : W1p μ H 2) ∧
      ∃ (d : W1p0 μ H 2) (G : Lp ℝ 2 (μ.restrict H)),
        HasWeakLineDerivOn μ H (W1p.value (w : W1p μ H 2)) (W1p.value (d : W1p μ H 2)) τ ∧
        HasWeakLineDerivOn μ (Ω ⊓ V) (Wkp.value 2 U) (W1p.value (d : W1p μ H 2)) τ ∧
        IsWeakSolutionDirichlet a 0 0 G d ∧
        (G : E → ℝ) =ᵐ[μ.restrict H] differentiatedPrincipalForcing a τ
          (Wkp.lineDerivL τ 0 Fψ) (w : W1p μ H 2)
          (fun j => Wkp.lineDerivL (EuclideanSpace.basisFun ι ℝ j) 1 Uψ) ∧
        ‖d‖ ≤ ‖τ‖ * ‖Uψ‖ ∧
        ‖G‖ ≤ ‖τ‖ * (‖Fψ‖ + 2 * (Fintype.card ι : ℝ) ^ 2 * M * ‖Uψ‖) := by
  have hB (x : E) : ‖matrixBilinearForm (a x)‖ ≤ ∑ _i : ι, ∑ _j : ι, M := by
    refine (norm_matrixBilinearForm_le_sum_abs _).trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_)
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM i j 0 (by decide) x
  obtain ⟨w, Fψ, hw, hval⟩ := exists_isWeakSolutionDirichlet_value_ae_eq_indicator
    hB hK hΩH 1 ha F U hu hψ hψc hψs hN hψN hgradN hmem
  rw [Wkp.value_firstOrder] at hval
  obtain ⟨Uψ, hUψ, d, G, hd, hdG, hG, hdn, hGn⟩ :=
    hell.exists_tangentialDerivative_solution_and_norm_le hν hH hτ hK.lipschitzOnWith
      hM₀ (fun i j => (ha i j).contDiffOn) (fun i j k hk x _ => hM i j k hk x) hw
  have hsub : Ω ⊓ V ≤ H := inf_le_left.trans hΩH
  have hnear : W1p.value (w : W1p μ H 2) =ᵐ[μ.restrict (Ω ⊓ V)] Wkp.value 2 U := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub) hval,
      ae_restrict_mem (Ω ⊓ V).isOpen.measurableSet] with x hx hxV
    rw [hx, indicator_of_mem hxV.1, hψV hxV.2, Pi.one_apply, one_mul]
  exact ⟨w, Fψ, Uψ, hw, hval, hUψ, d, G, hd, (hd.mono hsub).congr_ae hnear, hdG, hG, hdn, hGn⟩

end TauCeti.PDE
