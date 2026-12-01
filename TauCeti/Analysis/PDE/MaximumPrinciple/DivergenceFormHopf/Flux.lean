/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.DivergenceFormHopf.Ball
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.Basic
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.SphereChart
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.W1p.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Topology.Instances.Matrix
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Hopf's boundary-point lemma with a flux term inside the divergence

Let `B = ball y R` be a ball in an open set `Ω ⊆ ℝ^{n+1}` and let `x₀` lie on its bounding sphere.
This file proves Hopf's boundary-point lemma for weak supersolutions of

`-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0`,

with `a` uniformly elliptic and Hölder on the closed ball, a Hölder flux coefficient `e`, a drift
`β ∈ L^q` and a zeroth-order coefficient `c ∈ L^{q/2}` in the Morrey space `L^{1, n + γ}`,
`q > max(2, n + 1)`, under the weak sign condition `-∂ᵢeⁱ + c ≥ 0`: a supersolution that is
continuous on the closed ball with a strict minimum `g x₀ ≤ 0` at `x₀` leaves `x₀` at a positive
linear rate along the inward normal
(`TauCeti.PDE.exists_pos_mul_le_sub_of_forall_energyFormH1_add_setIntegral_flux_nonneg`). This is
Rosales's Theorem 4.1 on a ball, including his first-order term `bⁱ u` inside the divergence; the
case `e = 0` is `TauCeti.PDE.exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp`.

## The argument

The flux term is absorbed into the principal part by a change of unknown.

* **The weight.** Let `h ∈ H¹₀(B)` solve `-∂ᵢ(aⁱʲ ∂ⱼh) = -div e`. By the global Schauder estimate
  on the ball, `∇h` agrees with a field `G` that is Hölder and bounded on the closed ball, and `h`
  with a function `H` that is Lipschitz there. The field `σ = e - a G` is bounded with weak
  divergence zero, so `∫_B w ⟪σ, ∇φ⟫ + ∫_B ⟪σ, ∇w⟫ φ = 0` for `w ∈ H¹(B)` and `φ ∈ H¹₀(B)`
  (in the namespace `TauCeti.PDE`,
  `setIntegral_value_mul_inner_gradient_add_setIntegral_inner_gradient_mul_value_eq_zero`).
* **The change of unknown.** With `s₀ = g x₀`, the function `v = e^H (u - s₀)` lies in `H¹(B)`
  (`TauCeti.PDE.W1p.exists_value_gradient_ae_eq_lipschitzOnWith_mul`), and
  `a ∇u + e (u - s₀) = e^{-H} a ∇v + σ (u - s₀)`. Using the sign condition for the shift by
  `s₀ ≤ 0` and the divergence identity for the `σ` terms, `v ≥ 0` is a weak supersolution of
  `-∂ᵢ(e^{-H} aⁱʲ ∂ⱼv) + e^{-H} (β - σ)ⁱ ∂ᵢv + c' v ≥ 0` with
  `c' = (e^{-H} (c - ⟪β - σ, G⟫))⁺`, which has no flux term, a drift in `L^q` and a nonnegative
  zeroth-order coefficient in `L^{q/2}` and in a Morrey space, since `L^q` lies in
  `L^{1, n + 1 - (n + 1)/q}`.
* **Hopf's lemma for `v`.** The lemma without flux term applies to `v`, whose minimum `0` is
  attained at `x₀`, and `g - s₀ = e^{-H} v` inherits the linear growth.

## References

* L. Rosales, *Generalizing Hopf's boundary point lemma*, Canad. Math. Bull. **62** (2019),
  arXiv:1806.07003, Theorem 4.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.1 (the sign condition `(8.8)`) and Theorem 8.33 (the global `C^{1,α}` estimate).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace MeasureTheory TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions

namespace TauCeti

namespace PDE

section DivergenceFree

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {U : Opens (EuclideanSpace ℝ ι)}

/-- **Pairing with a divergence-free field.** Let `σ` be an essentially bounded vector field on
`U` with weak divergence zero, tested against `H¹₀(U)`: `∫_U ⟪σ, ∇ψ⟫ = 0` for every
`ψ ∈ H¹₀(U)`. Then for every `w ∈ H¹(U)` and `φ ∈ H¹₀(U)`,
`∫_U w ⟪σ, ∇φ⟫ + ∫_U ⟪σ, ∇w⟫ φ = 0`, which is `∫_U ⟪σ, ∇(w φ)⟫ = 0` although `w φ` need not lie
in `H¹₀(U)`. For a test function `φ` the product `w φ` does lie in `H¹₀(U)`, and both sides are
continuous in `φ ∈ H¹(U)`. -/
theorem setIntegral_value_mul_inner_gradient_add_setIntegral_inner_gradient_mul_value_eq_zero
    {σ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {M : ℝ}
    (hσm : AEStronglyMeasurable σ (mu.restrict U)) (hσb : ∀ᵐ x ∂mu.restrict U, ‖σ x‖ ≤ M)
    (hdiv : ∀ ψ : W1p0 mu U 2, ∫ x in U, ⟪σ x, W1p.gradient (ψ : W1p mu U 2) x⟫_ℝ ∂mu = 0)
    (w : W1p mu U 2) (φ : W1p0 mu U 2) :
    ∫ x in U, W1p.value w x * ⟪σ x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu +
      ∫ x in U, ⟪σ x, W1p.gradient w x⟫_ℝ * W1p.value (φ : W1p mu U 2) x ∂mu = 0 := by
  have hF : MemLp (fun x => W1p.value w x • σ x) 2 (mu.restrict U) :=
    ((Lp.memLp (W1p.value w)).const_mul M).of_le
      (by exact (Lp.aestronglyMeasurable (W1p.value w)).smul hσm) (by
        filter_upwards [hσb] with x hx
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (abs_nonneg _))
  have hf : MemLp (fun x => ⟪σ x, W1p.gradient w x⟫_ℝ) 2 (mu.restrict U) :=
    ((Lp.memLp (W1p.gradient w)).norm.const_mul M).of_le
      (hσm.inner (Lp.aestronglyMeasurable _)) (by
        filter_upwards [hσb] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (norm_nonneg _)))
  set L : W1p mu U 2 →L[ℝ] ℝ := (innerSL ℝ (hF.toLp _)).comp W1p.gradientL +
    (innerSL ℝ (hf.toLp _)).comp W1p.valueL
  have hL : ∀ φ : W1p mu U 2, L φ =
      ∫ x in U, W1p.value w x * ⟪σ x, W1p.gradient φ x⟫_ℝ ∂mu +
        ∫ x in U, ⟪σ x, W1p.gradient w x⟫_ℝ * W1p.value φ x ∂mu := by
    intro φ
    simp only [L, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.gradientL_apply, W1p.valueL_apply, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx, inner_smul_left, RCLike.conj_to_real]
    · refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real,
        mul_comm]
  suffices hzero : (w1p0Submodule mu U 2 : Set (W1p mu U 2)) ⊆ {φ | L φ = 0} by
    rw [← hL]
    exact hzero φ.property
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) fun ψ => ?_
  simp only [mem_ofPred_eq, hL]
  -- The product `ψ w` of the test function `ψ` with `w` lies in `H¹₀(U)`.
  have hN : ∀ t : ℝ, ‖deriv id t‖₊ ≤ 1 := fun t => by simp
  have hP := hdiv ⟨_, W1p.testFunctionSMulComp_mem_w1p0Submodule ENNReal.ofNat_ne_top ψ
    contDiff_id hN w⟩
  have h1 : Integrable (fun x => W1p.value w x *
      ⟪σ x, W1p.gradient (W1p.ofTestFunctionₗ mu U 2 ψ) x⟫_ℝ) (mu.restrict U) := by
    refine (((Lp.memLp (W1p.value w)).const_mul M).norm.integrable_mul
      (Lp.memLp (W1p.gradient (W1p.ofTestFunctionₗ mu U 2 ψ))).norm).mono'
      ((Lp.aestronglyMeasurable _).mul (hσm.inner (Lp.aestronglyMeasurable _))) ?_
    filter_upwards [hσb] with x hx
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |W1p.value w x| * |⟪σ x, W1p.gradient (W1p.ofTestFunctionₗ mu U 2 ψ) x⟫_ℝ|
        ≤ |W1p.value w x| * (M * ‖W1p.gradient (W1p.ofTestFunctionₗ mu U 2 ψ) x‖) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (abs_nonneg _)
      _ ≤ |M * W1p.value w x| * ‖W1p.gradient (W1p.ofTestFunctionₗ mu U 2 ψ) x‖ := by
          rw [abs_mul, ← mul_assoc, mul_comm |W1p.value w x| M]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M)
            (abs_nonneg _)) (norm_nonneg _)
  have h2 : Integrable (fun x => ⟪σ x, W1p.gradient w x⟫_ℝ *
      W1p.value (W1p.ofTestFunctionₗ mu U 2 ψ) x) (mu.restrict U) :=
    hf.integrable_mul (Lp.memLp _)
  rw [← integral_add h1 h2, ← hP]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_testFunctionSMulComp_ae ENNReal.ofNat_ne_top ψ contDiff_id hN w,
    W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) ψ,
    gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx hv hg
  rw [hx, W1p.gradient_ofTestFunctionₗ, hg, hv, inner_add_right, inner_smul_right,
    inner_smul_right]
  simp only [deriv_id, mul_one, id]
  ring

/-- **Multiplication by a bounded Lipschitz function.** If `ψ` is Lipschitz and bounded on `U`, then
for every `u ∈ H¹(U)` the product `ψ u` lies in `H¹(U)`, with weak gradient `ψ ∇u + u ∇ψ`, where
`∇ψ` is the classical gradient, which exists almost everywhere by Rademacher's theorem. -/
theorem W1p.exists_value_gradient_ae_eq_lipschitzOnWith_mul {ψ : EuclideanSpace ℝ ι → ℝ}
    {K : ℝ≥0} {M : ℝ} (hψ : LipschitzOnWith K ψ U) (hψb : ∀ x ∈ (U : Set _), |ψ x| ≤ M)
    (u : W1p mu U 2) :
    ∃ v : W1p mu U 2, W1p.value v =ᵐ[mu.restrict U] (fun x => ψ x * W1p.value u x) ∧
      W1p.gradient v =ᵐ[mu.restrict U]
        (fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) := by
  have hUm : MeasurableSet (U : Set (EuclideanSpace ℝ ι)) := U.isOpen.measurableSet
  have hdiff : ∀ᵐ x ∂mu.restrict U, DifferentiableAt ℝ ψ x := by
    have h := hψ.locallyLipschitzOn.ae_differentiableAt_of_mem (μ := mu) U.isOpen
    exact (ae_restrict_iff' hUm).2 h
  have hψm : AEStronglyMeasurable ψ (mu.restrict U) :=
    hψ.continuousOn.aestronglyMeasurable hUm
  -- The gradient of `ψ` is bounded by `K` wherever `ψ` is differentiable in `U`.
  have hgψ : ∀ᵐ x ∂mu.restrict U, ‖∇ ψ x‖ ≤ K := by
    filter_upwards [ae_restrict_mem hUm] with x hx
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hψ
  have hval : MemLp (fun x => ψ x * W1p.value u x) 2 (mu.restrict U) :=
    ((Lp.memLp (W1p.value u)).const_mul M).of_le (hψm.mul (Lp.aestronglyMeasurable _)) (by
      filter_upwards [ae_restrict_mem hUm] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hψb x hx).trans (le_abs_self M)) (abs_nonneg _))
  have hgψm : AEStronglyMeasurable (fun x => ∇ ψ x) (mu.restrict U) := by
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous
      |>.comp_aestronglyMeasurable (measurable_fderiv ℝ ψ).aestronglyMeasurable
  have hgrad : MemLp (fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) 2
      (mu.restrict U) := by
    refine MemLp.add (((Lp.memLp (W1p.gradient u)).norm.const_mul M).of_le
      (hψm.smul (Lp.aestronglyMeasurable _)) ?_) (((Lp.memLp (W1p.value u)).const_mul K).of_le
      (by exact (Lp.aestronglyMeasurable (W1p.value u)).smul hgψm) ?_)
    · filter_upwards [ae_restrict_mem hUm] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm]
      exact mul_le_mul_of_nonneg_right ((hψb x hx).trans (le_abs_self M)) (norm_nonneg _)
    · filter_upwards [hgψ] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, NNReal.abs_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hW : HasWeakFDerivOn mu U (fun x => ψ x * W1p.value u x)
      (fun x => innerSL ℝ (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    have h := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v).lipschitzOnWith_smul hψ
    refine h.congr_ae_deriv ?_
    filter_upwards [hdiff] with x hx
    rw [hx.lineDeriv_eq_fderiv, innerSL_apply_apply, innerSL_apply_apply, inner_add_left,
      inner_smul_left, inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]
    simp only [smul_eq_mul, RCLike.conj_to_real]
    ring
  refine ⟨W1p.mk (hval.toLp _) (hgrad.toLp _) ((hW.congr_ae hval.coeFn_toLp.symm).congr_ae_deriv
    (hgrad.coeFn_toLp.symm.mono fun x hx => congrArg (innerSL ℝ) hx)), ?_, ?_⟩
  · rw [W1p.value_mk]
    exact hval.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hgrad.coeFn_toLp

/-- **The change of unknown `v = e^H (u - s₀)`.** Let `σ = e - a G`, in the sense
`⟪σ, η⟫ = ⟪e, η⟫ - ⟨η, a G⟩`, and suppose that `∫ (u - s₀) ⟪σ, ∇φ⟫ + ∫ ⟪σ, ∇u⟫ φ = 0`. If `u` is a
weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0`, the sign condition holds, `s₀ ≤ 0`
and `u ≥ s₀`, then `v = e^H (u - s₀)` with `∇v = e^H (∇u + (u - s₀) G)` is a weak supersolution of
`-∂ᵢ(e^{-H} aⁱʲ ∂ⱼv) + e^{-H} (β - σ)ⁱ ∂ᵢv + c' v ≥ 0` with `c' = (e^{-H} (c - ⟪β - σ, G⟫))⁺`,
tested against `φ`. The flux term has been absorbed into the principal part. -/
private theorem energyFormH1_exp_mul_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {β e σ G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c H : EuclideanSpace ℝ ι → ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ≤ 0)
    (hσ : ∀ x η, ⟪σ x, η⟫_ℝ = ⟪e x, η⟫_ℝ - matrixBilinearForm (a x) η (G x))
    {u v : W1p mu U 2} (φ : W1p0 mu U 2)
    (hu0 : ∀ᵐ x ∂mu.restrict U, s₀ ≤ W1p.value u x)
    (hvv : W1p.value v =ᵐ[mu.restrict U] fun x => Real.exp (H x) * (W1p.value u x - s₀))
    (hvg : W1p.gradient v =ᵐ[mu.restrict U]
      fun x => Real.exp (H x) • (W1p.gradient u x + (W1p.value u x - s₀) • G x))
    (hφ : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (φ : W1p mu U 2) x)
    (hprin : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict U))
    (hdrift : Integrable (fun x => ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p mu U 2) x)
      (mu.restrict U))
    (hmass : Integrable (fun x => c x * W1p.value u x * W1p.value (φ : W1p mu U 2) x)
      (mu.restrict U))
    (hflux : Integrable (fun x => W1p.value u x * ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ)
      (mu.restrict U))
    (hsignI : Integrable (fun x => c x * W1p.value (φ : W1p mu U 2) x +
      ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ) (mu.restrict U))
    (hσ1 : Integrable (fun x => (W1p.value u x - s₀) * ⟪σ x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ)
      (mu.restrict U))
    (hσ2 : Integrable (fun x => ⟪σ x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p mu U 2) x)
      (mu.restrict U))
    (hdiv : ∫ x in U, (W1p.value u x - s₀) * ⟪σ x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu +
      ∫ x in U, ⟪σ x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p mu U 2) x ∂mu = 0)
    (hu : 0 ≤ energyFormH1 a 0 0 u (φ : W1p mu U 2) +
      ∫ x in U, ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p mu U 2) x ∂mu +
      ∫ x in U, c x * W1p.value u x * W1p.value (φ : W1p mu U 2) x ∂mu +
      ∫ x in U, W1p.value u x * ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu)
    (hsign : 0 ≤ ∫ x in U, c x * W1p.value (φ : W1p mu U 2) x +
      ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu) :
    0 ≤ energyFormH1 (fun x => Real.exp (-H x) • a x) (fun x => Real.exp (-H x) • (β x - σ x))
      (fun x => max (Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)) 0) v (φ : W1p mu U 2) := by
  set Φ : W1p mu U 2 := (φ : W1p mu U 2)
  rw [energyFormH1_def]
  by_cases hI : Integrable (fun x => energyIntegrand (Real.exp (-H x) • a x)
      (Real.exp (-H x) • (β x - σ x)) (max (Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)) 0)
      (jetField v x) (jetField Φ x)) (mu.restrict U)
  swap
  · rw [integral_undef hI]
  have hP := integrable_energyIntegrand_jetField hprin u Φ
  -- The lower bound, integrated.
  have hPD : Integrable (fun x => energyIntegrand (a x) 0 0 (jetField u x) (jetField Φ x) +
      ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value Φ x) (mu.restrict U) := hP.add hdrift
  have hPDM : Integrable (fun x => energyIntegrand (a x) 0 0 (jetField u x) (jetField Φ x) +
      ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value Φ x + c x * W1p.value u x * W1p.value Φ x)
      (mu.restrict U) := hPD.add hmass
  have hA : Integrable (fun x => energyIntegrand (a x) 0 0 (jetField u x) (jetField Φ x) +
      ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value Φ x + c x * W1p.value u x * W1p.value Φ x +
      W1p.value u x * ⟪e x, W1p.gradient Φ x⟫_ℝ) (mu.restrict U) :=
    hPDM.add hflux
  have hB : Integrable (fun x => (W1p.value u x - s₀) * ⟪σ x, W1p.gradient Φ x⟫_ℝ +
      ⟪σ x, W1p.gradient u x⟫_ℝ * W1p.value Φ x) (mu.restrict U) := hσ1.add hσ2
  have hS : Integrable (fun x => s₀ * (c x * W1p.value Φ x +
      ⟪e x, W1p.gradient Φ x⟫_ℝ)) (mu.restrict U) := hsignI.const_mul s₀
  have hAS : Integrable (fun x => energyIntegrand (a x) 0 0 (jetField u x) (jetField Φ x) +
      ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value Φ x + c x * W1p.value u x * W1p.value Φ x +
      W1p.value u x * ⟪e x, W1p.gradient Φ x⟫_ℝ -
      s₀ * (c x * W1p.value Φ x + ⟪e x, W1p.gradient Φ x⟫_ℝ)) (mu.restrict U) := hA.sub hS
  have hlowI : Integrable (fun x => energyIntegrand (a x) 0 0 (jetField u x) (jetField Φ x) +
      ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value Φ x + c x * W1p.value u x * W1p.value Φ x +
      W1p.value u x * ⟪e x, W1p.gradient Φ x⟫_ℝ -
      s₀ * (c x * W1p.value Φ x + ⟪e x, W1p.gradient Φ x⟫_ℝ) -
      ((W1p.value u x - s₀) * ⟪σ x, W1p.gradient Φ x⟫_ℝ +
        ⟪σ x, W1p.gradient u x⟫_ℝ * W1p.value Φ x)) (mu.restrict U) := hAS.sub hB
  have hP0 : energyFormH1 a 0 0 u Φ =
      ∫ x in U, energyIntegrand (a x) 0 0 (jetField u x) (jetField Φ x) ∂mu := by
    rw [energyFormH1_def]
    simp only [Pi.zero_apply]
  have hint := integral_sub hAS hB
  rw [integral_sub hA hS, integral_const_mul, integral_add hPDM hflux,
    integral_add hPD hmass, integral_add hP hdrift, ← hP0,
    integral_add hσ1 hσ2, hdiv, sub_zero] at hint
  refine le_trans ?_ (integral_mono_ae hlowI hI ?_)
  · rw [hint]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hs₀ hsign]
  filter_upwards [hu0, hvv, hvg, hφ] with x hx0 hxv hxg hxφ
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    hxv, hxg, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_smul_apply,
    map_smul, map_add, smul_eq_mul, inner_smul_left, RCLike.conj_to_real, inner_sub_left, hσ x]
  have hE : Real.exp (-H x) * Real.exp (H x) = 1 := by rw [← Real.exp_add, neg_add_cancel,
    Real.exp_zero]
  have hw : 0 ≤ Real.exp (H x) * (W1p.value u x - s₀) * W1p.value Φ x :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hx0)) hxφ
  have hmax := mul_le_mul_of_nonneg_right
    (le_max_left (Real.exp (-H x) * (c x - (⟪β x, G x⟫_ℝ - (⟪e x, G x⟫_ℝ -
      matrixBilinearForm (a x) (G x) (G x))))) 0) hw
  linear_combination hmax - (matrixBilinearForm (a x) (W1p.gradient Φ x) (W1p.gradient u x) +
    (W1p.value u x - s₀) * matrixBilinearForm (a x) (W1p.gradient Φ x) (G x) +
    (⟪β x, W1p.gradient u x⟫_ℝ - ⟪e x, W1p.gradient u x⟫_ℝ +
      matrixBilinearForm (a x) (W1p.gradient u x) (G x)) * W1p.value Φ x +
    c x * (W1p.value u x - s₀) * W1p.value Φ x) * hE

omit [mu.IsAddHaarMeasure] in
open Matrix in
/-- A uniformly elliptic coefficient field multiplied by a scalar weight with values in `[m, M]`,
`0 < m ≤ M`, is uniformly elliptic with constants `m λ` and `M Λ`. -/
private theorem uniformlyEllipticOn_smul [DecidableEq ι] {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam m M : ℝ} {s : EuclideanSpace ℝ ι → ℝ}
    (ha : UniformlyEllipticOn Ω a lam Lam) (hm : 0 < m) (hmM : m ≤ M)
    (hs : ∀ x ∈ Ω, m ≤ s x ∧ s x ≤ M) :
    UniformlyEllipticOn Ω (fun x => s x • a x) (m * lam) (M * Lam) := by
  obtain ⟨hlam, hlL, h⟩ := uniformlyEllipticOn_iff.1 ha
  refine uniformlyEllipticOn_iff.2 ⟨mul_pos hm hlam, mul_le_mul hmM hlL hlam.le (hm.le.trans hmM),
    fun x hx => ⟨fun ξ => ?_, fun η ξ => ?_⟩⟩
  · obtain ⟨hsm, -⟩ := hs x hx
    rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.toQuadraticForm'_apply]
    have h1 := (h hx).1 ξ
    calc m * lam * ‖ξ‖ ^ 2 = m * (lam * ‖ξ‖ ^ 2) := by ring
      _ ≤ s x * (a x).toQuadraticForm' ξ :=
          mul_le_mul hsm h1 (by positivity) (hm.le.trans hsm)
  · obtain ⟨hsm, hsM⟩ := hs x hx
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (hm.trans_le hsm)]
    have h2 := (h hx).2 η ξ
    calc s x * |η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)| ≤ s x * (Lam * ‖η‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left h2 (hm.le.trans hsm)
      _ ≤ M * (Lam * ‖η‖ * ‖ξ‖) := mul_le_mul_of_nonneg_right hsM
          ((abs_nonneg _).trans h2)
      _ = M * Lam * ‖η‖ * ‖ξ‖ := by ring

end DivergenceFree

section Flux

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The weight of the change of unknown.** For coefficients `a`, uniformly elliptic and Hölder on
`closedBall y R`, and a Hölder field `e` there, the solution `h ∈ H¹₀(B)` of
`-∂ᵢ(aⁱʲ ∂ⱼh) = -div e` on `B = ball y R` has a gradient `G` that is continuous and bounded on the
closed ball, by the global Schauder estimate, and a representative `H` that is Lipschitz on the
closed ball. So `a ∇H - e` is a bounded field of weak divergence zero on `B`. -/
private theorem exists_lipschitzOnWith_forall_setIntegral_matrixBilinearForm_eq
    {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {e : 𝔼 → 𝔼} {y : 𝔼} {R lam Lam : ℝ}
    {α Ka Ke : ℝ≥0} (hα : 0 < α) (hR : 0 < R)
    (hell : UniformlyEllipticOn (closedBall y R) a lam Lam)
    (hhol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall y R))
    (he : HolderOnWith Ke α e (closedBall y R)) :
    ∃ (H : 𝔼 → ℝ) (G : 𝔼 → 𝔼) (KH : ℝ≥0) (MG : ℝ),
      LipschitzOnWith KH H (closedBall y R) ∧ ContinuousOn G (closedBall y R) ∧
      (∀ x ∈ closedBall y R, ‖G x‖ ≤ MG) ∧ (∇ H =ᵐ[volume.restrict (ball y R)] G) ∧
      ∀ ψ : W1p0 volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2,
        ∫ x in ball y R, matrixBilinearForm (a x)
            (W1p.gradient (ψ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x) (G x) =
          ∫ x in ball y R,
            ⟪e x, W1p.gradient (ψ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x⟫_ℝ := by
  have : Fact (Module.finrank ℝ 𝔼 = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set U : Opens 𝔼 := ⟨ball y R, isOpen_ball⟩
  have hcl : closure (U : Set 𝔼) = closedBall y R := closure_ball y hR.ne'
  -- A common exponent `α₁ ≤ 1/2` for the coefficients and the field.
  set α₁ : ℝ≥0 := min α (1 / 2)
  have hα₁ : 0 < α₁ := lt_min hα (by norm_num)
  have hα₁1 : α₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Me, hMe⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn
    (he.continuousOn hα)
  obtain ⟨K₁, hhol₁⟩ : ∃ K₁ : ℝ≥0,
      HolderOnWith K₁ α₁ (fun x => matrixBilinearForm (a x)) (closedBall y R) :=
    ⟨_, hhol.of_le_of_norm_le (D := Lam.toNNReal) (fun x hx =>
      (hell.opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
      (min_le_left _ _) one_pos⟩
  obtain ⟨Ke₁, he₁⟩ : ∃ Ke₁ : ℝ≥0, HolderOnWith Ke₁ α₁ e (closedBall y R) :=
    ⟨_, he.of_le_of_norm_le (D := Me.toNNReal) (fun x hx =>
      (hMe x hx).trans (Real.le_coe_toNNReal _)) (min_le_left _ _) one_pos⟩
  -- The solution `h ∈ H¹₀(B)` of `-∂ᵢ(aⁱʲ ∂ⱼh) = -div e`.
  have ham : AEStronglyMeasurable a (volume.restrict (U : Set 𝔼)) :=
    ((continuousOn_of_continuousOn_matrixBilinearForm (hhol.continuousOn hα)).mono
      ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have heL2 : MemLp (-e) 2 (volume.restrict (U : Set 𝔼)) :=
    (he.continuousOn hα).neg.memLp_restrict_of_subset_isCompact (isCompact_closedBall y R)
      measurableSet_ball ball_subset_closedBall 2
  obtain ⟨h, hh⟩ := (hell.mono_set (ball_subset_closedBall : (U : Set 𝔼) ⊆ _))
    |>.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top ham measure_ball_lt_top.ne heL2
  have hh' : ∀ ψ : W1p0 volume U 2, energyFormH1 a 0 0 (h : W1p volume U 2) ψ =
      ∫ x in U, ⟪e x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ := fun ψ => by
    rw [hh ψ, ← integral_neg]
    simp only [Pi.neg_apply, inner_neg_left, neg_neg]
  -- The global `C^{1,α₁}` estimate on the ball.
  obtain ⟨C, -, HS⟩ := exists_holderOnWith_gradient_closure_of_isBounded (n := n)
    (E := EuclideanSpace ℝ (Fin n)) hα₁ hα₁1 le_rfl (q := ⊤) le_top (by simp [hα₁1.le])
    (Ω := U) isBounded_ball (fun x hx => by
      rw [show (U : Set 𝔼) = ball y R from rfl, frontier_ball y hR.ne'] at hx
      obtain ⟨ch, γ, Kγ, h0, hγ0, hγ, hK, hgraph⟩ :=
        exists_affineIsometryEquiv_graph_ball (n := n) hR hx hα₁1.le
      exact ⟨ch, γ, R / 4, R / 4, Kγ, h0, by positivity, by positivity, hγ0, hγ, hK, hgraph⟩)
    lam Lam K₁
  obtain ⟨G, hGae, hGhol, hGbd⟩ := HS (u := h) (a := a) (G := e) (f := 0) (Ka := K₁) (KG := Ke₁)
    (by rwa [hcl]) (by rwa [hcl]) le_rfl (by rwa [hcl]) MemLp.zero (fun φ => by
      rw [hh' ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
      simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx])
  rw [hcl] at hGhol hGbd
  set MG := C * (Ke₁ + (eLpNorm (0 : 𝔼 → ℝ) ⊤ (volume.restrict (U : Set 𝔼))).toReal +
    ‖h‖)
  obtain ⟨H, hHlip, hHae⟩ := W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le
    (convex_ball y R) (h : W1p volume U 2) (M := MG.toNNReal) (by
      filter_upwards [hGae, ae_restrict_mem measurableSet_ball] with x hx hxB
      rw [hx]
      exact (hGbd x (ball_subset_closedBall hxB)).trans (Real.le_coe_toNNReal _))
  rw [hcl] at hHlip
  have hgradH := W1p.gradient_ae_eq_of_locallyLipschitzOn (h : W1p volume U 2) hHae
    (hHlip.mono ball_subset_closedBall).locallyLipschitzOn
  refine ⟨H, G, MG.toNNReal, MG, hHlip, hGhol.continuousOn hα₁, hGbd,
    hgradH.symm.trans hGae, fun ψ => ?_⟩
  refine Eq.trans ?_ (hh' ψ)
  rw [energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [hGae] with x hx
  simp [energyIntegrand_apply, jetField_apply, hx]

/-- The product of two bounded Hölder functions on `s` with the same exponent is Hölder on `s`. -/
private theorem holderOnWith_smul_of_norm_le {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → ℝ} {g : X → Y} {Kf Kg Mf Mg r : ℝ≥0}
    {s : Set X} (hf : HolderOnWith Kf r f s) (hg : HolderOnWith Kg r g s)
    (hfb : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hgb : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    HolderOnWith (Mf * Kg + Kf * Mg) r (fun x => f x • g x) s :=
  HolderOnWith.of_dist_le fun x hx z hz => by
    have h1 := hg.dist_le hx hz
    have h2 := hf.dist_le hx hz
    rw [dist_eq_norm] at h1 h2 ⊢
    have hsplit : f x • g x - f z • g z = f x • (g x - g z) + (f x - f z) • g z := by
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    calc ‖f x • (g x - g z) + (f x - f z) • g z‖
        ≤ ‖f x‖ * ‖g x - g z‖ + ‖f x - f z‖ * ‖g z‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
      _ ≤ Mf * (Kg * dist x z ^ (r : ℝ)) + Kf * dist x z ^ (r : ℝ) * Mg := by
          gcongr
          · exact hfb x hx
          · exact hgb z hz
      _ = (Mf * Kg + Kf * Mg : ℝ≥0) * dist x z ^ (r : ℝ) := by push_cast; ring

/-- The exponent `q / 2` of the zeroth-order coefficient, for `q > max 2 (n + 1)`: it is finite,
larger than one, and larger than the dual Sobolev exponent `2 (n + 1) / (n + 3)`, so that
`L^{q/2}` functions act on `H¹₀`. -/
private theorem half_exponent {q : ℝ≥0∞} (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal) :
    ((q / 2).toNNReal : ℝ≥0∞) = q / 2 ∧ 1 < (q / 2).toNNReal ∧
      (Module.finrank ℝ 𝔼 : ℝ) * (2 - (q / 2).toNNReal) < 2 * (q / 2).toNNReal := by
  have hq0 : 0 < q.toReal := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hqtop : q ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hq0).2.ne
  have hq2r : 2 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).2 hq2
  have hr : (((q / 2).toNNReal : ℝ≥0) : ℝ) = q.toReal / 2 := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  refine ⟨ENNReal.coe_toNNReal (ENNReal.div_ne_top hqtop two_ne_zero), ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, hr, NNReal.coe_one]
    linarith
  · rw [hr, finrank_euclideanSpace_fin]
    push_cast
    exact mul_two_sub_lt_two_mul_of_lt_two_mul (by positivity) (by linarith) (by linarith)

/-- **Hopf's lemma with a flux term inside the divergence.** Let `B = ball y R ⊆ Ω ⊆ ℝⁿ⁺¹` and
let `x₀` lie on its bounding sphere. Let `a` be uniformly elliptic on `B` with constants `λ, Λ`, not
necessarily symmetric, and `α`-Hölder on `closedBall y R`, let the flux coefficient `e` be
`α`-Hölder on `closedBall y R`, let the drift `β` lie in `L^q(B)` for a finite exponent
`max(2, n + 1) < q < ∞`, and let the zeroth-order coefficient `c` lie in `L^{q/2}(B)` and in the
Morrey space `L^{1, n + γ}(B)` for some `γ > 0`. Suppose the weak sign condition
`∫_B c φ + ⟪e, ∇φ⟫ ≥ 0` for every nonnegative `φ ∈ H¹₀(B)`, that is `-∂ᵢeⁱ + c ≥ 0` weakly. Let
`u ∈ H¹(Ω)` be a weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0`, in the sense
that `energyFormH1 a β c u φ + ∫_Ω u ⟪e, ∇φ⟫ ≥ 0` for every nonnegative `φ ∈ H¹₀(Ω)`, equal almost
everywhere on `B` to a function `g` continuous on `closedBall y R` with `g x₀ < g x` for every
`x ∈ B` and `g x₀ ≤ 0`. Then, with `ν = (x₀ - y) / R` the outer unit normal of `B` at `x₀`,
`ε t ≤ g (x₀ - t ν) - g x₀` for some `ε > 0` and all small `t > 0`.

In Rosales's sign convention, whose operator is `∂ᵢ(aⁱʲ ∂ⱼu + bⁱ u) + cⁱ ∂ᵢu + d u`, the
coefficients here are `e = b`, `β = -c` and `c = -d`, and the sign condition is his weak
non-positivity of `(b, d)`; this is his Theorem 4.1 for a ball, without the symmetry of `a` at the
boundary point, except that `q > 2` is also required, which matters only in dimension one. -/
theorem exists_pos_mul_le_sub_of_forall_energyFormH1_add_setIntegral_flux_nonneg {Ω : Opens 𝔼}
    {u : W1p volume Ω 2} {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {β e : 𝔼 → 𝔼}
    {c g : 𝔼 → ℝ} {y x₀ : 𝔼} {R lam Lam : ℝ} {α γ Ka Ke : ℝ≥0} {q : ℝ≥0∞} (hα : 0 < α)
    (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R) (hB : ball y R ⊆ Ω)
    (hell : UniformlyEllipticOn (ball y R) a lam Lam)
    (hhol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall y R))
    (he : HolderOnWith Ke α e (closedBall y R))
    (hβ : MemLp β q (volume.restrict (ball y R))) (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal)
    (hcq : MemLp c (q / 2) (volume.restrict (ball y R)))
    (hγ : 0 < γ) (hcM : morreyNormPow volume (ball y R) 1 (n + γ) c ≠ ⊤)
    (hsign : ∀ φ : W1p0 volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2,
      (∀ᵐ x ∂volume.restrict (ball y R),
        0 ≤ W1p.value (φ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x) →
      0 ≤ ∫ x in ball y R,
        c x * W1p.value (φ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x +
        ⟪e x, W1p.gradient (φ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x⟫_ℝ)
    (hu : ∀ φ : W1p0 volume Ω 2, (∀ᵐ x ∂volume.restrict (Ω : Set 𝔼),
      0 ≤ W1p.value (φ : W1p volume Ω 2) x) →
      0 ≤ energyFormH1 a β c u (φ : W1p volume Ω 2) +
        ∫ x in Ω, W1p.value u x * ⟪e x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ)
    (hg : ContinuousOn g (closedBall y R))
    (hug : W1p.value u =ᵐ[volume.restrict (ball y R)] g)
    (hmin : ∀ x ∈ ball y R, g x₀ < g x) (hg₀ : g x₀ ≤ 0) :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ε * t ≤ g (x₀ - t • (R⁻¹ • (x₀ - y))) - g x₀ := by
  set U : Opens 𝔼 := ⟨ball y R, isOpen_ball⟩
  have hUΩ : U ≤ Ω := hB
  have hUm : MeasurableSet (U : Set 𝔼) := measurableSet_ball
  have hfin : volume (U : Set 𝔼) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (U : Set 𝔼)) := isFiniteMeasure_restrict.2 hfin
  have hellc : UniformlyEllipticOn (closedBall y R) a lam Lam := by
    have h := hell.closure_of_continuousOn
      (by rw [closure_ball y hR.ne']; exact hhol.continuousOn hα)
    rwa [closure_ball y hR.ne'] at h
  -- The weight `H`, with `∇H = G`, `a G - e` of weak divergence zero.
  obtain ⟨H, G, KH, MG, hHlip, hGc, hGb, hHG, hdivG⟩ :=
    exists_lipschitzOnWith_forall_setIntegral_matrixBilinearForm_eq hα hR hellc hhol he
  obtain ⟨MH, hMH⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn hHlip.continuousOn
  obtain ⟨Me, hMe⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn (he.continuousOn hα)
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn hg
  have hHM : ∀ x ∈ closedBall y R, Real.exp (-MH) ≤ Real.exp (-H x) ∧
      Real.exp (-H x) ≤ Real.exp MH := fun x hx => by
    have := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hMH x hx))
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  set s₀ := g x₀
  set uU : W1p volume U 2 := W1p.restrictL hUΩ u
  have huU : W1p.value uU =ᵐ[volume.restrict (U : Set 𝔼)] g :=
    (W1p.value_restrictL_ae hUΩ u).trans hug
  have hu0 : ∀ᵐ x ∂volume.restrict (U : Set 𝔼), s₀ ≤ W1p.value uU x := by
    filter_upwards [huU, ae_restrict_mem hUm] with x h hx
    rw [h]
    exact (hmin x hx).le
  -- The shifted function `w = u - s₀` and the change of unknown `v = e^H w`.
  set w : W1p volume U 2 := uU - W1p.const s₀
  have hwv : W1p.value w =ᵐ[volume.restrict (U : Set 𝔼)] fun x => W1p.value uU x - s₀ := by
    filter_upwards [W1p.value_sub_ae uU (W1p.const s₀), W1p.value_const_ae (mu := volume)
      (Omega := U) (p := 2) s₀] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hwg : W1p.gradient w = W1p.gradient uU := by
    rw [W1p.gradient_sub, W1p.gradient_const, sub_zero]
  have hψ : LipschitzOnWith ((Real.exp MH).toNNReal * KH) (fun x => Real.exp (H x))
      (U : Set 𝔼) := LipschitzOnWith.of_dist_le_mul fun x hx z hz => by
    rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_assoc]
    have hx' := ball_subset_closedBall hx
    have hz' := ball_subset_closedBall hz
    refine (Real.abs_exp_sub_exp_le (M := MH) ((le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.trans_le (hMH x hx'))) ((le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.trans_le (hMH z hz')))).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact hHlip.dist_le_mul x hx' z hz')
      (Real.exp_pos _).le
  obtain ⟨v, hvv, hvg⟩ := W1p.exists_value_gradient_ae_eq_lipschitzOnWith_mul hψ (M := Real.exp MH)
    (fun x hx => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.trans_le (hMH x (ball_subset_closedBall hx))))) w
  -- `∇ e^H = e^H G` almost everywhere on `B`.
  have hgψ : (fun x => ∇ (fun z => Real.exp (H z)) x) =ᵐ[volume.restrict (U : Set 𝔼)]
      fun x => Real.exp (H x) • G x := by
    have hdiff := (ae_restrict_iff' hUm).2 ((hHlip.mono ball_subset_closedBall).locallyLipschitzOn
      |>.ae_differentiableAt_of_mem (μ := volume) isOpen_ball)
    filter_upwards [hdiff, hHG] with x hx hxG
    rw [← hxG, gradient, gradient, hx.hasFDerivAt.exp.fderiv, map_smul]
  -- The divergence-free field `σ = e - a G`.
  set σ : 𝔼 → 𝔼 := fun x =>
    e x - (InnerProductSpace.toDual ℝ 𝔼).symm ((matrixBilinearForm (a x)).flip (G x))
  have hσ : ∀ x η, ⟪σ x, η⟫_ℝ = ⟪e x, η⟫_ℝ - matrixBilinearForm (a x) η (G x) := fun x η => by
    simp only [σ, inner_sub_left, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.flip_apply]
  have hσc : ContinuousOn σ (closedBall y R) :=
    (he.continuousOn hα).sub ((InnerProductSpace.toDual ℝ 𝔼).symm.continuous.comp_continuousOn
      (((ContinuousLinearMap.flipₗᵢ ℝ 𝔼 𝔼 ℝ).continuous.comp_continuousOn
        (hhol.continuousOn hα)).clm_apply hGc))
  obtain ⟨Mσ, hMσ⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn hσc
  have hσm : AEStronglyMeasurable σ (volume.restrict (U : Set 𝔼)) :=
    (hσc.mono ball_subset_closedBall).aestronglyMeasurable hUm
  have hσb : ∀ᵐ x ∂volume.restrict (U : Set 𝔼), ‖σ x‖ ≤ Mσ :=
    (ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => hMσ x (ball_subset_closedBall hx))
  -- Integrability of the pairings that occur.
  have hML : ∀ (F : 𝔼 → 𝔼) (M : ℝ), AEStronglyMeasurable F (volume.restrict (U : Set 𝔼)) →
      (∀ᵐ x ∂volume.restrict (U : Set 𝔼), ‖F x‖ ≤ M) → ∀ f : 𝔼 → 𝔼,
      MemLp f 2 (volume.restrict (U : Set 𝔼)) →
      MemLp (fun x => ⟪F x, f x⟫_ℝ) 2 (volume.restrict (U : Set 𝔼)) :=
    fun F M hFm hFb f hf => (hf.norm.const_mul M).of_le (hFm.inner hf.aestronglyMeasurable) (by
      filter_upwards [hFb] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (norm_nonneg _)))
  have hem : AEStronglyMeasurable e (volume.restrict (U : Set 𝔼)) :=
    ((he.continuousOn hα).mono ball_subset_closedBall).aestronglyMeasurable hUm
  have heb : ∀ᵐ x ∂volume.restrict (U : Set 𝔼), ‖e x‖ ≤ Me :=
    (ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => hMe x (ball_subset_closedBall hx))
  have hdivσ : ∀ ψ : W1p0 volume U 2,
      ∫ x in U, ⟪σ x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ = 0 := fun ψ => by
    have h1 := (hML e Me hem heb _ (Lp.memLp (W1p.gradient (ψ : W1p volume U 2)))).integrable
      one_le_two
    have h2 := (hML σ Mσ hσm hσb _ (Lp.memLp (W1p.gradient (ψ : W1p volume U 2)))).integrable
      one_le_two
    have h3 : ∫ x in U, ⟪e x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ -
        ⟪σ x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ =
          ∫ x in U, ⟪e x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ := by
      refine Eq.trans ?_ (hdivG ψ)
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hσ]
      ring
    rw [integral_sub h1 h2] at h3
    linarith
  obtain ⟨qs, hpq, S, hsob⟩ := exists_inv_add_inv_eq_and_forall_eLpNorm_value_le_of_measure_ne_top
    (mu := volume) (Omega := U) hfin hq2 (by simpa using hqn)
  obtain ⟨hr, hr1, hrn⟩ := half_exponent (n := n) hq2 hqn
  have hcr : MemLp c (q / 2).toNNReal (volume.restrict (U : Set 𝔼)) := by
    rw [hr]
    exact hcq
  have huM : MemLp (W1p.value uU) ⊤ (volume.restrict (U : Set 𝔼)) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) Mg (by
      filter_upwards [huU, ae_restrict_mem hUm] with x h hx
      rw [h]
      exact hMg x (ball_subset_closedBall hx))
  have hprin := (hell.mono_set (subset_refl (U : Set 𝔼))).memLp_energyIntegrand_zero_zero
    (mu := volume) (((continuousOn_of_continuousOn_matrixBilinearForm (hhol.continuousOn hα)).mono
      ball_subset_closedBall).aestronglyMeasurable hUm)
  -- The supersolution inequality for `v`.
  have hv : ∀ φ : W1p0 volume U 2, (∀ᵐ x ∂volume.restrict (U : Set 𝔼),
      0 ≤ W1p.value (φ : W1p volume U 2) x) →
      0 ≤ energyFormH1 (fun x => Real.exp (-H x) • a x)
        (fun x => Real.exp (-H x) • (β x - σ x))
        (fun x => max (Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)) 0) v
        (φ : W1p volume U 2) := by
    intro φ hφ
    have hφs := W1p.memLp_value_of_eLpNorm_le (hsob _ φ.property)
    have hdrift := integrable_inner_gradient_mul_value (beta := 0) (d := fun x => ‖β x‖)
      hβ.aestronglyMeasurable hβ.norm (fun x _ => by simp) hpq uU hφs
    have hmass := W1p0.integrable_mul_value_of_memLp hfin hr1 hrn (hcr.fun_mul huM) φ
    have hgradφ := Lp.memLp (W1p.gradient (φ : W1p volume U 2))
    have hflux := (Lp.memLp (W1p.value uU)).integrable_mul (hML e Me hem heb _ hgradφ)
    have hsignI := (W1p0.integrable_mul_value_of_memLp hfin hr1 hrn hcr φ).add
      ((hML e Me hem heb _ hgradφ).integrable one_le_two)
    have hσ1 := ((Lp.memLp (W1p.value uU)).sub (memLp_const s₀)).integrable_mul
      (hML σ Mσ hσm hσb _ hgradφ)
    have hσ2 := (hML σ Mσ hσm hσb _ (Lp.memLp (W1p.gradient uU))).integrable_mul
      (Lp.memLp (W1p.value (φ : W1p volume U 2)))
    -- The zero extension of `φ` tests the supersolution inequality on `Ω`.
    have hφ₀ : ∀ᵐ x ∂volume.restrict (Ω : Set 𝔼),
        0 ≤ W1p.value (W1p0.extendByZeroL hUΩ φ : W1p volume Ω 2) x := by
      filter_upwards [W1p0.value_extendByZeroL_ae hUΩ φ,
        ae_restrict_of_ae ((ae_restrict_iff' hUm).1 hφ)] with x h1 h2
      rw [h1]
      by_cases hxU : x ∈ (U : Set 𝔼)
      · rw [indicator_of_mem hxU]
        exact h2 hxU
      · rw [indicator_of_notMem hxU]
    have h1 := hu _ hφ₀
    rw [← energyFormH1_restrictL a β c hUΩ u φ,
      energyFormH1_eq_principal_add_setIntegral_of_integrable hprin hdrift hmass] at h1
    have hfluxΩ : ∫ x in Ω, W1p.value u x *
        ⟪e x, W1p.gradient (W1p0.extendByZeroL hUΩ φ : W1p volume Ω 2) x⟫_ℝ =
          ∫ x in U, W1p.value uU x * ⟪e x, W1p.gradient (φ : W1p volume U 2) x⟫_ℝ := by
      calc _ = ∫ x in Ω, (U : Set 𝔼).indicator (fun x => W1p.value u x *
              ⟪e x, W1p.gradient (φ : W1p volume U 2) x⟫_ℝ) x := by
            refine integral_congr_ae ?_
            filter_upwards [W1p0.gradient_extendByZeroL_ae hUΩ φ] with x hx
            rw [hx]
            by_cases hxU : x ∈ (U : Set 𝔼)
            · rw [indicator_of_mem hxU, indicator_of_mem hxU]
            · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_right, mul_zero]
        _ = ∫ x in U, W1p.value u x * ⟪e x, W1p.gradient (φ : W1p volume U 2) x⟫_ℝ := by
            rw [integral_indicator hUm, Measure.restrict_restrict hUm,
              inter_eq_left.2 (show (U : Set 𝔼) ⊆ Ω from hB)]
        _ = _ := integral_congr_ae (by
            filter_upwards [W1p.value_restrictL_ae hUΩ u] with x hx
            rw [hx])
    rw [hfluxΩ] at h1
    have hsplit : ∫ x in U, (⟪β x, W1p.gradient uU x⟫_ℝ + c x * W1p.value uU x) *
        W1p.value (φ : W1p volume U 2) x =
          (∫ x in U, ⟪β x, W1p.gradient uU x⟫_ℝ * W1p.value (φ : W1p volume U 2) x) +
            ∫ x in U, c x * W1p.value uU x * W1p.value (φ : W1p volume U 2) x := by
      rw [← integral_add hdrift hmass]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hsplit] at h1
    have hdiv :=
      setIntegral_value_mul_inner_gradient_add_setIntegral_inner_gradient_mul_value_eq_zero
        hσm hσb hdivσ w φ
    rw [hwg] at hdiv
    have hdiv' : (∫ x in U, (W1p.value uU x - s₀) *
        ⟪σ x, W1p.gradient (φ : W1p volume U 2) x⟫_ℝ) +
        ∫ x in U, ⟪σ x, W1p.gradient uU x⟫_ℝ * W1p.value (φ : W1p volume U 2) x = 0 := by
      rw [← hdiv]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hwv] with x hx
      rw [hx]
    refine energyFormH1_exp_mul_nonneg hg₀ hσ φ hu0 ?_ ?_ hφ hprin hdrift hmass hflux hsignI
      hσ1 hσ2 hdiv' (by linarith) (hsign φ hφ)
    · filter_upwards [hvv, hwv] with x h1 h2
      rw [h1, h2]
    · filter_upwards [hvg, hwv, hgψ] with x h1 h2 h3
      rw [h1, hwg, h2, h3, smul_add, smul_comm (W1p.value uU x - s₀)]
  -- The coefficients of the equation for `v`.
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hMH y (mem_closedBall_self hR.le))
  have hexpM : Real.exp (-MH) ≤ Real.exp MH := Real.exp_le_exp.2 (by linarith)
  have hellv := uniformlyEllipticOn_smul hell (Real.exp_pos (-MH)) hexpM
    (s := fun x => Real.exp (-H x)) fun x hx => hHM x (ball_subset_closedBall hx)
  set α₁ : ℝ≥0 := min α 1
  have hα₁ : 0 < α₁ := lt_min hα one_pos
  have hexpH : HolderOnWith ((Real.exp MH).toNNReal * KH + 2 * (Real.exp MH).toNNReal) α₁
      (fun x => Real.exp (-H x)) (closedBall y R) := by
    refine LipschitzOnWith.holderOnWith_of_norm_le ?_ (fun x hx => ?_) (min_le_right _ _)
    · refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
      rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_assoc]
      have hx' := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hMH x hx))
      have hz' := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hMH z hz))
      refine (Real.abs_exp_sub_exp_le (M := MH) (by linarith) (by linarith)).trans ?_
      rw [show -H x - -H z = -(H x - H z) by ring, abs_neg, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (hHlip.dist_le_mul x hx z hz) (Real.exp_pos _).le
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (hHM x hx).2.trans (Real.le_coe_toNNReal _)
  obtain ⟨Kv, hholv⟩ : ∃ Kv, HolderOnWith Kv α₁
      (fun x => matrixBilinearForm (Real.exp (-H x) • a x)) (closedBall y R) := by
    have h := holderOnWith_smul_of_norm_le hexpH
      (hhol.of_le_of_norm_le (D := Lam.toNNReal) (fun x hx =>
        (hellc.opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
        (min_le_left _ _) one_pos)
      (Mf := (Real.exp MH).toNNReal) (Mg := Lam.toNNReal)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (hHM x hx).2.trans (Real.le_coe_toNNReal _))
      (fun x hx => (hellc.opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
    refine ⟨_, h.congr fun x _ => ?_⟩
    ext η ξ
    rw [matrixBilinearForm_smul_apply]
    rfl
  have hHm : AEStronglyMeasurable H (volume.restrict (U : Set 𝔼)) :=
    (hHlip.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable hUm
  have hEm : AEStronglyMeasurable (fun x => Real.exp (-H x)) (volume.restrict (U : Set 𝔼)) :=
    Real.continuous_exp.comp_aestronglyMeasurable hHm.neg
  have hEb : ∀ᵐ x ∂volume.restrict (U : Set 𝔼), Real.exp (-H x) ≤ Real.exp MH :=
    (ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => (hHM x (ball_subset_closedBall hx)).2)
  have hqtop : q ≠ ⊤ := by
    rintro rfl
    simp at hqn
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hβσ : MemLp (fun x => β x - σ x) q (volume.restrict (U : Set 𝔼)) :=
    hβ.sub ((memLp_top_of_bound hσm Mσ hσb).mono_exponent le_top)
  have hβv : MemLp (fun x => Real.exp (-H x) • (β x - σ x)) q (volume.restrict (U : Set 𝔼)) :=
    (hβσ.norm.const_mul (Real.exp MH)).of_le (hEm.smul hβσ.aestronglyMeasurable) (by
      filter_upwards [hEb] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_norm, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  -- The zeroth-order coefficient `c' = (e^{-H} (c - ⟪β - σ, G⟫))⁺` and its two dominating parts.
  have hGm : AEStronglyMeasurable G (volume.restrict (U : Set 𝔼)) :=
    (hGc.mono ball_subset_closedBall).aestronglyMeasurable hUm
  have hcvm : AEStronglyMeasurable (fun x => max (Real.exp (-H x) *
      (c x - ⟪β x - σ x, G x⟫_ℝ)) 0) (volume.restrict (U : Set 𝔼)) :=
    (hEm.mul (hcq.aestronglyMeasurable.sub (hβσ.aestronglyMeasurable.inner hGm))).sup
      aestronglyMeasurable_const
  have hcvb : ∀ᵐ x ∂volume.restrict (U : Set 𝔼), ‖max (Real.exp (-H x) *
      (c x - ⟪β x - σ x, G x⟫_ℝ)) 0‖ ≤
      ‖Real.exp MH * ‖c x‖ + Real.exp MH * MG * ‖β x - σ x‖‖ := by
    filter_upwards [hEb, ae_restrict_mem hUm] with x hx hxU
    have hG := hGb x (ball_subset_closedBall hxU)
    have hin : |⟪β x - σ x, G x⟫_ℝ| ≤ ‖β x - σ x‖ * MG :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
    have hMG : 0 ≤ MG := (norm_nonneg _).trans hG
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (by positivity)]
    refine max_le ?_ (by positivity)
    have hE0 := (Real.exp_pos (-H x)).le
    have hin' := neg_abs_le ⟪β x - σ x, G x⟫_ℝ
    rw [Real.norm_eq_abs]
    calc Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)
        ≤ Real.exp (-H x) * (|c x| + ‖β x - σ x‖ * MG) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (c x)]) hE0
      _ ≤ Real.exp MH * (|c x| + ‖β x - σ x‖ * MG) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by ring
  have hq2le : q / 2 ≤ q := ENNReal.half_le_self
  have hf₁ : MemLp (fun x => Real.exp MH * ‖c x‖) (q / 2) (volume.restrict (U : Set 𝔼)) :=
    hcq.norm.const_mul _
  have hf₂ : MemLp (fun x => Real.exp MH * MG * ‖β x - σ x‖) q (volume.restrict (U : Set 𝔼)) :=
    hβσ.norm.const_mul _
  have hcvq : MemLp (fun x => max (Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)) 0) (q / 2)
      (volume.restrict (U : Set 𝔼)) :=
    (hf₁.add (hf₂.mono_exponent hq2le)).of_le hcvm hcvb
  -- The Morrey norm of `c'`, at the exponent `n + min γ δ` with `δ = 1 - (n + 1) / q`.
  have hq0 : 0 < q.toReal := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set δ : ℝ≥0 := (1 - ((n : ℝ) + 1) / q.toReal).toNNReal
  have hδ : (δ : ℝ) = 1 - ((n : ℝ) + 1) / q.toReal :=
    Real.coe_toNNReal _ (by rw [sub_nonneg, div_le_one hq0]; exact hqn.le)
  have hδ0 : 0 < δ := by
    rw [← NNReal.coe_pos, hδ, sub_pos, div_lt_one hq0]
    exact hqn
  set γ' : ℝ≥0 := min γ δ
  have hγ' : 0 < γ' := lt_min hγ hδ0
  have hd : diam (ball y R) ≤ 2 * R := diam_ball hR.le
  have hM1 : morreyNormPow volume (ball y R) 1 (n + γ') (fun x => Real.exp MH * ‖c x‖) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      (morreyNormPow_le_ofReal_rpow_mul_of_le (lam := (n : ℝ) + γ) isBounded_ball hd
        (by positivity) (by positivity) (by linarith [NNReal.coe_le_coe.2 (min_le_left γ δ)]))
    refine ne_top_of_le_ne_top ?_ (morreyNormPow_mono_ae (h := Real.exp MH • c) zero_le_one
      (ae_of_all _ fun x => by simp [Real.norm_eq_abs]))
    rw [morreyNormPow_smul zero_le_one]
    exact ENNReal.mul_ne_top (by simp) hcM
  have hM2 : morreyNormPow volume (ball y R) 1 (n + γ')
      (fun x => Real.exp MH * MG * ‖β x - σ x‖) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      (morreyNormPow_le_ofReal_rpow_mul_of_le (lam := (n : ℝ) + δ) isBounded_ball hd
        (by positivity) (by positivity) (by linarith [NNReal.coe_le_coe.2 (min_le_right γ δ)]))
    have hexp : (n : ℝ) + δ = Module.finrank ℝ 𝔼 * (1 - 1 / q.toReal) := by
      rw [hδ, finrank_euclideanSpace_fin]
      push_cast
      field_simp
      ring
    rw [hexp]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_one ?_)
      (ENNReal.rpow_ne_top_of_nonneg (by
        rw [sub_nonneg, div_le_one hq0]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) measure_closedBall_lt_top.ne))
      (morreyNormPow_le_eLpNorm_rpow_mul (p := 1) (q := q.toReal) one_pos (by
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hf₂.aestronglyMeasurable)
    rw [ENNReal.ofReal_toReal hqtop]
    exact hf₂.eLpNorm_ne_top
  have hMv : morreyNormPow volume (ball y R) 1 (n + γ')
      (fun x => max (Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)) 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (morreyNormPow_mono_ae zero_le_one hcvb)
    have h := morreyNormPow_add_rpow_le (μ := volume) (Ω := ball y R) (lam := n + γ') le_rfl
      hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable
    simp only [div_one, ENNReal.rpow_one] at h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hM1, hM2⟩) h
  -- Hopf's lemma for `v`, whose minimum `0` over `B` is attained at `x₀`.
  have hgv : ContinuousOn (fun x => Real.exp (H x) * (g x - s₀)) (closedBall y R) :=
    (Real.continuous_exp.comp_continuousOn hHlip.continuousOn).mul (hg.sub continuousOn_const)
  have hugv : W1p.value v =ᵐ[volume.restrict (ball y R)]
      fun x => Real.exp (H x) * (g x - s₀) := by
    filter_upwards [hvv, hwv, huU] with x h1 h2 h3
    rw [h1, h2, h3]
  obtain ⟨ε, hε, δ', hδ', hlin⟩ := exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp
    (Ω := U) hα₁ hR hx₀ le_rfl hellv hholv hβv hq2 hqn hcvq (fun _ _ => le_max_right _ _) hγ' hMv
    hv hgv hugv (fun x hx => by
      simp only [s₀, sub_self, mul_zero]
      exact mul_pos (Real.exp_pos _) (sub_pos.2 (hmin x hx)))
    (fun x _ => by simp [s₀])
  refine ⟨ε * Real.exp (-MH), by positivity, min δ' R, lt_min hδ' hR, fun t ht => ?_⟩
  have hlt := hlin t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  simp only [s₀, sub_self, mul_zero, sub_zero] at hlt
  -- The point `x₀ - t ν` lies in the closed ball, where `H ≤ MH`.
  have hz : x₀ - t • (R⁻¹ • (x₀ - y)) ∈ closedBall y R := by
    have hxy : ‖x₀ - y‖ = R := by rw [← dist_eq_norm]; exact hx₀
    have htR : t ≤ R := (ht.2.trans_le (min_le_right _ _)).le
    rw [mem_closedBall, dist_eq_norm, show x₀ - t • (R⁻¹ • (x₀ - y)) - y =
      (1 - t * R⁻¹) • (x₀ - y) by rw [smul_smul, sub_smul, one_smul]; abel, norm_smul, hxy,
      Real.norm_eq_abs, abs_of_nonneg (by
        rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hR]; exact htR)]
    nlinarith [ht.1, inv_pos.2 hR, mul_inv_cancel₀ hR.ne']
  have hHz := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hMH _ hz))).2
  have hE : Real.exp (H (x₀ - t • (R⁻¹ • (x₀ - y)))) ≤ Real.exp MH := Real.exp_le_exp.2 hHz
  have hpos : 0 < g (x₀ - t • (R⁻¹ • (x₀ - y))) - g x₀ := by
    by_contra hneg
    rw [not_lt] at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (H (x₀ - t • (R⁻¹ • (x₀ - y))))).le hneg
    nlinarith [mul_pos hε ht.1]
  have h1 : ε * t ≤ Real.exp MH * (g (x₀ - t • (R⁻¹ • (x₀ - y))) - g x₀) :=
    hlt.trans (mul_le_mul_of_nonneg_right hE hpos.le)
  have h2 : Real.exp (-MH) * Real.exp MH = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ε * Real.exp (-MH) * t = Real.exp (-MH) * (ε * t) := by ring
    _ ≤ Real.exp (-MH) * (Real.exp MH * (g (x₀ - t • (R⁻¹ • (x₀ - y))) - g x₀)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, h2, one_mul]

end Flux

end PDE

end TauCeti
