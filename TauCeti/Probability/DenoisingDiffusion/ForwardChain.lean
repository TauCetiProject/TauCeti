/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.ChainPath
public import TauCeti.Probability.DenoisingDiffusion.NoiseKernel

import TauCeti.Probability.Kernel.Randomization

/-!
# The forward noising chain of a denoising diffusion model

A noise schedule `β : ℕ → ℝ` assigns to each step `t ≥ 1` a noise level `β t ∈ [0, 1]`. The
forward chain of a denoising diffusion model starts from a law `μ₀` on `EuclideanSpace ℝ ι` and
moves from the state at time `n` to the state at time `n + 1` by the noising kernel
`noiseKernel (1 - β (n + 1))`. Its path law up to a horizon `T` is the specialization of
`TauCeti.Probability.chainPath` to these kernels, on paths indexed by `Finset.Iic T`, which are
evaluated at a fixed time with `TauCeti.Probability.pathEval`.

Since composing noising kernels multiplies their signal levels, the state at time `t` given the
initial state `x₀` is `noiseKernel (alphaBar β t) x₀`, where `alphaBar β t` is the product of the
signal levels `1 - β s` for `1 ≤ s ≤ t`. This file proves this closed form, both for the
marginals of the path law and for the joint law of the initial and the time-`t` states.

## Main definitions

* `TauCeti.Probability.alphaBar`: the cumulative signal level `∏_{s=1}^t (1 - β s)`.
* `TauCeti.Probability.forwardPath`: the law of the forward chain on paths up to time `T`.
* `TauCeti.Probability.forwardMarginal`: the law `noiseKernel (alphaBar β t) ∘ₘ μ₀`.
* `TauCeti.Probability.noiseOf`: the noise recovered from the initial and noisy states.

## Main results

* `TauCeti.Probability.forwardPath_map_eval`: the time-`t` marginal of the path law is
  `forwardMarginal μ₀ β t`.
* `TauCeti.Probability.forwardPath_map_eval_zero_eval`: the joint law of the states at times `0`
  and `t` is `μ₀ ⊗ₘ noiseKernel (alphaBar β t)`.
* `TauCeti.Probability.forwardPath_map_eval_zero`: for every `β`, the path law starts from `μ₀`.
* `TauCeti.Probability.forwardMarginal_succ`: the marginals satisfy the forward recursion.
* `TauCeti.Probability.forwardMarginal_stdGaussian`: the standard Gaussian law is stationary.
* `TauCeti.Probability.hasLaw_prodMk_fst_noiseOf`: below unit cumulative signal level, the
  recovered noise is standard Gaussian and independent of the initial state for any initial law.
* `TauCeti.Probability.forwardMarginal_eq_bind_gaussianKernel`: the marginal at time `t` as the
  law of the data through the Gaussian kernel at the level `(√a_t, √(1 - a_t))`.

## References

* J. Ho, A. Jain and P. Abbeel, *Denoising diffusion probabilistic models*, NeurIPS 2020,
  equations (2) and (4).
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

/-! ### Cumulative signal levels -/

section AlphaBar

variable {β : ℕ → ℝ}

/-- The cumulative signal level `alphaBar β t = ∏_{s=1}^t (1 - β s)` of a noise schedule `β`. -/
noncomputable def alphaBar (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Icc 1 t, (1 - β s)

/-- Unfolding lemma for `alphaBar`. -/
theorem alphaBar_def (β : ℕ → ℝ) (t : ℕ) : alphaBar β t = ∏ s ∈ Icc 1 t, (1 - β s) := (rfl)

/-- With no step taken the signal level is `1`. -/
@[simp]
theorem alphaBar_zero (β : ℕ → ℝ) : alphaBar β 0 = 1 := by
  simp [alphaBar]

/-- Each step multiplies the cumulative signal level by the signal level `1 - β (t + 1)`. -/
theorem alphaBar_succ (β : ℕ → ℝ) (t : ℕ) :
    alphaBar β (t + 1) = alphaBar β t * (1 - β (t + 1)) := by
  rw [alphaBar, prod_Icc_succ_top (by lia), ← alphaBar]

/-- A cumulative signal level other than `1` is taken at a step `t ≠ 0`, since
`alphaBar β 0 = 1`. -/
theorem ne_zero_of_alphaBar_ne_one {t : ℕ} (h : alphaBar β t ≠ 1) : t ≠ 0 := by
  rintro rfl
  exact h (alphaBar_zero β)

/-- At a step `t ≠ 0` the cumulative signal level is `alphaBar β (t - 1) * (1 - β t)`. -/
theorem alphaBar_eq_sub_one_mul {t : ℕ} (ht : t ≠ 0) :
    alphaBar β t = alphaBar β (t - 1) * (1 - β t) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ht
  rw [alphaBar_succ, Nat.add_sub_cancel]

/-- At a step `t ≠ 0` with `β t ≤ 1`, the square root of the cumulative signal level splits as
`√(alphaBar β (t - 1)) * √(1 - β t)`. -/
theorem sqrt_alphaBar_eq_sub_one_mul {t : ℕ} (ht : t ≠ 0) (hβ : β t ≤ 1) :
    √(alphaBar β t) = √(alphaBar β (t - 1)) * √(1 - β t) := by
  rw [alphaBar_eq_sub_one_mul ht, Real.sqrt_mul' _ (sub_nonneg.2 hβ)]

/-- For noise levels at most `1` the cumulative signal level is nonnegative. -/
theorem alphaBar_nonneg (hβ : ∀ s, 1 ≤ s → β s ≤ 1) (t : ℕ) : 0 ≤ alphaBar β t :=
  prod_nonneg fun s hs ↦ sub_nonneg.2 (hβ s (mem_Icc.1 hs).1)

/-- For noise levels below `1` the cumulative signal level is positive. -/
theorem alphaBar_pos (hβ : ∀ s, 1 ≤ s → β s < 1) (t : ℕ) : 0 < alphaBar β t :=
  prod_pos fun s hs ↦ sub_pos.2 (hβ s (mem_Icc.1 hs).1)

/-- For noise levels in `[0, 1]` the cumulative signal level is at most `1`. -/
theorem alphaBar_le_one (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (t : ℕ) : alphaBar β t ≤ 1 :=
  prod_le_one₀ (fun s hs ↦ sub_nonneg.2 (hβ s (mem_Icc.1 hs).1).2)
    fun s hs ↦ sub_le_self _ (hβ s (mem_Icc.1 hs).1).1

/-- For a schedule with noise levels in `[0, 1]` the cumulative signal level decreases. -/
theorem alphaBar_antitone (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) : Antitone (alphaBar β) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [alphaBar_succ]
    exact mul_le_of_le_one_right (alphaBar_nonneg (fun s hs ↦ (hβ s hs).2) t)
      (sub_le_self _ (hβ (t + 1) (by lia)).1)

/-- For noise levels in `[0, 1]`, a step `t ≥ 1` with positive noise level brings the cumulative
signal level below `1`. -/
theorem alphaBar_lt_one (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {t : ℕ} (ht : 1 ≤ t)
    (hβt : 0 < β t) : alphaBar β t < 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [alphaBar_succ]
  have h₁ := alphaBar_le_one hβ t
  have hb := (hβ (t + 1) (by lia)).2
  nlinarith

end AlphaBar

/-! ### Paths and the forward chain -/

section Paths

variable {ι : Type*} [Fintype ι]

/-- The law of the forward chain on paths up to time `T`, started from the law `μ₀`: the initial
state is drawn from `μ₀`, and the state at time `n + 1` from `noiseKernel (1 - β (n + 1))` at the
state at time `n`. -/
noncomputable def forwardPath (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (T : ℕ) :
    Measure (Iic T → EuclideanSpace ℝ ι) :=
  chainPath μ₀ (fun n ↦ noiseKernel (1 - β (n + 1))) T

/-- Unfolding lemma for `forwardPath`. -/
theorem forwardPath_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (T : ℕ) :
    forwardPath μ₀ β T = chainPath μ₀ (fun n ↦ noiseKernel (1 - β (n + 1))) T :=
  (rfl)

instance (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀] (β : ℕ → ℝ) (T : ℕ) :
    IsFiniteMeasure (forwardPath μ₀ β T) := by
  rw [forwardPath_def]
  infer_instance

instance (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ₀] (β : ℕ → ℝ) (T : ℕ) :
    IsProbabilityMeasure (forwardPath μ₀ β T) := by
  rw [forwardPath_def]
  infer_instance

/-- The law `noiseKernel (alphaBar β t) ∘ₘ μ₀`. For a schedule with noise levels in `[0, 1]` this is
the law of the state at time `t` of the forward chain started from `μ₀` (`forwardPath_map_eval`). -/
noncomputable def forwardMarginal (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (t : ℕ) :
    Measure (EuclideanSpace ℝ ι) :=
  noiseKernel (alphaBar β t) ∘ₘ μ₀

/-- Unfolding lemma for `forwardMarginal`. -/
theorem forwardMarginal_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (t : ℕ) :
    forwardMarginal μ₀ β t = noiseKernel (alphaBar β t) ∘ₘ μ₀ :=
  (rfl)

instance (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (β : ℕ → ℝ) (t : ℕ) :
    SFinite (forwardMarginal μ₀ β t) := by
  rw [forwardMarginal_def]
  infer_instance

instance (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀] (β : ℕ → ℝ) (t : ℕ) :
    IsFiniteMeasure (forwardMarginal μ₀ β t) := by
  rw [forwardMarginal_def]
  infer_instance

instance (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ₀] (β : ℕ → ℝ) (t : ℕ) :
    IsProbabilityMeasure (forwardMarginal μ₀ β t) := by
  rw [forwardMarginal_def]
  infer_instance

/-- At time `0` the forward chain has not moved. -/
@[simp]
theorem forwardMarginal_zero (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) :
    forwardMarginal μ₀ β 0 = μ₀ := by
  rw [forwardMarginal_def, alphaBar_zero, noiseKernel_one, Measure.id_comp]

/-- The forward recursion for the marginals of the forward chain: the law at time `t + 1` is the
law at time `t` noised with signal level `1 - β (t + 1)`. -/
theorem forwardMarginal_succ (μ₀ : Measure (EuclideanSpace ℝ ι)) {β : ℕ → ℝ}
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (t : ℕ) :
    forwardMarginal μ₀ β (t + 1) = noiseKernel (1 - β (t + 1)) ∘ₘ forwardMarginal μ₀ β t := by
  have hb := hβ (t + 1) (by lia)
  rw [forwardMarginal_def, forwardMarginal_def, Measure.comp_assoc,
    noiseKernel_comp (alphaBar_le_one hβ t) (sub_nonneg.2 hb.2) (sub_le_self _ hb.1),
    alphaBar_succ]

/-- The standard Gaussian law is stationary for the forward chain. -/
theorem forwardMarginal_stdGaussian {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (t : ℕ) :
    forwardMarginal (stdGaussian (EuclideanSpace ℝ ι)) β t = stdGaussian (EuclideanSpace ℝ ι) :=
  stdGaussian_bind_noiseKernel (alphaBar_nonneg (fun s hs ↦ (hβ s hs).2) t)
    (alphaBar_le_one hβ t)

/-- For a schedule with noise levels in `[0, 1]`, the marginal of the forward chain at time `t` is
the law of the data observed through the Gaussian kernel with signal scale `√a_t` and noise scale
`√(1 - a_t)`, where `a_t = alphaBar β t`. -/
theorem forwardMarginal_eq_bind_gaussianKernel [DecidableEq ι] (μ₀ : Measure (EuclideanSpace ℝ ι))
    {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (t : ℕ) :
    forwardMarginal μ₀ β t =
      μ₀.bind (gaussianKernel √(alphaBar β t) (√(1 - alphaBar β t) ^ 2)) := by
  rw [forwardMarginal_def, noiseKernel_eq_gaussianKernel,
    Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ t))]

/-! ### Marginals of the path law -/

/-- The recursive marginals for the noising kernels have the closed Gaussian form. -/
theorem chainMarginal_noiseKernel (μ₀ : Measure (EuclideanSpace ℝ ι)) {β : ℕ → ℝ}
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (t : ℕ) :
    chainMarginal μ₀ (fun n ↦ noiseKernel (1 - β (n + 1))) t = forwardMarginal μ₀ β t := by
  induction t with
  | zero => rw [chainMarginal_zero, forwardMarginal_zero]
  | succ t ih => rw [chainMarginal_succ, ih, forwardMarginal_succ μ₀ hβ]

/-- Pushing the forward path law along `f` integrates the pushed-forward trajectory kernel,
started at the constant path, against `μ₀`. -/
private theorem forwardPath_map_eq_bind (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (T : ℕ)
    {γ : Type*} [MeasurableSpace γ] {f : (Iic T → EuclideanSpace ℝ ι) → γ} (hf : Measurable f)
    (κ : Kernel (EuclideanSpace ℝ ι) γ)
    (hκ : (Kernel.partialTraj (X := fun _ ↦ EuclideanSpace ℝ ι)
        (chainStep (fun n ↦ noiseKernel (1 - β (n + 1)))) 0 T).map f =
      κ.comap (pathEval 0 le_rfl) (measurable_pathEval 0 le_rfl)) :
    (forwardPath μ₀ β T).map f = κ ∘ₘ μ₀ := by
  rw [forwardPath_def, chainPath_def, Measure.map_comp _ _ hf, hκ, Kernel.coe_comap,
    Measure.bind_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_apply, pathEval_apply]

/-- For every sequence `β`, the forward path law starts from the initial law `μ₀`. -/
@[simp]
theorem forwardPath_map_eval_zero (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (T : ℕ) :
    (forwardPath μ₀ β T).map (pathEval 0 (Nat.zero_le T)) = μ₀ := by
  rw [forwardPath_def, chainPath_map_pathEval, chainMarginal_zero]

/-- **The marginals of the forward chain.** For a noise schedule with levels in `[0, 1]`, the state
at time `t ≤ T` of the forward chain started from `μ₀` has law
`forwardMarginal μ₀ β t = noiseKernel (alphaBar β t) ∘ₘ μ₀`. -/
theorem forwardPath_map_eval (μ₀ : Measure (EuclideanSpace ℝ ι)) {β : ℕ → ℝ}
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {T t : ℕ} (ht : t ≤ T) :
    (forwardPath μ₀ β T).map (pathEval t ht) = forwardMarginal μ₀ β t := by
  rw [forwardPath_def, chainPath_map_pathEval, chainMarginal_noiseKernel μ₀ hβ]

/-- **The `t`-step transition of the forward chain.** For a noise schedule with levels in `[0, 1]`,
the joint law of the states at times `0` and `t ≤ T` of the forward chain started from `μ₀` is
`μ₀ ⊗ₘ noiseKernel (alphaBar β t)`: given the initial state `x₀`, the state at time `t` has law
`noiseKernel (alphaBar β t) x₀`. -/
theorem forwardPath_map_eval_zero_eval (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀]
    {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {T t : ℕ} (ht : t ≤ T) :
    (forwardPath μ₀ β T).map (fun x ↦ (pathEval 0 (Nat.zero_le T) x, pathEval t ht x)) =
      μ₀ ⊗ₘ noiseKernel (alphaBar β t) := by
  rw [Measure.compProd_eq_comp_prod]
  refine forwardPath_map_eq_bind μ₀ β T (by fun_prop) _ ?_
  ext1 y
  set P := Kernel.partialTraj (X := fun _ ↦ EuclideanSpace ℝ ι)
    (chainStep (fun n ↦ noiseKernel (1 - β (n + 1)))) 0 T y with hP
  -- Under `P` the initial state is almost surely `y 0`.
  have h0 : P.map (pathEval 0 (Nat.zero_le T)) = Measure.dirac (pathEval 0 le_rfl y) := by
    rw [hP, ← Kernel.map_apply _ (by fun_prop), Kernel.partialTraj_map_pathEval_left,
      Kernel.deterministic_apply]
  have hae : ∀ᵐ x ∂P, pathEval 0 (Nat.zero_le T) x = pathEval 0 le_rfl y := by
    refine ae_of_ae_map (p := fun z ↦ z = pathEval 0 le_rfl y)
      (measurable_pathEval (X := fun _ ↦ EuclideanSpace ℝ ι) 0 (Nat.zero_le T)).aemeasurable ?_
    rw [h0, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have ht' : P.map (pathEval t ht) = noiseKernel (alphaBar β t) (pathEval 0 le_rfl y) := by
    rw [hP, partialTraj_chainStep_map_pathEval, chainMarginal_noiseKernel _ hβ,
      forwardMarginal_def, Measure.dirac_bind (by fun_prop)]
  rw [Kernel.map_apply _ (by fun_prop), Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, ← ht', Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_congr (hae.mono fun x hx ↦ by simp only [Function.comp_apply, hx])

end Paths

/-! ### Recovering the noise -/

variable {ι : Type*} {β : ℕ → ℝ} {t : ℕ}

/-- The noise recovered from the initial and noisy states at step `t`.
When the cumulative signal level is one this is zero by the convention for division by zero. -/
noncomputable def noiseOf (β : ℕ → ℝ) (t : ℕ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (√(1 - alphaBar β t))⁻¹ • (p.2 - √(alphaBar β t) • p.1)

/-- The recovered noise is the residual divided by the noise scale. -/
theorem noiseOf_apply (β : ℕ → ℝ) (t : ℕ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    noiseOf β t p = (√(1 - alphaBar β t))⁻¹ • (p.2 - √(alphaBar β t) • p.1) :=
  (rfl)

/-- Recovering the noise after noising with `ε` returns `ε`. -/
@[simp]
theorem noiseOf_add_smul (ha : alphaBar β t < 1) (x₀ ε : EuclideanSpace ℝ ι) :
    noiseOf β t (x₀, √(alphaBar β t) • x₀ + √(1 - alphaBar β t) • ε) = ε := by
  rw [noiseOf_apply, add_sub_cancel_left, inv_smul_smul₀ (Real.sqrt_pos.2 (sub_pos.2 ha)).ne']

/-- Noising the initial state with the recovered noise gives back the observed state. -/
@[simp]
theorem add_smul_noiseOf (ha : alphaBar β t < 1)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    √(alphaBar β t) • p.1 + √(1 - alphaBar β t) • noiseOf β t p = p.2 := by
  rw [noiseOf_apply, smul_inv_smul₀ (Real.sqrt_pos.2 (sub_pos.2 ha)).ne', add_sub_cancel]

/-- The recovered noise depends continuously on the two states. -/
@[fun_prop]
theorem continuous_noiseOf [Finite ι] (β : ℕ → ℝ) (t : ℕ) :
    Continuous (noiseOf (ι := ι) β t) := by
  have := Fintype.ofFinite ι
  simp only [funext (noiseOf_apply (ι := ι) β t)]
  fun_prop

variable [Fintype ι] {μ₀ : Measure (EuclideanSpace ℝ ι)}

/-- Under the joint forward law, the initial state and the recovered noise have product law
with a standard Gaussian second factor. -/
theorem hasLaw_prodMk_fst_noiseOf [SFinite μ₀] (ha : alphaBar β t < 1) :
    HasLaw (fun p ↦ (p.1, noiseOf β t p)) (μ₀.prod (stdGaussian (EuclideanSpace ℝ ι)))
      (μ₀ ⊗ₘ noiseKernel (alphaBar β t)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← Kernel.map_prod_eq_compProd_of_map _ (stdGaussian (EuclideanSpace ℝ ι))
    (fun x₀ ε ↦ √(alphaBar β t) • x₀ + √(1 - alphaBar β t) • ε)
    (by fun_prop) (fun x₀ ↦ (noiseKernel_apply_eq_map _ x₀).symm),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, noiseOf_add_smul ha, Prod.mk.eta, Measure.map_id']

/-- The recovered noise has the standard Gaussian law, even for heavy-tailed data. -/
theorem hasLaw_noiseOf [IsProbabilityMeasure μ₀] (ha : alphaBar β t < 1) :
    HasLaw (noiseOf β t) (stdGaussian (EuclideanSpace ℝ ι))
      (μ₀ ⊗ₘ noiseKernel (alphaBar β t)) :=
  measurePreserving_snd.hasLaw.fun_comp (hasLaw_prodMk_fst_noiseOf ha)

end TauCeti.Probability
