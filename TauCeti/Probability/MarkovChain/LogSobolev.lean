/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
public import TauCeti.Probability.MarkovChain.DirichletForm

import Mathlib.Basic.Real.Pointwise
import TauCeti.MeasureTheory.Integral.Entropy.Finite.Perturbation

/-!
# The finite-chain logarithmic Sobolev constant

For a probability measure on a finite state space with measurable singletons, the entropy
Rayleigh infimum supplies the coefficient in the logarithmic Sobolev inequality.
Strictly positive tests give the same infimum. Linearizing the inequality at the constant
function one gives a Poincaré bound, which yields the comparison with the spectral gap.

The perturbation follows Colin Defant's
[CycleCutoff proof](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiImpliesPoincare.lean#L60-L130).
The classical comparison is due to Aldous and Fill, *Reversible Markov Chains and Random
Walks on Graphs*, [Chapter 8, Lemma 22](https://www.stat.berkeley.edu/~aldous/RWG/Chap08.pdf#page=27).
The comparison here allows kernels without reversibility or irreducibility assumptions.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Pointwise Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- The real `sInf` of the quotients `E(f) / Ent_μ(f²)` over functions with nonzero squared
entropy. The value is zero when the quotient set is empty or unbounded below. The quotient set
is bounded below for a probability measure on a finite state space with measurable singletons. -/
noncomputable def logSobolevConstant (κ : Kernel S S) (μ : Measure S) : ℝ :=
  sInf ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
    {f | μ.entropy (fun x => f x ^ 2) ≠ 0})

/-- The defining formula of the logarithmic Sobolev constant. -/
theorem logSobolevConstant_def (κ : Kernel S S) (μ : Measure S) :
    κ.logSobolevConstant μ =
      sInf ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
        {f | μ.entropy (fun x => f x ^ 2) ≠ 0}) :=
  (rfl)

variable (κ : Kernel S S) (μ : Measure S)

/-- The logarithmic Sobolev constant is zero when every squared function has zero entropy. -/
theorem logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero
    (h : ∀ f : S → ℝ, μ.entropy (fun x => f x ^ 2) = 0) : κ.logSobolevConstant μ = 0 := by
  have he : {f : S → ℝ | μ.entropy (fun x => f x ^ 2) ≠ 0} = ∅ := by ext f; simp [h f]
  rw [logSobolevConstant_def, he, Set.image_empty, Real.sInf_empty]

/-- The logarithmic Sobolev constant is zero when the Dirichlet form vanishes on every test
function. -/
theorem logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero
    (h : ∀ f : S → ℝ, κ.dirichletForm μ f = 0) : κ.logSobolevConstant μ = 0 := by
  rw [logSobolevConstant_def]
  exact le_antisymm (Real.sInf_nonpos (by rintro _ ⟨f, -, rfl⟩; simp [h f]))
    (Real.sInf_nonneg (by rintro _ ⟨f, -, rfl⟩; simp [h f]))

/-- The lazy kernel has half the logarithmic Sobolev constant of the original kernel. -/
@[simp]
theorem logSobolevConstant_lazyKernel [MeasurableSingletonClass S] :
    (lazyKernel κ).logSobolevConstant μ = κ.logSobolevConstant μ / 2 := by
  have himage :
      (fun f : S → ℝ => (lazyKernel κ).dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
        {f | μ.entropy (fun x => f x ^ 2) ≠ 0} =
      (2⁻¹ : ℝ) • ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
        {f | μ.entropy (fun x => f x ^ 2) ≠ 0}) := by
    rw [← Set.image_smul, Set.image_image]
    refine Set.image_congr fun f _ => ?_
    rw [dirichletForm_lazyKernel, smul_eq_mul]
    ring
  rw [logSobolevConstant_def, himage, Real.sInf_smul_of_nonneg (by norm_num), smul_eq_mul,
    ← logSobolevConstant_def, inv_mul_eq_div]

/-- The logarithmic Sobolev constant of the zero measure is zero. -/
@[simp]
theorem logSobolevConstant_zero_measure : κ.logSobolevConstant (0 : Measure S) = 0 :=
  κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero _ (by simp)

/-- The logarithmic Sobolev constant of a point mass is zero. -/
@[simp]
theorem logSobolevConstant_dirac [MeasurableSingletonClass S] (x : S) :
    κ.logSobolevConstant (Measure.dirac x) = 0 :=
  κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero _ (by simp)

/-- The logarithmic Sobolev constant of a subsingleton probability space is zero. -/
@[simp]
theorem logSobolevConstant_eq_zero_of_subsingleton [Subsingleton S] [IsProbabilityMeasure μ] :
    κ.logSobolevConstant μ = 0 :=
  κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero μ (by simp)

/-- A lower bound on all entropy Rayleigh quotients bounds the logarithmic Sobolev constant
from below, provided some squared function has nonzero entropy. -/
theorem le_logSobolevConstant {c : ℝ} (h : ∃ f : S → ℝ, μ.entropy (fun x => f x ^ 2) ≠ 0)
    (hc : ∀ f : S → ℝ, μ.entropy (fun x => f x ^ 2) ≠ 0 →
      c ≤ κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) :
    c ≤ κ.logSobolevConstant μ := by
  obtain ⟨f, hf⟩ := h
  rw [logSobolevConstant_def]
  refine le_csInf ⟨_, f, hf, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact hc g hg

variable [MeasurableSingletonClass S] [IsProbabilityMeasure μ]

private theorem zero_mem_lowerBounds_dirichletForm_div_entropy_sq :
    0 ∈ lowerBounds ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
      {f | μ.entropy (fun x => f x ^ 2) ≠ 0}) := by
  rintro _ ⟨f, -, rfl⟩
  exact div_nonneg (κ.dirichletForm_nonneg μ f) (μ.entropy_sq_nonneg_finite f)

/-- For a probability measure, the logarithmic Sobolev constant is nonnegative. -/
theorem logSobolevConstant_nonneg : 0 ≤ κ.logSobolevConstant μ := by
  rw [logSobolevConstant_def]
  exact Real.sInf_nonneg (zero_mem_lowerBounds_dirichletForm_div_entropy_sq κ μ)

/-- For a probability measure, the logarithmic Sobolev constant is at most the Rayleigh
quotient of every function with nonzero squared entropy. -/
theorem logSobolevConstant_le_dirichletForm_div_entropy_sq {f : S → ℝ}
    (hf : μ.entropy (fun x => f x ^ 2) ≠ 0) :
    κ.logSobolevConstant μ ≤ κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2) := by
  rw [logSobolevConstant_def]
  exact csInf_le ⟨0, zero_mem_lowerBounds_dirichletForm_div_entropy_sq κ μ⟩ ⟨f, hf, rfl⟩

/-- For a probability measure, every function satisfies the logarithmic Sobolev inequality
at the infimum constant. -/
theorem logSobolevConstant_mul_entropy_sq_le_dirichletForm (f : S → ℝ) :
    κ.logSobolevConstant μ * μ.entropy (fun x => f x ^ 2) ≤ κ.dirichletForm μ f := by
  rcases eq_or_ne (μ.entropy (fun x => f x ^ 2)) 0 with he | he
  · rw [he, mul_zero]
    exact κ.dirichletForm_nonneg μ f
  · have hpos := (μ.entropy_sq_nonneg_finite f).lt_of_ne' he
    exact (le_div_iff₀ hpos).mp (κ.logSobolevConstant_le_dirichletForm_div_entropy_sq μ he)

/-- For a probability measure, the coefficient in any logarithmic Sobolev inequality is at
most the logarithmic Sobolev constant when some squared function has nonzero entropy. -/
theorem le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm {c : ℝ}
    (h : ∃ f : S → ℝ, μ.entropy (fun x => f x ^ 2) ≠ 0)
    (hc : ∀ f : S → ℝ, c * μ.entropy (fun x => f x ^ 2) ≤ κ.dirichletForm μ f) :
    c ≤ κ.logSobolevConstant μ := by
  refine κ.le_logSobolevConstant μ h fun f hf => ?_
  have hpos := (μ.entropy_sq_nonneg_finite f).lt_of_ne' hf
  exact (le_div_iff₀ hpos).mpr (hc f)

private theorem exists_pos_and_sInf_positive_le_dirichletForm_div_entropy_sq
    (f : S → ℝ) (hf : μ.entropy (fun x => f x ^ 2) ≠ 0) {B : Set ℝ}
    (hB : B = (fun g : S → ℝ => κ.dirichletForm μ g / μ.entropy (fun x => g x ^ 2)) ''
      {g | (∀ x, 0 < g x) ∧ μ.entropy (fun x => g x ^ 2) ≠ 0}) :
    B.Nonempty ∧ sInf B ≤ κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2) := by
  let E (g : S → ℝ) := μ.entropy (fun x => g x ^ 2)
  let Q (g : S → ℝ) := κ.dirichletForm μ g / E g
  let g : S → ℝ := fun x => |f x|
  have he : E g = E f := by simp only [E, g, sq_abs]
  let p (t : ℝ) (x : S) := g x + t
  have hp0 : Tendsto p (𝓝[>] 0) (𝓝 g) := by
    have hp : Continuous p := continuous_pi fun x => continuous_const.add continuous_id
    have hp_zero : p 0 = g := by funext x; simp [p]
    simpa only [hp_zero] using
      (hp.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hE : Continuous E :=
    μ.continuous_entropy_finite.comp (continuous_pi fun x => (continuous_apply x).pow 2)
  have hgE : E g ≠ 0 := by rwa [he]
  have hpE : Tendsto (E ∘ p) (𝓝[>] 0) (𝓝 (E g)) :=
    hE.continuousAt.tendsto.comp hp0
  have hgmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), Q (p t) ∈ B := by
    filter_upwards [self_mem_nhdsWithin, hpE.eventually_ne hgE] with t ht htE
    rw [hB]
    exact ⟨p t, ⟨fun x => add_pos_of_nonneg_of_pos (abs_nonneg _) ht, htE⟩, rfl⟩
  have hQ : Tendsto (Q ∘ p) (𝓝[>] 0) (𝓝 (Q g)) :=
    ((κ.continuous_dirichletForm μ).continuousAt.div hE.continuousAt hgE).tendsto.comp hp0
  have hbd : BddBelow B := ⟨0, by
    rw [hB]
    rintro _ ⟨v, hv, rfl⟩
    exact (zero_mem_lowerBounds_dirichletForm_div_entropy_sq κ μ) ⟨v, hv.2, rfl⟩⟩
  have hgQ : sInf B ≤ Q g :=
    ge_of_tendsto hQ (hgmem.mono fun _ ht => csInf_le hbd ht)
  have habs : LipschitzWith 1 (fun t : ℝ => |t|) := by
    simpa only [Real.norm_eq_abs] using! (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ))
  obtain ⟨t, ht⟩ := hgmem.exists
  refine ⟨⟨Q (p t), ht⟩, hgQ.trans ?_⟩
  dsimp only [Q]
  rw [he]
  exact div_le_div_of_nonneg_right (κ.dirichletForm_comp_le μ f habs)
    (μ.entropy_sq_nonneg_finite f)

/-- For a probability measure, strictly positive functions of nonzero squared entropy give
the same logarithmic Sobolev infimum. -/
theorem logSobolevConstant_eq_sInf_positive :
    κ.logSobolevConstant μ =
      sInf ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
        {f | (∀ x, 0 < f x) ∧ μ.entropy (fun x => f x ^ 2) ≠ 0}) := by
  let E (f : S → ℝ) := μ.entropy (fun x => f x ^ 2)
  let Q (f : S → ℝ) := κ.dirichletForm μ f / E f
  let A := Q '' {f | E f ≠ 0}
  let B := Q '' {f | (∀ x, 0 < f x) ∧ E f ≠ 0}
  have hBA : B ⊆ A := by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf.2, rfl⟩
  have hbd : BddBelow A := ⟨0, zero_mem_lowerBounds_dirichletForm_div_entropy_sq κ μ⟩
  have hstep (f : S → ℝ) (hf : E f ≠ 0) : B.Nonempty ∧ sInf B ≤ Q f :=
    exists_pos_and_sInf_positive_le_dirichletForm_div_entropy_sq κ μ f hf rfl
  have hinf : sInf A = sInf B := by
    by_cases ha : A.Nonempty
    · obtain ⟨_, f, hf, rfl⟩ := ha
      refine le_antisymm (csInf_le_csInf hbd (hstep f hf).1 hBA)
        (le_csInf ⟨Q f, f, hf, rfl⟩ ?_)
      rintro _ ⟨g, hg, rfl⟩
      exact (hstep g hg).2
    · have hA : A = ∅ := Set.not_nonempty_iff_eq_empty.mp ha
      have hB : B = ∅ := Set.eq_empty_of_subset_empty (hA ▸ hBA)
      rw [hA, hB]
  simpa only [logSobolevConstant_def, A, B, Q, E] using hinf

/-- For a probability measure, a logarithmic Sobolev inequality on strictly positive tests
bounds the constant from below when some squared function has nonzero entropy. -/
theorem le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm_of_pos {c : ℝ}
    (h : ∃ f : S → ℝ, μ.entropy (fun x => f x ^ 2) ≠ 0)
    (hc : ∀ f : S → ℝ, (∀ x, 0 < f x) →
      c * μ.entropy (fun x => f x ^ 2) ≤ κ.dirichletForm μ f) :
    c ≤ κ.logSobolevConstant μ := by
  obtain ⟨f, hf⟩ := h
  rw [logSobolevConstant_eq_sInf_positive]
  refine le_csInf
    (exists_pos_and_sInf_positive_le_dirichletForm_div_entropy_sq κ μ f hf rfl).1 ?_
  rintro _ ⟨g, ⟨hg, hge⟩, rfl⟩
  exact (le_div_iff₀ ((μ.entropy_sq_nonneg_finite g).lt_of_ne' hge)).mpr (hc g hg)

/-- For a probability measure, linearizing an entropy bound on strictly positive tests at
the constant function one gives a variance bound with twice the original constant. -/
theorem two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le {c : ℝ}
    (h : ∀ f : S → ℝ, (∀ x, 0 < f x) →
      c * μ.entropy (fun x => f x ^ 2) ≤ κ.dirichletForm μ f)
    (f : S → ℝ) :
    (2 * c) * Var[f; μ] ≤ κ.dirichletForm μ f := by
  have hlim := (μ.tendsto_entropy_sq_affine_div_sq f).const_mul c
  have hcoeff : (2 * c) * Var[f; μ] = c * (2 * Var[f; μ]) := by ring
  rw [hcoeff]
  apply le_of_tendsto hlim
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, 0 < 1 + t * f x := by
    refine eventually_all.2 fun x => ?_
    have hcont : Continuous (fun t : ℝ => 1 + t * f x) := by fun_prop
    exact hcont.continuousAt.eventually (Ioi_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, hpos.filter_mono nhdsWithin_le_nhds] with t ht htpos
  have ht0 : t ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
  have htest := h (fun x => 1 + t * f x) htpos
  have hscale : κ.dirichletForm μ (fun x => 1 + t * f x) = t ^ 2 * κ.dirichletForm μ f := by
    have haffine : (fun x => 1 + t * f x) = fun x => (t • f) x + 1 := by
      funext x
      simpa only [Pi.smul_apply, smul_eq_mul] using add_comm 1 (t * f x)
    rw [haffine, dirichletForm_add_const, dirichletForm_smul]
  rw [hscale] at htest
  rw [← mul_div_assoc, div_le_iff₀ ht2, mul_comm (κ.dirichletForm μ f)]
  exact htest

/-- For a probability measure, linearizing the entropy inequality gives an upper bound on
twice the logarithmic Sobolev constant by the spectral gap. -/
theorem two_mul_logSobolevConstant_le_spectralGap_of_probability :
    2 * κ.logSobolevConstant μ ≤ κ.spectralGap μ := by
  by_cases hv : ∃ f : S → ℝ, Var[f; μ] ≠ 0
  · refine le_spectralGap (κ := κ) hv fun f hf => ?_
    exact (le_div_iff₀ ((variance_nonneg f μ).lt_of_ne' hf)).mpr
      (κ.two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le μ
        (fun g _ => κ.logSobolevConstant_mul_entropy_sq_le_dirichletForm μ g) f)
  · push Not at hv
    have hc : ∀ f : S → ℝ, μ.entropy (fun x => f x ^ 2) = 0 := by
      intro f
      have hconst := ae_eq_integral_of_variance_eq_zero MemLp.of_discrete (hv f)
      have hs : (fun x => f x ^ 2) =ᵐ[μ] fun _ => (∫ x, f x ∂μ) ^ 2 := by
        filter_upwards [hconst] with x hx using congrArg (· ^ 2) hx
      rw [μ.entropy_congr_ae hs, μ.entropy_const_of_isProbabilityMeasure]
    rw [κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero μ hc, mul_zero]
    exact spectralGap_nonneg

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass S] in
private theorem logSobolevConstant_nonpos_of_quotient {f : S → ℝ}
    (he : μ.entropy (fun x => f x ^ 2) ≠ 0)
    (hq : κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2) ≤ 0) :
    κ.logSobolevConstant μ ≤ 0 := by
  rw [logSobolevConstant_def]
  exact Real.sInf_nonpos' ⟨_, ⟨f, he, rfl⟩, hq⟩

omit [IsProbabilityMeasure μ] in
private theorem logSobolevConstant_nonpos_of_measure_univ_eq_top (hm : μ univ = ⊤) :
    κ.logSobolevConstant μ ≤ 0 := by
  by_cases h : ∃ x : S, 0 < μ.real {x}
  · obtain ⟨x, hx⟩ := h
    have hsum : (∑ y : S, μ {y}) = ⊤ := by
      simpa only [sum_measure_singleton, Finset.coe_univ] using hm
    obtain ⟨y, _, hy⟩ := ENNReal.sum_eq_top.mp hsum
    obtain ⟨f, hf⟩ := μ.exists_entropy_sq_neg_of_singletons hx hy
    exact logSobolevConstant_nonpos_of_quotient κ μ hf.ne
      (div_nonpos_of_nonneg_of_nonpos (κ.dirichletForm_nonneg μ f) hf.le)
  · push Not at h
    have hform (f : S → ℝ) : κ.dirichletForm μ f = 0 := by
      simp [dirichletForm_def, fun x => (h x).antisymm measureReal_nonneg]
    exact (κ.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero μ hform).le

omit [IsProbabilityMeasure μ] in
/-- For a reference measure whose total mass differs from one, the logarithmic Sobolev
constant is nonpositive under the totalized entropy and infimum conventions. -/
theorem logSobolevConstant_nonpos_of_measure_univ_ne_one (hprob : μ univ ≠ 1) :
    κ.logSobolevConstant μ ≤ 0 := by
  by_cases htop : μ univ = ⊤
  · exact logSobolevConstant_nonpos_of_measure_univ_eq_top κ μ htop
  by_cases hzero : μ = 0
  · simp [hzero]
  have hm0 : μ.real univ ≠ 0 :=
    (measureReal_ne_zero_iff htop).mpr (fun h => hzero (Measure.measure_univ_eq_zero.mp h))
  have hm1 : μ.real univ ≠ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_ne_one] using hprob
  have he : μ.entropy (fun _ => (1 : ℝ) ^ 2) ≠ 0 := by
    simpa [Measure.entropy_const] using mul_ne_zero hm0
      (Real.log_ne_zero_of_pos_of_ne_one (measureReal_nonneg.lt_of_ne' hm0) hm1)
  exact logSobolevConstant_nonpos_of_quotient κ μ he (by simp [dirichletForm_const])

omit [IsProbabilityMeasure μ] in
/-- Twice the logarithmic Sobolev constant is at most the spectral gap. Unit mass
gives the quadratic entropy comparison. At other masses the entropy Rayleigh
infimum is nonpositive under its totalized convention. -/
theorem two_mul_logSobolevConstant_le_spectralGap :
    2 * κ.logSobolevConstant μ ≤ κ.spectralGap μ := by
  by_cases hprob : μ univ = 1
  · have : IsProbabilityMeasure μ := ⟨hprob⟩
    exact κ.two_mul_logSobolevConstant_le_spectralGap_of_probability μ
  have hc := κ.logSobolevConstant_nonpos_of_measure_univ_ne_one μ hprob
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc).trans spectralGap_nonneg

end ProbabilityTheory.Kernel
