/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.FinitePerturbation
public import TauCeti.Probability.MarkovChain.DirichletForm

/-!
# The finite-chain logarithmic Sobolev constant

* `ProbabilityTheory.Kernel.logSobolevConstant` is the entropy Rayleigh infimum.
* `ProbabilityTheory.Kernel.logSobolevConstant_eq_sInf_positive` restricts the infimum to
  strictly positive functions.
* `ProbabilityTheory.Kernel.two_mul_logSobolevConstant_le_spectralGap` compares the two infima.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- The infimum of the Dirichlet form divided by the entropy of the squared function.
When no squared function has nonzero entropy, this is zero. -/
noncomputable def logSobolevConstant (κ : Kernel S S) (μ : Measure S) : ℝ :=
  sInf ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
    {f | μ.entropy (fun x => f x ^ 2) ≠ 0})

theorem logSobolevConstant_def (κ : Kernel S S) (μ : Measure S) :
    κ.logSobolevConstant μ =
      sInf ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
        {f | μ.entropy (fun x => f x ^ 2) ≠ 0}) :=
  (rfl)

variable (κ : Kernel S S) (μ : Measure S)

theorem logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero
    (h : ∀ f : S → ℝ, μ.entropy (fun x => f x ^ 2) = 0) : κ.logSobolevConstant μ = 0 := by
  have he : {f : S → ℝ | μ.entropy (fun x => f x ^ 2) ≠ 0} = ∅ := by ext f; simp [h f]
  rw [logSobolevConstant_def, he, Set.image_empty, Real.sInf_empty]

variable [MeasurableSingletonClass S] [IsProbabilityMeasure μ]

omit [Fintype S] in
private theorem entropy_sq_nonneg_finite [Finite S] (f : S → ℝ) :
    0 ≤ μ.entropy (fun x => f x ^ 2) :=
  μ.entropy_nonneg (Eventually.of_forall fun x => sq_nonneg (f x))
    Integrable.of_finite Integrable.of_finite

private theorem bddBelow_dirichletForm_div_entropy_sq :
    BddBelow ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
      {f | μ.entropy (fun x => f x ^ 2) ≠ 0}) :=
  ⟨0, by
    rintro _ ⟨f, -, rfl⟩
    exact div_nonneg (κ.dirichletForm_nonneg μ f) (entropy_sq_nonneg_finite μ f)⟩

/-- The logarithmic Sobolev constant of a finite chain is nonnegative. -/
theorem logSobolevConstant_nonneg : 0 ≤ κ.logSobolevConstant μ := by
  rw [logSobolevConstant_def]
  exact Real.sInf_nonneg fun _ ⟨f, _, hf⟩ => hf ▸
    div_nonneg (κ.dirichletForm_nonneg μ f) (entropy_sq_nonneg_finite μ f)

/-- Every function satisfies the logarithmic Sobolev inequality at the infimum constant. -/
theorem logSobolevConstant_mul_entropy_sq_le_dirichletForm (f : S → ℝ) :
    κ.logSobolevConstant μ * μ.entropy (fun x => f x ^ 2) ≤ κ.dirichletForm μ f := by
  rcases eq_or_ne (μ.entropy (fun x => f x ^ 2)) 0 with he | he
  · rw [he, mul_zero]
    exact κ.dirichletForm_nonneg μ f
  · refine (le_div_iff₀ ((entropy_sq_nonneg_finite μ f).lt_of_ne' he)).mp ?_
    exact csInf_le (bddBelow_dirichletForm_div_entropy_sq κ μ) ⟨f, he, rfl⟩

/-- Strictly positive functions give the same logarithmic Sobolev infimum. -/
theorem logSobolevConstant_eq_sInf_positive :
    κ.logSobolevConstant μ =
      sInf ((fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
        {f | (∀ x, 0 < f x) ∧ μ.entropy (fun x => f x ^ 2) ≠ 0}) := by
  let E (f : S → ℝ) := μ.entropy (fun x => f x ^ 2)
  let Q (f : S → ℝ) := κ.dirichletForm μ f / E f
  let A := Q '' {f | E f ≠ 0}
  let B := Q '' {f | (∀ x, 0 < f x) ∧ E f ≠ 0}
  rw [logSobolevConstant_def]
  change sInf A = sInf B
  have hBA : B ⊆ A := by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf.2, rfl⟩
  have hbd : BddBelow A := bddBelow_dirichletForm_div_entropy_sq κ μ
  by_cases ha : A.Nonempty
  · have hstep (f : S → ℝ) (hf : E f ≠ 0) : B.Nonempty ∧ sInf B ≤ Q f := by
      let g : S → ℝ := fun x => |f x|
      have he : E g = E f := by simp only [E, g, sq_abs]
      let p (t : ℝ) (x : S) := g x + t
      have hp0 : Tendsto p (𝓝[>] 0) (𝓝 g) := by
        have hp : Continuous p := continuous_pi fun x => continuous_const.add continuous_id
        simpa only [show p 0 = g by funext x; simp [p]] using
          (hp.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hgE : E g ≠ 0 := by rwa [he]
      have hpE : Tendsto (E ∘ p) (𝓝[>] 0) (𝓝 (E g)) :=
        (μ.continuous_entropy_sq_finite).continuousAt.tendsto.comp hp0
      have hgmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), Q (p t) ∈ B := by
        filter_upwards [self_mem_nhdsWithin, hpE.eventually_ne hgE] with t ht htE
        exact ⟨p t, ⟨fun x => add_pos_of_nonneg_of_pos (abs_nonneg _) ht, htE⟩, rfl⟩
      have hQ : Tendsto (Q ∘ p) (𝓝[>] 0) (𝓝 (Q g)) :=
        ((κ.continuous_dirichletForm μ).continuousAt.div
        (μ.continuous_entropy_sq_finite).continuousAt hgE).tendsto.comp hp0
      have hgQ : sInf B ≤ Q g :=
        ge_of_tendsto hQ (hgmem.mono fun _ ht => csInf_le (hbd.mono hBA) ht)
      have habs : LipschitzWith 1 (fun t : ℝ => |t|) := by
        refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
        simpa only [Real.norm_eq_abs, Real.dist_eq, NNReal.coe_one, one_mul] using
          dist_norm_norm_le x y
      obtain ⟨t, ht⟩ := hgmem.exists
      exact ⟨⟨Q (p t), ht⟩, hgQ.trans (by
        dsimp only [Q]
        rw [he]
        exact div_le_div_of_nonneg_right (κ.dirichletForm_comp_le μ f habs)
          (entropy_sq_nonneg_finite μ f))⟩
    obtain ⟨_, f, hf, rfl⟩ := ha
    refine le_antisymm (le_csInf (hstep f hf).1 fun _ h => csInf_le hbd (hBA h))
      (le_csInf ⟨Q f, f, hf, rfl⟩ ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact (hstep g hg).2
  · have hA : A = ∅ := Set.not_nonempty_iff_eq_empty.mp ha
    have hB : B = ∅ := Set.eq_empty_of_subset_empty (hA ▸ hBA)
    rw [hA, hB]

/-- Linearizing an entropy bound at the constant function gives a variance bound
with twice the original constant. -/
theorem two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le {c : ℝ}
    (h : ∀ f : S → ℝ, c * μ.entropy (fun x => f x ^ 2) ≤ κ.dirichletForm μ f)
    (f : S → ℝ) :
    (2 * c) * Var[f; μ] ≤ κ.dirichletForm μ f := by
  have hlim := (μ.tendsto_entropy_sq_affine_div_sq f).const_mul c
  rw [show (2 * c) * Var[f; μ] = c * (2 * Var[f; μ]) by ring]
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ ({0} : Set ℝ)ᶜ)
  have ht0 : t ≠ 0 := ht
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
  have htest := h (fun x => 1 + t * f x)
  have hscale : κ.dirichletForm μ (fun x => 1 + t * f x) = t ^ 2 * κ.dirichletForm μ f := by
    simpa only [add_comm, Pi.smul_apply, smul_eq_mul, dirichletForm_smul] using
      κ.dirichletForm_add_const μ (t • f) 1
  rw [hscale] at htest
  rw [← mul_div_assoc, div_le_iff₀ ht2, mul_comm (κ.dirichletForm μ f)]
  exact htest

private theorem two_mul_logSobolevConstant_le_spectralGap_of_probability :
    2 * κ.logSobolevConstant μ ≤ κ.spectralGap μ := by
  by_cases hv : ∃ f : S → ℝ, Var[f; μ] ≠ 0
  · refine le_spectralGap (κ := κ) hv fun f hf => ?_
    exact (le_div_iff₀ ((variance_nonneg f μ).lt_of_ne' hf)).mpr
      (κ.two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le μ
        (κ.logSobolevConstant_mul_entropy_sq_le_dirichletForm μ) f)
  · push Not at hv
    have hc : ∀ f : S → ℝ, μ.entropy (fun x => f x ^ 2) = 0 := by
      intro f
      have hfm : Measurable f := Measurable.of_discrete
      have hf2 : MemLp f 2 μ :=
        (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr Integrable.of_finite
      have he : evariance f μ = 0 := by rw [← ofReal_variance hf2, hv f, ENNReal.ofReal_zero]
      have hconst := (evariance_eq_zero_iff hfm.aemeasurable).mp he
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
  let A := (fun f : S → ℝ => κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) ''
    {f | μ.entropy (fun x => f x ^ 2) ≠ 0}
  change sInf A ≤ 0
  by_cases hA : BddBelow A
  · exact (csInf_le hA ⟨f, he, rfl⟩).trans hq
  · rw [csInf_of_not_bddBelow hA, Real.sInf_empty]

omit [Fintype S] [IsProbabilityMeasure μ] in
private theorem exists_entropy_sq_neg_of_singletons {x y : S}
    (hx : 0 < μ.real {x}) (hy : μ {y} = ⊤) :
    ∃ f : S → ℝ, μ.entropy (fun z => f z ^ 2) < 0 := by
  classical
  have hxy : x ≠ y := by
    rintro rfl
    simp [Measure.real, hy] at hx
  let f (z : S) : ℝ := if z = y then 1 else if z = x then 1 / 2 else 0
  refine ⟨f, ?_⟩
  have hno : ¬ Integrable (fun z => f z ^ 2) μ := by
    intro hi
    have hc : IntegrableOn (fun _ : S => (1 : ℝ)) {y} μ :=
      hi.integrableOn.congr_fun (by rintro z rfl; simp [f]) (MeasurableSet.singleton _)
    simp [hy] at hc
  have hlog : (fun z => f z ^ 2 * Real.log (f z ^ 2)) =
      ({x} : Set S).indicator (fun _ => (1 / 2 : ℝ) ^ 2 * Real.log ((1 / 2 : ℝ) ^ 2)) := by
    funext z
    by_cases hz : z = y
    · subst z
      simp [f, Ne.symm hxy]
    · by_cases hxz : z = x <;> simp [f, hz, hxz, hxy]
  rw [μ.entropy_def, hlog, integral_undef hno, zero_mul, sub_zero, integral_indicator_const,
    smul_eq_mul]
  · exact mul_neg_of_pos_of_neg hx (mul_neg_of_pos_of_neg (by norm_num)
      (Real.log_neg (by norm_num) (by norm_num)))
  · exact MeasurableSet.singleton _

omit [IsProbabilityMeasure μ] in
private theorem logSobolevConstant_nonpos_of_measure_univ_eq_top (hm : μ univ = ⊤) :
    κ.logSobolevConstant μ ≤ 0 := by
  by_cases h : ∃ x : S, 0 < μ.real {x}
  · obtain ⟨x, hx⟩ := h
    have hy : ∃ y : S, μ {y} = ⊤ := by
      by_contra! h
      have hsum : (∑ y : S, μ {y}) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr (fun y _ => h y)
      exact hsum (by simpa using hm)
    obtain ⟨y, hy⟩ := hy
    obtain ⟨f, hf⟩ := exists_entropy_sq_neg_of_singletons μ hx hy
    exact logSobolevConstant_nonpos_of_quotient κ μ hf.ne
      (div_nonpos_of_nonneg_of_nonpos (κ.dirichletForm_nonneg μ f) hf.le)
  · push Not at h
    have hform (f : S → ℝ) : κ.dirichletForm μ f = 0 := by
      simp [dirichletForm_def, fun x => (h x).antisymm measureReal_nonneg]
    by_cases hex : ∃ f : S → ℝ, μ.entropy (fun x => f x ^ 2) ≠ 0
    · obtain ⟨f, hf⟩ := hex
      exact logSobolevConstant_nonpos_of_quotient κ μ hf (by simp [hform])
    · push Not at hex
      rw [κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero μ hex]

omit [IsProbabilityMeasure μ] in
/-- Twice the logarithmic Sobolev constant is at most the spectral gap. Unit mass
gives the quadratic entropy comparison. At other masses the entropy Rayleigh
infimum is nonpositive under its totalized convention. -/
theorem two_mul_logSobolevConstant_le_spectralGap :
    2 * κ.logSobolevConstant μ ≤ κ.spectralGap μ := by
  by_cases hprob : μ univ = 1
  · have : IsProbabilityMeasure μ := ⟨hprob⟩
    exact two_mul_logSobolevConstant_le_spectralGap_of_probability κ μ
  have hc : κ.logSobolevConstant μ ≤ 0 := by
    by_cases htop : μ univ = ⊤
    · exact logSobolevConstant_nonpos_of_measure_univ_eq_top κ μ htop
    by_cases hzero : μ = 0
    · rw [κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero μ (by simp [hzero])]
    have hm0 : μ.real univ ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨fun h => hzero (Measure.measure_univ_eq_zero.mp h), htop⟩
    have hm1 : μ.real univ ≠ 1 := by
      intro hm
      apply hprob
      exact le_antisymm ((ENNReal.toReal_le_toReal htop (by simp)).mp
        (by simpa [Measure.real] using hm.le)) ((ENNReal.toReal_le_toReal (by simp) htop).mp
        (by simpa [Measure.real] using hm.ge))
    have he : μ.entropy (fun _ => (1 : ℝ) ^ 2) ≠ 0 := by
      simpa [Measure.entropy_const] using mul_ne_zero hm0
        (Real.log_ne_zero_of_pos_of_ne_one (measureReal_nonneg.lt_of_ne' hm0) hm1)
    exact logSobolevConstant_nonpos_of_quotient κ μ he (by simp [dirichletForm_const])
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc).trans spectralGap_nonneg

end ProbabilityTheory.Kernel
