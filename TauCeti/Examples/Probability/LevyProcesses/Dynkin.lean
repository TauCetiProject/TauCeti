/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Generator
public import TauCeti.Probability.Process.SkorokhodSpace.MartingaleApproximation
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Dynkin
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Process.Progressive

/-!
# Examples for Dynkin's martingales of a Lévy process

For Brownian motion `B` and a Schwartz function `f`, `f (B t) - ∫_0^t f'' (B s) / 2 ds` is a
martingale.

The other examples concern the random walks in continuous time on `ℝ` which jump by `1 / m` and by
`-1 / m`, each at rate `m² / 2`, for `m = n + 1`. They are Lévy processes, with generator
`A_n f (x) = (m² / 2) (f (x + 1 / m) + f (x - 1 / m) - 2 f x)`. If `f` is twice continuously
differentiable with compact support, then `f (X_n)` has martingale drift `A_n f (X_n)`, and
`|A_n f| ≤ sup |f''| / 2`, uniformly in `n`. So `f (X_n)` is its own martingale approximation, with
the exponent `p = ∞`. By density, the processes `f (X_n)` are martingale approximable for every
continuous function `f` vanishing at infinity, and their laws on the Skorokhod space are tight.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 9.4, for the tightness criterion.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal SchwartzMap Topology ZeroAtInfty

namespace TauCeti.Examples.LevyDynkin

/-- For Brownian motion `B`, adapted to a filtration whose past is independent of its increments,
with `(t, ω) ↦ B t ω` progressively measurable, `f (B t) - ∫_0^t f'' (B s) / 2 ds` is a
martingale. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (hB : IsPreBrownianReal B P) (hℱ : IsStronglyProgressive ℱ B)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (B t - B s) inferInstance) (ℱ s) P)
    (f : 𝓢(ℝ, ℝ)) :
    Martingale (fun t ω ↦ f (B t ω) - ∫ s in Iic t, iteratedDeriv 2 f (B s ω) / 2 ∂nnvolume)
      ℱ P := by
  have hm (t : ℝ≥0) : Measurable (B t) := ((hℱ.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hT : HasLevyTriplet (P.map (B 1)) (.gaussian 0 1) :=
    hasLevyTriplet_gaussian_iff.2 (hB.hasLaw_eval 1).map_eq
  simpa [div_eq_inv_mul] using (IsLevyProcessInLaw.of_isPreBrownianReal hB hm)
    |>.martingale_schwartzMap_comp_sub_setIntegral_levyGenerator hT hℱ hindep f

/-! ### Random walks with small steps -/

/-- The Lévy triplet of the random walk in continuous time with steps `1 / (n + 1)` and
`-1 / (n + 1)`, each at rate `(n + 1)² / 2`. -/
noncomputable def walkTriplet (n : ℕ) : LevyTriplet :=
  .compoundPoisson (((n + 1 : ℝ≥0) ^ 2 / 2) •
    (Measure.dirac (1 / (n + 1 : ℝ)) + Measure.dirac (-(1 / (n + 1 : ℝ)))))

/-- Unfolding `walkTriplet`. -/
theorem walkTriplet_def (n : ℕ) : walkTriplet n = .compoundPoisson (((n + 1 : ℝ≥0) ^ 2 / 2) •
    (Measure.dirac (1 / (n + 1 : ℝ)) + Measure.dirac (-(1 / (n + 1 : ℝ))))) :=
  (rfl)

/-- The generator of the walk is a second difference quotient, for every function `f`. -/
theorem levyGenerator_walkTriplet (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    levyGenerator (walkTriplet n) f x =
      (n + 1) ^ 2 / 2 * (f (x + 1 / (n + 1)) + f (x - 1 / (n + 1)) - 2 * f x) := by
  have hi (g : ℝ → ℝ) (a : ℝ) : Integrable g (Measure.dirac a) := integrable_dirac (by simp)
  rw [walkTriplet_def, levyGenerator_compoundPoisson _
    (((hi _ _).add_measure (hi _ _)).smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_add_measure (hi _ _) (hi _ _), integral_dirac, integral_dirac, NNReal.smul_def]
  push_cast
  rw [smul_eq_mul, sub_eq_add_neg x]
  ring

/-- If `f` is twice continuously differentiable with `|f''| ≤ M`, then `|A_n f| ≤ M / 2`, uniformly
in `n`. -/
theorem norm_levyGenerator_walkTriplet_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ M) (n : ℕ) (x : ℝ) :
    ‖levyGenerator (walkTriplet n) f x‖ ≤ M / 2 := by
  have h := hf.abs_add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le
    (fun y ↦ by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hM y) x (1 / (n + 1))
  rw [← Real.norm_eq_abs] at h
  rw [levyGenerator_walkTriplet, norm_mul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1) ^ 2 / 2)]
  calc _ ≤ ((n : ℝ) + 1) ^ 2 / 2 * (M * ‖1 / ((n : ℝ) + 1)‖ ^ 2) := by gcongr
    _ = M / 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      field_simp

section Walk

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Let `X` be a walk, progressively measurable for `ℱ`, with every increment `X t - X s`, `s ≤ t`,
independent of `ℱ s`. For `f` continuous and vanishing at infinity, `f (X)` has martingale drift
`A_n f (X)`. -/
theorem hasMartingaleDrift_walk {n : ℕ} (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) (walkTriplet n)) (hℱ : IsStronglyProgressive ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (f : C₀(ℝ, ℝ)) :
    HasMartingaleDrift ℱ P (fun t ω ↦ f (X t ω))
      fun t ω ↦ levyGenerator (walkTriplet n) f (X t ω) := by
  -- For Schwartz functions this is Dynkin's martingale. As `A_n` is continuous for uniform
  -- convergence, it extends to the uniform limits of Schwartz functions.
  have := hX.isProbabilityMeasure
  have hXm := hℱ.stronglyMeasurable_uncurry
  -- `A_n` as an operator on bounded continuous functions.
  let A (g : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ := ((n + 1 : ℝ) ^ 2 / 2) •
    (g.compContinuous ⟨fun x ↦ x + 1 / (n + 1), by fun_prop⟩ +
      g.compContinuous ⟨fun x ↦ x - 1 / (n + 1), by fun_prop⟩ - (2 : ℝ) • g)
  have hA (g : C₀(ℝ, ℝ)) : ⇑(A g.toBCF) = levyGenerator (walkTriplet n) g := by
    ext x
    simp [A, levyGenerator_walkTriplet]
  have hAc : Continuous A := by
    have := BoundedContinuousFunction.continuous_compContinuous (β := ℝ)
      ⟨fun x : ℝ ↦ x + 1 / (n + 1), by fun_prop⟩
    have := BoundedContinuousFunction.continuous_compContinuous (β := ℝ)
      ⟨fun x : ℝ ↦ x - 1 / (n + 1), by fun_prop⟩
    fun_prop
  have hclosed : IsClosed {g : C₀(ℝ, ℝ) | Martingale
      (fun t ω ↦ g (X t ω) - ∫ s in Iic t, A g.toBCF (X s ω) ∂nnvolume) ℱ P} :=
    (isClosed_setOf_martingale_comp_sub_setIntegral (E := ℝ) (Z := X) (by simp) fun ω ↦
      (hXm.comp_measurable (measurable_prodMk_right (y := ω))).aestronglyMeasurable).preimage
        ((continuous_id.prodMk hAc).comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous)
  have h : Martingale (fun t ω ↦ f (X t ω) - ∫ s in Iic t, A f.toBCF (X s ω) ∂nnvolume) ℱ P := by
    refine (SchwartzMap.denseRange_toZeroAtInftyCLM ℝ ℝ ℝ).induction_on (p := fun g ↦
      Martingale (fun t ω ↦ g (X t ω) - ∫ s in Iic t, A g.toBCF (X s ω) ∂nnvolume) ℱ P)
      f hclosed fun g ↦ ?_
    have hg : ⇑(SchwartzMap.toZeroAtInftyCLM ℝ ℝ ℝ g) = g := by ext; simp
    simpa only [hA, hg] using
      hX.martingale_schwartzMap_comp_sub_setIntegral_levyGenerator hT hℱ hindep g
  rw [hA] at h
  exact ⟨hA f ▸ (A f.toBCF).continuous.measurable.comp hXm.measurable, h⟩

end Walk

section Family

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  {F : ∀ n, Filtration ℝ≥0 (m n)} {X : ∀ n, ℝ≥0 → Ω n → ℝ}

/-- If `f` is twice continuously differentiable with `|f''| ≤ M`, then the mean of the supremum norm
of the drift `A_n f (X)` on `[0, S]` is at most `M / 2`, uniformly in `n` and `S`, for every jointly
measurable process `X`. -/
theorem lintegral_eLpNorm_levyGenerator_walkTriplet_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable (Function.uncurry X)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ M) (n : ℕ) (S : ℝ≥0) :
    ∫⁻ ω, eLpNorm (fun t ↦ levyGenerator (walkTriplet n) f (X t ω)) ∞
      (nnvolume.restrict (Iic S)) ∂P ≤ ENNReal.ofReal (M / 2) := by
  have hL : Measurable (levyGenerator (walkTriplet n) f) := by
    have := hf.continuous
    simp only [funext (levyGenerator_walkTriplet n f)]
    fun_prop
  have hb (ω : Ω) : eLpNorm (fun t ↦ levyGenerator (walkTriplet n) f (X t ω)) ∞
      (nnvolume.restrict (Iic S)) ≤ ENNReal.ofReal (M / 2) := by
    have hm : Measurable fun t ↦ levyGenerator (walkTriplet n) f (X t ω) :=
      hL.comp (hX.comp measurable_prodMk_right)
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound
      (ae_of_all _ fun t ↦ norm_levyGenerator_walkTriplet_le hf hM n _)
  exact (lintegral_mono hb).trans (by simp)

/-- **Martingale approximations of the walks.** Let the walks `X_n` be progressively measurable for
filtrations of whose past their increments are independent. If `f` is twice continuously
differentiable with compact support, then `f (X_n)` has martingale drift `A_n f (X_n)`, and the
means of the norms of these drifts in `L^∞([0, S])` are bounded uniformly in `n` and `S`. So
`f (X_n)` is its own martingale approximation, with the exponent `p = ∞`. -/
example (hX : ∀ n, IsLevyProcessInLaw (X n) (μ n))
    (hT : ∀ n, HasLevyTriplet ((μ n).map (X n 1)) (walkTriplet n))
    (hF : ∀ n, IsStronglyProgressive (F n) (X n))
    (hindep : ∀ n, ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (X n t - X n s) inferInstance) (F n s) (μ n))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∀ n, HasMartingaleDrift (F n) (μ n) (fun t ω ↦ f (X n t ω))
      fun t ω ↦ levyGenerator (walkTriplet n) f (X n t ω)) ∧
    ∃ M, ∀ n S, ∫⁻ ω, eLpNorm (fun t ↦ levyGenerator (walkTriplet n) f (X n t ω)) ∞
      (nnvolume.restrict (Iic S)) ∂μ n ≤ ENNReal.ofReal (M / 2) := by
  obtain ⟨M, hM⟩ := (hf.continuous_iteratedDeriv 2 le_rfl).bounded_above_of_compact_support
    (by simpa [iteratedDeriv_succ] using hc.deriv.deriv)
  refine ⟨fun n ↦ hasMartingaleDrift_walk (hX n) (hT n) (hF n) (hindep n)
    ⟨⟨f, hf.continuous⟩, hc.is_zero_at_infty⟩, M, fun n S ↦ ?_⟩
  have := (hX n).isProbabilityMeasure
  exact lintegral_eLpNorm_levyGenerator_walkTriplet_le
    (hF n).stronglyMeasurable_uncurry.measurable hf hM n S

/-- Let the walks `X_n` be progressively measurable for filtrations of whose past their increments
are independent. Then the processes `f (X_n)` are martingale approximable, uniformly in `n`, for
every continuous function `f` vanishing at infinity. -/
theorem isMartingaleApproximable_walk (hX : ∀ n, IsLevyProcessInLaw (X n) (μ n))
    (hT : ∀ n, HasLevyTriplet ((μ n).map (X n 1)) (walkTriplet n))
    (hF : ∀ n, IsStronglyProgressive (F n) (X n))
    (hindep : ∀ n, ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (X n t - X n s) inferInstance) (F n s) (μ n)) (f : C₀(ℝ, ℝ)) :
    IsMartingaleApproximable F μ (fun n t ω ↦ f (X n t ω)) ⊤ := by
  -- `f` is a uniform limit of Schwartz functions `g`, for which the drifts `A_n g (X_n)` are
  -- bounded by `sup |g''| / 2`.
  have hμ (n : ℕ) := (hX n).isProbabilityMeasure
  refine .of_forall_exists_dist_le fun ε hε ↦ ?_
  obtain ⟨g, hg⟩ := (SchwartzMap.denseRange_toZeroAtInftyCLM ℝ ℝ ℝ).exists_dist_lt f hε
  have hgM (x : ℝ) : ‖iteratedDeriv 2 g x‖ ≤ SchwartzMap.seminorm ℝ 0 2 g := by
    simpa using g.le_seminorm' ℝ 0 2 x
  refine ⟨fun n t ω ↦ SchwartzMap.toZeroAtInftyCLM ℝ ℝ ℝ g (X n t ω),
    .of_hasMartingaleDrift
      (.of_forall fun n ↦ hasMartingaleDrift_walk (hX n) (hT n) (hF n) (hindep n) _)
      fun S ↦ ⟨∞, ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 2 g / 2), ENNReal.one_lt_top,
        ENNReal.ofReal_ne_top, .of_forall fun n ↦ ?_⟩, .of_forall fun n t ω ↦
        (BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (X n t ω)).trans hg.le⟩
  have hg0 : ⇑(SchwartzMap.toZeroAtInftyCLM ℝ ℝ ℝ g) = g := by ext; simp
  rw [hg0]
  exact lintegral_eLpNorm_levyGenerator_walkTriplet_le
    (hF n).stronglyMeasurable_uncurry.measurable (g.smooth 2) hgM n S

/-- Let `X_n` be random elements of `D([0, ∞); ℝ)` which are the walks above. Then the processes
`f (X_n)` are martingale approximable for the natural filtrations, uniformly in `n`, for every
continuous function `f` vanishing at infinity. -/
theorem isMartingaleApproximable_walk_natural {X : ∀ n, Ω n → Cadlag ℝ}
    (hX : ∀ n, IsLevyProcessInLaw (fun t ω ↦ X n ω t) (μ n))
    (hT : ∀ n, HasLevyTriplet ((μ n).map fun ω ↦ X n ω 1) (walkTriplet n)) (f : C₀(ℝ, ℝ)) :
    IsMartingaleApproximable (fun n ↦ Filtration.natural (fun t ω ↦ X n ω t)
      fun t ↦ ((hX n).measurable t).stronglyMeasurable) μ (fun n t ω ↦ f (X n ω t)) ⊤ :=
  isMartingaleApproximable_walk hX hT
    (fun n ↦ (Filtration.stronglyAdapted_natural _).isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (X n ω).isCadlag.isRightContinuous)
    (fun n _ _ hst ↦ (hX n).hasIndepIncrements.indep_comap_sub_natural _ (hX n).ae_eval_zero hst) f

/-- **Tightness.** Let `X_n` be random elements of `D([0, ∞); ℝ)` which are the walks above. For
every continuous function `f` vanishing at infinity, the laws of `f ∘ X_n` are tight. -/
example {X : ∀ n, Ω n → Cadlag ℝ} (hX : ∀ n, IsLevyProcessInLaw (fun t ω ↦ X n ω t) (μ n))
    (hT : ∀ n, HasLevyTriplet ((μ n).map fun ω ↦ X n ω 1) (walkTriplet n)) (f : C₀(ℝ, ℝ)) :
    IsTightMeasureSet (range fun n ↦ (μ n).map fun ω ↦ Cadlag.map f (X n ω)) := by
  have hμ (n : ℕ) := (hX n).isProbabilityMeasure
  have hm (n : ℕ) (t : ℝ≥0) : StronglyMeasurable fun ω ↦ X n ω t :=
    ((hX n).measurable t).stronglyMeasurable
  have h := isMartingaleApproximable_walk_natural hX hT
  refine Cadlag.isTightMeasureSet_map_of_isMartingaleApproximable (f := f.toBCF)
    (fun n t ↦ (Filtration.stronglyAdapted_natural (hm n) t).measurable)
    (subset_closure ((h f).mono le_top)) (subset_closure ?_)
  simpa [sq] using (h (f * f)).mono le_top

/-- Such random elements exist: for every `n` there is a law on `D([0, ∞); ℝ)`, under which the
coordinate process is a walk. -/
example (n : ℕ) : ∃ Q : Measure (Cadlag ℝ), IsLevyProcessInLaw (fun t (x : Cadlag ℝ) ↦ x t) Q ∧
    HasLevyTriplet (Q.map fun x ↦ x 1) (walkTriplet n) := by
  obtain ⟨ν, hν, hνT⟩ := (walkTriplet n).exists_hasLevyTriplet
  obtain ⟨Q, ⟨hQ, hQ1⟩, -⟩ := hν.existsUnique_levyLaw
  exact ⟨Q, hQ.toIsLevyProcessInLaw, hQ1 ▸ hνT⟩

end Family

end TauCeti.Examples.LevyDynkin
