/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.GNZ
public import TauCeti.Probability.PointProcess.Finite.Poisson.Density

/-!
# The pseudolikelihood of a finite point process

For a conditional intensity `λ : Finset S → S → ℝ≥0`, the configuration first and the point
second, the **pseudolikelihood** of a configuration `x` on a set `A` is
`PL(λ; x) = exp(-∫_A λ(x, ξ) dμ(ξ)) ∏_{ξ ∈ x ∩ A} λ(x ∖ {ξ}, ξ)`,
with the exponential factor `ENNReal.expNeg`, which is `0` when the integral is infinite.
Its three basic properties are proved here.

* **Unbiased score.** If the random configuration `X` has a measurable hereditary density `f`
  against the Poisson reference law on a window `W` on which `μ` has no atoms, `A ⊆ W` is
  measurable and `ψ` is measurable with `E ∑_{ξ ∈ X ∩ A} |ψ(X ∖ {ξ}, ξ)| < ∞`, then
  `E[∑_{ξ ∈ X ∩ A} ψ(X ∖ {ξ}, ξ) - ∫_A ψ(X, ξ) λ*(X, ξ) dμ(ξ)] = 0`, with `λ* = papangelou f`.
  For `ψ = ∇_θ log λ*_θ` at the true parameter this is the mean-zero property of the
  pseudo-score. The proof is the Georgii–Nguyen–Zessin formula, restricted to `A` and with the
  integrals in the point and in the configuration exchanged.
* **Concavity.** For an exponential family `λ_θ(x, ξ) = b(x, ξ) e^{⟪θ, t(x, ξ)⟫}` whose integral
  over `A` is finite for every `θ`, `θ ↦ log PL(λ_θ; x)` is concave. Here the logarithm is that
  of the real number `PL(λ_θ; x)`, so it is `0` where `PL(λ_θ; x) = 0`; this happens for every `θ`
  at once, when `b(x ∖ {ξ}, ξ) = 0` for some `ξ ∈ x ∩ A`.
* **The Poisson case.** For a constant-in-`x` intensity `ρ` and `x ⊆ W`, the pseudolikelihood on
  `W` is `e^{-μ(W)}` times the Poisson density `poissonConfigDensity μ W ρ x`.

## Main definitions

* `TauCeti.pseudolikelihood lam μ A x`: the pseudolikelihood, in `ℝ≥0∞`.
* `TauCeti.expFamilyIntensity b t θ`: the exponential-family conditional intensity
  `b(x, ξ) e^{⟪θ, t(x, ξ)⟫}`.

## Main statements

* `TauCeti.lintegral_sum_filter_erase_eq_of_hasConfigDensity`: the Georgii–Nguyen–Zessin formula
  on `A ⊆ W`, in the form `E ∑_{ξ ∈ X ∩ A} g(X ∖ {ξ}, ξ) = E ∫_A g(X, ξ) λ*(X, ξ) dμ(ξ)`.
* `TauCeti.pseudolikelihood_score_mean_zero`: the pseudo-score has mean zero.
* `TauCeti.concaveOn_log_pseudolikelihood`: concavity of the log-pseudolikelihood of an
  exponential family.
* `TauCeti.pseudolikelihood_poisson`: the Poisson case.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman and Hall/CRC, 2004, §9.2.1, (9.13) and (9.15)–(9.16), and the text after
  Remark 9.2.
* J. Møller and R. P. Waagepetersen, *Modern statistics for spatial point processes*,
  Scandinavian Journal of Statistics 34 (2007), p. 672, and (31), p. 657.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, (5.40) and p. 220.

The pseudolikelihood and the concavity argument are adapted from
`MSSS/GibbsPointProcesses/Finite.lean` (`MSSS.pseudolikelihood`,
`MSSS.concaveOn_log_pseudolikelihood`, `MSSS.pseudolikelihood_poisson`) of B. Braams, `lean-MSSS`
(https://github.com/bjbraams/lean-MSSS).
-/

public section

noncomputable section

open MeasureTheory Function Finset
open scoped ENNReal NNReal RealInnerProductSpace TauCeti.FiniteConfiguration
open TauCeti.Probability

namespace TauCeti

variable {S : Type*}

section ExpFamily

variable {E : Type*} [Inner ℝ E]

/-- The exponential-family conditional intensity `b(x, ξ) e^{⟪θ, t(x, ξ)⟫}` with base intensity
`b`, sufficient statistic `t` and parameter `θ`. -/
def expFamilyIntensity (b : Finset S → S → ℝ≥0) (t : Finset S → S → E) (θ : E)
    (x : Finset S) (ξ : S) : ℝ≥0 :=
  b x ξ * (Real.exp ⟪θ, t x ξ⟫).toNNReal

theorem expFamilyIntensity_def (b : Finset S → S → ℝ≥0) (t : Finset S → S → E) (θ : E)
    (x : Finset S) (ξ : S) :
    expFamilyIntensity b t θ x ξ = b x ξ * (Real.exp ⟪θ, t x ξ⟫).toNNReal :=
  (rfl)

/-- As a real number, the exponential-family intensity is `b(x, ξ) e^{⟪θ, t(x, ξ)⟫}`. -/
theorem coe_expFamilyIntensity (b : Finset S → S → ℝ≥0) (t : Finset S → S → E) (θ : E)
    (x : Finset S) (ξ : S) :
    (expFamilyIntensity b t θ x ξ : ℝ) = b x ξ * Real.exp ⟪θ, t x ξ⟫ := by
  rw [expFamilyIntensity_def, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- The exponential-family intensity vanishes exactly where the base intensity does. -/
@[simp] theorem expFamilyIntensity_eq_zero_iff {b : Finset S → S → ℝ≥0}
    {t : Finset S → S → E} {θ : E} {x : Finset S} {ξ : S} :
    expFamilyIntensity b t θ x ξ = 0 ↔ b x ξ = 0 := by
  simp [expFamilyIntensity_def, Real.exp_pos]

end ExpFamily

/-- At the zero parameter the exponential-family intensity is the base intensity. -/
@[simp] theorem expFamilyIntensity_zero {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Finset S → S → ℝ≥0) (t : Finset S → S → E) :
    expFamilyIntensity b t 0 = b := by
  ext x ξ
  simp [expFamilyIntensity_def]

variable [MeasurableSpace S] [DecidableEq S]

section Definition

/-- The **pseudolikelihood** `exp(-∫_A λ(x, ξ) dμ(ξ)) ∏_{ξ ∈ x ∩ A} λ(x ∖ {ξ}, ξ)` of the
configuration `x` on the set `A`, for a conditional intensity `lam`, the configuration first and
the point second. The exponential factor is `ENNReal.expNeg`, which is `0` where the integral is
infinite. -/
def pseudolikelihood (lam : Finset S → S → ℝ≥0) (μ : Measure S) (A : Set S)
    [DecidablePred (· ∈ A)] (x : Finset S) : ℝ≥0∞ :=
  ENNReal.expNeg (∫⁻ ξ in A, lam x ξ ∂μ) * ∏ ξ ∈ x.filter (· ∈ A), (lam (x.erase ξ) ξ : ℝ≥0∞)

variable (lam : Finset S → S → ℝ≥0) (μ : Measure S) (A : Set S) [DecidablePred (· ∈ A)]

theorem pseudolikelihood_def (x : Finset S) :
    pseudolikelihood lam μ A x =
      ENNReal.expNeg (∫⁻ ξ in A, lam x ξ ∂μ) *
        ∏ ξ ∈ x.filter (· ∈ A), (lam (x.erase ξ) ξ : ℝ≥0∞) :=
  (rfl)

/-- At the empty configuration only the exponential factor remains. -/
@[simp] theorem pseudolikelihood_empty :
    pseudolikelihood lam μ A ∅ = ENNReal.expNeg (∫⁻ ξ in A, lam ∅ ξ ∂μ) := by
  simp [pseudolikelihood_def]

/-- The pseudolikelihood is finite. -/
@[simp] theorem pseudolikelihood_ne_top (x : Finset S) : pseudolikelihood lam μ A x ≠ ∞ := by
  rw [pseudolikelihood_def]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top)

end Definition

section Score

variable [MeasurableEq S] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Finset S}
  {μ : Measure S} {W A : Set S} [NullSingletonClass (μ.restrict W)] [DecidablePred (· ∈ A)]
  {f : Finset S → ℝ≥0}

omit [DecidableEq S] [MeasurableEq S] [NullSingletonClass (μ.restrict W)] in
/-- A random configuration with a density against the Poisson reference law on a window of
infinite measure lives on the zero measure, since that reference law is zero. -/
theorem HasConfigDensity.eq_zero_of_measure_eq_top (hX : HasConfigDensity P X μ W f)
    (hW : μ W = ∞) : P = 0 := by
  obtain ⟨hXm, hXd⟩ := hasConfigDensity_iff.1 hX
  rw [← Measure.measure_univ_eq_zero, ← Set.preimage_univ (f := X),
    ← Measure.map_apply hXm MeasurableSet.univ, hXd,
    poissonConfigLaw_eq_zero_of_measure_eq_top μ hW, withDensity_zero_left,
    FunLike.coe_zero, Pi.zero_apply]

omit [MeasurableEq S] [NullSingletonClass (μ.restrict W)] [DecidablePred (· ∈ A)] in
/-- On every tuple space, `g(x, ξ) λ*(x, ξ)` is measurable in the point and the tuple. -/
private theorem measurable_mul_papangelou_toConfig (hf : Measurable f)
    {g : Finset S → S → ℝ≥0∞} (hg : Measurable fun z : S × Finset S ↦ g z.2 z.1) (n : ℕ) :
    Measurable fun z : S × (Fin n → S) ↦
      g (toConfig z.2) z.1 * ((papangelou f (toConfig z.2) z.1 : ℝ≥0) : ℝ≥0∞) := by
  simp_rw [papangelou_def]
  exact (hg.comp (measurable_fst.prodMk ((measurable_toConfig n).comp measurable_snd))).mul
    ((measurable_insert_toConfig hf n).div
      ((hf.comp (measurable_toConfig n)).comp measurable_snd)).coe_nnreal_ennreal

/-- **The Georgii–Nguyen–Zessin formula on a subwindow.** If `X` has a measurable hereditary
density `f` against the Poisson reference law on a window `W` on which `μ` has no atoms, and
`A ⊆ W` is measurable, then for every measurable `g ≥ 0`,
`E ∑_{ξ ∈ X ∩ A} g(X ∖ {ξ}, ξ) = E ∫_A g(X, ξ) λ*(X, ξ) dμ(ξ)`, with `λ* = papangelou f`. -/
theorem lintegral_sum_filter_erase_eq_of_hasConfigDensity (hAm : MeasurableSet A)
    (hAW : A ⊆ W) (hf : Measurable f) (hX : HasConfigDensity P X μ W f)
    (hher : IsHereditary f) {g : Finset S → S → ℝ≥0∞}
    (hg : Measurable fun z : S × Finset S ↦ g z.2 z.1) :
    ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), g ((X ω).erase ξ) ξ ∂P =
      ∫⁻ ω, ∫⁻ ξ in A, g (X ω) ξ * papangelou f (X ω) ξ ∂μ ∂P := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [hX.eq_zero_of_measure_eq_top hW]
  have : IsFiniteMeasure (μ.restrict A) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hW (measure_mono hAW))
  -- the test function of the Georgii–Nguyen–Zessin formula, cut off outside `A`
  set G : S → Finset S → ℝ≥0∞ := fun ξ y ↦ if ξ ∈ A then g y ξ else 0 with hG
  have hGm : Measurable (uncurry G) := Measurable.ite (hAm.preimage measurable_fst) hg
    measurable_const
  have hgξ (ξ : S) : Measurable fun y ↦ g y ξ * papangelou f y ξ :=
    (hg.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_papangelou hf ξ).coe_nnreal_ennreal
  have hJ : Measurable fun y ↦ ∫⁻ ξ in A, g y ξ * papangelou f y ξ ∂μ :=
    (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
      (measurable_mul_papangelou_toConfig hf hg n).lintegral_prod_left'
  have hK (n : ℕ) : Measurable fun z : S × (Fin n → S) ↦
      (f (toConfig z.2) : ℝ≥0∞) * (g (toConfig z.2) z.1 * papangelou f (toConfig z.2) z.1) :=
    ((hf.comp (measurable_toConfig n)).comp measurable_snd).coe_nnreal_ennreal.mul
      (measurable_mul_papangelou_toConfig hf hg n)
  calc ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), g ((X ω).erase ξ) ξ ∂P
      = ∫⁻ ξ in W, ∫⁻ ω, G ξ (X ω) * papangelou f (X ω) ξ ∂P ∂μ := by
        simp_rw [Finset.sum_filter]
        exact gnz_of_hasConfigDensity hf hX hher hGm
    _ = ∫⁻ ξ in A, ∫⁻ ω, g (X ω) ξ * papangelou f (X ω) ξ ∂P ∂μ := by
        rw [← Set.inter_eq_left.2 hAW, ← Measure.restrict_restrict hAm, ← lintegral_indicator hAm]
        refine lintegral_congr fun ξ ↦ ?_
        by_cases hξ : ξ ∈ A <;> simp [hG, hξ]
    _ = ∫⁻ ξ in A, ∫⁻ y, f y * (g y ξ * papangelou f y ξ) ∂poissonConfigLaw μ W ∂μ :=
        lintegral_congr fun ξ ↦ hX.lintegral_comp hf (hgξ ξ)
    _ = ∫⁻ y, ∫⁻ ξ in A, f y * (g y ξ * papangelou f y ξ) ∂μ ∂poissonConfigLaw μ W :=
        (lintegral_lintegral_swap_poissonConfigLaw μ W hK).symm
    _ = ∫⁻ ω, ∫⁻ ξ in A, g (X ω) ξ * papangelou f (X ω) ξ ∂μ ∂P := by
        rw [hX.lintegral_comp hf hJ]
        exact lintegral_congr fun y ↦ lintegral_const_mul' _ _ ENNReal.coe_ne_top

omit [MeasurableEq S] [NullSingletonClass (μ.restrict W)] [DecidablePred (· ∈ A)] in
/-- For a measurable density, `ξ ↦ φ(y, ξ) λ*(y, ξ)` is measurable for every configuration `y`. -/
private theorem measurable_coe_mul_papangelou (hf : Measurable f) {φ : Finset S → S → ℝ≥0}
    (hφ : Measurable fun z : S × Finset S ↦ φ z.2 z.1) (y : Finset S) :
    Measurable fun ξ ↦ (φ y ξ : ℝ) * papangelou f y ξ := by
  simp_rw [papangelou_def]
  exact (hφ.comp (measurable_id.prodMk measurable_const)).coe_nnreal_real.mul
    ((measurable_apply_insert hf y).div_const _).coe_nnreal_real

/-- The score identity for a nonnegative `φ`: both terms are integrable, the integral over `A`
is integrable for almost every outcome, and the two expectations agree. -/
private theorem integrable_and_integral_eq_of_nonneg (hAm : MeasurableSet A) (hAW : A ⊆ W)
    (hf : Measurable f) (hX : HasConfigDensity P X μ W f) (hher : IsHereditary f)
    {φ : Finset S → S → ℝ≥0} (hφ : Measurable fun z : S × Finset S ↦ φ z.2 z.1)
    (hint : ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ≥0∞) ∂P ≠ ∞) :
    Integrable (fun ω ↦ ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ)) P ∧
      Integrable (fun ω ↦ ∫ ξ in A, (φ (X ω) ξ : ℝ) * papangelou f (X ω) ξ ∂μ) P ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun ξ ↦ (φ (X ω) ξ : ℝ) * papangelou f (X ω) ξ) A μ) ∧
      ∫ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ) ∂P =
        ∫ ω, ∫ ξ in A, (φ (X ω) ξ : ℝ) * papangelou f (X ω) ξ ∂μ ∂P := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [hX.eq_zero_of_measure_eq_top hW]
  have : IsFiniteMeasure (μ.restrict A) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hW (measure_mono hAW))
  have hXm : Measurable X := (hasConfigDensity_iff.1 hX).1
  have hg : Measurable fun z : S × Finset S ↦ (φ z.2 z.1 : ℝ≥0∞) := hφ.coe_nnreal_ennreal
  have hL := lintegral_sum_filter_erase_eq_of_hasConfigDensity hAm hAW hf hX hher
    (g := fun y ξ ↦ (φ y ξ : ℝ≥0∞)) hg
  rw [hL] at hint
  have hU : Measurable fun ω ↦ ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ≥0∞) := by
    simp_rw [Finset.sum_filter]
    exact (measurable_sum_erase (g := fun ξ y ↦ if ξ ∈ A then (φ y ξ : ℝ≥0∞) else 0)
      (Measurable.ite (hAm.preimage measurable_fst) hg measurable_const)).comp hXm
  have hJ' : Measurable fun y ↦ ∫⁻ ξ in A, (φ y ξ : ℝ≥0∞) * papangelou f y ξ ∂μ :=
    (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
      (measurable_mul_papangelou_toConfig hf (g := fun y ξ ↦ (φ y ξ : ℝ≥0∞)) hg
        n).lintegral_prod_left'
  have hJ : Measurable fun ω ↦ ∫⁻ ξ in A, (φ (X ω) ξ : ℝ≥0∞) * papangelou f (X ω) ξ ∂μ :=
    hJ'.comp hXm
  -- the real integrands are the real parts of the extended ones
  have he (y : Finset S) (ξ : S) : ((φ y ξ : ℝ≥0∞) * papangelou f y ξ).toReal =
      (φ y ξ : ℝ) * papangelou f y ξ := by
    simp
  have hu (ω : Ω) : ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ) =
      (∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.coe_ne_top]
    simp
  have hv (ω : Ω) : ∫ ξ in A, (φ (X ω) ξ : ℝ) * papangelou f (X ω) ξ ∂μ =
      (∫⁻ ξ in A, (φ (X ω) ξ : ℝ≥0∞) * papangelou f (X ω) ξ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
      (measurable_coe_mul_papangelou hf hφ (X ω)).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun ξ ↦ ?_
    rw [← he, ENNReal.ofReal_toReal (by finiteness)]
  simp_rw [hu, hv]
  refine ⟨integrable_toReal_of_lintegral_ne_top hU.aemeasurable (hL ▸ hint),
    integrable_toReal_of_lintegral_ne_top hJ.aemeasurable hint, ?_, ?_⟩
  · filter_upwards [ae_lt_top hJ hint] with ω hω
    simp_rw [← he]
    exact integrable_toReal_of_lintegral_ne_top
      ((measurable_coe_mul_papangelou hf hφ (X ω)).ennreal_ofReal.aemeasurable.congr
        (.of_forall fun ξ ↦ by simp)) hω.ne
  · rw [integral_toReal hU.aemeasurable (ae_lt_top hU (hL ▸ hint)),
      integral_toReal hJ.aemeasurable (ae_lt_top hJ hint), hL]

/-- **The pseudolikelihood score has mean zero** (Georgii–Nguyen–Zessin). If `X` has a
measurable hereditary density `f` against the Poisson reference law on a window `W` on which `μ`
has no atoms, `A ⊆ W` is measurable and `ψ` is measurable with
`E ∑_{ξ ∈ X ∩ A} |ψ(X ∖ {ξ}, ξ)| < ∞`, then
`E[∑_{ξ ∈ X ∩ A} ψ(X ∖ {ξ}, ξ) - ∫_A ψ(X, ξ) λ*(X, ξ) dμ(ξ)] = 0`, with `λ* = papangelou f`.
Both terms are integrable, by the same formula. -/
theorem pseudolikelihood_score_mean_zero (hAm : MeasurableSet A) (hAW : A ⊆ W)
    (hf : Measurable f) (hX : HasConfigDensity P X μ W f) (hher : IsHereditary f)
    {ψ : Finset S → S → ℝ} (hψ : Measurable fun z : S × Finset S ↦ ψ z.2 z.1)
    (hint : ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), ‖ψ ((X ω).erase ξ) ξ‖ₑ ∂P ≠ ∞) :
    ∫ ω, (∑ ξ ∈ (X ω).filter (· ∈ A), ψ ((X ω).erase ξ) ξ -
        ∫ ξ in A, ψ (X ω) ξ * papangelou f (X ω) ξ ∂μ) ∂P = 0 := by
  -- split `ψ` into its positive and negative parts, each with finite expected sum
  have hfin {φ : Finset S → S → ℝ≥0} (h : ∀ y ξ, (φ y ξ : ℝ≥0∞) ≤ ‖ψ y ξ‖ₑ) :
      ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ≥0∞) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hint (lintegral_mono fun _ ↦ Finset.sum_le_sum fun _ _ ↦ h _ _)
  obtain ⟨hup, hvp, haep, heqp⟩ := integrable_and_integral_eq_of_nonneg hAm hAW hf hX hher
    (φ := fun y ξ ↦ (ψ y ξ).toNNReal) hψ.real_toNNReal (hfin fun y ξ ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  obtain ⟨hun, hvn, haen, heqn⟩ := integrable_and_integral_eq_of_nonneg hAm hAW hf hX hher
    (φ := fun y ξ ↦ (-ψ y ξ).toNNReal) hψ.neg.real_toNNReal (hfin fun y ξ ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _))
  have hd (r : ℝ) : (r.toNNReal : ℝ) - ((-r).toNNReal : ℝ) = r := by
    rw [Real.coe_toNNReal', Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
  have hae : (fun ω ↦ ∑ ξ ∈ (X ω).filter (· ∈ A), ψ ((X ω).erase ξ) ξ -
      ∫ ξ in A, ψ (X ω) ξ * papangelou f (X ω) ξ ∂μ) =ᵐ[P] fun ω ↦
      (∑ ξ ∈ (X ω).filter (· ∈ A), ((ψ ((X ω).erase ξ) ξ).toNNReal : ℝ) -
        ∫ ξ in A, ((ψ (X ω) ξ).toNNReal : ℝ) * papangelou f (X ω) ξ ∂μ) -
      (∑ ξ ∈ (X ω).filter (· ∈ A), ((-ψ ((X ω).erase ξ) ξ).toNNReal : ℝ) -
        ∫ ξ in A, ((-ψ (X ω) ξ).toNNReal : ℝ) * papangelou f (X ω) ξ ∂μ) := by
    filter_upwards [haep, haen] with ω hp hn
    have hs : ∑ ξ ∈ (X ω).filter (· ∈ A), ψ ((X ω).erase ξ) ξ =
        ∑ ξ ∈ (X ω).filter (· ∈ A), ((ψ ((X ω).erase ξ) ξ).toNNReal : ℝ) -
          ∑ ξ ∈ (X ω).filter (· ∈ A), ((-ψ ((X ω).erase ξ) ξ).toNNReal : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hd]
    have hi : ∫ ξ in A, ψ (X ω) ξ * papangelou f (X ω) ξ ∂μ =
        ∫ ξ in A, ((ψ (X ω) ξ).toNNReal : ℝ) * papangelou f (X ω) ξ ∂μ -
          ∫ ξ in A, ((-ψ (X ω) ξ).toNNReal : ℝ) * papangelou f (X ω) ξ ∂μ := by
      rw [← integral_sub hp hn]
      simp_rw [← sub_mul, hd]
    rw [hs, hi]
    ring
  rw [integral_congr_ae hae, integral_sub (by exact hup.sub hvp) (by exact hun.sub hvn),
    integral_sub hup hvp, integral_sub hun hvn, heqp, heqn, sub_self, sub_self, sub_zero]

end Score

section Concavity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Concavity of the log-pseudolikelihood of an exponential family.** For the conditional
intensity `λ_θ(x, ξ) = b(x, ξ) e^{⟪θ, t(x, ξ)⟫}`, if `ξ ↦ λ_θ(x, ξ)` is a.e. measurable and has
finite integral over `A` for every `θ`, then `θ ↦ log PL(λ_θ; x)` is concave, the logarithm being
that of the real number `PL(λ_θ; x)`. Where `b(x ∖ {ξ}, ξ) = 0` for some `ξ ∈ x ∩ A`, the
pseudolikelihood vanishes for every `θ` and the function is the constant `0`. -/
theorem concaveOn_log_pseudolikelihood (μ : Measure S) (A : Set S) [DecidablePred (· ∈ A)]
    {b : Finset S → S → ℝ≥0} {t : Finset S → S → E} (x : Finset S)
    (hm : ∀ θ, AEMeasurable (expFamilyIntensity b t θ x) (μ.restrict A))
    (hint : ∀ θ, ∫⁻ ξ in A, expFamilyIntensity b t θ x ξ ∂μ ≠ ∞) :
    ConcaveOn ℝ Set.univ
      fun θ ↦ Real.log (pseudolikelihood (expFamilyIntensity b t θ) μ A x).toReal := by
  set s := x.filter (· ∈ A)
  -- the integral in the exponent, as a Bochner integral
  set Z : E → ℝ := fun θ ↦ ∫ ξ in A, (expFamilyIntensity b t θ x ξ : ℝ) ∂μ with hZdef
  have hZ (θ : E) : (∫⁻ ξ in A, (expFamilyIntensity b t θ x ξ : ℝ≥0∞) ∂μ).toReal = Z θ := by
    rw [hZdef,
      ← integral_toReal (hm θ).coe_nnreal_ennreal (.of_forall fun _ ↦ ENNReal.coe_lt_top)]
    simp only [ENNReal.coe_toReal]
  have hZc : ConvexOn ℝ Set.univ Z := by
    refine integral_convexOn_of_integrand_ae convex_univ (.of_forall fun ξ ↦ ?_) fun θ _ ↦ ?_
    · simp_rw [coe_expFamilyIntensity]
      exact (convexOn_exp.comp_linearMap ((innerₛₗ ℝ).flip (t x ξ))).smul (b x ξ).coe_nonneg
    · simpa using integrable_toReal_of_lintegral_ne_top (hm θ).coe_nnreal_ennreal (hint θ)
  have hPL (θ : E) : (pseudolikelihood (expFamilyIntensity b t θ) μ A x).toReal =
      Real.exp (-Z θ) * ∏ ξ ∈ s, ((b (x.erase ξ) ξ : ℝ) * Real.exp ⟪θ, t (x.erase ξ) ξ⟫) := by
    rw [pseudolikelihood_def, ENNReal.toReal_mul, ← hZ, ← ENNReal.coe_toNNReal (hint θ),
      ENNReal.expNeg_coe, ENNReal.toReal_prod]
    simp [coe_expFamilyIntensity, Real.coe_toNNReal _ (Real.exp_pos _).le, s]
  by_cases hb : ∀ ξ ∈ s, b (x.erase ξ) ξ ≠ 0
  · have hlog (θ : E) :
        Real.log (pseudolikelihood (expFamilyIntensity b t θ) μ A x).toReal =
          ∑ ξ ∈ s, (Real.log (b (x.erase ξ) ξ) + ⟪θ, t (x.erase ξ) ξ⟫) - Z θ := by
      have hpos (ξ : S) (hξ : ξ ∈ s) : (b (x.erase ξ) ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hb ξ hξ)
      rw [hPL, Real.log_mul (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.2 fun ξ hξ ↦
        mul_ne_zero (hpos ξ hξ) (Real.exp_pos _).ne'), Real.log_exp,
        Real.log_prod fun ξ hξ ↦ mul_ne_zero (hpos ξ hξ) (Real.exp_pos _).ne']
      rw [neg_add_eq_sub]
      congr 1
      exact Finset.sum_congr rfl fun ξ hξ ↦ by
        rw [Real.log_mul (hpos ξ hξ) (Real.exp_pos _).ne', Real.log_exp]
    have hlin : ConcaveOn ℝ Set.univ
        fun θ ↦ ∑ ξ ∈ s, (Real.log (b (x.erase ξ) ξ) + ⟪θ, t (x.erase ξ) ξ⟫) := by
      refine (((innerₛₗ ℝ (∑ ξ ∈ s, t (x.erase ξ) ξ)).concaveOn convex_univ).add_const
        (∑ ξ ∈ s, Real.log (b (x.erase ξ) ξ))).congr fun θ _ ↦ ?_
      simp [Finset.sum_add_distrib, real_inner_comm, add_comm]
    exact (hlin.sub hZc).congr fun θ _ ↦ (hlog θ).symm
  · obtain ⟨ξ, hξ, h0⟩ : ∃ ξ ∈ s, b (x.erase ξ) ξ = 0 := by simpa using hb
    refine (concaveOn_const (0 : ℝ) convex_univ).congr fun θ _ ↦ ?_
    rw [pseudolikelihood_def, Finset.prod_eq_zero hξ (by simp [h0]), mul_zero,
      ENNReal.toReal_zero, Real.log_zero]

end Concavity

/-- **The Poisson case.** For the conditional intensity `λ(x, ξ) = ρ(ξ)` of the Poisson process
with intensity `ρ · μ`, a window `W` of finite measure and a configuration `x ⊆ W`, the
pseudolikelihood on `W` is `e^{-μ(W)}` times the Poisson density
`poissonConfigDensity μ W ρ x = e^{μ(W) - ∫_W ρ dμ} ∏_{ξ ∈ x} ρ(ξ)`. -/
theorem pseudolikelihood_poisson (μ : Measure S) {W : Set S} [DecidablePred (· ∈ W)]
    (hW : μ W ≠ ∞) (ρ : S → ℝ≥0) {x : Finset S} (hx : (x : Set S) ⊆ W) :
    pseudolikelihood (fun _ ξ ↦ ρ ξ) μ W x =
      (ENNReal.expNeg (μ W) : ℝ≥0∞) * poissonConfigDensity μ W ρ x := by
  rw [pseudolikelihood_def, poissonConfigDensity_def, Finset.filter_true_of_mem fun _ h ↦ hx h,
    ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.expNeg (μ W) : ℝ≥0∞),
    ENNReal.ofReal_exp_toReal_mul_expNeg_self hW, one_mul]

end TauCeti
