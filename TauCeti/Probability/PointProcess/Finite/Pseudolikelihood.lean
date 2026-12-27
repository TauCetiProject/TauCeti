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
  Suppose the intensities are positive and differentiable near the true parameter, their
  integrals are finite and differentiation under the integral is valid. Taking
  `ψ = ∂ᵢ log λ*_θ` at that parameter then gives the mean-zero property of the pseudo-score
  component by component.
* **Concavity.** For an exponential family `λ_θ(x, ξ) = b(x, ξ) e^{⟪θ, t(x, ξ)⟫}` suppose that
  for every `θ`, `ξ ↦ λ_θ(x, ξ)` is a.e. measurable on `A` and has finite integral over `A`.
  Then `θ ↦ log PL(λ_θ; x)` is concave. Here the logarithm is that
  of the real number `PL(λ_θ; x)`, so it is `0` where `PL(λ_θ; x) = 0`; this happens for every `θ`
  at once, when `b(x ∖ {ξ}, ξ) = 0` for some `ξ ∈ x ∩ A`.
* **The Poisson case.** For a constant-in-`x` intensity `ρ` and `x ⊆ W` with `μ W ≠ ∞`,
  the pseudolikelihood on `W` is `e^{-μ(W)}` times the formula `poissonConfigDensity μ W ρ x`.
  Its interpretation as a density uses the hypotheses of `poissonConfigLaw_withDensity_eq`.

## Main definitions

* `TauCeti.pseudolikelihood lam μ A x`: the pseudolikelihood, in `ℝ≥0∞`.
* `TauCeti.expFamilyIntensity b t θ`: the exponential-family conditional intensity
  `b(x, ξ) e^{⟪θ, t(x, ξ)⟫}`.

## Main statements

* `Measurable.expFamilyIntensity`, `AEMeasurable.expFamilyIntensity`: measurability of the
  exponential-family intensity, from that of `b` and of `⟪θ, t⟫`.
* `TauCeti.pseudolikelihood_score_mean_zero`: the mean-zero identity for scalar test functions.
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
`b`, local statistic `t` and parameter `θ`. For a configuration statistic `T`, the usual choice
is the change `t(x, ξ) = T(x ∪ {ξ}) - T(x)`. -/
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

section Measurability

variable {α : Type*} [MeasurableSpace α] {b : Finset S → S → ℝ≥0} {t : Finset S → S → E}
  {θ : α → E} {x : α → Finset S} {ξ : α → S}

/-- The exponential-family intensity is measurable when the base intensity and the inner product
`⟪θ, t(x, ξ)⟫` are. The parameter, the configuration and the point may all vary: constant `θ` and
`x` give measurability in the point, and `x` and `ξ` the two projections joint measurability. -/
@[fun_prop]
theorem _root_.Measurable.expFamilyIntensity (hb : Measurable fun a ↦ b (x a) (ξ a))
    (ht : Measurable fun a ↦ ⟪θ a, t (x a) (ξ a)⟫) :
    Measurable fun a ↦ expFamilyIntensity b t (θ a) (x a) (ξ a) := by
  simp only [expFamilyIntensity_def]
  exact hb.mul ht.exp.real_toNNReal

/-- The exponential-family intensity is almost everywhere measurable when the base intensity and
the inner product `⟪θ, t(x, ξ)⟫` are. -/
@[fun_prop]
theorem _root_.AEMeasurable.expFamilyIntensity {ν : Measure α}
    (hb : AEMeasurable (fun a ↦ b (x a) (ξ a)) ν)
    (ht : AEMeasurable (fun a ↦ ⟪θ a, t (x a) (ξ a)⟫) ν) :
    AEMeasurable (fun a ↦ expFamilyIntensity b t (θ a) (x a) (ξ a)) ν := by
  simp only [expFamilyIntensity_def]
  exact hb.mul ht.exp.real_toNNReal

end Measurability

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
infinite. Membership in `A` is decided classically; `TauCeti.pseudolikelihood_def` gives the formula
for any decidability instance. -/
def pseudolikelihood (lam : Finset S → S → ℝ≥0) (μ : Measure S) (A : Set S)
    (x : Finset S) : ℝ≥0∞ :=
  haveI := Classical.decPred (· ∈ A)
  ENNReal.expNeg (∫⁻ ξ in A, lam x ξ ∂μ) * ∏ ξ ∈ x.filter (· ∈ A), (lam (x.erase ξ) ξ : ℝ≥0∞)

variable (lam : Finset S → S → ℝ≥0) (μ : Measure S) (A : Set S)

/-- The defining formula of the pseudolikelihood, for any decidability instance of `A`. -/
theorem pseudolikelihood_def [DecidablePred (· ∈ A)] (x : Finset S) :
    pseudolikelihood lam μ A x =
      ENNReal.expNeg (∫⁻ ξ in A, lam x ξ ∂μ) *
        ∏ ξ ∈ x.filter (· ∈ A), (lam (x.erase ξ) ξ : ℝ≥0∞) := by
  rw [pseudolikelihood]
  congr!

/-- At the empty configuration only the exponential factor remains. -/
@[simp] theorem pseudolikelihood_empty :
    pseudolikelihood lam μ A ∅ = ENNReal.expNeg (∫⁻ ξ in A, lam ∅ ξ ∂μ) := by
  classical simp [pseudolikelihood_def]

/-- The pseudolikelihood is finite. -/
@[simp, aesop (rule_sets := [finiteness]) safe apply]
theorem pseudolikelihood_ne_top (x : Finset S) : pseudolikelihood lam μ A x ≠ ∞ := by
  classical
  rw [pseudolikelihood_def]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top)

/-- The pseudolikelihood vanishes exactly when the integrated intensity is infinite or a
point of the configuration in the window has zero intensity after its removal. -/
@[simp] theorem pseudolikelihood_eq_zero_iff (x : Finset S) :
    pseudolikelihood lam μ A x = 0 ↔ (∫⁻ ξ in A, lam x ξ ∂μ) = ∞ ∨
      ∃ ξ ∈ x, ξ ∈ A ∧ lam (x.erase ξ) ξ = 0 := by
  classical simp [pseudolikelihood_def, Finset.prod_eq_zero_iff, and_assoc]

/-- With finite integrated intensity and nonzero observed factors, the log-pseudolikelihood
is the sum of the log intensities at the removed points minus the integrated intensity. -/
theorem log_pseudolikelihood {lam : Finset S → S → ℝ≥0} {μ : Measure S} {A : Set S}
    [DecidablePred (· ∈ A)] {x : Finset S} (hint : ∫⁻ ξ in A, lam x ξ ∂μ ≠ ∞)
    (hne : ∀ ξ ∈ x.filter (· ∈ A), lam (x.erase ξ) ξ ≠ 0) :
    Real.log (pseudolikelihood lam μ A x).toReal =
      ∑ ξ ∈ x.filter (· ∈ A), Real.log (lam (x.erase ξ) ξ) - (∫⁻ ξ in A, lam x ξ ∂μ).toReal := by
  have hpos : ∀ ξ ∈ x.filter (· ∈ A), (lam (x.erase ξ) ξ : ℝ) ≠ 0 :=
    fun ξ hξ ↦ NNReal.coe_ne_zero.2 (hne ξ hξ)
  rw [pseudolikelihood_def, ENNReal.toReal_mul, ENNReal.toReal_prod, ← ENNReal.coe_toNNReal hint,
    ENNReal.expNeg_coe]
  simp only [ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_pos _).le]
  rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.2 hpos), Real.log_exp,
    Real.log_prod hpos, neg_add_eq_sub]

end Definition

section Score

variable [MeasurableEq S] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Finset S}
  {μ : Measure S} {W A : Set S} [NullSingletonClass (μ.restrict W)] [DecidablePred (· ∈ A)]
  {f : Finset S → ℝ≥0}

/-- **The pseudolikelihood score has mean zero** (Georgii–Nguyen–Zessin). If `X` has a
measurable hereditary density `f` against the Poisson reference law on a window `W` on which `μ`
has no atoms, `A ⊆ W` is measurable and `ψ` is measurable with
`E ∑_{ξ ∈ X ∩ A} |ψ(X ∖ {ξ}, ξ)| < ∞`, then
`E[∑_{ξ ∈ X ∩ A} ψ(X ∖ {ξ}, ξ) - ∫_A ψ(X, ξ) λ*(X, ξ) dμ(ξ)] = 0`, with `λ* = papangelou f`. -/
theorem pseudolikelihood_score_mean_zero (hAm : MeasurableSet A) (hAW : A ⊆ W)
    (hf : Measurable f) (hX : HasConfigDensity P X μ W f) (hher : IsHereditary f)
    {ψ : Finset S → S → ℝ} (hψ : Measurable fun z : S × Finset S ↦ ψ z.2 z.1)
    (hint : ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), ‖ψ ((X ω).erase ξ) ξ‖ₑ ∂P ≠ ∞) :
    ∫ ω, (∑ ξ ∈ (X ω).filter (· ∈ A), ψ ((X ω).erase ξ) ξ -
        ∫ ξ in A, ψ (X ω) ξ * papangelou f (X ω) ξ ∂μ) ∂P = 0 := by
  obtain ⟨hs, hi, _, heq⟩ := gnz_integrable_and_integral_eq hAm hAW hf hX hher hψ hint
  rw [integral_sub hs hi, heq, sub_self]

end Score

section Concavity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Concavity of the log-pseudolikelihood of an exponential family.** For the conditional
intensity `λ_θ(x, ξ) = b(x, ξ) e^{⟪θ, t(x, ξ)⟫}`, if `ξ ↦ λ_θ(x, ξ)` is a.e. measurable and has
finite integral over `A` for every `θ` in a convex set `Θ`, then `θ ↦ log PL(λ_θ; x)` is concave
on `Θ`, the logarithm being that of the real number `PL(λ_θ; x)`.
Where `b(x ∖ {ξ}, ξ) = 0` for some `ξ ∈ x ∩ A`, the
pseudolikelihood vanishes for every `θ` and the function is the constant `0`. -/
theorem concaveOn_log_pseudolikelihood (μ : Measure S) (A : Set S)
    {b : Finset S → S → ℝ≥0} {t : Finset S → S → E} (x : Finset S)
    {Θ : Set E} (hΘ : Convex ℝ Θ)
    (hm : ∀ θ ∈ Θ, AEMeasurable (expFamilyIntensity b t θ x) (μ.restrict A))
    (hint : ∀ θ ∈ Θ, ∫⁻ ξ in A, expFamilyIntensity b t θ x ξ ∂μ ≠ ∞) :
    ConcaveOn ℝ Θ
      fun θ ↦ Real.log (pseudolikelihood (expFamilyIntensity b t θ) μ A x).toReal := by
  classical
  set s := x.filter (· ∈ A)
  -- the integral in the exponent, as a Bochner integral
  set Z : E → ℝ := fun θ ↦ ∫ ξ in A, (expFamilyIntensity b t θ x ξ : ℝ) ∂μ with hZdef
  have hZ (θ : E) (hθ : θ ∈ Θ) :
      (∫⁻ ξ in A, (expFamilyIntensity b t θ x ξ : ℝ≥0∞) ∂μ).toReal = Z θ := by
    rw [hZdef,
      ← integral_toReal (hm θ hθ).coe_nnreal_ennreal (.of_forall fun _ ↦ ENNReal.coe_lt_top)]
    simp only [ENNReal.coe_toReal]
  have hZc : ConvexOn ℝ Θ Z := by
    refine integral_convexOn_of_integrand_ae hΘ (.of_forall fun ξ ↦ ?_) fun θ hθ ↦ ?_
    · simp_rw [coe_expFamilyIntensity]
      exact ((convexOn_exp.comp_linearMap ((innerₛₗ ℝ).flip (t x ξ))).smul
        (b x ξ).coe_nonneg).subset (Set.subset_univ _) hΘ
    · simpa using integrable_toReal_of_lintegral_ne_top (hm θ hθ).coe_nnreal_ennreal (hint θ hθ)
  by_cases hb : ∀ ξ ∈ s, b (x.erase ξ) ξ ≠ 0
  · have hlog (θ : E) (hθ : θ ∈ Θ) :
        Real.log (pseudolikelihood (expFamilyIntensity b t θ) μ A x).toReal =
          ∑ ξ ∈ s, (Real.log (b (x.erase ξ) ξ) + ⟪θ, t (x.erase ξ) ξ⟫) - Z θ := by
      have hpos (ξ : S) (hξ : ξ ∈ s) : (b (x.erase ξ) ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hb ξ hξ)
      rw [log_pseudolikelihood (hint θ hθ) (by simpa [s] using hb), hZ θ hθ]
      congr 1
      exact Finset.sum_congr rfl fun ξ hξ ↦ by
        rw [coe_expFamilyIntensity, Real.log_mul (hpos ξ hξ) (Real.exp_pos _).ne', Real.log_exp]
    have hlin : ConcaveOn ℝ Θ
        fun θ ↦ ∑ ξ ∈ s, (Real.log (b (x.erase ξ) ξ) + ⟪θ, t (x.erase ξ) ξ⟫) := by
      refine (((innerₛₗ ℝ (∑ ξ ∈ s, t (x.erase ξ) ξ)).concaveOn hΘ).add_const
        (∑ ξ ∈ s, Real.log (b (x.erase ξ) ξ))).congr fun θ _ ↦ ?_
      simp [Finset.sum_add_distrib, real_inner_comm, add_comm]
    exact (hlin.sub hZc).congr fun θ hθ ↦ (hlog θ hθ).symm
  · obtain ⟨ξ, hξ, h0⟩ : ∃ ξ ∈ s, b (x.erase ξ) ξ = 0 := by simpa using hb
    refine (concaveOn_const (0 : ℝ) hΘ).congr fun θ _ ↦ ?_
    obtain ⟨hx, hA⟩ := Finset.mem_filter.mp hξ
    have hz : pseudolikelihood (expFamilyIntensity b t θ) μ A x = 0 :=
      (pseudolikelihood_eq_zero_iff _ _ _ _).2 (.inr ⟨ξ, hx, hA, by simp [h0]⟩)
    rw [hz, ENNReal.toReal_zero, Real.log_zero]

end Concavity

/-- **The Poisson case.** For `λ(x, ξ) = ρ(ξ)`, a window `W` of finite measure and `x ⊆ W`,
the pseudolikelihood on `W` is `e^{-μ(W)}` times the formula `poissonConfigDensity μ W ρ x`.
When equality on `S` is measurable, `μ` has no atoms on `W` and `ρ` is a.e. measurable there,
`poissonConfigLaw_withDensity_eq` identifies this formula as the density of the configuration
law for `ρ · μ` against the Poisson reference law. -/
theorem pseudolikelihood_poisson (μ : Measure S) {W : Set S}
    (hW : μ W ≠ ∞) (ρ : S → ℝ≥0) {x : Finset S} (hx : (x : Set S) ⊆ W) :
    pseudolikelihood (fun _ ξ ↦ ρ ξ) μ W x =
      (ENNReal.expNeg (μ W) : ℝ≥0∞) * poissonConfigDensity μ W ρ x := by
  classical
  rw [pseudolikelihood_def, poissonConfigDensity_def, Finset.filter_true_of_mem fun _ h ↦ hx h,
    ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.expNeg (μ W) : ℝ≥0∞),
    ENNReal.ofReal_exp_toReal_mul_expNeg_self hW, one_mul]

end TauCeti
