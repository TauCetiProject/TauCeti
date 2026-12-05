/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Convergence
public import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Tightness
public import TauCeti.Analysis.PDE.Incompressible.StrongEnergyInequality
import TauCeti.Analysis.PDE.Incompressible.AubinLions
import TauCeti.Analysis.PDE.Incompressible.WeakCompactness
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Integral.Semicontinuity
import TauCeti.MeasureTheory.Function.Lp.WeakConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Leray's existence theorem for the Navier–Stokes equations

Let `E` be a real inner product space of dimension `d ∈ {2, 3}` with Lebesgue measure. For a
viscosity `ν > 0`, an initial value `u₀ ∈ L²_σ(E)` and a force `f` square integrable in time with
values in `L²(E; E)`, the Navier–Stokes equations

`∂ₜu + (u·∇)u + ∇p = νΔu + f`, `div u = 0`, `u(a) = u₀`

have a Leray–Hopf solution (`TauCeti.IsLerayHopfSolution`) on `(a, b)` for every `b > a`
(`TauCeti.exists_isLerayHopfSolution`), and one on `(a, ∞)`, that is, a single function of time
that is a Leray–Hopf solution on `(a, b)` for every `b`
(`TauCeti.exists_forall_isLerayHopfSolution`). These solutions also satisfy the strong energy
inequality (`TauCeti.SatisfiesStrongEnergyInequality`).

## The construction

The solutions are limits of solutions `uₙ` of Leray's regularized equations
(`TauCeti.IsLerayRegularizedSolution`), in which the transporting velocity is mollified by
normalized bump functions `ρₙ` whose radii tend to zero. These exist for all time and satisfy the
energy equality. A subsequence converges to a Leray–Hopf solution
(`TauCeti.exists_subseq_isLerayHopfSolution`), in three steps.

* **Compactness** (`TauCeti.exists_subseq_tendsto_eLpNorm_sub`). The energy bounds give a
  subsequence converging weakly in `L²(a, b; H¹_σ(E))`. With the bound on the time derivatives in
  `L^{4/d}(a, b; (H¹_σ)*)`, the Aubin–Lions theorem gives strong convergence in `L²(a, b; L²(B))`
  on every ball `B`. The spatial tightness of the regularized solutions
  (`TauCeti.eventually_forall_integral_compl_ball_le`) upgrades this to strong convergence in
  `L²(a, b; L²(E; E))`, and a further subsequence converges in `L²(E; E)` at almost every time.
* **The weak formulation** (`TauCeti.isNavierStokesWeakSolution_of_tendsto`). For a solenoidal
  test field `φ`, `∫ ⟪uₙ(t), φ⟫` is `∫ ⟪u₀, φ⟫` plus the integral over `(a, t)` of its derivative.
  The viscous term passes to the limit by weak convergence, and the convective term converges in
  `L¹` in time (`TauCeti.SolenoidalW1p.tendsto_eLpNorm_lerayConvectiveL_add_integral_inner`). So
  `∫ ⟪v(t), φ⟫` is, almost everywhere, `∫ ⟪u₀, φ⟫` plus a primitive of the derivative that the
  weak formulation requires. This gives both the weak derivative and the initial value.
* **Energy** (`TauCeti.satisfiesStrongEnergyInequality_of_tendsto`). The regularized solutions
  satisfy the energy equality from every time. At almost every time the norms converge, the force
  terms converge, and the dissipation is weakly lower semicontinuous. So the limit satisfies the
  energy inequality from `a` and from almost every later time.

On `(a, ∞)`, a diagonal subsequence converges on every interval `(a, a + k + 1)`. The limits agree
almost everywhere where the intervals overlap, and gluing them gives the solution. This uses that
the solution predicates only see a function of time almost everywhere
(`TauCeti.IsLerayHopfSolution.congr_ae`, `TauCeti.SatisfiesStrongEnergyInequality.congr_ae`).

The dimension is `d ∈ {2, 3}` because the Aubin–Lions step uses the exponent `4 / d > 1`.

## Checks

* `TauCeti.IsLerayHopfSolution.ae_eq_zero`: with zero force and zero initial value, a Leray–Hopf
  solution vanishes.
* `TauCeti.ae_eq_of_tendsto_of_isLinearStokesSolution`: without the nonlinearity, the regularized
  equations are the linear Stokes system, so the construction returns the Stokes solution.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63**
  (1934), 193–248.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Section 4 (the construction of weak solutions).
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Distributions

namespace TauCeti

open SolenoidalW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Auxiliary facts -/

/-- On a subinterval `(s, t)` of `(a, b)`, integrals for Lebesgue measure restricted to `(a, b)`
are interval integrals. -/
private theorem setIntegral_Ioo_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (g : ℝ → F) :
    ∫ r in Ioo s t, g r ∂volume.restrict (Ioo a b) = ∫ r in s..t, g r := by
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo has htb),
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]

/-- **Weak convergence passes through bounded bilinear pairings.** If `gₙ → g` weakly in
`L²(τ; X)`, then `∫_S B (gₙ r) (h r) → ∫_S B (g r) (h r)` for every bounded bilinear form `B`,
every `h ∈ L²(τ; Y)` and every set `S`. -/
private theorem tendsto_setIntegral_of_tendsto_toWeakSpace {T X Y : Type*} [MeasurableSpace T]
    {τ : Measure T} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (B : X →L[ℝ] Y →L[ℝ] ℝ) {g : ℕ → T → X} (hg : ∀ n, MemLp (g n) 2 τ)
    {g₀ : T → X} (hg₀ : MemLp g₀ 2 τ)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp X 2 τ) ((hg n).toLp (g n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp X 2 τ) (hg₀.toLp g₀))))
    {h : T → Y} (hh : MemLp h 2 τ) (S : Set T) :
    Tendsto (fun n ↦ ∫ r in S, B (g n r) (h r) ∂τ) atTop (𝓝 (∫ r in S, B (g₀ r) (h r) ∂τ)) := by
  -- Pair the restriction to `S` with the restriction of `h` to `S`.
  have key {k : T → X} (hk : MemLp k 2 τ) :
      ((B.lpPairing (τ.restrict S) 2 2).flip (LpToLpRestrictCLM T Y ℝ τ 2 S (hh.toLp h))).comp
        (LpToLpRestrictCLM T X ℝ τ 2 S) (hk.toLp k) = ∫ r in S, B (k r) (h r) ∂τ := by
    rw [comp_apply, flip_apply, lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S (hk.toLp k),
      LpToLpRestrictCLM_coeFn ℝ S (hh.toLp h), ae_restrict_of_ae hk.coeFn_toLp,
      ae_restrict_of_ae hh.coeFn_toLp] with r h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  simpa only [key] using tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim
    (((B.lpPairing (τ.restrict S) 2 2).flip (LpToLpRestrictCLM T Y ℝ τ 2 S (hh.toLp h))).comp
      (LpToLpRestrictCLM T X ℝ τ 2 S))

/-- If `gₙ → g₀` in `L¹(a, b)`, then `∫ₐᵗ gₙ → ∫ₐᵗ g₀` for every `t ∈ [a, b]`. -/
private theorem tendsto_intervalIntegral_of_tendsto_eLpNorm {a b : ℝ} {g : ℕ → ℝ → ℝ}
    {g₀ : ℝ → ℝ} (hg : ∀ n, Integrable (g n) (volume.restrict (Ioo a b)))
    (hlim : Tendsto (fun n ↦ eLpNorm (fun r ↦ g n r - g₀ r) 1 (volume.restrict (Ioo a b))) atTop
      (𝓝 0)) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n ↦ ∫ r in a..t, g n r) atTop (𝓝 (∫ r in a..t, g₀ r)) := by
  simp only [← setIntegral_Ioo_eq_intervalIntegral le_rfl ht.1 ht.2]
  refine tendsto_integral_of_L1' _ (.of_forall fun n ↦ (hg n).restrict) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **A function equal to a constant plus a primitive.** If `F = c + ∫ₐᵗ G` almost everywhere on
`(a, b)`, with `G` integrable on `(a, b)`, then `F` has the weak derivative `G` on `(a, b)` and
tends to `c` at `a` outside null sets. -/
private theorem hasWeakLineDerivOn_and_tendsto_of_ae_eq {a b : ℝ} (hab : a < b) {F G : ℝ → ℝ}
    {c : ℝ} (hG : IntegrableOn G (Ioo a b))
    (hF : F =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ r in a..t, G r) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ F G 1 ∧
      Tendsto F (𝓝[>] a ⊓ ae volume) (𝓝 c) := by
  have hcont : ContinuousOn (fun t ↦ c + ∫ r in a..t, G r) (Icc a b) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hG
        (left_mem_Icc.2 hab.le))
  refine ⟨(((hasWeakLineDerivOn_const c).add
    (hasWeakLineDerivOn_intervalIntegral_left hG)).congr_ae hF.symm).congr_ae_deriv
    (.of_forall fun t ↦ by simp), ?_⟩
  have h := ((hcont a (left_mem_Icc.2 hab.le)).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)).tendsto
  simp only [intervalIntegral.integral_same, add_zero] at h
  exact (h.mono_left inf_le_left).congr'
    (hF.symm.filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab))

/-- For a finite measure `τ` and `η > 0`, there is `δ > 0` with `τ(T)^{1/2} √δ ≤ η`. -/
private theorem exists_rpow_mul_ofReal_sqrt_le {T : Type*} [MeasurableSpace T] (τ : Measure T)
    [IsFiniteMeasure τ] {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, τ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal √δ ≤ η ∧ δ ∈ Ioi 0 := by
  have hc : Tendsto (fun δ : ℝ ↦ τ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal √δ) (𝓝 0)
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := τ univ ^ (2 : ℝ≥0∞).toReal⁻¹)
      (ENNReal.tendsto_ofReal (Real.continuous_sqrt.tendsto 0))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (measure_ne_top τ univ)))
    simpa using h
  exact (((hc.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds hη)).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists

section Restriction

variable {μ : Measure E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The norm of the restriction of `g ∈ L²(E; E)` to `s` is the `L²` norm of `g` on `s`. -/
private theorem norm_LpToLpRestrictCLM_eq (s : Set E) (g : Lp E 2 μ) :
    ‖LpToLpRestrictCLM E E ℝ μ 2 s g‖ = (eLpNorm g 2 (μ.restrict s)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ s g)]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Restriction does not increase the `L²` norm. -/
private theorem norm_LpToLpRestrictCLM_le (s : Set E) (g : Lp E 2 μ) :
    ‖LpToLpRestrictCLM E E ℝ μ 2 s g‖ ≤ ‖g‖ := by
  rw [norm_LpToLpRestrictCLM_eq, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_mono_measure _ Measure.restrict_le_self)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The squared norm of the restriction of `g` to `s` is `∫_s ‖g‖²`. -/
private theorem norm_LpToLpRestrictCLM_sq (s : Set E) (g : Lp E 2 μ) :
    ‖LpToLpRestrictCLM E E ℝ μ 2 s g‖ ^ 2 = ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ s g] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The norm of `g` is at most the sum of the norms of its restrictions to `s` and to `sᶜ`. -/
private theorem norm_le_LpToLpRestrictCLM_add {s : Set E} (hs : MeasurableSet s)
    (g : Lp E 2 μ) :
    ‖g‖ ≤ ‖LpToLpRestrictCLM E E ℝ μ 2 s g‖ + ‖LpToLpRestrictCLM E E ℝ μ 2 sᶜ g‖ := by
  have hg : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  have hi : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) g g
  have h := integral_add_compl hs hi
  rw [← norm_LpToLpRestrictCLM_sq, ← norm_LpToLpRestrictCLM_sq, ← hg] at h
  nlinarith [norm_nonneg g, norm_nonneg (LpToLpRestrictCLM E E ℝ μ 2 s g),
    norm_nonneg (LpToLpRestrictCLM E E ℝ μ 2 sᶜ g)]

omit [FiniteDimensional ℝ E] in
/-- **The spatial tail of a fixed function vanishes in `L²` in time.** For `g ∈ L²(τ; L²(E; E))`,
the restrictions of `g` to the complements of the balls `B(0, R)` tend to zero in
`L²(τ; L²(E; E))` as `R → ∞`. -/
private theorem tendsto_eLpNorm_LpToLpRestrictCLM_compl_ball {T : Type*} [MeasurableSpace T]
    {τ : Measure T} {g : T → Lp E 2 μ} (hg : MemLp g 2 τ) :
    Tendsto (fun R : ℝ ↦ eLpNorm (fun t ↦
      LpToLpRestrictCLM E E ℝ μ 2 (Metric.ball (0 : E) R)ᶜ (g t)) 2 τ) atTop (𝓝 0) := by
  have hm (R : ℝ) : AEStronglyMeasurable (fun t ↦
      LpToLpRestrictCLM E E ℝ μ 2 (Metric.ball (0 : E) R)ᶜ (g t)) τ :=
    (LpToLpRestrictCLM E E ℝ μ 2 _).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hb (R : ℝ) (t : T) :
      ‖‖LpToLpRestrictCLM E E ℝ μ 2 (Metric.ball (0 : E) R)ᶜ (g t)‖‖ₑ ≤ ‖g t‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_norm]
    exact ENNReal.ofReal_le_ofReal (norm_LpToLpRestrictCLM_le _ _)
  have hlim (t : T) : Tendsto (fun R : ℝ ↦
      ‖LpToLpRestrictCLM E E ℝ μ 2 (Metric.ball (0 : E) R)ᶜ (g t)‖) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_restrict_compl_ball (q := 2) ENNReal.ofNat_ne_top (Lp.memLp (g t)) 0)
    rw [ENNReal.toReal_zero] at h
    exact h.congr fun R ↦ (norm_LpToLpRestrictCLM_eq _ _).symm
  have h := tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) (C := 1) ENNReal.ofNat_ne_top
    (f := fun R t ↦ ‖LpToLpRestrictCLM E E ℝ μ 2 (Metric.ball (0 : E) R)ᶜ (g t)‖) (g := 0)
    (.of_forall fun R ↦ (hm R).norm) hg (.of_forall fun R ↦ .of_forall fun t ↦ by
      simpa using hb R t) (.of_forall hlim)
  refine h.congr fun R ↦ ?_
  rw [sub_zero]
  exact eLpNorm_norm _ (hm R)

omit [FiniteDimensional ℝ E] in
/-- **Local convergence and uniform tightness give global convergence.** Let `gₙ, g₀` be functions
on a finite measure space with values in `L²(E; E)`, `g₀ ∈ L²(τ; L²(E; E))`. If `gₙ → g₀` in
`L²(τ; L²(B(0, R); E))` for every radius `R`, and the tails `∫_{‖x‖ ≥ R} ‖gₙ‖²` are at most any
`ε > 0` almost everywhere, uniformly in `n`, for every large enough `R`, then `gₙ → g₀` in
`L²(τ; L²(E; E))`. -/
private theorem tendsto_eLpNorm_sub_of_forall_tendsto_restrict {T : Type*}
    [MeasurableSpace T] {τ : Measure T} [IsFiniteMeasure τ] {g : ℕ → T → Lp E 2 μ}
    {g₀ : T → Lp E 2 μ} (hg : ∀ n, AEStronglyMeasurable (g n) τ) (hg₀ : MemLp g₀ 2 τ)
    (hloc : ∀ R : ℝ, Tendsto (fun n ↦ eLpNorm (fun t ↦
      LpToLpRestrictCLM E E ℝ μ 2 (Metric.ball (0 : E) R) (g n t - g₀ t)) 2 τ) atTop (𝓝 0))
    (htight : ∀ ε > 0, ∀ᶠ R in atTop, ∀ n, ∀ᵐ t ∂τ,
      ∫ x in (Metric.ball (0 : E) R)ᶜ, ‖g n t x‖ ^ 2 ∂μ ≤ ε) :
    Tendsto (fun n ↦ eLpNorm (fun t ↦ g n t - g₀ t) 2 τ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  -- A level `δ > 0` of tightness whose contribution `τ(T)^{1/2} √δ` is at most `η / 3`.
  obtain ⟨δ, hδη, hδ⟩ := exists_rpow_mul_ofReal_sqrt_le τ hη3
  -- A radius `R` beyond which the tails of every `gₙ` are at most `δ` and the tail of `g₀` is at
  -- most `η / 3`.
  obtain ⟨R, hRg, hR₀⟩ := ((htight δ hδ).and
    ((tendsto_eLpNorm_LpToLpRestrictCLM_compl_ball hg₀).eventually
      (eventually_le_nhds hη3))).exists
  filter_upwards [(hloc R).eventually (eventually_le_nhds hη3)] with n hn
  set B := Metric.ball (0 : E) R
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hm₁ : AEStronglyMeasurable (fun t ↦ LpToLpRestrictCLM E E ℝ μ 2 B (g n t - g₀ t)) τ :=
    (LpToLpRestrictCLM E E ℝ μ 2 B).continuous.comp_aestronglyMeasurable
      ((hg n).sub hg₀.aestronglyMeasurable)
  have hm₂ : AEStronglyMeasurable (fun t ↦ LpToLpRestrictCLM E E ℝ μ 2 Bᶜ (g n t)) τ :=
    (LpToLpRestrictCLM E E ℝ μ 2 Bᶜ).continuous.comp_aestronglyMeasurable (hg n)
  have hm₃ : AEStronglyMeasurable (fun t ↦ LpToLpRestrictCLM E E ℝ μ 2 Bᶜ (g₀ t)) τ :=
    (LpToLpRestrictCLM E E ℝ μ 2 Bᶜ).continuous.comp_aestronglyMeasurable
      hg₀.aestronglyMeasurable
  calc eLpNorm (fun t ↦ g n t - g₀ t) 2 τ
      ≤ eLpNorm ((fun t ↦ ‖LpToLpRestrictCLM E E ℝ μ 2 B (g n t - g₀ t)‖) +
          (fun t ↦ ‖LpToLpRestrictCLM E E ℝ μ 2 Bᶜ (g n t)‖) +
          fun t ↦ ‖LpToLpRestrictCLM E E ℝ μ 2 Bᶜ (g₀ t)‖) 2 τ := by
        refine eLpNorm_mono_real ((hg n).sub hg₀.aestronglyMeasurable) fun t ↦ ?_
        simp only [Pi.add_apply]
        refine (norm_le_LpToLpRestrictCLM_add hB _).trans ?_
        rw [add_assoc]
        refine add_le_add le_rfl ?_
        rw [map_sub (LpToLpRestrictCLM E E ℝ μ 2 Bᶜ)]
        exact norm_sub_le _ _
    _ ≤ eLpNorm (fun t ↦ ‖LpToLpRestrictCLM E E ℝ μ 2 B (g n t - g₀ t)‖) 2 τ +
          eLpNorm (fun t ↦ ‖LpToLpRestrictCLM E E ℝ μ 2 Bᶜ (g n t)‖) 2 τ +
          eLpNorm (fun t ↦ ‖LpToLpRestrictCLM E E ℝ μ 2 Bᶜ (g₀ t)‖) 2 τ :=
        (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
    _ ≤ η / 3 + η / 3 + η / 3 := by
        refine add_le_add (add_le_add ((eLpNorm_norm _ hm₁).le.trans hn) ?_)
          ((eLpNorm_norm _ hm₃).le.trans hR₀)
        refine (eLpNorm_le_of_ae_bound hm₂.norm ?_).trans hδη
        filter_upwards [hRg n] with t ht
        rw [norm_norm]
        simpa only [abs_norm] using
          Real.abs_le_sqrt ((norm_LpToLpRestrictCLM_sq _ _).trans_le ht)
    _ = η := ENNReal.add_thirds η

end Restriction

/-! ### Passing to the limit in the energy equality -/

section Energy

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {f : ℝ → Lp E 2 μ}
  {u₀ : (solenoidalLp E 2 μ).toSubmodule} {ρ : ℕ → Lp ℝ 2 μ} {u : ℕ → ℝ → SolenoidalW1p E 2 μ}
  {w : ℕ → ℝ → (solenoidalLp E 2 μ).toSubmodule} {v : ℝ → SolenoidalW1p E 2 μ}

/-- **The energy inequality passes to weak limits.** Let `uₙ` be weak solutions of Leray's
regularized equations with continuous representatives `wₙ`, converging weakly in
`L²(a, b; H¹_σ(E))` to `v`. If `‖wₙ s‖² → X` and `‖wₙ t‖² → Y` for some `a ≤ s ≤ t ≤ b`, then
`Y + 2ν ∫ₛᵗ ‖∇v‖² ≤ X + 2 ∫ₛᵗ ⟪f, v⟫`. -/
private theorem energy_le_of_tendsto (hν : 0 ≤ ν) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 μ (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2
        (volume.restrict (Ioo a b))) ((hu n).memLp.toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2 (volume.restrict (Ioo a b))) (hv.toLp v))))
    {s t X Y : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hX : Tendsto (fun n ↦ ‖w n s‖ ^ 2) atTop (𝓝 X))
    (hY : Tendsto (fun n ↦ ‖w n t‖ ^ 2) atTop (𝓝 Y)) :
    Y + 2 * ν * ∫ r in s..t, gradientForm μ (v r) (v r) ≤
      X + 2 * ∫ r in s..t, ⟪f r, (toLpL E 2 μ (v r) : Lp E 2 μ)⟫_ℝ := by
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
  have hI (g : ℝ → ℝ) : ∫ r in Ioo s t, g r ∂volume.restrict (Ioo a b) = ∫ r in s..t, g r :=
    setIntegral_Ioo_eq_intervalIntegral hs.1 ht.1 ht.2 g
  -- The force term converges, by weak convergence.
  have hF := tendsto_setIntegral_of_tendsto_toWeakSpace
    ((innerSL ℝ).flip.comp ((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp (toLpL E 2 μ)))
    (fun n ↦ (hu n).memLp) hv hweak hf (Ioo s t)
  simp only [comp_apply, flip_apply, innerSL_apply_apply, Submodule.subtypeL_apply, hI] at hF
  -- The dissipation is weakly lower semicontinuous.
  obtain ⟨l, hl, hle⟩ := exists_setIntegral_lower_comparison (A := gradientForm μ)
    gradientForm_self_nonneg (Ioo s t) hweak
  have hG {g : ℝ → SolenoidalW1p E 2 μ} (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
      ∫ r in Ioo s t, gradientForm μ (hg.toLp g r) (hg.toLp g r) ∂volume.restrict (Ioo a b) =
        ∫ r in s..t, gradientForm μ (g r) (g r) := by
    rw [← hI]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hg.coeFn_toLp] with r hr
    rw [hr]
  rw [hG hv] at hl
  refine le_of_tendsto_of_tendsto' (hY.add (hl.const_mul (2 * ν))) (hX.add (hF.const_mul 2))
    fun n ↦ ?_
  have heq := (hu n).norm_sq_add_two_mul_integral_eq hf (hw n) (hae n) hs ht'
  have hln := mul_le_mul_of_nonneg_left ((hle n).trans_eq (hG (hu n).memLp))
    (by positivity : 0 ≤ 2 * ν)
  linarith

/-- **The strong energy inequality of a limit of regularized solutions.** Let `ν ≥ 0` and
`f ∈ L²(a, b; L²)`, and let `uₙ` be weak solutions of Leray's regularized equations, with any
kernels, whose continuous representatives `wₙ` start at `wₙ a = u₀`. If `uₙ → v` weakly in
`L²(a, b; H¹_σ(E))` and in `L²(E; E)` at almost every time, then `v` satisfies the strong energy
inequality. -/
theorem satisfiesStrongEnergyInequality_of_tendsto (hν : 0 ≤ ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 μ (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀) (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2
        (volume.restrict (Ioo a b))) ((hu n).memLp.toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2 (volume.restrict (Ioo a b))) (hv.toLp v))))
    (hconv : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ))
      atTop (𝓝 (toLpL E 2 μ (v t)))) :
    SatisfiesStrongEnergyInequality ν f u₀ a b v := by
  -- At almost every time the energies of the representatives converge to that of `v`.
  have hY : ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun n ↦ ‖w n t‖ ^ 2) atTop (𝓝 (‖toLpL E 2 μ (v t)‖ ^ 2)) := by
    filter_upwards [hconv, ae_all_iff.2 hae] with t ht ht'
    simpa only [Submodule.norm_coe, ht'] using ht.norm.pow 2
  refine ⟨?_, ?_⟩
  · filter_upwards [hY, ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact energy_le_of_tendsto hν hf hu hw hae hv hweak (left_mem_Icc.2 (htI.1.trans htI.2).le)
      ⟨htI.1.le, htI.2.le⟩ (by simp only [hw₀]; exact tendsto_const_nhds) ht
  · filter_upwards [hY, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hsI.1.le) hY,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact energy_le_of_tendsto hν hf hu hw hae hv hweak ⟨hsI.1.le, hsI.2.le⟩
      ⟨htI.1.le, htI.2.le⟩ hs ht

end Energy

/-! ### Passing to the limit in the weak formulation -/

section Limit

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {f : ℝ → Lp E 2 μ}
  {u₀ : (solenoidalLp E 2 μ).toSubmodule} {ρ : ℕ → Lp ℝ 2 μ} {u : ℕ → ℝ → SolenoidalW1p E 2 μ}
  {w : ℕ → ℝ → (solenoidalLp E 2 μ).toSubmodule} {v : ℝ → SolenoidalW1p E 2 μ}

/-- The continuous representative of a regularized solution is bounded on `[a, b]` by
`‖u₀‖ + ∫ₐᵇ ‖f‖`. -/
private theorem norm_le_of_isLerayRegularizedSolution (hν : 0 ≤ ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {ρ' : Lp ℝ 2 μ}
    {u' : ℝ → SolenoidalW1p E 2 μ} {w' : ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (h : IsLerayRegularizedSolution ν ρ' f a b u') (hw : ContinuousOn w' (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u' t)) =ᵐ[volume.restrict (Ioo a b)] w') (hw₀ : w' a = u₀)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖w' t‖ ≤ ‖u₀‖ + ∫ s in a..b, ‖f s‖ := by
  have hfi : IntervalIntegrable (fun s ↦ ‖f s‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (ht.1.trans ht.2)).2
      (hf.integrable one_le_two).norm
  have h' := h.norm_le_add_integral hν hf hw hae ht
  rw [hw₀] at h'
  exact h'.trans (add_le_add le_rfl (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (.of_forall fun _ ↦ norm_nonneg _) hfi))

/-- An almost everywhere limit in time of regularized solutions is essentially bounded by
`‖u₀‖ + ∫ₐᵇ ‖f‖`. -/
private theorem ae_norm_le_of_tendsto (hν : 0 ≤ ν) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 μ (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀)
    (hconv : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ))
      atTop (𝓝 (toLpL E 2 μ (v t)))) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖toLpL E 2 μ (v t)‖ ≤ ‖u₀‖ + ∫ s in a..b, ‖f s‖ := by
  filter_upwards [hconv, ae_all_iff.2 hae, ae_restrict_mem measurableSet_Ioo] with t ht ht' htI
  have hn := ht.norm
  simp only [Submodule.norm_coe, ht'] at hn
  exact le_of_tendsto' hn fun n ↦ norm_le_of_isLerayRegularizedSolution hν hf (hu n) (hw n)
    (hae n) (hw₀ n) (Ioo_subset_Icc_self htI)

/-- The right side of the weak formulation of a regularized solution, tested with `z`, is
integrable in time. -/
private theorem integrable_inner_deriv (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    {ρ' : Lp ℝ 2 μ} {u' : ℝ → SolenoidalW1p E 2 μ} {w' : ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (h : IsLerayRegularizedSolution ν ρ' f a b u') (hw : ContinuousOn w' (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u' t)) =ᵐ[volume.restrict (Ioo a b)] w')
    (z : SolenoidalW1p E 2 μ) :
    Integrable (fun r ↦ ⟪f r, (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ - ν * gradientForm μ (u' r) z -
      lerayConvectiveL ρ' (toLpL E 2 μ (u' r)) (toLpL E 2 μ (u' r)) z)
      (volume.restrict (Ioo a b)) := by
  refine (((apply ℝ ℝ z).comp_memLp' (h.memLp_deriv hf hw hae)).integrable one_le_two).congr
    (.of_forall fun r ↦ ?_)
  simp only [Function.comp_apply, apply_apply, add_apply, sub_apply, neg_apply, smul_apply,
    smul_eq_mul, gelfandDual_toLpL_solenoidalProjection_apply]
  ring

/-- **The integrated weak formulation of a regularized solution.** Along the continuous
representative `w'`, `⟪w' t, z⟫ - ⟪w' a, z⟫` is the integral over `(a, t)` of the right side of
the weak formulation tested with `z`. -/
private theorem intervalIntegral_inner_deriv_eq (hab : a ≤ b)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {ρ' : Lp ℝ 2 μ} {u' : ℝ → SolenoidalW1p E 2 μ}
    {w' : ℝ → (solenoidalLp E 2 μ).toSubmodule} (h : IsLerayRegularizedSolution ν ρ' f a b u')
    (hw : ContinuousOn w' (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u' t)) =ᵐ[volume.restrict (Ioo a b)] w')
    (z : SolenoidalW1p E 2 μ) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ r in a..t, (⟪f r, (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ - ν * gradientForm μ (u' r) z -
      lerayConvectiveL ρ' (toLpL E 2 μ (u' r)) (toLpL E 2 μ (u' r)) z) =
      ⟪(w' t : Lp E 2 μ), (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ -
        ⟪(w' a : Lp E 2 μ), (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ := by
  refine (h.hasWeakLineDerivOn z).integral_eq_sub (integrable_inner_deriv hf h hw hae z)
    ((continuous_subtypeVal.comp_continuousOn hw).inner continuousOn_const) ?_
    (left_mem_Icc.2 hab) ht
  filter_upwards [hae] with r hr
  rw [hr]
  rfl

/-- **The convective terms converge in `L¹` in time.** If `uₙ → v` in `L²(a, b; L²(E; E))`, the
convective terms of the regularized equations, tested with the element `z` of `H¹_σ(E)` given by
a test field `φ`, converge in `L¹(a, b)` to `-∫ ⟪v, (v·∇)φ⟫`. -/
private theorem tendsto_eLpNorm_lerayConvectiveL_add {phi : ℕ → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0))
    (hρ : ∀ n, (ρ n : E → ℝ) =ᵐ[μ] (phi n).normed μ)
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hstrong : Tendsto (fun n ↦ eLpNorm (fun t ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ) -
      (toLpL E 2 μ (v t) : Lp E 2 μ)) 2 (volume.restrict (Ioo a b))) atTop (𝓝 0))
    {z : SolenoidalW1p E 2 μ} {φ : 𝓓((⊤ : Opens E), E)} (hz : z.IsTestField φ) :
    Tendsto (fun n ↦ eLpNorm (fun r ↦
      lerayConvectiveL (ρ n) (toLpL E 2 μ (u n r)) (toLpL E 2 μ (u n r)) z +
        ∫ x, ⟪(toLpL E 2 μ (v r) : Lp E 2 μ) x,
          fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (v r) : Lp E 2 μ) x)⟫_ℝ ∂μ) 1
      (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
  have hιu (n : ℕ) : AEStronglyMeasurable (fun t ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ))
      (volume.restrict (Ioo a b)) :=
    ((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp
      (toLpL E 2 μ)).continuous.comp_aestronglyMeasurable (hu n).memLp.aestronglyMeasurable
  have hιv : MemLp (fun t ↦ (toLpL E 2 μ (v t) : Lp E 2 μ)) 2 (volume.restrict (Ioo a b)) :=
    ((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp (toLpL E 2 μ)).comp_memLp' hv
  exact tendsto_eLpNorm_lerayConvectiveL_add_integral_inner hphi hρ
    (w := fun n t ↦ toLpL E 2 μ (u n t)) (u := fun t ↦ (toLpL E 2 μ (v t) : Lp E 2 μ)) hιu hιv
    (fun B _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstrong
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_mono ((LpToLpRestrictCLM E E ℝ μ 2
        B).continuous.comp_aestronglyMeasurable ((hιu n).sub hιv.aestronglyMeasurable)) fun _ ↦
          norm_LpToLpRestrictCLM_le _ _) hz

/-- **The integrated weak formulation passes to the limit**, at every time `t ∈ [a, b]` and for
every `z ∈ H¹_σ(E)`: the viscous term by weak convergence in `L²(a, b; H¹_σ(E))`, and the
convective term given its limit `-C` in `L¹(a, b)`. -/
private theorem tendsto_intervalIntegral_inner_deriv
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 μ (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2
        (volume.restrict (Ioo a b))) ((hu n).memLp.toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2 (volume.restrict (Ioo a b))) (hv.toLp v))))
    (z : SolenoidalW1p E 2 μ) {C : ℝ → ℝ} (hC : Integrable C (volume.restrict (Ioo a b)))
    (hLC : Tendsto (fun n ↦ eLpNorm (fun r ↦
      lerayConvectiveL (ρ n) (toLpL E 2 μ (u n r)) (toLpL E 2 μ (u n r)) z + C r) 1
      (volume.restrict (Ioo a b))) atTop (𝓝 0)) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n ↦ ∫ r in a..t, (⟪f r, (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ -
      ν * gradientForm μ (u n r) z -
        lerayConvectiveL (ρ n) (toLpL E 2 μ (u n r)) (toLpL E 2 μ (u n r)) z)) atTop
      (𝓝 (∫ r in a..t, (⟪f r, (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ - ν * gradientForm μ (v r) z +
        C r))) := by
  set τ := volume.restrict (Ioo a b)
  have hA : Integrable (fun r ↦ ⟪f r, (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ) τ :=
    ((innerSL ℝ).flip (toLpL E 2 μ z : Lp E 2 μ)).integrable_comp (hf.integrable one_le_two)
  have hB (n : ℕ) : Integrable (fun r ↦ gradientForm μ (u n r) z) τ :=
    ((gradientForm μ).flip z).integrable_comp ((hu n).memLp.integrable one_le_two)
  have hB₀ : Integrable (fun r ↦ gradientForm μ (v r) z) τ :=
    ((gradientForm μ).flip z).integrable_comp (hv.integrable one_le_two)
  have hL (n : ℕ) : Integrable (fun r ↦
      lerayConvectiveL (ρ n) (toLpL E 2 μ (u n r)) (toLpL E 2 μ (u n r)) z) τ :=
    ((hA.sub ((hB n).const_mul ν)).sub (integrable_inner_deriv hf (hu n) (hw n) (hae n) z)).congr
      (.of_forall fun r ↦ by
        simp only [Pi.sub_apply]
        ring)
  have hI (g : ℝ → ℝ) : ∫ r in Ioo a t, g r ∂τ = ∫ r in a..t, g r :=
    setIntegral_Ioo_eq_intervalIntegral le_rfl ht.1 ht.2 g
  have hii {g : ℝ → ℝ} (hg : Integrable g τ) : IntervalIntegrable g volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (IntegrableOn.mono_set hg (Ioo_subset_Ioo_right ht.2))
  -- The viscous term converges by weak convergence, the convective term in `L¹`.
  have hBl : Tendsto (fun n ↦ ∫ r in Ioo a t, gradientForm μ (u n r) z ∂τ) atTop
      (𝓝 (∫ r in Ioo a t, gradientForm μ (v r) z ∂τ)) :=
    tendsto_setIntegral_of_tendsto_toWeakSpace (gradientForm μ)
      (fun n ↦ (hu n).memLp) hv hweak (memLp_const z) (Ioo a t)
  simp only [hI] at hBl
  have hLl := tendsto_intervalIntegral_of_tendsto_eLpNorm hL (g₀ := fun r ↦ -C r)
    (hLC.congr fun n ↦ by simp only [sub_neg_eq_add]; rfl) ht
  have hCn : IntervalIntegrable (fun r ↦ -C r) volume a t := (hii hC).neg
  rw [intervalIntegral.integral_congr (g := fun r ↦ ⟪f r, (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ -
    ν * gradientForm μ (v r) z - -C r) fun r _ ↦ by simp only [sub_neg_eq_add],
    intervalIntegral.integral_sub ((hii hA).sub ((hii hB₀).const_mul ν)) hCn,
    intervalIntegral.integral_sub (hii hA) ((hii hB₀).const_mul ν),
    intervalIntegral.integral_const_mul]
  refine ((tendsto_const_nhds.sub (hBl.const_mul ν)).sub hLl).congr fun n ↦ ?_
  rw [intervalIntegral.integral_sub ((hii hA).sub ((hii (hB n)).const_mul ν)) (hii (hL n)),
    intervalIntegral.integral_sub (hii hA) ((hii (hB n)).const_mul ν),
    intervalIntegral.integral_const_mul]

/-- **The limit satisfies the integrated weak formulation.** If, at every `t ∈ [a, b]`, the
integrals over `(a, t)` of the right sides of the weak formulations of the regularized solutions,
tested with `z`, tend to `∫ₐᵗ H`, then `⟪v t, z⟫ = ⟪u₀, z⟫ + ∫ₐᵗ H` at almost every `t`. -/
private theorem ae_inner_eq_add_intervalIntegral (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 μ (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀)
    (hconv : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ))
      atTop (𝓝 (toLpL E 2 μ (v t))))
    (z : SolenoidalW1p E 2 μ) {H : ℝ → ℝ}
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun n ↦ ∫ r in a..t, (⟪f r, (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ -
      ν * gradientForm μ (u n r) z -
        lerayConvectiveL (ρ n) (toLpL E 2 μ (u n r)) (toLpL E 2 μ (u n r)) z)) atTop
      (𝓝 (∫ r in a..t, H r))) :
    (fun t ↦ ⟪(toLpL E 2 μ (v t) : Lp E 2 μ), (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ ⟪(u₀ : Lp E 2 μ), (toLpL E 2 μ z : Lp E 2 μ)⟫_ℝ + ∫ r in a..t, H r := by
  filter_upwards [hconv, ae_all_iff.2 hae, ae_restrict_mem measurableSet_Ioo] with t ht ht' htI
  refine tendsto_nhds_unique (ht.inner tendsto_const_nhds)
    ((tendsto_const_nhds.add (hlim t (Ioo_subset_Icc_self htI))).congr fun n ↦ ?_)
  rw [intervalIntegral_inner_deriv_eq hab.le hf (hu n) (hw n) (hae n) z (Ioo_subset_Icc_self htI),
    ht' n, hw₀ n]
  ring

omit [FiniteDimensional ℝ E] in
/-- The convective term `∫ ⟪v, (v·∇)φ⟫` of the weak formulation, for a path `v` essentially bounded
in `L²(E; E)`, is integrable over a finite measure. It is the quadratic form `⟪v, M v⟫` of the
bounded operator `M v = (v·∇)φ` on `L²(E; E)`. -/
private theorem integrable_integral_inner_fderiv_apply_of_memLp_top {T : Type*} [MeasurableSpace T]
    {τ : Measure T} [IsFiniteMeasure τ] {v : T → Lp E 2 μ} (hv : MemLp v ∞ τ)
    (φ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun t ↦ ∫ x, ⟪v t x, fderiv ℝ (φ : E → E) x (v t x)⟫_ℝ ∂μ) τ := by
  set M := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ ∞ 2 2
    (TestFunction.ambientToLp ℝ ∞ μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
  have h (g : Lp E 2 μ) : ∫ x, ⟪g x, fderiv ℝ (φ : E → E) x (g x)⟫_ℝ ∂μ = ⟪g, M g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder (r := 2)
      (TestFunction.ambientToLp ℝ ∞ μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)) g,
      TestFunction.coeFn_ambientToLp_fderivCLM (p := ∞) (k := ⊤) le_top φ] with x h₁ h₂
    rw [holderL_apply_apply, h₁, id_apply, h₂]
  simp_rw [h]
  exact ((innerSL ℝ).memLp_of_bilin ∞ hv (M.comp_memLp' hv)).integrable le_top

/-- **The weak formulation passes to the limit**, for one test field. Let `a < b` and
`f ∈ L²(a, b; L²)`, and let `uₙ` be weak solutions of Leray's regularized equations with kernels
represented by normalized bumps whose radii tend to zero, and with continuous representatives
`wₙ` starting at `wₙ a = u₀`. If `uₙ → v` weakly in `L²(a, b; H¹_σ(E))`, strongly in
`L²(a, b; L²(E; E))` and in `L²(E; E)` at almost every time, and `v` is essentially bounded in
`L²(E; E)`, then for every solenoidal test field `φ`, `∫ ⟪v, φ⟫` has the weak derivative of the
Navier–Stokes equations on `(a, b)` and tends to `∫ ⟪u₀, φ⟫` at `a`. -/
private theorem hasWeakLineDerivOn_and_tendsto_of_tendsto (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {phi : ℕ → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0))
    (hρ : ∀ n, (ρ n : E → ℝ) =ᵐ[μ] (phi n).normed μ)
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 μ (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀) (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hv' : MemLp (fun t ↦ (toLpL E 2 μ (v t) : Lp E 2 μ)) ∞ (volume.restrict (Ioo a b)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2
        (volume.restrict (Ioo a b))) ((hu n).memLp.toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2 (volume.restrict (Ioo a b))) (hv.toLp v))))
    (hstrong : Tendsto (fun n ↦ eLpNorm (fun t ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ) -
      (toLpL E 2 μ (v t) : Lp E 2 μ)) 2 (volume.restrict (Ioo a b))) atTop (𝓝 0))
    (hconv : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ))
      atTop (𝓝 (toLpL E 2 μ (v t))))
    {φ : 𝓓((⊤ : Opens E), E)} (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (v t) : Lp E 2 μ) x, φ x⟫_ℝ ∂μ)
      (fun t ↦ ∫ x, ⟪f t x, φ x⟫_ℝ ∂μ -
        ν * ∫ x, (weakFDerivL E 2 μ (v t) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) ∂μ +
        ∫ x, ⟪(toLpL E 2 μ (v t) : Lp E 2 μ) x,
          fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (v t) : Lp E 2 μ) x)⟫_ℝ ∂μ) 1 ∧
    Tendsto (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (v t) : Lp E 2 μ) x, φ x⟫_ℝ ∂μ) (𝓝[>] a ⊓ ae volume)
      (𝓝 (∫ x, ⟪(u₀ : Lp E 2 μ) x, φ x⟫_ℝ ∂μ)) := by
  set τ := volume.restrict (Ioo a b)
  -- The element `vφ` of `H¹_σ(E)` given by `φ`.
  obtain ⟨vφ, hvφ, hvφ'⟩ := exists_toLpL_eq_and_weakFDerivL_eq
    (ambientToLp_mem_solenoidalLp_iff.2 hφ)
    (TestFunction.hasWeakFDerivOn_ambientToLp (p := 2) (ν := μ) (k := ⊤) le_top φ)
  have hinner (g : Lp E 2 μ) : ⟪g, (toLpL E 2 μ vφ : Lp E 2 μ)⟫_ℝ = ∫ x, ⟪g x, φ x⟫_ℝ ∂μ := by
    rw [hvφ, TestFunction.inner_ambientToLp]
  set G : ℝ → ℝ := fun t ↦ ∫ x, ⟪f t x, φ x⟫_ℝ ∂μ -
    ν * ∫ x, (weakFDerivL E 2 μ (v t) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) ∂μ +
    ∫ x, ⟪(toLpL E 2 μ (v t) : Lp E 2 μ) x,
      fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (v t) : Lp E 2 μ) x)⟫_ℝ ∂μ with hG
  set C : ℝ → ℝ := fun t ↦ ∫ x, ⟪(toLpL E 2 μ (v t) : Lp E 2 μ) x,
      fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (v t) : Lp E 2 μ) x)⟫_ℝ ∂μ with hC
  have hGeq : G = fun r ↦ ⟪f r, (toLpL E 2 μ vφ : Lp E 2 μ)⟫_ℝ - ν * gradientForm μ (v r) vφ +
      C r := by
    ext r
    simp only [hG, hC, hinner, gradientForm_eq_integral hvφ']
  have hCi : Integrable C τ := integrable_integral_inner_fderiv_apply_of_memLp_top hv' φ
  have hGi : IntegrableOn G (Ioo a b) := by
    have hA : Integrable (fun r ↦ ⟪f r, (toLpL E 2 μ vφ : Lp E 2 μ)⟫_ℝ) τ :=
      ((innerSL ℝ).flip (toLpL E 2 μ vφ : Lp E 2 μ)).integrable_comp (hf.integrable one_le_two)
    have hB : Integrable (fun r ↦ gradientForm μ (v r) vφ) τ :=
      ((gradientForm μ).flip vφ).integrable_comp (hv.integrable one_le_two)
    rw [hGeq]
    exact (hA.sub (hB.const_mul ν)).add hCi
  -- `∫ ⟪v t, φ⟫ = ∫ ⟪u₀, φ⟫ + ∫ₐᵗ G` at almost every `t`.
  have hFeq := ae_inner_eq_add_intervalIntegral hab hf hu hw hae hw₀ hconv vφ (H := G)
    fun t ht ↦ by
      rw [hGeq]
      exact tendsto_intervalIntegral_inner_deriv hf hu hw hae hv hweak vφ hCi
        (tendsto_eLpNorm_lerayConvectiveL_add hphi hρ hu hv hstrong ⟨hvφ, hvφ'⟩) ht
  simp only [hinner] at hFeq
  exact hasWeakLineDerivOn_and_tendsto_of_ae_eq hab hGi hFeq

/-- **The limit of regularized solutions is a weak solution.** Let `ν ≥ 0`, `a < b` and
`f ∈ L²(a, b; L²)`, and let `uₙ` be weak solutions of Leray's regularized equations
(`TauCeti.IsLerayRegularizedSolution`) with kernels `ρₙ` represented by normalized bumps whose
radii tend to zero, and with continuous representatives `wₙ` starting at `wₙ a = u₀`. If `uₙ → v`
weakly in `L²(a, b; H¹_σ(E))`, strongly in `L²(a, b; L²(E; E))` and in `L²(E; E)` at almost every
time, then `v` is a weak solution of the Navier–Stokes equations with initial value `u₀`. -/
theorem isNavierStokesWeakSolution_of_tendsto (hν : 0 ≤ ν) (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {phi : ℕ → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0))
    (hρ : ∀ n, (ρ n : E → ℝ) =ᵐ[μ] (phi n).normed μ)
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 μ (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀) (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2
        (volume.restrict (Ioo a b))) ((hu n).memLp.toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E 2 μ) 2 (volume.restrict (Ioo a b))) (hv.toLp v))))
    (hstrong : Tendsto (fun n ↦ eLpNorm (fun t ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ) -
      (toLpL E 2 μ (v t) : Lp E 2 μ)) 2 (volume.restrict (Ioo a b))) atTop (𝓝 0))
    (hconv : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ (toLpL E 2 μ (u n t) : Lp E 2 μ))
      atTop (𝓝 (toLpL E 2 μ (v t)))) :
    IsNavierStokesWeakSolution ν f u₀ a b v := by
  have hv' : MemLp (fun t ↦ (toLpL E 2 μ (v t) : Lp E 2 μ)) ∞ (volume.restrict (Ioo a b)) :=
    memLp_top_of_bound (((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp
      (toLpL E 2 μ)).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable) _
      (ae_norm_le_of_tendsto hν hf hu hw hae hw₀ hconv)
  exact ⟨hv, hv', fun φ hφ ↦ (hasWeakLineDerivOn_and_tendsto_of_tendsto hab hf hphi hρ hu hw
    hae hw₀ hv hv' hweak hstrong hconv hφ).1, fun φ hφ ↦ (hasWeakLineDerivOn_and_tendsto_of_tendsto
    hab hf hphi hρ hu hw hae hw₀ hv hv' hweak hstrong hconv hφ).2⟩

end Limit

/-! ### Compactness of the regularized solutions -/

section Compactness

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

/-- **The time derivatives are bounded uniformly in the kernel.** In dimension `d ∈ {2, 3}`, the
time derivatives of regularized solutions with kernels of `L¹` norm at most `1` and a common
initial value are bounded in `L^{4/d}(a, b; (H¹_σ)*)`, uniformly in the kernel. -/
private theorem exists_eLpNorm_deriv_le (hd : finrank ℝ E ∈ Icc 2 3) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {ρ : ℕ → Lp ℝ 2 (volume : Measure E)}
    (hρ : ∀ n, MemLp (ρ n) 1 volume) (hρ1 : ∀ n, eLpNorm (ρ n) 1 volume ≤ 1)
    {u : ℕ → ℝ → SolenoidalW1p E 2 volume}
    {w : ℕ → ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 volume (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀) :
    ∃ K : ℝ≥0, ∀ n, eLpNorm (fun t ↦
      (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t)) +
        -lerayConvectiveL (ρ n) (toLpL E 2 volume (u n t)) (toLpL E 2 volume (u n t)) -
        (ν • gradientForm volume) (u n t)) (4 / finrank ℝ E) (volume.restrict (Ioo a b)) ≤ K := by
  have hd' : finrank ℝ E ∈ Icc 2 4 := ⟨hd.1, hd.2.trans (by norm_num)⟩
  set M := ‖u₀‖ + ∫ s in a..b, ‖f s‖
  set K : ℝ≥0∞ := eLpNorm f (4 / finrank ℝ E) (volume.restrict (Ioo a b)) +
      1 * (ladyzhenskayaConst (finrank ℝ E) : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal M ^ (2 - finrank ℝ E / 2 : ℝ) *
        ENNReal.ofReal (M / √(2 * ν)) ^ (finrank ℝ E / 2 : ℝ) +
      ENNReal.ofReal (ν * finrank ℝ E) * ENNReal.ofReal (b - a) ^ (finrank ℝ E / 4 - 1 / 2 : ℝ) *
        ENNReal.ofReal (M / √(2 * ν)) with hK
  have hKtop : K ≠ ∞ := by
    have h4 : 4 / (finrank ℝ E : ℝ≥0∞) ≤ 2 := by
      rw [ENNReal.div_le_iff (Nat.cast_ne_zero.2 (by have := hd.1; omega)) (by simp)]
      exact_mod_cast (by have := hd.1; omega : 4 ≤ 2 * finrank ℝ E)
    have hd₃ : (finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd.2
    have hd₂ : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd.1
    rw [hK]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨(hf.mono_exponent h4).eLpNorm_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
        ENNReal.ofReal_ne_top⟩
  refine ⟨K.toNNReal, fun n ↦ ?_⟩
  have h := (hu n).eLpNorm_gelfandDual_add_neg_lerayConvectiveL_sub_le hd' (hρ n) hν hf (hw n)
    (hae n)
  rw [hw₀ n] at h
  refine (h.trans ?_).trans (ENNReal.coe_toNNReal hKtop).symm.le
  rw [hK]
  gcongr
  exact hρ1 n

/-- **Global strong convergence.** In dimension `d ∈ {2, 3, 4}`, if regularized solutions with
kernels of `L¹` norm at most `1` and a common initial value converge to `v` in
`L²(a, b; L²(B(0, R); E))` for every radius `R`, then, by their spatial tightness, they converge
to `v` in `L²(a, b; L²(E; E))`. -/
private theorem tendsto_eLpNorm_sub_of_forall_tendsto_ball (hd : finrank ℝ E ∈ Icc 2 4)
    (hν : 0 < ν) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    {ρ : ℕ → Lp ℝ 2 (volume : Measure E)} (hρ : ∀ n, MemLp (ρ n) 1 volume)
    (hρ1 : ∀ n, eLpNorm (ρ n) 1 volume ≤ 1) {u : ℕ → ℝ → SolenoidalW1p E 2 volume}
    {w : ℕ → ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 volume (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀) {v : ℝ → SolenoidalW1p E 2 volume}
    (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hloc : ∀ R : ℝ, Tendsto (fun n ↦ eLpNorm (fun t ↦
      LpToLpRestrictCLM E E ℝ volume 2 (Metric.ball (0 : E) R)
        ((toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E)) -
          (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)))) 2
      (volume.restrict (Ioo a b))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun t ↦
      (toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E)) -
        (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E))) 2
      (volume.restrict (Ioo a b))) atTop (𝓝 0) :=
  tendsto_eLpNorm_sub_of_forall_tendsto_restrict
    (g := fun n t ↦ (toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E)))
    (g₀ := fun t ↦ (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)))
    (fun n ↦ ((solenoidalLp E 2 (volume : Measure E)).toSubmodule.subtypeL.comp
      (toLpL E 2 volume)).continuous.comp_aestronglyMeasurable (hu n).memLp.aestronglyMeasurable)
    (((solenoidalLp E 2 (volume : Measure E)).toSubmodule.subtypeL.comp
      (toLpL E 2 volume)).comp_memLp' hv) hloc fun ε hε ↦
    (eventually_forall_integral_compl_ball_le hd hν hf u₀ hε).mono fun R hR n ↦ by
      filter_upwards [hae n, ae_restrict_mem measurableSet_Ioo] with t ht htI
      show ∫ x in (Metric.ball (0 : E) R)ᶜ,
        ‖(toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E)) x‖ ^ 2 ≤ ε
      rw [ht]
      exact hR _ (hρ n) (hρ1 n) _ _ (hu n) (hw n) (hae n) (hw₀ n) t (Ioo_subset_Icc_self htI)

/-- **Compactness of Leray's regularized solutions.** In dimension `d ∈ {2, 3}`, let `ν > 0` and
`f ∈ L²(a, b; L²)`, and let `uₙ` be weak solutions of Leray's regularized equations
(`TauCeti.IsLerayRegularizedSolution`) with kernels `ρₙ ∈ L¹ ∩ L²` of `‖ρₙ‖₁ ≤ 1`, whose
continuous representatives `wₙ` start at `wₙ a = u₀`. Then a subsequence converges to some
`v ∈ L²(a, b; H¹_σ(E))` weakly in `L²(a, b; H¹_σ(E))`, strongly in `L²(a, b; L²(E; E))`, and
in `L²(E; E)` at almost every time.

The strong convergence is local in space by the Aubin–Lions theorem, and global by the spatial
tightness `TauCeti.eventually_forall_integral_compl_ball_le`. -/
theorem exists_subseq_tendsto_eLpNorm_sub (hd : finrank ℝ E ∈ Icc 2 3) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {ρ : ℕ → Lp ℝ 2 (volume : Measure E)}
    (hρ : ∀ n, MemLp (ρ n) 1 volume) (hρ1 : ∀ n, eLpNorm (ρ n) 1 volume ≤ 1)
    {u : ℕ → ℝ → SolenoidalW1p E 2 volume}
    {w : ℕ → ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 volume (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → SolenoidalW1p E 2 volume)
      (hv : MemLp v 2 (volume.restrict (Ioo a b))), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E 2 volume) 2
          (volume.restrict (Ioo a b))) ((hu (φ n)).memLp.toLp (u (φ n)))) atTop
        (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E 2 volume) 2 (volume.restrict (Ioo a b)))
          (hv.toLp v))) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦
          (toLpL E 2 volume (u (φ n) t) : Lp E 2 (volume : Measure E)) -
            (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E))) 2
          (volume.restrict (Ioo a b))) atTop (𝓝 0) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦
        (toLpL E 2 volume (u (φ n) t) : Lp E 2 (volume : Measure E))) atTop
          (𝓝 (toLpL E 2 volume (v t))) := by
  set τ := volume.restrict (Ioo a b)
  -- A subsequence converges weakly in `L²(a, b; H¹_σ)`, by the energy bound.
  have h₂ (n : ℕ) : eLpNorm (u n) 2 τ ≤
      (((‖u₀‖ + ∫ s in a..b, ‖f s‖) * √(b - a + (2 * ν)⁻¹)).toNNReal : ℝ≥0∞) := by
    have h := (hu n).eLpNorm_two_le hν hf (hw n) (hae n)
    rwa [hw₀ n] at h
  obtain ⟨v, hv, φ₁, hφ₁, hweak⟩ := SolenoidalW1p.tendsto_subseq_toWeakSpace_of_eLpNorm_le
    ENNReal.one_lt_two ENNReal.ofNat_ne_top ENNReal.one_lt_two ENNReal.ofNat_ne_top
    (fun n ↦ (hu n).memLp) h₂
  -- By the Aubin–Lions theorem, with the bound on the time derivatives in
  -- `L^{4/d}(a, b; (H¹_σ)*)`, a further subsequence converges in `L²(a, b; L²(B))` for every
  -- bounded `B`.
  have hr : (1 : ℝ≥0∞) < 4 / finrank ℝ E := by
    rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp), one_mul]
    exact_mod_cast hd.2.trans_lt (by norm_num : 3 < 4)
  obtain ⟨K, hK⟩ := exists_eLpNorm_deriv_le hd hν hf hρ hρ1 hu hw hae hw₀
  obtain ⟨φ₂, hφ₂, hAL⟩ :=
    SolenoidalW1p.exists_subseq_forall_isBounded_tendsto_eLpNorm_of_hasWeakLineDerivOn
      (u := fun n ↦ u (φ₁ n)) (M' := K) one_le_two hr (fun n ↦ h₂ (φ₁ n))
      (fun n ↦ (hu (φ₁ n)).hasWeakLineDerivOn_gelfandDual hf) (fun n ↦ hK (φ₁ n))
  have hweak₂ : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E 2 volume) 2 τ)
      ((hu (φ₁ (φ₂ n))).memLp.toLp (u (φ₁ (φ₂ n))))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E 2 volume) 2 τ) (hv.toLp v))) :=
    hweak.comp hφ₂.tendsto_atTop
  -- The local limits are the weak limit `v`, and by tightness the convergence is global.
  have hloc (R : ℝ) : Tendsto (fun n ↦ eLpNorm (fun t ↦
      LpToLpRestrictCLM E E ℝ volume 2 (Metric.ball (0 : E) R)
        ((toLpL E 2 volume (u (φ₁ (φ₂ n)) t) : Lp E 2 (volume : Measure E)) -
          (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)))) 2 τ) atTop (𝓝 0) := by
    obtain ⟨g, -, hg⟩ := hAL (Metric.ball 0 R) Metric.isBounded_ball
    have h := ((LpToLpRestrictCLM E E ℝ volume 2 (Metric.ball (0 : E) R)).comp
      ((solenoidalLp E 2 (volume : Measure E)).toSubmodule.subtypeL.comp
        (toLpL E 2 volume))).tendsto_eLpNorm_comp_sub_of_tendsto_toWeakSpace
      (fun n ↦ (hu (φ₁ (φ₂ n))).memLp) hv hweak₂ hg
    simpa only [comp_apply, Submodule.subtypeL_apply, map_sub] using h
  have hglob := tendsto_eLpNorm_sub_of_forall_tendsto_ball ⟨hd.1, hd.2.trans (by norm_num)⟩ hν hf
    (fun n ↦ hρ (φ₁ (φ₂ n))) (fun n ↦ hρ1 (φ₁ (φ₂ n))) (fun n ↦ hu (φ₁ (φ₂ n)))
    (fun n ↦ hw (φ₁ (φ₂ n))) (fun n ↦ hae (φ₁ (φ₂ n))) (fun n ↦ hw₀ (φ₁ (φ₂ n))) hv hloc
  -- A further subsequence converges at almost every time.
  obtain ⟨φ₃, hφ₃, hae₃⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f := fun n t ↦ (toLpL E 2 volume (u (φ₁ (φ₂ n)) t) : Lp E 2 (volume : Measure E)))
    (g := fun t ↦ (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E))) two_ne_zero
    hglob).exists_seq_tendsto_ae
  exact ⟨fun n ↦ φ₁ (φ₂ (φ₃ n)), v, hv, (hφ₁.comp hφ₂).comp hφ₃,
    hweak₂.comp hφ₃.tendsto_atTop, hglob.comp hφ₃.tendsto_atTop, hae₃⟩

end Compactness

/-! ### Changing solutions on null sets of times -/

section Congr

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {f : ℝ → Lp E 2 μ}
  {u₀ : (solenoidalLp E 2 μ).toSubmodule} {u v : ℝ → SolenoidalW1p E 2 μ}

/-- Interval integrals over `[s, t]` with `a ≤ s ≤ t < b` only see a function of time almost
everywhere on `(a, b)`. -/
private theorem intervalIntegral_congr_of_ae_eq {X : Type*} {u v : ℝ → X}
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) (F : ℝ → X → ℝ) {s t : ℝ} (hs : a ≤ s)
    (hst : s ≤ t) (ht : t < b) : ∫ r in s..t, F r (u r) = ∫ r in s..t, F r (v r) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 huv] with r hr hr'
  rw [uIoc_of_le hst] at hr'
  rw [hr ⟨hs.trans_lt hr'.1, hr'.2.trans_lt ht⟩]

/-- The energy inequality from the initial time only sees a function of time almost everywhere. -/
private theorem energy_le_congr (huv : u =ᵐ[volume.restrict (Ioo a b)] v)
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖toLpL E 2 μ (u t)‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) ≤
        ‖u₀‖ ^ 2 + 2 * ∫ s in a..t, ⟪f s, (toLpL E 2 μ (u s) : Lp E 2 μ)⟫_ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖toLpL E 2 μ (v t)‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm μ (v s) (v s) ≤
        ‖u₀‖ ^ 2 + 2 * ∫ s in a..t, ⟪f s, (toLpL E 2 μ (v s) : Lp E 2 μ)⟫_ℝ := by
  filter_upwards [h, huv, ae_restrict_mem measurableSet_Ioo] with t ht htv htI
  rwa [htv, intervalIntegral_congr_of_ae_eq huv (fun _ x ↦ gradientForm μ x x) le_rfl htI.1.le
    htI.2, intervalIntegral_congr_of_ae_eq huv
    (fun r x ↦ ⟪f r, (toLpL E 2 μ x : Lp E 2 μ)⟫_ℝ) le_rfl htI.1.le htI.2] at ht

/-- **Changing a weak solution on a null set of times.** If `a < b`, a function of time equal almost
everywhere on `(a, b)` to a weak solution of the Navier–Stokes equations is a weak solution. -/
theorem IsNavierStokesWeakSolution.congr_ae (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hab : a < b) (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    IsNavierStokesWeakSolution ν f u₀ a b v where
  memLp := h.memLp.ae_eq huv
  memLp_top := h.memLp_top.ae_eq <| by
    filter_upwards [huv] with t ht
    rw [ht]
  hasWeakLineDerivOn φ hφ := by
    refine ((h.hasWeakLineDerivOn φ hφ).congr_ae ?_).congr_ae_deriv ?_ <;>
    · filter_upwards [huv] with t ht
      simp only [ht]
  tendsto φ hφ := (h.tendsto φ hφ).congr' <| by
    refine EventuallyEq.filter_mono ?_ (nhdsGT_inf_ae_le_ae_restrict_Ioo hab)
    filter_upwards [huv] with t ht
    rw [ht]

/-- **Changing a Leray–Hopf solution on a null set of times.** If `a < b`, a function of time equal
almost everywhere on `(a, b)` to a Leray–Hopf solution is a Leray–Hopf solution. -/
theorem IsLerayHopfSolution.congr_ae (h : IsLerayHopfSolution ν f u₀ a b u) (hab : a < b)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : IsLerayHopfSolution ν f u₀ a b v where
  toIsNavierStokesWeakSolution := h.toIsNavierStokesWeakSolution.congr_ae hab huv
  energy_le := energy_le_congr huv h.energy_le

/-- **Changing a function of time on a null set keeps the strong energy inequality.** -/
theorem SatisfiesStrongEnergyInequality.congr_ae (hS : SatisfiesStrongEnergyInequality ν f u₀ a b u)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : SatisfiesStrongEnergyInequality ν f u₀ a b v where
  energy_le := energy_le_congr huv hS.energy_le
  ae_energy_le := by
    filter_upwards [hS.ae_energy_le, huv, ae_restrict_mem measurableSet_Ioo] with s hs hsv hsI
    filter_upwards [hs, ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hsI.1.le) huv,
      ae_restrict_mem measurableSet_Ioo] with t ht htv htI
    rwa [htv, hsv, intervalIntegral_congr_of_ae_eq huv (fun _ x ↦ gradientForm μ x x) hsI.1.le
      htI.1.le htI.2, intervalIntegral_congr_of_ae_eq huv
      (fun r x ↦ ⟪f r, (toLpL E 2 μ x : Lp E 2 μ)⟫_ℝ) hsI.1.le htI.1.le htI.2] at ht

end Congr

/-! ### Leray's existence theorem -/

section Existence

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}

/-- A function equal almost everywhere to a normalized bump function is in `L¹`, with norm `1`. -/
private theorem memLp_one_and_eLpNorm_le_of_ae_eq_normed {ρ : Lp ℝ 2 (volume : Measure E)}
    {phi : ContDiffBump (0 : E)} (h : (ρ : E → ℝ) =ᵐ[volume] phi.normed volume) :
    MemLp ρ 1 volume ∧ eLpNorm ρ 1 volume ≤ 1 := by
  have hi : Integrable (phi.normed volume) volume := phi.integrable_normed
  refine ⟨(memLp_one_iff_integrable.2 hi).ae_eq h.symm, le_of_eq ?_⟩
  have hn (x : E) : ‖phi.normed volume x‖ = phi.normed volume x :=
    Real.norm_of_nonneg (phi.nonneg_normed x)
  rw [eLpNorm_congr_ae h, eLpNorm_one_eq_lintegral_eNorm,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  · simp only [hn, phi.integral_normed, ENNReal.ofReal_one]
  · exact hi.aestronglyMeasurable

/-- **Leray's construction converges to a Leray–Hopf solution.** In dimension `d ∈ {2, 3}`, let
`ν > 0`, `a < b` and `f ∈ L²(a, b; L²)`, and let `uₙ` be weak solutions of Leray's regularized
equations (`TauCeti.IsLerayRegularizedSolution`) whose kernels `ρₙ` are normalized bump functions
with radii tending to zero, with continuous representatives `wₙ` starting at `wₙ a = u₀`. Then a
subsequence `u_{φ n}` converges to a Leray–Hopf solution `v` with initial value `u₀` that
satisfies the strong energy inequality:
* weakly in `L²(a, b; H¹_σ(E))`;
* strongly in `L²(a, b; L²(E; E))`, and in `L²(E; E)` at almost every time;
* weak-star in `L^∞(a, b; L²(E; E))`, that is, against every `g ∈ L¹(a, b; L²(E; E))`. -/
theorem exists_subseq_isLerayHopfSolution (hd : finrank ℝ E ∈ Icc 2 3) (hν : 0 < ν)
    (hab : a < b) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule} {phi : ℕ → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0)) {ρ : ℕ → Lp ℝ 2 (volume : Measure E)}
    (hρ : ∀ n, (ρ n : E → ℝ) =ᵐ[volume] (phi n).normed volume)
    {u : ℕ → ℝ → SolenoidalW1p E 2 volume}
    {w : ℕ → ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hu : ∀ n, IsLerayRegularizedSolution ν (ρ n) f a b (u n))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hae : ∀ n, (fun t ↦ toLpL E 2 volume (u n t)) =ᵐ[volume.restrict (Ioo a b)] w n)
    (hw₀ : ∀ n, w n a = u₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → SolenoidalW1p E 2 volume)
      (hv : MemLp v 2 (volume.restrict (Ioo a b))), StrictMono φ ∧
      IsLerayHopfSolution ν f u₀ a b v ∧ SatisfiesStrongEnergyInequality ν f u₀ a b v ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E 2 volume) 2
          (volume.restrict (Ioo a b))) ((hu (φ n)).memLp.toLp (u (φ n)))) atTop
        (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E 2 volume) 2 (volume.restrict (Ioo a b)))
          (hv.toLp v))) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦
          (toLpL E 2 volume (u (φ n) t) : Lp E 2 (volume : Measure E)) -
            (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E))) 2
          (volume.restrict (Ioo a b))) atTop (𝓝 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦
        (toLpL E 2 volume (u (φ n) t) : Lp E 2 (volume : Measure E))) atTop
          (𝓝 (toLpL E 2 volume (v t)))) ∧
      ∀ g : ℝ → Lp E 2 (volume : Measure E), Integrable g (volume.restrict (Ioo a b)) →
        Tendsto (fun n ↦ ∫ t in Ioo a b,
          ⟪(toLpL E 2 volume (u (φ n) t) : Lp E 2 (volume : Measure E)), g t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo a b,
            ⟪(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)), g t⟫_ℝ)) := by
  have hρ' (n : ℕ) := memLp_one_and_eLpNorm_le_of_ae_eq_normed (hρ n)
  obtain ⟨φ, v, hv, hφ, hweak, hstrong, hconv⟩ := exists_subseq_tendsto_eLpNorm_sub hd hν hf
    (fun n ↦ (hρ' n).1) (fun n ↦ (hρ' n).2) hu hw hae hw₀
  have hns := isNavierStokesWeakSolution_of_tendsto hν.le hab hf (phi := fun n ↦ phi (φ n))
    (hphi.comp hφ.tendsto_atTop) (fun n ↦ hρ (φ n)) (fun n ↦ hu (φ n)) (fun n ↦ hw (φ n))
    (fun n ↦ hae (φ n)) (fun n ↦ hw₀ (φ n)) hv hweak hstrong hconv
  have hS := satisfiesStrongEnergyInequality_of_tendsto hν.le hf (fun n ↦ hu (φ n))
    (fun n ↦ hw (φ n)) (fun n ↦ hae (φ n)) (fun n ↦ hw₀ (φ n)) hv hweak hconv
  refine ⟨φ, v, hv, hφ, hS.isLerayHopfSolution hns, hS, hweak, hstrong, hconv, fun g hg ↦ ?_⟩
  -- Weak-star convergence, by dominated convergence.
  refine tendsto_integral_of_dominated_convergence
    (fun t ↦ (‖u₀‖ + ∫ s in a..b, ‖f s‖) * ‖g t‖) (fun n ↦ ?_) (hg.norm.const_mul _)
    (fun n ↦ ?_) ?_
  · exact (((solenoidalLp E 2 (volume : Measure E)).toSubmodule.subtypeL.comp
      (toLpL E 2 volume)).continuous.comp_aestronglyMeasurable
        (hu (φ n)).memLp.aestronglyMeasurable).inner hg.aestronglyMeasurable
  · filter_upwards [hae (φ n), ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [Real.norm_eq_abs, ht]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Submodule.norm_coe]
    exact norm_le_of_isLerayRegularizedSolution hν.le hf (hu (φ n)) (hw (φ n)) (hae (φ n))
      (hw₀ (φ n)) (Ioo_subset_Icc_self htI)
  · filter_upwards [hconv] with t ht
    exact ht.inner tendsto_const_nhds

/-- Normalized bump functions with radii `1 / (n + 1)`, as elements of `L²(E; ℝ)`. -/
private theorem exists_bump_kernels : ∃ (phi : ℕ → ContDiffBump (0 : E))
    (ρ : ℕ → Lp ℝ 2 (volume : Measure E)), Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0) ∧
      ∀ n, (ρ n : E → ℝ) =ᵐ[volume] (phi n).normed volume := by
  let phi (n : ℕ) : ContDiffBump (0 : E) :=
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  exact ⟨phi, fun n ↦ (((phi n).continuous_normed (μ := volume)).memLp_of_hasCompactSupport
    ((phi n).hasCompactSupport_normed (μ := volume))).toLp _,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun n ↦ MemLp.coeFn_toLp _⟩

/-- **Leray's existence theorem** on a bounded time interval. In dimension `d ∈ {2, 3}`, for
`ν > 0`, `a < b`, `f ∈ L²(a, b; L²(E; E))` and `u₀ ∈ L²_σ(E)`, there is a Leray–Hopf solution of
the Navier–Stokes equations on `(a, b)` with initial value `u₀` that satisfies the strong energy
inequality. It is the limit of a subsequence of solutions of Leray's regularized equations
(`TauCeti.exists_subseq_isLerayHopfSolution`). -/
theorem exists_isLerayHopfSolution (hd : finrank ℝ E ∈ Icc 2 3) (hν : 0 < ν) (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
    ∃ v : ℝ → SolenoidalW1p E 2 volume,
      IsLerayHopfSolution ν f u₀ a b v ∧ SatisfiesStrongEnergyInequality ν f u₀ a b v := by
  obtain ⟨phi, ρ, hphi, hρ⟩ := exists_bump_kernels (E := E)
  choose u w hu hw hae hw₀ using fun n ↦ exists_isLerayRegularizedSolution hν hab.le (ρ n) hf u₀
  obtain ⟨-, v, -, -, hv, hS, -⟩ :=
    exists_subseq_isLerayHopfSolution hd hν hab hf hphi hρ hu hw hae hw₀
  exact ⟨v, hv, hS⟩

/-- **Leray's existence theorem** on `(a, ∞)`. In dimension `d ∈ {2, 3}`, for `ν > 0`, a force `f`
square integrable on every bounded interval and `u₀ ∈ L²_σ(E)`, there is a function of time that
is a Leray–Hopf solution of the Navier–Stokes equations on `(a, b)` with initial value `u₀`, and
satisfies the strong energy inequality there, for every `b`. It is the limit of a diagonal
subsequence of solutions of Leray's regularized equations on `(a, ∞)`. -/
theorem exists_forall_isLerayHopfSolution (hd : finrank ℝ E ∈ Icc 2 3) (hν : 0 < ν)
    (hf : ∀ b, MemLp f 2 (volume.restrict (Ioo a b)))
    (u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
    ∃ v : ℝ → SolenoidalW1p E 2 volume, ∀ b,
      IsLerayHopfSolution ν f u₀ a b v ∧ SatisfiesStrongEnergyInequality ν f u₀ a b v := by
  obtain ⟨phi, ρ, hphi, hρ⟩ := exists_bump_kernels (E := E)
  choose u w hu hw hae hw₀ using fun n ↦
    exists_forall_isLerayRegularizedSolution (a := a) hν (ρ n) hf u₀
  have hak (k : ℕ) : a < a + k + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  -- On `(a, a + k + 1)`, every subsequence has a further subsequence converging to a solution.
  set P : ℕ → Filter ℕ → Prop := fun k l ↦ ∃ V : ℝ → SolenoidalW1p E 2 volume,
    IsLerayHopfSolution ν f u₀ a (a + k + 1) V ∧
    SatisfiesStrongEnergyInequality ν f u₀ a (a + k + 1) V ∧
    ∀ᵐ t ∂volume.restrict (Ioo a (a + k + 1)), Tendsto (fun n ↦
      (toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E))) l (𝓝 (toLpL E 2 volume (V t)))
  have hPmono (k : ℕ) ⦃l l' : Filter ℕ⦄ (hl : l' ≤ l) (h : P k l) : P k l' := by
    obtain ⟨V, hV, hSV, hconv⟩ := h
    exact ⟨V, hV, hSV, hconv.mono fun _ ht ↦ ht.mono_left hl⟩
  have hPsub (k : ℕ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P k (map (ψ ∘ ψ') atTop) := by
    obtain ⟨ψ', V, -, hψ', hV, hSV, -, -, hconv, -⟩ := exists_subseq_isLerayHopfSolution hd hν
      (hak k) (hf _) (phi := fun n ↦ phi (ψ n)) (hphi.comp hψ.tendsto_atTop) (fun n ↦ hρ (ψ n))
      (fun n ↦ hu (ψ n) _) (fun n ↦ (hw (ψ n)).mono Icc_subset_Ici_self) (fun n ↦ hae (ψ n) _)
      (fun n ↦ hw₀ (ψ n))
    exact ⟨ψ', hψ', V, hV, hSV, hconv.mono fun _ ht ↦ tendsto_map'_iff.2 ht⟩
  obtain ⟨D, -, hD⟩ := extraction_forall_of_antitone hPmono hPsub
  choose V hV hSV hconv using hD
  -- The limits on nested intervals agree.
  have hcompat {j k : ℕ} (hjk : j ≤ k) : V j =ᵐ[volume.restrict (Ioo a (a + j + 1))] V k := by
    have hsub : Ioo a (a + j + 1) ⊆ Ioo a (a + k + 1) :=
      Ioo_subset_Ioo_right (by gcongr)
    filter_upwards [hconv j, ae_restrict_of_ae_restrict_of_subset hsub (hconv k)] with t h₁ h₂
    exact toLpL_injective (Subtype.ext (tendsto_nhds_unique h₁ h₂))
  -- Glue the limits: at time `t`, use the limit on `(a, a + ⌊t - a⌋₊ + 1)`.
  set v : ℝ → SolenoidalW1p E 2 volume := fun t ↦ V ⌊t - a⌋₊ t
  have hglue (k : ℕ) : V k =ᵐ[volume.restrict (Ioo a (a + k + 1))] v := by
    have h (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a (a + k + 1)),
        j ≤ k → t ∈ Ioo a (a + j + 1) → V j t = V k t := by
      by_cases hjk : j ≤ k
      · have h' := hcompat hjk
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h'
        exact ae_restrict_of_ae (h'.mono fun t ht _ htj ↦ ht htj)
      · exact .of_forall fun _ h ↦ absurd h hjk
    filter_upwards [ae_all_iff.2 h, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hfl : ⌊t - a⌋₊ ≤ k := Nat.lt_succ_iff.1 <| (Nat.floor_lt (by linarith [htI.1])).2 <| by
      push_cast
      linarith [htI.2]
    exact (ht _ hfl ⟨htI.1, by linarith [Nat.lt_floor_add_one (t - a)]⟩).symm
  refine ⟨v, fun b ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b ≤ a + k + 1 := ⟨⌈b - a⌉₊, by linarith [Nat.le_ceil (b - a)]⟩
  exact ⟨((hV k).congr_ae (hak k) (hglue k)).mono hk, ((hSV k).congr_ae (hglue k)).mono hk⟩

end Existence

/-! ### Checks -/

section Checks

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {f : ℝ → Lp E 2 μ}
  {u₀ : (solenoidalLp E 2 μ).toSubmodule}

/-- **Check: zero data give the zero solution.** For `ν ≥ 0`, a Leray–Hopf solution with zero
force and zero initial value vanishes at almost every time, by the energy inequality. -/
theorem IsLerayHopfSolution.ae_eq_zero {u : ℝ → SolenoidalW1p E 2 μ}
    (h : IsLerayHopfSolution ν (0 : ℝ → Lp E 2 μ) 0 a b u) (hν : 0 ≤ ν) :
    u =ᵐ[volume.restrict (Ioo a b)] 0 := by
  filter_upwards [h.energy_le, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hg : 0 ≤ ∫ s in a..t, gradientForm μ (u s) (u s) :=
    intervalIntegral.integral_nonneg htI.1.le fun s _ ↦ gradientForm_self_nonneg _
  simp only [Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero, mul_zero, add_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at ht
  have h0 : ‖toLpL E 2 μ (u t)‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith [mul_nonneg (mul_nonneg zero_le_two hν) hg]) (sq_nonneg _)
  exact toLpL_injective ((norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)).trans
    (map_zero _).symm)

/-- **Check: without the nonlinearity, the construction returns the Stokes solution.** Dropping the
convective term, Leray's regularized equations become the linear Stokes system
(`TauCeti.isLerayRegularizedSolution_zero_iff`). So for `ν > 0` the approximations `uₙ`, weak
solutions with continuous representatives starting at `u₀`, all agree almost everywhere with the
Stokes solution `u` with initial value `u₀`, and so does every limit `v` of them in `L²(E; E)` at
almost every time. -/
theorem ae_eq_of_tendsto_of_isLinearStokesSolution (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {u : ℝ → SolenoidalW1p E 2 μ}
    {w : ℝ → (solenoidalLp E 2 μ).toSubmodule} (hu : IsLinearStokesSolution ν f 0 a b u)
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hw₀ : w a = u₀)
    {U : ℕ → ℝ → SolenoidalW1p E 2 μ} {W : ℕ → ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (hU : ∀ n, IsLerayRegularizedSolution ν 0 f a b (U n)) (hW : ∀ n, ContinuousOn (W n) (Icc a b))
    (hUW : ∀ n, (fun t ↦ toLpL E 2 μ (U n t)) =ᵐ[volume.restrict (Ioo a b)] W n)
    (hW₀ : ∀ n, W n a = u₀) {v : ℝ → SolenoidalW1p E 2 μ}
    (hconv : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ (toLpL E 2 μ (U n t) : Lp E 2 μ))
      atTop (𝓝 (toLpL E 2 μ (v t)))) :
    v =ᵐ[volume.restrict (Ioo a b)] u := by
  have hUu (n : ℕ) : U n =ᵐ[volume.restrict (Ioo a b)] u :=
    ((hU n).eqOn_and_ae_eq hν (isLerayRegularizedSolution_zero_iff.2 hu) hf (hW n) (hUW n) hw
      hae ((hW₀ n).trans hw₀.symm)).2
  filter_upwards [hconv, ae_all_iff.2 hUu] with t ht ht'
  refine toLpL_injective (Subtype.ext (tendsto_nhds_unique ht ?_))
  simp only [ht']
  exact tendsto_const_nhds

end Checks

end TauCeti
