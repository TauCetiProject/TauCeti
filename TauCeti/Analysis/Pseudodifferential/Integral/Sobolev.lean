/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Integral.Basic
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Parameter integrals of symbols as Bochner integrals of Sobolev operators

Let `a_y`, `y ∈ Y`, be a family of symbols of order `m` on `ℝⁿ` over a compact parameter space
`Y` with a finite measure `μ`, whose spatial jets are jointly continuous in `y` and `(x, ξ)` and
whose symbol estimates hold with constants independent of `y`. These are the hypotheses under
which the coefficient integral `∫ a_y dμ(y)` is a symbol of order `m` (`TauCeti.Symbol.integral`);
the Haar average of a symbol over a compact group is the main example
(`TauCeti.Symbol.average`). If all `a_y` vanish at positions outside one compact set, their
quantizations are bounded operators `Op(a_y) : H^s → H^{s - m}` for every real `s`
(`TauCeti.Symbol.quantizeSobolev`). This file shows that the operator of the integral is the
integral of the operators, as a Bochner integral in `H^{s - m}`:

`Op(∫ a_y dμ(y)) u = ∫ Op(a_y) u dμ(y)` for every `u ∈ H^s`

(`TauCeti.Symbol.quantizeSobolev_integral_apply`). Consequently a bound `‖Op(a_y)‖ ≤ C` on the
operator norms, uniform in `y`, gives `‖Op(∫ a_y dμ(y))‖ ≤ μ(Y) C`
(`TauCeti.Symbol.norm_quantizeSobolev_integral_le`). The file
`TauCeti/Analysis/Pseudodifferential/Averaging/Sobolev.lean` specializes both statements to Haar
averages over a compact group.

Read in any larger order `m' > m`, the identity also holds in the Banach space of bounded
operators `H^s → H^{s - m'}`: the operators `Op(a_y)` are Bochner integrable in operator norm
there (`TauCeti.Symbol.integrable_quantizeSobolev_inclusion`), since the family is continuous into
the symbols of order `m'`, and

`Op(∫ a_y dμ(y)) = ∫ Op(a_y) dμ(y)`

as operators `H^s → H^{s - m'}` (`TauCeti.Symbol.quantizeSobolev_inclusion_integral`). The
operators `Op(a_y) : H^s → H^{s - m}` are in general not continuous in operator norm, which is why
this comparison is made in order `m'`.

## The integrand

The integrand `y ↦ Op(a_y) u` is continuous into `H^{s - m}`
(`TauCeti.Symbol.continuous_quantizeSobolev_apply_of_continuous_jets`), hence Bochner integrable
over the compact space `Y`. This is not a consequence of continuity of `y ↦ a_y` in the symbol
class of order `m`, which fails in general. For a smooth compactly supported `χ` and a smooth
compactly supported `ψ` equal to `1` near `0`, the family `a_t(x, ξ) = χ(x) ψ(t ξ)`, `t ∈ [0, 1]`,
has jointly continuous jets and estimates of order `0` uniform in `t`, but for `t > 0` the
difference `a_t - a_0 = χ(x) (ψ(t ξ) - 1)` equals `-χ(x)` at large frequencies, so `t ↦ a_t` is
not continuous at `0` in the symbols of order `0`. The proof uses two weaker facts.

* **Continuity in larger orders.** Jointly continuous jets and uniform estimates of order `m`
  make `y ↦ a_y` continuous into the symbols of every order `m' > m`
  (`TauCeti.Symbol.continuous_inclusion_of_continuous_jets`): on bounded frequencies the jets are
  uniformly continuous on compact sets, and at large frequencies `⟨ξ⟩ ^ (m - m')` is small. So
  `y ↦ Op(a_y) : H^{s + 1} → H^{s - m}`, read in order `m + 1`, is continuous in operator norm
  (`TauCeti.Symbol.continuous_quantizeSobolev`).
* **Uniform bounds.** The operator norms `‖Op(a_y)‖_{H^s → H^{s - m}}` are bounded uniformly in
  `y`, since they are controlled by finitely many symbol seminorms
  (`TauCeti.Symbol.exists_forall_norm_quantizeSobolev_le`). So the family is equicontinuous, and
  the set of `u ∈ H^s` at which `y ↦ Op(a_y) u` is continuous is closed. It contains the dense
  subspace of Schwartz functions, which lie in `H^{s + 1}`, hence it is all of `H^s`.

The identity of the integrals then holds on Schwartz functions, where both sides are the
tempered distributions `φ ↦ ∫∫ φ(x) Op(a_y) u (x) dμ(y) dx`, by
`TauCeti.Symbol.quantizeSchwartzValue_integral` and Fubini's theorem; both sides are continuous
in `u`, and Schwartz functions are dense in `H^s`.

## Main results

* `TauCeti.Symbol.exists_forall_norm_quantizeSobolev_le`: uniform operator norm bounds.
* `TauCeti.Symbol.continuous_quantizeSobolev_apply_of_continuous_jets`: continuity of the
  integrand.
* `TauCeti.Symbol.quantizeSobolev_integral_apply`,
  `TauCeti.Symbol.norm_quantizeSobolev_integral_le`: the operator of the integral is the Bochner
  integral of the operators, with operator norm at most `μ(Y) sup_y ‖Op(a_y)‖`.
* `TauCeti.Symbol.integrable_quantizeSobolev_inclusion`,
  `TauCeti.Symbol.quantizeSobolev_inclusion_integral`: in every larger order `m' > m`, the
  operators are Bochner integrable in operator norm and the operator of the integral is their
  Bochner integral.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Chapter III, proof of Theorem 9.7,
  p. 214: compact-group averaging of operators.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open TopologicalSpace (Compacts)
open scoped ContDiff BesselPotentialSpace SchwartzMap FourierTransform RealInnerProductSpace

namespace TauCeti.Symbol

section Sobolev

variable {Y : Type*} [TopologicalSpace Y]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℝ}
  (a : Y → Symbol n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).coefficient p.2))
  (hbound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a y).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
  {K : Compacts (CoordinateSpace n)} (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0)

omit [TopologicalSpace Y] [CompleteSpace V] [CompleteSpace W] in
include hbound in
/-- Estimates uniform in the parameter bound the seminorms of the family. -/
private theorem bddAbove_seminorm (K : Compacts (CoordinateSpace n)) (α : List (Fin n)) :
    BddAbove (range fun y ↦ Symbol.seminorm K α [] (a y)) := by
  obtain ⟨C, hC0, hC⟩ := hbound K K.isCompact α []
  exact ⟨C, forall_mem_range.2 fun y ↦ seminorm_le_bound K α [] (a y) hC0 (hC y)⟩

omit [TopologicalSpace Y] in
/-- **Uniform operator bounds.** If the symbols `a_y` of order `m` all vanish at positions
outside a fixed compact set `K` and their seminorms `p_{K,α,[]}(a_y)` are bounded uniformly in
`y`, the operators `Op(a_y) : H^s → H^{s - m}` are bounded uniformly in `y`. -/
theorem exists_forall_norm_quantizeSobolev_le
    (ha : ∀ α, BddAbove (range fun y ↦ Symbol.seminorm K α [] (a y))) (s : ℝ) :
    ∃ M, ∀ y, ‖(a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s‖ ≤ M := by
  obtain ⟨t, C, hC0, hop⟩ := exists_norm_quantizeSobolev_le_sum_seminorm (V := V) (W := W)
    (m := m) K s
  choose B hB using ha
  refine ⟨C * ∑ α ∈ t, B α, fun y ↦ (hop _ _ (haK y)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hB α ⟨y, rfl⟩) hC0

include hjets hbound in
/-- **Continuity of the integrand.** For a family of symbols of order `m` with jointly continuous
jets, uniform estimates and a common compact spatial support, `y ↦ Op(a_y) u` is continuous into
`H^{s - m}` for every `u ∈ H^s`. -/
theorem continuous_quantizeSobolev_apply_of_continuous_jets (s : ℝ)
    (u : H^{s}(CoordinateSpace n, V)) :
    Continuous fun y ↦ (a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s u := by
  set T : Y → H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, W) :=
    fun y ↦ (a y).quantizeSobolev (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s
  -- The family is uniformly bounded, hence equicontinuous.
  have hequi : Equicontinuous ((↑) ∘ T) :=
    ((NormedSpace.equicontinuous_tfae T).out 6 2).1
      (exists_forall_norm_quantizeSobolev_le a haK (bddAbove_seminorm a hbound K) s)
  -- On the symbols of order `m + 1` the family is continuous.
  have hcont : Continuous fun y ↦ inclusion (lt_add_one m).le (a y) :=
    continuous_inclusion_of_continuous_jets a hjets hbound (lt_add_one m)
  have haK' (y : Y) : ∀ x ∉ K, ∀ ξ, (inclusion (lt_add_one m).le (a y)).coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ by simpa only [coefficient_inclusion] using haK y x hx ξ
  have hop := continuous_quantizeSobolev hcont (K := K) haK' (s + 1)
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  -- The points `u` at which `y ↦ T y u` is continuous at `y₀` form a closed set.
  have hclosed : IsClosed {u | Tendsto (fun y ↦ T y u) (𝓝 y₀) (𝓝 (T y₀ u))} :=
    hequi.isClosed_setOfPred_tendsto (T y₀).continuous
  -- It contains the Schwartz functions.
  have hschwartz : range (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n)
      (F := V) s 2) ⊆ {u | Tendsto (fun y ↦ T y u) (𝓝 y₀) (𝓝 (T y₀ u))} := by
    rintro _ ⟨v, rfl⟩
    have hle : s - m ≤ s + 1 - (m + 1) := by linarith
    have hs : s ≤ s + 1 := by linarith
    -- On the Schwartz function `v`, `T y` factors through `Op(a_y) : H^{s + 1} → H^{s + 1 - m}`,
    -- which is the operator of `a_y` read in order `m + 1`.
    have heq (y : Y) : T y (SchwartzMap.toBesselPotentialSpaceCLM s 2 v) =
        BesselPotentialSpace.inclusion hle ((inclusion (lt_add_one m).le (a y)).quantizeSobolev
          (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK' y⟩) (s + 1)
          (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 v)) := by
      rw [quantizeSobolev_inclusion (lt_add_one m).le
          (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩),
        ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_inclusion,
        ← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hs]
      exact DFunLike.congr_fun (quantizeSobolev_comp_inclusion _ hs) _
    simp only [mem_ofPred_eq, heq]
    exact ((BesselPotentialSpace.inclusion hle).continuous.comp
      ((hop.clm_apply continuous_const))).continuousAt
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n)
    (F := V) (p := 2) s ENNReal.ofNat_ne_top
  have hall := hclosed.closure_subset_iff.2 hschwartz
  rw [hdense.closure_range] at hall
  exact hall (mem_univ u)

variable [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  (μ : Measure Y) [IsFiniteMeasure μ]

include hjets hbound in
/-- The integrand `y ↦ Op(a_y) u` is Bochner integrable in `H^{s - m}`. -/
theorem integrable_quantizeSobolev_apply (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    Integrable (fun y ↦ (a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s u) μ :=
  (continuous_quantizeSobolev_apply_of_continuous_jets a hjets hbound haK s u
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hjets hbound haK in
/-- On a Schwartz function `v`, the operator of the integral is the integral of the operators,
tested against a Schwartz function `φ`: both are `∫∫ φ(x) Op(a_y) v (x) dμ(y) dx`. -/
private theorem toDistr_quantizeSobolev_integral_toBesselPotentialSpaceCLM_apply
    (hI : (integral μ a hjets hbound).HasCompactSpatialSupport) (s : ℝ)
    (v : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    ((integral μ a hjets hbound).quantizeSobolev hI s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toDistr φ =
      ∫ y, ((a y).quantizeSobolev (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toDistr φ ∂μ := by
  simp only [toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    quantizeSchwartzValue_integral]
  have hc := continuous_coefficient_of_continuous_jets a hjets
  obtain ⟨C, hC0, hC⟩ := hbound K K.isCompact [] []
  have hCb (y : Y) (x ξ : CoordinateSpace n) :
      ‖(a y).coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    by_cases hx : x ∈ K
    · simpa using hC y x hx ξ
    · rw [haK y x hx ξ, norm_zero]
      exact mul_nonneg hC0 (rpow_weight_pos ξ m).le
  -- The quantized values `Op(a_y) v (x)` are strongly measurable in `(y, x)`, as parameter
  -- integrals of a continuous function on the σ-compact space `(Y × ℝⁿ) × ℝⁿ`.
  have hH : StronglyMeasurable (Function.uncurry fun (p : Y × CoordinateSpace n)
      (ζ : CoordinateSpace n) ↦ 𝐞 ⟪ζ, p.2⟫ • (a p.1).coefficient (p.2, (2 * π) • ζ) (𝓕 v ζ)) :=
    ((Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst.snd)).smul
      ((hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
        (continuous_snd.const_smul (2 * π))))).clm_apply ((𝓕 v).continuous.comp continuous_snd))
      ).stronglyMeasurable_of_sigmaCompactSpace
  have hq : StronglyMeasurable (fun p : Y × CoordinateSpace n ↦
      quantizeSchwartzValue (a p.1).coefficient v p.2) := by
    simpa only [quantizeSchwartzValue_def] using hH.integral_prod_right
  -- They are bounded, so the integrand `(y, x) ↦ φ(x) Op(a_y) v (x)` is integrable.
  have hint : Integrable (fun p : Y × CoordinateSpace n ↦
      φ p.2 • quantizeSchwartzValue (a p.1).coefficient v p.2) (μ.prod volume) := by
    refine ((integrable_const (C * ∫ ζ, (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 v ζ‖)).mul_prod
      φ.integrable.norm).mono' (φ.continuous.aestronglyMeasurable.comp_snd.smul
        hq.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_quantizeSchwartzValue_le (hCb p.1 p.2) v)
      (norm_nonneg _)
  calc _ = ∫ x, ∫ y, φ x • quantizeSchwartzValue (a y).coefficient v x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ (MeasureTheory.integral_smul (φ x) _).symm)
    _ = _ := (integral_integral_swap hint).symm

include hjets hbound haK in
/-- **The operator of an integral of symbols is the integral of the operators.** For a compact
family of symbols `a_y` of order `m` with jointly continuous jets, uniform estimates and a common
compact spatial support, `Op(∫ a_y dμ(y)) u = ∫ Op(a_y) u dμ(y)` for every `u ∈ H^s`, the right
side being a Bochner integral in `H^{s - m}`. -/
theorem quantizeSobolev_integral_apply
    (hI : (integral μ a hjets hbound).HasCompactSpatialSupport) (s : ℝ)
    (u : H^{s}(CoordinateSpace n, V)) :
    (integral μ a hjets hbound).quantizeSobolev hI s u =
      ∫ y, (a y).quantizeSobolev (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s u
        ∂μ := by
  obtain ⟨M, hM⟩ := exists_forall_norm_quantizeSobolev_le a haK (bddAbove_seminorm a hbound K) s
  -- The right side is continuous in `u`, by dominated convergence.
  have hR : Continuous fun u : H^{s}(CoordinateSpace n, V) ↦ ∫ y, (a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s u ∂μ := by
    refine continuous_iff_continuousAt.2 fun u₀ ↦ continuousAt_of_dominated
      (bound := fun _ ↦ M * (‖u₀‖ + 1)) (Eventually.of_forall fun u ↦
        (integrable_quantizeSobolev_apply a hjets hbound haK μ s u).aestronglyMeasurable) ?_
      (integrable_const _)
      (Eventually.of_forall fun y ↦ (ContinuousLinearMap.continuous _).continuousAt)
    filter_upwards [Metric.ball_mem_nhds u₀ one_pos] with u hu
    refine Eventually.of_forall fun y ↦ ((ContinuousLinearMap.le_opNorm _ u).trans ?_)
    have hu' : ‖u‖ ≤ ‖u₀‖ + 1 := by
      linarith [norm_sub_norm_le u u₀, (mem_ball_iff_norm.1 hu).le]
    exact mul_le_mul (hM y) hu' (norm_nonneg _) ((norm_nonneg _).trans (hM y))
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n)
    (F := V) (p := 2) s ENNReal.ofNat_ne_top
  refine congr_fun (hdense.equalizer ((integral μ a hjets hbound).quantizeSobolev hI s).continuous
    hR (funext fun v ↦ BesselPotentialSpace.ext ?_)) u
  ext φ
  have hL := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) W φ ∘L
    BesselPotentialSpace.toDistrCLM (CoordinateSpace n) W (s - m) 2).integral_comp_comm
      (integrable_quantizeSobolev_apply a hjets hbound haK μ s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 v))
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistrCLM_apply,
    PointwiseConvergenceCLM.evalCLM_apply] at hL
  simp only [Function.comp_apply]
  rw [toDistr_quantizeSobolev_integral_toBesselPotentialSpaceCLM_apply a hjets hbound haK μ hI s v
    φ]
  exact hL

include hjets hbound haK in
/-- **Operator-norm control.** If the operators `Op(a_y) : H^s → H^{s - m}` have norm at most `C`
for every `y`, the operator of `∫ a_y dμ(y)` has norm at most `μ(Y) C`. -/
theorem norm_quantizeSobolev_integral_le
    (hI : (integral μ a hjets hbound).HasCompactSpatialSupport) (s : ℝ) {C : ℝ}
    (hC : ∀ y, ‖(a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s‖ ≤ C) :
    ‖(integral μ a hjets hbound).quantizeSobolev hI s‖ ≤ μ.real univ * C := by
  have hC0 : 0 ≤ μ.real univ * C := by
    rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
    · simp [univ_eq_empty_iff.2 hY]
    · exact mul_nonneg measureReal_nonneg ((norm_nonneg _).trans (hC y))
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u ↦ ?_
  rw [quantizeSobolev_integral_apply a hjets hbound haK μ hI s u]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y ↦
    ((ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg u))))).trans_eq ?_
  ring

include hjets hbound in
/-- **The operators are Bochner integrable in a larger order.** For a compact family of symbols
`a_y` of order `m` with jointly continuous jets, uniform estimates and a common compact spatial
support, and `m < m'`, the operators `Op(a_y) : H^s → H^{s - m'}` are Bochner integrable in
operator norm: they depend continuously on `y`. -/
theorem integrable_quantizeSobolev_inclusion {m' : ℝ} (h : m < m') (s : ℝ) :
    Integrable (fun y ↦ (inclusion h.le (a y)).quantizeSobolev
      ((hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩).inclusion h.le) s) μ :=
  (continuous_quantizeSobolev (continuous_inclusion_of_continuous_jets a hjets hbound h)
    (K := K) (fun y x hx ξ ↦ by rw [coefficient_inclusion]; exact haK y x hx ξ)
    s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hjets hbound in
/-- **The operator of an integral of symbols is the integral of the operators, in operator
norm.** For a compact family of symbols `a_y` of order `m` with jointly continuous jets, uniform
estimates and a common compact spatial support, and `m < m'`, as bounded operators
`H^s → H^{s - m'}` the operator of the integral is the Bochner integral of the operators:

`Op(∫ a_y dμ(y)) = ∫ Op(a_y) dμ(y)`. -/
theorem quantizeSobolev_inclusion_integral {m' : ℝ} (h : m < m') (s : ℝ) :
    (inclusion h.le (integral μ a hjets hbound)).quantizeSobolev
        ((hasCompactSpatialSupport_integral μ a hjets hbound K.isCompact haK).inclusion h.le) s =
      ∫ y, (inclusion h.le (a y)).quantizeSobolev
        ((hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩).inclusion h.le) s ∂μ := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.integral_apply (integrable_quantizeSobolev_inclusion a hjets hbound haK μ
      h s) u, quantizeSobolev_inclusion h.le
      (hasCompactSpatialSupport_integral μ a hjets hbound K.isCompact haK),
    ContinuousLinearMap.comp_apply, quantizeSobolev_integral_apply a hjets hbound haK μ _ s u,
    ← ContinuousLinearMap.integral_comp_comm _
      (integrable_quantizeSobolev_apply a hjets hbound haK μ s u)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [quantizeSobolev_inclusion h.le (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩),
    ContinuousLinearMap.comp_apply]

end Sobolev

end TauCeti.Symbol
