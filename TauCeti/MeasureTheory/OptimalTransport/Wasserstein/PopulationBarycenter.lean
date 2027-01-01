/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.FrechetMean.Selection
import TauCeti.MeasureTheory.Measure.FrechetMean.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Population Wasserstein barycenters: tails, compactness and existence

Let `X` be a metric space and `1 ≤ p < ∞`. A `p`-Fréchet barycenter of a law `P` on the
Wasserstein space `P_p(X)` is a minimizer of `ν ↦ ∫ W_p(ν, μ) ^ p dP(μ)`. This file shows that
barycenters of laws converging in `W_p` form a relatively compact family in `P_p(X)` when `X` is
proper, and deduces the existence theorem of Le Gouic and Loubes. The space `P_p(X)` is not
proper, so relative compactness does not come for free.

The reason is a tail estimate, valid on every Polish metric space. Let `ν` be a barycenter of `P`,
fix a point `z` and a radius `R`, and let `ν'` be the image of `ν` under the map collapsing the far
region `{y | 4 R ≤ d(z, y)}` onto `z`. For a point `y` of the far region and any point `x`,
`d(z, y) ^ p + 2 ^ p d(z, x) ^ p ≤ 2 ^ p d(y, x) ^ p` when `d(z, x) < R`, and in general the
right side only needs the extra term `2 * 2 ^ p d(z, x) ^ p`. Integrating against a coupling of
`ν` and `μ` bounds `W_p(ν', μ) ^ p` by `W_p(ν, μ) ^ p`, minus `2 ^ (-p)` times the far part of the
`p`-th moment of `ν`, plus twice the part of the `p`-th moment of `μ` beyond distance `R`.
Integrating in `μ` against `P` and using that `ν` minimizes the Fréchet functional, the far part of
the `p`-th moment of `ν` is at most `2 * 2 ^ p` times the average over `P` of the tails of the laws
`μ`. When `P n → P`, these averages are the tails of the mixtures `∫ μ dP n(μ)`, which converge in
`P_p(X)` by `TauCeti.wassersteinEDist_comp_le_mul`, so the moment tails of the barycenters are
uniformly small: on a proper space this is relative compactness in `P_p(X)`, and every limit
point is a barycenter of the limit law by the stability theorem
`TauCeti.isFrechetBarycenter_of_mapClusterPt`.

Existence follows by approximating a law `P` of finite `p`-th moment in `W_p` by finitely
supported laws, which have barycenters by
`TauCeti.WassersteinSpace.exists_isFrechetBarycenter_sum_smul_dirac`.

## Main statements

* `TauCeti.WassersteinSpace.setLIntegral_edist_rpow_le_of_isFrechetBarycenter` — the tails of the
  `p`-th moment of a barycenter of a law `P` are dominated by the average over `P` of the tails of
  the laws it charges.
* `TauCeti.WassersteinSpace.isCompact_closure_range_of_isFrechetBarycenter` — barycenters of laws
  converging in `W_p` form a relatively compact sequence in `P_p(X)`.
* `TauCeti.WassersteinSpace.exists_isFrechetBarycenter_tendsto_comp` — some subsequence of such
  barycenters converges to a barycenter of the limit law.
* `TauCeti.WassersteinSpace.exists_isFrechetBarycenter` — every law of finite `p`-th moment on
  `P_p(X)` has a `p`-Fréchet barycenter.

## References

* T. Le Gouic and J.-M. Loubes, *Existence and consistency of Wasserstein barycenters*,
  Probab. Theory Relat. Fields 168 (2017), 901--917: Theorem 2 (existence of population
  barycenters) and Theorem 3 (relative compactness and consistency of barycenters).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞}

omit [MeasurableSpace X] [BorelSpace X] in
/-- For a point `y` at distance at least `4 R` from `z`, moving `y` onto `z` saves enough cost
against any point `x`: `d(z, y) ^ q + 2 ^ q d(z, x) ^ q ≤ 2 ^ q d(y, x) ^ q`, up to the term
`2 * 2 ^ q d(z, x) ^ q` when `x` itself lies at distance at least `R` from `z`. -/
private theorem edist_rpow_add_le {q : ℝ} (hq : 1 ≤ q) {z y : X} {R : ℝ≥0}
    (hy : 4 * R ≤ nnDist z y) (x : X) :
    edist z y ^ q + 2 ^ q * edist z x ^ q ≤
      2 ^ q * edist y x ^ q + 2 * 2 ^ q * {u | R ≤ nnDist z u}.indicator (edist z · ^ q) x := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  by_cases hx : R ≤ nnDist z x
  · -- Far `x`: the triangle inequality and the convexity bound on `(a + b) ^ q`.
    rw [indicator_of_mem (show x ∈ {u | R ≤ nnDist z u} from hx)]
    have htri : edist z y ^ q ≤ 2 ^ q * (edist z x ^ q + edist y x ^ q) := by
      calc edist z y ^ q ≤ (edist z x + edist y x) ^ q := by
            gcongr
            rw [edist_comm y x]
            exact edist_triangle z x y
        _ ≤ 2 ^ (q - 1) * (edist z x ^ q + edist y x ^ q) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
        _ ≤ 2 ^ q * (edist z x ^ q + edist y x ^ q) := by
            gcongr
            · exact one_le_two
            · linarith
    calc edist z y ^ q + 2 ^ q * edist z x ^ q
        ≤ 2 ^ q * (edist z x ^ q + edist y x ^ q) + 2 ^ q * edist z x ^ q := by gcongr
      _ = 2 ^ q * edist y x ^ q + 2 * 2 ^ q * edist z x ^ q := by ring
  · -- Near `x`: `d(z, y) + 2 d(z, x) ≤ 2 d(y, x)`, and `t ↦ t ^ q` is superadditive.
    rw [indicator_of_notMem (show x ∉ {u | R ≤ nnDist z u} from hx), mul_zero, add_zero]
    have h4 : 4 * nnDist z x ≤ nnDist z y := by
      have := (not_le.1 hx).le
      calc 4 * nnDist z x ≤ 4 * R := by gcongr
        _ ≤ nnDist z y := hy
    have key : nnDist z y + 2 * nnDist z x ≤ 2 * nnDist y x := by
      rw [← NNReal.coe_le_coe] at h4 ⊢
      push_cast [coe_nnDist] at h4 ⊢
      linarith [dist_triangle z x y, dist_comm x y]
    calc edist z y ^ q + 2 ^ q * edist z x ^ q = edist z y ^ q + (2 * edist z x) ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
      _ ≤ (edist z y + 2 * edist z x) ^ q := ENNReal.add_rpow_le_rpow_add _ _ hq
      _ ≤ (2 * edist y x) ^ q := by
          gcongr
          simp only [eDist_nnDist]
          exact_mod_cast key
      _ = 2 ^ q * edist y x ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq0

/-- **Collapsing the far part of a law.** Let `T` send the points at distance at least `4 R` from
`z` to `z` and fix the others. Then for every law `μ`, the far part of the `p`-th moment of `ν`
about `z`, plus `2 ^ p W_p(T_# ν, μ) ^ p`, is at most `2 ^ p W_p(ν, μ) ^ p` plus `2 * 2 ^ p` times
the part of the `p`-th moment of `μ` about `z` coming from distance at least `R`. -/
private theorem setLIntegral_add_wassersteinEDist_map_rpow_le [SecondCountableTopology X]
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (ν μ : Measure X) (z : X) (R : ℝ≥0) :
    ∫⁻ y in {y | 4 * R ≤ nnDist z y}, edist z y ^ p.toReal ∂ν +
        2 ^ p.toReal * wassersteinEDist p
          (ν.map ({y | 4 * R ≤ nnDist z y}.piecewise (fun _ ↦ z) id)) μ ^ p.toReal ≤
      2 ^ p.toReal * wassersteinEDist p ν μ ^ p.toReal +
        2 * 2 ^ p.toReal * ∫⁻ x in {x | R ≤ nnDist z x}, edist z x ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  set q := p.toReal
  set A := {y : X | 4 * R ≤ nnDist z y}
  set B := {x : X | R ≤ nnDist z x}
  set T := A.piecewise (fun _ ↦ z) id
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_const.nnDist continuous_id).measurable
  have hB : MeasurableSet B :=
    measurableSet_le measurable_const (continuous_const.nnDist continuous_id).measurable
  have hT : Measurable T := Measurable.piecewise hA measurable_const measurable_id
  have hf : Measurable fun y ↦ edist z y ^ q := measurable_edist_right.pow_const _
  have hd : Measurable fun w : X × X ↦ edist w.1 w.2 ^ q := measurable_edist.pow_const _
  have hfA : Measurable fun w : X × X ↦ A.indicator (edist z · ^ q) w.1 :=
    (hf.indicator hA).comp measurable_fst
  have hfB : Measurable fun w : X × X ↦ B.indicator (edist z · ^ q) w.2 :=
    (hf.indicator hB).comp measurable_snd
  have h2 : (2 : ℝ≥0∞) ^ q ≠ 0 := by positivity
  have h2' : (2 : ℝ≥0∞) ^ q ≠ ∞ := by finiteness
  -- Compare with each coupling `π` of `ν` and `μ`; `T × id` pushes it to a coupling of `T_# ν`
  -- and `μ`.
  rw [wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top ν μ, transportCost_def]
  simp only [ENNReal.mul_iInf_of_ne h2 h2', ENNReal.iInf_add]
  refine le_iInf₂ fun π hπ ↦ ?_
  have hπT : IsCoupling (π.map (Prod.map T id)) (ν.map T) μ := by
    simpa using hπ.map hT measurable_id
  calc ∫⁻ y in A, edist z y ^ q ∂ν + 2 ^ q * wassersteinEDist p (ν.map T) μ ^ q
      ≤ ∫⁻ w, A.indicator (edist z · ^ q) w.1 ∂π + 2 ^ q * ∫⁻ w, edist (T w.1) w.2 ^ q ∂π := by
        rw [← lintegral_indicator hA, hπ.lintegral_comp_fst (hf.indicator hA).aemeasurable]
        gcongr
        refine (wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp_top hπT).trans_eq ?_
        rw [lintegral_map hd (hT.prodMap measurable_id)]
        simp
    _ = ∫⁻ w, (A.indicator (edist z · ^ q) w.1 + 2 ^ q * edist (T w.1) w.2 ^ q) ∂π := by
        rw [lintegral_add_left hfA, lintegral_const_mul' _ _ h2']
    _ ≤ ∫⁻ w, (2 ^ q * edist w.1 w.2 ^ q + 2 * 2 ^ q * B.indicator (edist z · ^ q) w.2) ∂π := by
        refine lintegral_mono fun w ↦ ?_
        by_cases hw : w.1 ∈ A
        · rw [indicator_of_mem hw, show T w.1 = z from piecewise_eq_of_mem _ _ _ hw]
          exact edist_rpow_add_le hq hw w.2
        · rw [indicator_of_notMem hw, show T w.1 = w.1 from piecewise_eq_of_notMem _ _ _ hw,
            zero_add]
          exact le_self_add
    _ = 2 ^ q * ∫⁻ w, edist w.1 w.2 ^ q ∂π +
          2 * 2 ^ q * ∫⁻ x in B, edist z x ^ q ∂μ := by
        rw [lintegral_add_left (hd.const_mul _), lintegral_const_mul _ hd,
          lintegral_const_mul _ hfB,
          hπ.lintegral_comp_snd (hf.indicator hB).aemeasurable, lintegral_indicator hB]

/-- Collapsing a measurable set onto a point `x` keeps the `p`-th moment of a finite measure
finite: no point moves away from `x`. -/
private theorem hasFiniteMoment_map_piecewise (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {ν : Measure X}
    [IsFiniteMeasure ν] (hν : HasFiniteMoment p ν) (x : X) {A : Set X} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) :
    HasFiniteMoment p (ν.map (A.piecewise (fun _ ↦ x) id)) := by
  have hT : Measurable (A.piecewise (fun _ ↦ x) id) :=
    Measurable.piecewise hA measurable_const measurable_id
  rw [hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top x,
    lintegral_map (measurable_edist_right.pow_const _) hT]
  refine ne_top_of_le_ne_top ((hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top x
    ν).1 hν) (lintegral_mono fun y ↦ ?_)
  by_cases hy : y ∈ A
  · rw [piecewise_eq_of_mem _ _ _ hy, edist_self]
    exact ENNReal.rpow_le_rpow zero_le ENNReal.toReal_nonneg
  · rw [piecewise_eq_of_notMem _ _ _ hy, id]

namespace WassersteinSpace

section Polish

variable [PolishSpace X]

/-- **Barycenters have dominated moment tails.** On a Polish metric space and for `1 ≤ p < ∞`,
let `ν` be a `p`-Fréchet barycenter in `P_p(X)` of a probability law `P` on `P_p(X)`. Then for
every point `x` and radius `R`, the part of the `p`-th moment of `ν` about `x` coming from
distance at least `4 R` is at most `2 * 2 ^ p` times the average over `P` of the parts of the
`p`-th moments of the laws `μ` coming from distance at least `R`. -/
theorem setLIntegral_edist_rpow_le_of_isFrechetBarycenter [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {P : Measure (WassersteinSpace p X)} [IsProbabilityMeasure P] {ν : WassersteinSpace p X}
    (hν : IsFrechetBarycenter p P ν) (x : X) (R : ℝ≥0) :
    ∫⁻ y in {y | 4 * R ≤ nnDist x y}, edist x y ^ p.toReal
        ∂((ν : ProbabilityMeasure X) : Measure X) ≤
      2 * 2 ^ p.toReal * ∫⁻ μ, ∫⁻ y in {y | R ≤ nnDist x y}, edist x y ^ p.toReal
        ∂((μ : ProbabilityMeasure X) : Measure X) ∂P := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have : Fact (p ≠ ∞) := ⟨hp_top⟩
  set q := p.toReal
  set A := {y : X | 4 * R ≤ nnDist x y}
  set T := A.piecewise (fun _ ↦ x) id
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_const.nnDist continuous_id).measurable
  set ν₀ : Measure X := ((ν : ProbabilityMeasure X) : Measure X)
  -- The competitor `ν'` collapses the far part of `ν` onto `x`.
  set ν' : WassersteinSpace p X := mk ⟨ν₀.map T, inferInstance⟩
    (hasFiniteMoment_map_piecewise hp0 hp_top ν.hasFiniteMoment x hA)
  have hν' : ((ν' : ProbabilityMeasure X) : Measure X) = ν₀.map T :=
    congrArg ProbabilityMeasure.toMeasure (coe_mk _ _)
  obtain ⟨hfin, hmin⟩ := (isFrechetBarycenter_iff_frechetPower_ne_top_and_forall_le hp0 hp_top).1 hν
  set tail : WassersteinSpace p X → ℝ≥0∞ := fun μ ↦ ∫⁻ y in {y | R ≤ nnDist x y},
    edist x y ^ q ∂((μ : ProbabilityMeasure X) : Measure X)
  -- Integrate the comparison of `ν'` with `ν` against each law `μ` over `P`.
  have hint : ∫⁻ y in A, edist x y ^ q ∂ν₀ + 2 ^ q * frechetPower p P ν' ≤
      2 ^ q * frechetPower p P ν + 2 * 2 ^ q * ∫⁻ μ, tail μ ∂P := by
    have hm : Measurable fun μ : WassersteinSpace p X ↦ 2 ^ q * edist ν μ ^ q :=
      (measurable_edist_right.pow_const _).const_mul _
    calc ∫⁻ y in A, edist x y ^ q ∂ν₀ + 2 ^ q * frechetPower p P ν'
        = ∫⁻ μ, (∫⁻ y in A, edist x y ^ q ∂ν₀ + 2 ^ q * edist ν' μ ^ q) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ (by finiteness), frechetPower_def]
      _ ≤ ∫⁻ μ, (2 ^ q * edist ν μ ^ q + 2 * 2 ^ q * tail μ) ∂P := by
          refine lintegral_mono fun μ ↦ ?_
          rw [edist_def, edist_def, hν']
          exact setLIntegral_add_wassersteinEDist_map_rpow_le hp hp_top _ _ x R
      _ = 2 ^ q * frechetPower p P ν + 2 * 2 ^ q * ∫⁻ μ, tail μ ∂P := by
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by finiteness),
            lintegral_const_mul' _ _ (by finiteness), frechetPower_def]
  -- Since `ν` minimizes the Fréchet functional, the finite term `2 ^ q F(ν)` cancels.
  have hfin' : 2 ^ q * frechetPower p P ν ≠ ∞ := ENNReal.mul_ne_top (by finiteness) hfin
  refine ENNReal.le_of_add_le_add_right hfin' ?_
  calc ∫⁻ y in A, edist x y ^ q ∂ν₀ + 2 ^ q * frechetPower p P ν
      ≤ ∫⁻ y in A, edist x y ^ q ∂ν₀ + 2 ^ q * frechetPower p P ν' := by
        gcongr
        exact hmin ν'
    _ ≤ 2 ^ q * frechetPower p P ν + 2 * 2 ^ q * ∫⁻ μ, tail μ ∂P := hint
    _ = 2 * 2 ^ q * ∫⁻ μ, tail μ ∂P + 2 ^ q * frechetPower p P ν := add_comm _ _

end Polish

section Proper

variable [ProperSpace X]

/-- If laws `P n` on `P_p(X)` of finite `p`-th moment converge in `W_p` to a probability law,
then the `p`-th moment tails of the laws they charge are uniformly small on average: the averaged
tail is that of the mixture `∫ μ dP n(μ)` on `X`, and these mixtures converge in `P_p(X)`, since
mixing is `1`-Lipschitz for `W_p`. -/
private theorem exists_lintegral_setLIntegral_edist_rpow_le [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {P : ℕ → Measure (WassersteinSpace p X)} [∀ n, IsProbabilityMeasure (P n)]
    (hPmom : ∀ n, HasFiniteMoment p (P n)) {Q : Measure (WassersteinSpace p X)}
    [IsProbabilityMeasure Q] (hPQ : Tendsto (fun n ↦ wassersteinEDist p (P n) Q) atTop (𝓝 0))
    (x : X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ n, ∫⁻ μ, ∫⁻ y in {y | R ≤ nnDist x y}, edist x y ^ p.toReal
      ∂((μ : ProbabilityMeasure X) : Measure X) ∂P n ≤ ε := by
  have hp : 1 ≤ p := Fact.out
  have : Fact (p ≠ ∞) := ⟨hp_top⟩
  obtain ⟨μ₀⟩ : Nonempty (WassersteinSpace p X) := nonempty_of_isProbabilityMeasure (P 0)
  -- The mixture kernel sends a law on `P_p(X)` to its mean law on `X`; it is `1`-Lipschitz.
  set κ : Kernel (WassersteinSpace p X) X := (Probability.samplingKernel X).comap
    (fun μ ↦ (μ : ProbabilityMeasure X)) measurable_toProbabilityMeasure
  have hκ (μ : WassersteinSpace p X) : κ μ = ((μ : ProbabilityMeasure X) : Measure X) := by
    simp [κ]
  have hκL (μ ν : WassersteinSpace p X) :
      wassersteinEDist p (κ μ) (κ ν) ≤ ((1 : ℝ≥0) : ℝ≥0∞) * edist μ ν := by
    rw [hκ, hκ, ENNReal.coe_one, one_mul, edist_def]
  have hmom (R : Measure (WassersteinSpace p X)) [IsProbabilityMeasure R]
      (hR : HasFiniteMoment p R) : HasFiniteMoment p (κ ∘ₘ R) :=
    hR.comp_kernel hp (x₀ := μ₀) (.of_forall fun μ ↦ hκL μ₀ μ)
      (by rw [hκ]; exact μ₀.hasFiniteMoment)
  have hQmom : HasFiniteMoment p Q := by
    obtain ⟨n, hn⟩ := (hPQ.eventually (gt_mem_nhds zero_lt_one)).exists
    exact (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hPmom n)).2 hn.ne_top
  -- The mixtures of the laws `P n` converge in `P_p(X)` to the mixture of `Q`.
  set m : ℕ → WassersteinSpace p X := fun n ↦ mk ⟨κ ∘ₘ P n, inferInstance⟩ (hmom _ (hPmom n))
  set m₀ : WassersteinSpace p X := mk ⟨κ ∘ₘ Q, inferInstance⟩ (hmom _ hQmom)
  have hmcoe (n : ℕ) : ((m n : ProbabilityMeasure X) : Measure X) = κ ∘ₘ P n :=
    congrArg ProbabilityMeasure.toMeasure (coe_mk _ _)
  have hm₀coe : ((m₀ : ProbabilityMeasure X) : Measure X) = κ ∘ₘ Q :=
    congrArg ProbabilityMeasure.toMeasure (coe_mk _ _)
  have hm : Tendsto m atTop (𝓝 m₀) := by
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hPQ (fun _ ↦ bot_le) fun n ↦ ?_)
    rw [edist_def, hmcoe, hm₀coe]
    simpa using wassersteinEDist_comp_le_mul hp hp_top (hmom _ (hPmom n)) (hmom _ hQmom) hκL
  -- They form a compact set, so their moment tails are uniformly small.
  have hK := hm.isCompact_insert_range
  obtain ⟨R, hR⟩ := exists_setLIntegral_edist_rpow_le_of_isCompact_closure
    (hK.isClosed.closure_eq.symm ▸ hK) x hε
  refine ⟨R, fun n ↦ ?_⟩
  have hA : MeasurableSet {y : X | R ≤ nnDist x y} :=
    measurableSet_le measurable_const (continuous_const.nnDist continuous_id).measurable
  have hf : Measurable ({y : X | R ≤ nnDist x y}.indicator fun y ↦ edist x y ^ p.toReal) :=
    (measurable_edist_right.pow_const _).indicator hA
  have hn := hR (m n) (mem_insert_of_mem _ (mem_range_self n))
  rw [hmcoe, ← lintegral_indicator hA, Measure.lintegral_bind κ.aemeasurable hf.aemeasurable]
    at hn
  simpa only [hκ, lintegral_indicator hA] using hn

/-- **Barycenters of converging laws are relatively compact** (Le Gouic–Loubes). On a proper
metric space and for `1 ≤ p < ∞`, let probability laws `P n` on `P_p(X)` converge in `W_p` to a
law `Q`, and let `b n` be a `p`-Fréchet barycenter of `P n`. Then the sequence `b` is
relatively compact in `P_p(X)`. -/
theorem isCompact_closure_range_of_isFrechetBarycenter [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {P : ℕ → Measure (WassersteinSpace p X)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure (WassersteinSpace p X)}
    (hPQ : Tendsto (fun n ↦ wassersteinEDist p (P n) Q) atTop (𝓝 0))
    {b : ℕ → WassersteinSpace p X} (hb : ∀ n, IsFrechetBarycenter p (P n) (b n)) :
    IsCompact (closure (range b)) := by
  -- The limit law is at finite distance from probability laws, so it is a probability law.
  have : IsProbabilityMeasure Q := by
    obtain ⟨n, hn⟩ := (hPQ.eventually (gt_mem_nhds zero_lt_one)).exists
    exact isProbabilityMeasure_right_of_wassersteinEDist_ne_top hn.ne_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have : Fact (p ≠ ∞) := ⟨hp_top⟩
  obtain ⟨x⟩ : Nonempty X :=
    nonempty_of_isProbabilityMeasure ((b 0 : ProbabilityMeasure X) : Measure X)
  -- A law with a barycenter has finite `p`-th moment about it.
  have hPmom (n : ℕ) : HasFiniteMoment p (P n) := by
    rw [hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top (b n), ← frechetPower_def]
    exact ((isFrechetBarycenter_iff_frechetPower_ne_top_and_forall_le hp0 hp_top).1 (hb n)).1
  -- The moment tails of the barycenters are dominated by the averaged tails of the laws charged
  -- by the `P n`, which are uniformly small.
  refine (isCompact_closure_iff_exists_setLIntegral_edist_rpow_le hp_top x).2 fun ε hε ↦ ?_
  set C : ℝ≥0∞ := 2 * 2 ^ p.toReal
  have hC0 : C ≠ 0 := by positivity
  have hCtop : C ≠ ∞ := by finiteness
  obtain ⟨R, hR⟩ := exists_lintegral_setLIntegral_edist_rpow_le hp_top hPmom hPQ x
    (ENNReal.div_pos hε.ne' hCtop)
  refine ⟨4 * R, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc ∫⁻ y in {y | 4 * R ≤ nnDist x y}, edist x y ^ p.toReal
        ∂((b n : ProbabilityMeasure X) : Measure X)
      ≤ C * ∫⁻ μ, ∫⁻ y in {y | R ≤ nnDist x y}, edist x y ^ p.toReal
          ∂((μ : ProbabilityMeasure X) : Measure X) ∂P n :=
        setLIntegral_edist_rpow_le_of_isFrechetBarycenter hp_top (hb n) x R
    _ ≤ C * (ε / C) := by gcongr; exact hR n
    _ = ε := ENNReal.mul_div_cancel hC0 hCtop

/-- **Barycenters of converging laws converge along a subsequence** (Le Gouic–Loubes). On a proper
metric space and for `1 ≤ p < ∞`, let probability laws `P n` on `P_p(X)` converge in `W_p` to a
law `Q`, and let `b n` be a `p`-Fréchet barycenter of `P n`. Then some subsequence of
`b` converges in `P_p(X)` to a `p`-Fréchet barycenter of `Q`. -/
theorem exists_isFrechetBarycenter_tendsto_comp [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {P : ℕ → Measure (WassersteinSpace p X)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure (WassersteinSpace p X)}
    (hPQ : Tendsto (fun n ↦ wassersteinEDist p (P n) Q) atTop (𝓝 0))
    {b : ℕ → WassersteinSpace p X} (hb : ∀ n, IsFrechetBarycenter p (P n) (b n)) :
    ∃ c, IsFrechetBarycenter p Q c ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (b ∘ φ) atTop (𝓝 c) := by
  -- The limit law is at finite distance from probability laws, so it is a probability law.
  have : IsProbabilityMeasure Q := by
    obtain ⟨n, hn⟩ := (hPQ.eventually (gt_mem_nhds zero_lt_one)).exists
    exact isProbabilityMeasure_right_of_wassersteinEDist_ne_top hn.ne_top
  have : Fact (p ≠ ∞) := ⟨hp_top⟩
  obtain ⟨c, -, φ, hφ, hlim⟩ := (isCompact_closure_range_of_isFrechetBarycenter hp_top hPQ
    hb).tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  exact ⟨c, isFrechetBarycenter_of_mapClusterPt Fact.out hPQ (.of_forall hb)
    (hlim.mapClusterPt.of_comp hφ.tendsto_atTop), φ, hφ, hlim⟩

/-- **Existence of population Wasserstein barycenters** (Le Gouic–Loubes). On a proper metric
space and for `1 ≤ p < ∞`, every probability law `P` on the Wasserstein space `P_p(X)` with finite
`p`-th moment has a `p`-Fréchet barycenter in `P_p(X)`: a minimizer over `P_p(X)` of
`ν ↦ ∫ W_p(ν, μ) ^ p dP(μ)` at which this value is finite. -/
theorem exists_isFrechetBarycenter [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (P : Measure (WassersteinSpace p X)) [IsProbabilityMeasure P] (hP : HasFiniteMoment p P) :
    ∃ ν : WassersteinSpace p X, IsFrechetBarycenter p P ν := by
  have : Fact (p ≠ ∞) := ⟨hp_top⟩
  -- `P` is a limit in `W_p` of finitely supported laws.
  obtain ⟨Ps, hPs, hlim⟩ := mem_closure_iff_seq_limit.1
    (dense_setOfPred_ae_mem_finset (X := WassersteinSpace p X) hp_top (mk ⟨P, ‹_›⟩ hP))
  set P' : ℕ → Measure (WassersteinSpace p X) :=
    fun n ↦ ((Ps n : ProbabilityMeasure (WassersteinSpace p X)) : Measure (WassersteinSpace p X))
  have hfin (n : ℕ) : ∃ s : Finset (WassersteinSpace p X), ∀ᵐ μ ∂P' n, μ ∈ s := by
    obtain ⟨s, hs⟩ := hPs n
    exact ⟨s, ae_iff.2 hs⟩
  have hPQ : Tendsto (fun n ↦ wassersteinEDist p (P' n) P) atTop (𝓝 0) := by
    have hPcoe : ((mk ⟨P, ‹_›⟩ hP : ProbabilityMeasure (WassersteinSpace p X)) :
        Measure (WassersteinSpace p X)) = P := congrArg ProbabilityMeasure.toMeasure (coe_mk _ _)
    have h := tendsto_iff_edist_tendsto_0.1 hlim
    simp only [edist_def, hPcoe] at h
    exact h
  -- Each approximating law has a barycenter, and these cluster at a barycenter of `P`.
  have hb (n : ℕ) : ∃ ν : WassersteinSpace p X, IsFrechetBarycenter p (P' n) ν := by
    obtain ⟨s, hs⟩ := hfin n
    obtain ⟨w, hw, hPn⟩ := exists_eq_sum_smul_dirac_of_ae_mem_finset hs
    rw [hPn]
    exact exists_isFrechetBarycenter_sum_smul_dirac hp_top hw _
  choose b hb using hb
  obtain ⟨c, hc, -⟩ := exists_isFrechetBarycenter_tendsto_comp hp_top hPQ hb
  exact ⟨c, hc⟩

end Proper

end WassersteinSpace

end TauCeti
