/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.LevyProcesses.JumpMeasure
public import TauCeti.Probability.LevyProcesses.SmallTime
public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.Process.Windows
import TauCeti.Probability.LevyProcesses.JumpExponential
import TauCeti.Probability.LevyProcesses.LargeJumpSum
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.Process.JumpWindow
import TauCeti.Probability.RandomMeasure.PiSystem
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The jumps of a Lévy process form a Poisson random measure

Let `X` be a Lévy process with càdlàg paths whose law at time `1` has the Lévy–Khintchine triplet
`T`, with Lévy measure `ν`. The random measure `N = ∑ δ_{(s, ΔX_s)}` of its jumps is a Poisson
random measure on `ℝ≥0 × ℝ` of intensity `ds ⊗ ν`
(`TauCeti.IsLevyProcess.isPoissonRandomMeasure_levyJumpMeasure`).

The proof compares `N` with a Poisson random measure `M` of intensity `ds ⊗ ν`.

* Over one window `(a, b]`, the Laplace functionals of `N` and `M` agree on the functions of the
  jump size which vanish near `0`. For `N` this is the case `u = 0` of the joint exponential formula
  `TauCeti.IsLevyProcess.integral_cexp_add_finsum_mem_jump`.
* So for sets `B 1, …, B k` of jump sizes bounded away from `0`, the vectors of the counts of the
  points in `(0, t] × B i` have, as processes in `t`, increments with the same laws under `N` and
  `M`. Both processes have independent increments, so they have the same law.
* The rectangles `[0, t] × B`, with `B \ {0}` bounded away from `0`, are a π-system which determines
  the law of a random measure
  (`MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_isPiSystem`).

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 19.2.
* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet} {ω : Ω}

/-! ### The jumps in a window -/

private lemma exists_pos_of_eventually_nhds_zero {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝 0, p r) :
    ∃ ε > 0, ∀ r : ℝ, |r| < ε → p r := by
  simpa [Metric.eventually_nhds_iff, dist_eq_norm] using h

/-- On a càdlàg path, the integral over a window of a function of the jump size which vanishes near
`0` is the finite sum of its values at the jumps in the window. -/
private lemma setLIntegral_levyJumpMeasure_Ioc_prod (hc : IsCadlag fun t ↦ X t ω) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (a b : ℝ≥0) :
    ∫⁻ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω =
      ENNReal.ofReal (∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ)) := by
  obtain ⟨ε, hε, hhε⟩ := exists_pos_of_eventually_nhds_zero h0
  have hfin := hc.finite_Ioc_inter_support_jump hε hhε a b
  have hf : Measurable fun p : ℝ≥0 × ℝ ↦ (h p.2 : ℝ≥0∞) := by fun_prop
  rw [← lintegral_indicator (measurableSet_Ioc.prod .univ),
    lintegral_levyJumpMeasure hc (hf.indicator (measurableSet_Ioc.prod .univ))
      fun s ↦ indicator_apply_eq_zero.2 fun _ ↦ by simp [h0.self_of_nhds]]
  have hcoe : ∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ) =
      ((∑ᶠ s ∈ Ioc a b, h (X s ω - leftLim (X · ω) s) : ℝ≥0) : ℝ) :=
    (NNReal.toRealHom.toAddMonoidHom.map_finsum_mem' hfin).symm
  have hcoe' : ((∑ᶠ s ∈ Ioc a b, h (X s ω - leftLim (X · ω) s) : ℝ≥0) : ℝ≥0∞) =
      ∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ≥0∞) :=
    ENNReal.ofNNRealHom.toAddMonoidHom.map_finsum_mem' hfin
  rw [hcoe, ENNReal.ofReal_coe_nnreal, hcoe', finsum_mem_def,
    ← tsum_eq_finsum (L := .unconditional _)]
  · refine tsum_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioc a b <;> simp [indicator, hs]
  · refine hfin.subset fun s hs ↦ ?_
    rw [support_indicator] at hs
    exact ⟨hs.1, fun h ↦ hs.2 (ENNReal.coe_eq_zero.2 h)⟩

/-- On a càdlàg path, the number of jumps in a window with size in a set bounded away from `0` is
finite, and it is the sum of the indicator of the set over the jumps in the window. -/
private lemma levyJumpMeasure_Ioc_prod (hc : IsCadlag fun t ↦ X t ω) {B : Set ℝ}
    (hB : MeasurableSet B) (hB0 : ∀ᶠ r in 𝓝 0, r ∉ B) (a b : ℝ≥0) :
    levyJumpMeasure X ω (Ioc a b ×ˢ B) =
      ENNReal.ofReal (∑ᶠ s ∈ Ioc a b, B.indicator (1 : ℝ → ℝ) (X s ω - leftLim (X · ω) s)) := by
  have hm : Measurable (B.indicator (1 : ℝ → ℝ≥0)) := measurable_one.indicator hB
  have h := setLIntegral_levyJumpMeasure_Ioc_prod hc hm
    (hB0.mono fun r hr ↦ indicator_of_notMem hr _) a b
  have hi (r : ℝ) : ((B.indicator (1 : ℝ → ℝ≥0) r : ℝ≥0) : ℝ) = B.indicator (1 : ℝ → ℝ) r := by
    by_cases hr : r ∈ B <;> simp [hr]
  have hi' (p : ℝ≥0 × ℝ) : ((B.indicator (1 : ℝ → ℝ≥0) p.2 : ℝ≥0) : ℝ≥0∞) =
      (univ ×ˢ B).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) p := by
    by_cases hr : p.2 ∈ B <;> simp [indicator, hr]
  simp only [hi, hi'] at h
  rw [← h, lintegral_indicator_one (MeasurableSet.univ.prod hB),
    Measure.restrict_apply (MeasurableSet.univ.prod hB), prod_inter_prod, univ_inter, inter_univ]

private lemma levyJumpMeasure_Ioc_prod_lt_top (hc : IsCadlag fun t ↦ X t ω) {B : Set ℝ}
    (hB : MeasurableSet B) (hB0 : ∀ᶠ r in 𝓝 0, r ∉ B) (a b : ℝ≥0) :
    levyJumpMeasure X ω (Ioc a b ×ˢ B) < ∞ :=
  (levyJumpMeasure_Ioc_prod hc hB hB0 a b).trans_lt ENNReal.ofReal_lt_top

/-! ### The Laplace functional over a window -/

/-- The joint exponential formula at `u = 0`, for the exponential of a nonpositive real function. -/
private lemma IsLevyProcess.integral_exp_neg_finsum_mem_jump (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, Real.exp (-∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ)) ∂P =
      Real.exp (-((b - a : ℝ≥0) * ∫ x, (1 - Real.exp (-h x)) ∂T.levyMeasure)) := by
  obtain ⟨ε, hε, hhε⟩ := exists_pos_of_eventually_nhds_zero h0
  have key := hX.integral_cexp_add_finsum_mem_jump hT 0 (G := fun x ↦ ((-h x : ℝ) : ℂ))
    (by fun_prop) (fun x ↦ by simp) hε (fun x hx ↦ by simp [hhε x hx]) hab
  have hsum (ω : Ω) : ∑ᶠ s ∈ Ioc a b, ((-h (X s ω - leftLim (X · ω) s) : ℝ) : ℂ) =
      ((-∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ) : ℝ) : ℂ) := by
    exact ((Complex.ofRealHom.toAddMonoidHom.comp (negAddMonoidHom (α := ℝ))).map_finsum_mem'
      ((hc ω).finite_Ioc_inter_support_jump (g := fun x ↦ (h x : ℝ)) hε
        (fun x hx ↦ by simp [hhε x hx]) a b)).symm
  simp only [hsum, Complex.ofReal_zero, zero_mul, zero_add, Complex.exp_zero, one_mul,
    LevyTriplet.exponent_zero, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at key
  rw [key, ← mul_neg, ← integral_neg]
  simp only [neg_sub, NNReal.coe_sub hab]

/-- Over a window, the Laplace functional of the jump measure of a Lévy process is that of a Poisson
random measure, on the functions of the jump size which vanish near `0`. -/
private lemma IsLevyProcess.laplaceFunctional_levyJumpMeasure_Ioc_prod (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) {a b : ℝ≥0} (hab : a ≤ b) :
    P.laplaceFunctional (levyJumpMeasure X)
        ((Ioc a b ×ˢ univ).indicator fun p ↦ (h p.2 : ℝ≥0∞)) =
      (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg
        ((Ioc a b ×ˢ univ).indicator (fun p ↦ (h p.2 : ℝ≥0∞)) p) : ℝ≥0∞)
          ∂nnvolume.prod T.levyMeasure) : ℝ≥0∞) := by
  obtain ⟨ε, hε, hhε⟩ := exists_pos_of_eventually_nhds_zero h0
  have := hX.isProbabilityMeasure
  have hS : MeasurableSet (Ioc a b ×ˢ (univ : Set ℝ)) := measurableSet_Ioc.prod .univ
  have hg (ω : Ω) : 0 ≤ ∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ) :=
    finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  have hle (x : ℝ) : 0 ≤ 1 - Real.exp (-h x) := by simp
  have hint : Integrable (fun x ↦ 1 - Real.exp (-h x)) T.levyMeasure := by
    refine ((integrable_indicator_iff (measurableSet_le measurable_const (by fun_prop))).2
      (integrableOn_const (C := (1 : ℝ)) (T.measure_abs_ge_lt_top hε).ne)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : ε ≤ |x|
    · simpa [indicator, hx, abs_of_nonneg (hle x)] using (Real.exp_pos _).le
    · simp [indicator, hx, hhε x (not_le.1 hx)]
  -- The integral over the window with respect to the intensity
  have hΛ : ∫⁻ p, 1 - (ENNReal.expNeg ((Ioc a b ×ˢ univ).indicator
      (fun p ↦ (h p.2 : ℝ≥0∞)) p) : ℝ≥0∞) ∂nnvolume.prod T.levyMeasure =
      ENNReal.ofReal ((b - a : ℝ≥0) * ∫ x, (1 - Real.exp (-h x)) ∂T.levyMeasure) := by
    have hi (p : ℝ≥0 × ℝ) : 1 - (ENNReal.expNeg ((Ioc a b ×ˢ univ).indicator
        (fun p ↦ (h p.2 : ℝ≥0∞)) p) : ℝ≥0∞) =
        (Ioc a b).indicator 1 p.1 * ENNReal.ofReal (1 - Real.exp (-h p.2)) := by
      rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ← ENNReal.coe_expNeg_coe_eq_ofReal]
      by_cases hp : p.1 ∈ Ioc a b <;> simp [indicator, hp]
    simp only [hi]
    rw [lintegral_prod_mul (f := (Ioc a b).indicator 1)
      (g := fun x ↦ ENNReal.ofReal (1 - Real.exp (-h x)))
      (measurable_one.indicator measurableSet_Ioc).aemeasurable (by fun_prop),
      lintegral_indicator_one measurableSet_Ioc, nnvolume_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hle),
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [hΛ, ENNReal.coe_expNeg_ofReal (mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg hle)),
    ← hX.integral_exp_neg_finsum_mem_jump hc hT hh h0 hab, Measure.laplaceFunctional_def]
  simp only [lintegral_indicator hS, setLIntegral_levyJumpMeasure_Ioc_prod (hc _) hh h0,
    ENNReal.coe_expNeg_ofReal (hg _)]
  refine (ofReal_integral_eq_lintegral_ofReal (.of_bound (C := 1) ?_ (ae_of_all _ fun ω ↦ ?_))
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  · have hm : Measurable fun ω ↦ Real.exp
        (-(∫⁻ p in Ioc a b ×ˢ univ, (h p.2 : ℝ≥0∞) ∂levyJumpMeasure X ω).toReal) :=
      ((Measure.measurable_lintegral (by fun_prop)).comp ((Measure.measurable_restrict hS).comp
        (measurable_levyJumpMeasure hX.measurable hc))).ennreal_toReal.neg.exp
    simpa only [setLIntegral_levyJumpMeasure_Ioc_prod (hc _) hh h0, ENNReal.toReal_ofReal (hg _)]
      using hm.aestronglyMeasurable
  · simpa using hg ω

/-! ### The counts in finitely many sets of jump sizes -/

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} {M : Ω' → Measure (ℝ≥0 × ℝ)}
  {k : ℕ} {B : Fin k → Set ℝ}

private lemma LevyTriplet.measure_lt_top_of_eventually_notMem (T : LevyTriplet) {A : Set ℝ}
    (hA : ∀ᶠ r in 𝓝 0, r ∉ A) : T.levyMeasure A < ∞ := by
  obtain ⟨ε, hε, hεA⟩ := exists_pos_of_eventually_nhds_zero hA
  exact (measure_mono fun r hr ↦ not_lt.1 fun h ↦ hεA r h hr).trans_lt (T.measure_abs_ge_lt_top hε)

/-- The laws of the vector of the numbers of points in the sets `(a, b] × B i` agree. -/
private lemma IsLevyProcess.map_levyJumpMeasure_Ioc_prod (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hM : IsPoissonRandomMeasure Q M (nnvolume.prod T.levyMeasure)) (hB : ∀ i, MeasurableSet (B i))
    (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i) {a b : ℝ≥0} (hab : a ≤ b) :
    P.map (fun ω i ↦ levyJumpMeasure X ω (Ioc a b ×ˢ B i)) =
      Q.map fun ω i ↦ M ω (Ioc a b ×ˢ B i) := by
  have := hX.isProbabilityMeasure
  have := hM.isProbabilityMeasure
  have hS (i : Fin k) : MeasurableSet (Ioc a b ×ˢ B i) := measurableSet_Ioc.prod (hB i)
  have hv : Measurable fun (μ : Measure (ℝ≥0 × ℝ)) i ↦ μ (Ioc a b ×ˢ B i) :=
    Measurable.of_eval fun i ↦ Measure.measurable_coe (hS i)
  refine Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n ↦ ?_
  have hN := hv.comp (measurable_levyJumpMeasure hX.measurable hc)
  have hM' := hv.comp hM.measurable
  simp only [comp_def] at hN hM'
  rw [lintegral_map (by fun_prop) hN, lintegral_map (by fun_prop) hM',
    ← Measure.laplaceFunctional_sum_indicator_natCast _ _ hS,
    ← Measure.laplaceFunctional_sum_indicator_natCast _ _ hS]
  let h : ℝ → ℝ≥0 := fun r ↦ ∑ i, (B i).indicator (fun _ ↦ (n i : ℝ≥0)) r
  have hh : Measurable h :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.indicator (hB i)
  have h0 : ∀ᶠ r in 𝓝 0, h r = 0 := (eventually_all.2 hB0).mono fun r hr ↦
    Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hr i) _
  have heq : (fun p : ℝ≥0 × ℝ ↦ ∑ i, (Ioc a b ×ˢ B i).indicator (fun _ ↦ (n i : ℝ≥0∞)) p) =
      (Ioc a b ×ˢ univ).indicator fun p ↦ (h p.2 : ℝ≥0∞) := by
    funext p
    by_cases hp : p.1 ∈ Ioc a b
    · rw [indicator_of_mem (by simpa using hp), ENNReal.ofNNReal_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hr : p.2 ∈ B i <;> simp [indicator, mem_prod, hp, hr]
    · simp [indicator, hp]
  rw [heq, hX.laplaceFunctional_levyJumpMeasure_Ioc_prod hc hT hh h0 hab,
    hM.laplaceFunctional_eq_expNeg
      ((by fun_prop : Measurable _).indicator (measurableSet_Ioc.prod .univ))]

private lemma measureReal_Ioc_prod_sub {μ : Measure (ℝ≥0 × ℝ)} {A : Set ℝ} (hA : MeasurableSet A)
    {a b : ℝ≥0} (hab : a ≤ b) (hμ : μ (Ioc 0 b ×ˢ A) < ∞) :
    μ.real (Ioc 0 b ×ˢ A) - μ.real (Ioc 0 a ×ˢ A) = μ.real (Ioc a b ×ˢ A) := by
  simpa using setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod (g := fun _ ↦ (1 : ℝ)) hA hab
    (integrableOn_const hμ.ne)

/-- The number of jumps in `(0, t] × B` has independent increments, jointly for finitely many `B`
which are bounded away from `0`. -/
private lemma IsLevyProcess.hasIndepIncrements_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hB : ∀ i, MeasurableSet (B i))
    (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i) :
    HasIndepIncrements (fun t ω i ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ B i)) P := by
  -- The number of jumps in a window is a measurable function of the path in the window.
  have hΦ (i : Fin k) (a b : ℝ≥0) : ∃ Φ : (Icc a b → ℝ) → ℝ, Measurable Φ ∧
      (a ≤ b → ∀ ω, (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i) = Φ fun s ↦ X s ω - X a ω) := by
    by_cases hab : a ≤ b
    · obtain ⟨ε, hε, hεB⟩ := exists_pos_of_eventually_nhds_zero (hB0 i)
      obtain ⟨Φ, hΦ, h⟩ := exists_stronglyMeasurable_finsum_mem_jump_eq
        (G := (B i).indicator (1 : ℝ → ℝ)) (measurable_one.indicator (hB i)).stronglyMeasurable hε
        (fun y hy ↦ indicator_of_notMem (hεB y hy) _) hab
      refine ⟨Φ, hΦ.measurable, fun _ ω ↦ ?_⟩
      rw [measureReal_def, levyJumpMeasure_Ioc_prod (hc ω) (hB i) (hB0 i), ENNReal.toReal_ofReal]
      · exact h _ (hc ω)
      · exact finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
          indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · exact ⟨0, measurable_zero, fun h ↦ absurd h hab⟩
  choose Φ hΦm hΦ using hΦ
  refine hX.hasIndepIncrements.of_ae_sub_eq_window hX.measurable (fun a b z i ↦ Φ i a b z)
    (fun a b _ ↦ Measurable.of_eval fun i ↦ hΦm i a b) fun a b hab ↦ ae_of_all _ fun ω ↦ ?_
  funext i
  refine Eq.trans ?_ (hΦ i a b hab ω)
  exact measureReal_Ioc_prod_sub (hB i) hab
    (levyJumpMeasure_Ioc_prod_lt_top (hc ω) (hB i) (hB0 i) 0 b)

/-- The number of points in `(0, t] × B` of a Poisson random measure has independent increments,
jointly for finitely many `B` of finite intensity. -/
private lemma hasIndepIncrements_real_Ioc_prod {ν : Measure ℝ} [SFinite ν]
    (hM : IsPoissonRandomMeasure Q M (nnvolume.prod ν)) (hB : ∀ i, MeasurableSet (B i))
    (hν : ∀ i, ν (B i) < ∞) :
    HasIndepIncrements (fun t ω i ↦ (M ω).real (Ioc 0 t ×ˢ B i)) Q := by
  have hU : MeasurableSet (⋃ i, B i) := .iUnion hB
  have hνU : ν (⋃ i, B i) < ∞ :=
    (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦ hν i)
  have hf : Measurable fun (r : ℝ) i ↦ (B i).indicator (1 : ℝ → ℝ) r :=
    Measurable.of_eval fun i ↦ measurable_one.indicator (hB i)
  have h := hM.hasIndepIncrements_setIntegral_Ioc_prod hf hU hνU
  refine h.congr fun t ↦ ?_
  filter_upwards [hM.ae_forall_integrableOn_Ioc_prod hf.aestronglyMeasurable hU hνU] with ω hω
  funext i
  have hi (p : ℝ≥0 × ℝ) : (B i).indicator (1 : ℝ → ℝ) p.2 =
      (univ ×ˢ B i).indicator (1 : ℝ≥0 × ℝ → ℝ) p := by
    by_cases hp : p.2 ∈ B i <;> simp [indicator, hp]
  rw [eval_integral fun j ↦ (hω t).eval j]
  simp only [hi]
  rw [integral_indicator_one (MeasurableSet.univ.prod (hB i)),
    measureReal_restrict_apply (MeasurableSet.univ.prod (hB i)), prod_inter_prod, univ_inter,
    inter_eq_left.2 (subset_iUnion B i)]

/-- The numbers of points in the sets `(0, t] × B i`, as processes in `t`, have the same law. -/
private lemma IsLevyProcess.identDistrib_levyJumpMeasure_real (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hM : IsPoissonRandomMeasure Q M (nnvolume.prod T.levyMeasure)) (hB : ∀ i, MeasurableSet (B i))
    (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i) :
    IdentDistrib (fun ω t i ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ B i))
      (fun ω t i ↦ (M ω).real (Ioc 0 t ×ˢ B i)) P Q := by
  have hν (i : Fin k) := T.measure_lt_top_of_eventually_notMem (hB0 i)
  have hv (a b : ℝ≥0) : Measurable fun (μ : Measure (ℝ≥0 × ℝ)) i ↦ μ (Ioc a b ×ˢ B i) :=
    Measurable.of_eval fun i ↦ Measure.measurable_coe (measurableSet_Ioc.prod (hB i))
  have hr : Measurable fun (y : Fin k → ℝ≥0∞) i ↦ (y i).toReal := by fun_prop
  have hN := measurable_levyJumpMeasure hX.measurable hc
  refine (hX.hasIndepIncrements_levyJumpMeasure hc hB hB0).identDistrib
    (hasIndepIncrements_real_Ioc_prod hM hB hν) (fun t ↦ hr.comp ((hv 0 t).comp hN))
    (fun t ↦ hr.comp ((hv 0 t).comp hM.measurable)) (ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ ?_) fun a b hab ↦ ?_
  · funext i
    simp
  · funext i
    simp
  -- The increments are the numbers of points in the windows `(a, b]`.
  have hid : IdentDistrib (fun ω i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i))
      (fun ω i ↦ (M ω).real (Ioc a b ×ˢ B i)) P Q :=
    (IdentDistrib.mk ((hv a b).comp hN).aemeasurable ((hv a b).comp hM.measurable).aemeasurable
      (hX.map_levyJumpMeasure_Ioc_prod hc hT hM hB hB0 hab)).comp hr
  refine ((IdentDistrib.of_ae_eq ?_ (ae_of_all _ fun ω ↦ ?_)).trans hid).trans
    (IdentDistrib.of_ae_eq hid.aemeasurable_snd ?_)
  · exact ((hr.comp ((hv 0 b).comp hN)).sub (hr.comp ((hv 0 a).comp hN))).aemeasurable
  · funext i
    exact measureReal_Ioc_prod_sub (hB i) hab
      (levyJumpMeasure_Ioc_prod_lt_top (hc ω) (hB i) (hB0 i) 0 b)
  · filter_upwards [ae_all_iff.2 fun i ↦ hM.ae_lt_top (measurableSet_Ioc.prod (hB i))
      (A := Ioc 0 b ×ˢ B i) (by
        rw [Measure.nnvolume_prod_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hν i))] with ω hω
    funext i
    exact (measureReal_Ioc_prod_sub (hB i) hab (hω i)).symm

/-! ### The rectangles which determine the law -/

/-- The measurable sets of jump sizes which are bounded away from `0`, up to the point `0`. -/
private def markSets : Set (Set ℝ) := {A | MeasurableSet A ∧ ∀ᶠ r in 𝓝 0, r ∉ A \ {0}}

/-- An exhaustion of the jump sizes by sets in `markSets`. -/
private def markCover (n : ℕ) : Set ℝ := {0} ∪ {r | 1 / ((n : ℝ) + 1) ≤ |r|}

private lemma markCover_mem (n : ℕ) : markCover n ∈ markSets := by
  refine ⟨(measurableSet_singleton 0).union (measurableSet_le measurable_const (by fun_prop)), ?_⟩
  have h : Tendsto (fun r : ℝ ↦ |r|) (𝓝 0) (𝓝 0) := by simpa using continuous_abs.tendsto (0 : ℝ)
  filter_upwards [h.eventually_lt_const (Nat.one_div_pos_of_nat (n := n))] with r hr
  rintro ⟨rfl | hr', h0⟩
  · exact h0 rfl
  · exact absurd hr' (not_le.2 hr)

private lemma monotone_markCover : Monotone markCover := fun _ _ hmn ↦
  union_subset_union_right _ fun _ hr ↦ mem_ofPred.2 ((Nat.one_div_le_one_div hmn).trans hr)

private lemma iUnion_markCover : ⋃ n, markCover n = univ := by
  refine eq_univ_of_forall fun r ↦ mem_iUnion.2 ?_
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, .inl rfl⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hr)
    exact ⟨n, .inr hn.le⟩

private lemma isPiSystem_markSets : IsPiSystem markSets := fun _ hA _ hB _ ↦
  ⟨hA.1.inter hB.1, hA.2.mono fun _ hr h ↦ hr ⟨h.1.1, h.2⟩⟩

private lemma generateFrom_markSets :
    MeasurableSpace.generateFrom markSets = Real.measurableSpace := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun A hA ↦ hA.1) fun A hA ↦ ?_
  rw [← inter_univ A, ← iUnion_markCover, inter_iUnion]
  exact .iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
    ⟨hA.inter (markCover_mem n).1, (markCover_mem n).2.mono fun _ hr h ↦ hr ⟨h.1.2, h.2⟩⟩

/-- The rectangles `[0, t] × A` with `A ∈ markSets`. -/
private def windowSets : Set (Set (ℝ≥0 × ℝ)) := image2 (· ×ˢ ·) (range Iic) markSets

private lemma windowCover_mem (n : ℕ) : Iic (n : ℝ≥0) ×ˢ markCover n ∈ windowSets :=
  mem_image2_of_mem (mem_range_self _) (markCover_mem n)

private lemma iUnion_Iic_natCast : ⋃ n : ℕ, Iic (n : ℝ≥0) = univ :=
  eq_univ_of_forall fun t ↦ mem_iUnion.2 (exists_nat_ge t)

private lemma iUnion_windowCover : ⋃ n : ℕ, Iic (n : ℝ≥0) ×ˢ markCover n = univ := by
  rw [iUnion_prod_of_monotone (fun _ _ h ↦ Iic_subset_Iic.2 (Nat.cast_le.2 h)) monotone_markCover,
    iUnion_Iic_natCast, iUnion_markCover, univ_prod_univ]

private lemma generateFrom_windowSets :
    (inferInstance : MeasurableSpace (ℝ≥0 × ℝ)) = MeasurableSpace.generateFrom windowSets := by
  have h₁ : (inferInstance : MeasurableSpace ℝ≥0) = .generateFrom (range Iic) :=
    (BorelSpace.measurable_eq (X := ℝ≥0)).trans (borel_eq_generateFrom_Iic ℝ≥0)
  rw [windowSets, ← generateFrom_prod_eq ⟨fun n ↦ Iic (n : ℝ≥0), fun _ ↦ mem_range_self _,
    iUnion_Iic_natCast⟩ ⟨markCover, markCover_mem, iUnion_markCover⟩, generateFrom_markSets, ← h₁]

/-- For a measure without mass at time `0` or at jump size `0`, these may be left out. -/
private lemma measure_Iic_prod_eq {μ : Measure (ℝ≥0 × ℝ)}
    (hμ : μ ({0} ×ˢ univ ∪ univ ×ˢ {0}) = 0) (t : ℝ≥0) (A : Set ℝ) :
    μ (Iic t ×ˢ A) = μ (Ioc 0 t ×ˢ (A \ {0})) := by
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with p hp
  simp only [mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true, true_and, not_or] at hp
  simp [hp.1, hp.2, pos_iff_ne_zero]

private lemma levyJumpMeasure_zero_union_zero (hc : IsCadlag fun t ↦ X t ω) :
    levyJumpMeasure X ω ({0} ×ˢ univ ∪ univ ×ˢ {0}) = 0 := by
  rw [levyJumpMeasure_apply hc (((measurableSet_singleton 0).prod .univ).union
    (MeasurableSet.univ.prod (measurableSet_singleton 0))), ENat.toENNReal_eq_zero,
    encard_eq_zero]
  refine eq_empty_of_forall_notMem ?_
  rintro s ⟨hs, h | h⟩
  · obtain rfl : s = 0 := h.1
    exact hs (leftLim_eq_of_eq_bot _ (by simp))
  · exact hs (sub_eq_zero.1 h.2).symm

private lemma LevyTriplet.prod_zero_union_zero (T : LevyTriplet) :
    (nnvolume.prod T.levyMeasure) ({0} ×ˢ univ ∪ univ ×ˢ {0}) = 0 := by
  refine measure_union_null ?_ ?_
  · have h : nnvolume ({0} : Set ℝ≥0) = 0 := by simp
    rw [Measure.prod_prod, h, zero_mul]
  · rw [Measure.prod_prod, T.measure_zero, mul_zero]

/-- The jump measure of a Lévy process and a Poisson random measure of intensity `ds ⊗ ν` have the
same joint laws on finitely many of the rectangles in `windowSets`. -/
private lemma IsLevyProcess.map_levyJumpMeasure_windowSets (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hM : IsPoissonRandomMeasure Q M (nnvolume.prod T.levyMeasure))
    {A : Fin k → Set (ℝ≥0 × ℝ)} (hA : ∀ i, A i ∈ windowSets) :
    P.map (fun ω i ↦ levyJumpMeasure X ω (A i)) = Q.map fun ω i ↦ M ω (A i) := by
  choose S hS B hB hSB using hA
  choose t ht using hS
  obtain rfl : (fun i ↦ Iic (t i) ×ˢ B i) = A := funext fun i ↦ by rw [ht i]; exact hSB i
  have hB' (i : Fin k) : MeasurableSet (B i \ {0}) :=
    MeasurableSet.diff (hB i).1 (measurableSet_singleton 0)
  have hid := (hX.identDistrib_levyJumpMeasure_real hc hT hM hB' fun i ↦ (hB i).2).comp
    (u := fun (y : ℝ≥0 → Fin k → ℝ) i ↦ ENNReal.ofReal (y (t i) i)) (by fun_prop)
  have hN : (fun ω i ↦ levyJumpMeasure X ω (Iic (t i) ×ˢ B i)) = fun ω i ↦
      ENNReal.ofReal ((levyJumpMeasure X ω).real (Ioc 0 (t i) ×ˢ (B i \ {0}))) := by
    funext ω i
    rw [measure_Iic_prod_eq (levyJumpMeasure_zero_union_zero (hc ω)), ofReal_measureReal
      (levyJumpMeasure_Ioc_prod_lt_top (hc ω) (hB' i) (hB i).2 _ _).ne]
  have hM' : (fun ω i ↦ M ω (Iic (t i) ×ˢ B i)) =ᵐ[Q] fun ω i ↦
      ENNReal.ofReal ((M ω).real (Ioc 0 (t i) ×ˢ (B i \ {0}))) := by
    filter_upwards [hM.ae_eq_zero T.prod_zero_union_zero, ae_all_iff.2 fun i ↦
      hM.ae_lt_top (measurableSet_Ioc.prod (hB' i)) (A := Ioc 0 (t i) ×ˢ (B i \ {0})) (by
        rw [Measure.nnvolume_prod_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top
          (T.measure_lt_top_of_eventually_notMem (hB i).2))] with ω h0 hω
    funext i
    rw [measure_Iic_prod_eq h0, ofReal_measureReal (hω i).ne]
  rw [hN, Measure.map_congr hM']
  exact hid.map_eq

/-- **The jumps of a Lévy process form a Poisson random measure.** If the law of `X 1` has the
Lévy–Khintchine triplet `T` and all paths of `X` are càdlàg, then the random measure
`∑ δ_{(s, X s - X (s-))}` of the jumps of `X` is a Poisson random measure of intensity `ds ⊗ ν`,
with `ν` the Lévy measure of `T`. -/
theorem IsLevyProcess.isPoissonRandomMeasure_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) :
    IsPoissonRandomMeasure P (levyJumpMeasure X) (nnvolume.prod T.levyMeasure) := by
  have := hX.isProbabilityMeasure
  have hM := Measure.isPoissonRandomMeasure_poissonLaw (nnvolume.prod T.levyMeasure)
  have hN := measurable_levyJumpMeasure hX.measurable hc
  have hlaw := Measure.map_eq_of_forall_map_eval_eq_of_isPiSystem generateFrom_windowSets
    (isPiSystem_Iic.prod isPiSystem_markSets) windowCover_mem iUnion_windowCover hN.aemeasurable
    hM.measurable.aemeasurable (fun n ↦ ae_of_all _ fun ω ↦ ?_)
    fun k A hA ↦ hX.map_levyJumpMeasure_windowSets hc hT hM hA
  · exact hM.of_identDistrib hN ⟨hM.measurable.aemeasurable, hN.aemeasurable, hlaw.symm⟩
  · have hK := markCover_mem n
    rw [measure_Iic_prod_eq (levyJumpMeasure_zero_union_zero (hc ω))]
    exact (levyJumpMeasure_Ioc_prod_lt_top (hc ω)
      (MeasurableSet.diff hK.1 (measurableSet_singleton 0)) hK.2 _ _).ne

end TauCeti
