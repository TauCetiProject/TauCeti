/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.LevyProcesses.Jump.Measure
public import TauCeti.Probability.LevyProcesses.SmallTime
public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.Process.Windows
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Jump.Exponential
import TauCeti.Probability.LevyProcesses.Jump.PiSystem
import TauCeti.Probability.LevyProcesses.LargeJumpSum
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The jumps of a Lévy process form a Poisson random measure

Let `X` be a Lévy process with càdlàg paths whose law at time `1` has the Lévy–Khintchine triplet
`T`, with Lévy measure `ν`. The random measure `N = ∑ δ_{(s, ΔX_s)}` of its jumps is a Poisson
random measure on `ℝ≥0 × ℝ` of intensity `ds ⊗ ν`
(`TauCeti.IsLevyProcess.isPoissonRandomMeasure_levyJumpMeasure`). If the paths are only almost
surely càdlàg, `N` is almost surely equal to such a random measure
(`TauCeti.IsLevyProcess.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure`). In particular, `ν` is
finite if `X` almost surely has finitely many jumps up to some time `t > 0`
(`TauCeti.IsLevyProcess.levyMeasure_univ_lt_top_of_ae_levyJumpMeasure_lt_top`).

So `ν` charges exactly the sets of jump sizes which the jumps hit: if the paths of a Lévy process
are almost surely càdlàg and `B` is a measurable set with `0 ∉ B`, then almost surely no jump lies
in `B` if and only if `ν B = 0` (`TauCeti.IsLevyProcess.ae_forall_sub_leftLim_notMem_iff`). More
precisely, the probability that no jump up to time `t` lies in `B` is `exp (-t ν B)`
(`TauCeti.IsLevyProcess.measure_forall_sub_leftLim_notMem_eq_expNeg`).

The proof of the Poisson property compares `N` with a Poisson random measure `M` of intensity
`ds ⊗ ν`.

* Over one window `(a, b]`, the Laplace functionals of `N` and `M` agree on the functions of the
  jump size which vanish near `0`. For `N` this is the case `u = 0` of the joint exponential formula
  `TauCeti.IsLevyProcess.integral_cexp_add_finsum_mem_jump`.
* So for sets `B 1, …, B k` of jump sizes bounded away from `0`, the vectors of the counts of the
  points in `(0, t] × B i` have, as processes in `t`, increments with the same laws under `N` and
  `M`. Both processes have independent increments, so they have the same law.
* These counts determine the law of the jump measure
  (`TauCeti.map_levyJumpMeasure_eq_of_forall_identDistrib_measureReal`).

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
  {T : LevyTriplet}

/-! ### The Laplace functional over a window -/

/-- The joint exponential formula at `u = 0`, for the exponential of a nonpositive real function. -/
private lemma IsLevyProcess.integral_exp_neg_finsum_mem_jump (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, Real.exp (-∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ)) ∂P =
      Real.exp (-((b - a : ℝ≥0) * ∫ x, (1 - Real.exp (-h x)) ∂T.levyMeasure)) := by
  obtain ⟨ε, hε, hhε⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1 h0
  have key := hX.integral_cexp_add_finsum_mem_jump hT 0 (G := fun x ↦ ((-h x : ℝ) : ℂ))
    (by fun_prop) (fun x ↦ by simp) hε (fun x hx ↦ by simp [hhε hx]) hab
  have hsum (ω : Ω) : ∑ᶠ s ∈ Ioc a b, ((-h (X s ω - leftLim (X · ω) s) : ℝ) : ℂ) =
      ((-∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ) : ℝ) : ℂ) := by
    exact ((Complex.ofRealHom.toAddMonoidHom.comp (negAddMonoidHom (α := ℝ))).map_finsum_mem'
      ((hc ω).finite_Ioc_inter_support_jump (g := fun x ↦ (h x : ℝ)) hε
        (fun x hx ↦ by simp [hhε hx]) a b)).symm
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
  have := hX.isProbabilityMeasure
  have hS : MeasurableSet (Ioc a b ×ˢ (univ : Set ℝ)) := measurableSet_Ioc.prod .univ
  have hg (ω : Ω) : 0 ≤ ∑ᶠ s ∈ Ioc a b, (h (X s ω - leftLim (X · ω) s) : ℝ) :=
    finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  have hle (x : ℝ) : 0 ≤ 1 - Real.exp (-h x) := by simp
  have hint : Integrable (fun x ↦ 1 - Real.exp (-h x)) T.levyMeasure :=
    T.integrable_of_norm_le (C := 1) (by fun_prop)
      (ae_of_all _ fun x ↦ by simpa [abs_of_nonneg (hle x)] using (Real.exp_pos _).le)
      (h0.mono fun x hx ↦ by simp [hx])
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

/-- The number of jumps in `(0, t] × B` has independent increments, jointly for finitely many `B`
which are bounded away from `0`. -/
private lemma IsLevyProcess.hasIndepIncrements_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hB : ∀ i, MeasurableSet (B i))
    (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i) :
    HasIndepIncrements (fun t ω i ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ B i)) P := by
  -- The number of jumps in a window is a measurable function of the path in the window.
  refine hX.hasIndepIncrements.of_exists_measurable_window_ae_eq hX.measurable fun a b hab ↦ ?_
  choose Φ hΦm hΦ using fun i ↦
    exists_measurable_measureReal_levyJumpMeasure_eq (Ω := Ω) (hB i) (hB0 i) hab
  refine ⟨_, (Measurable.of_eval hΦm).comp (comap_measurable _),
    ae_of_all _ fun ω ↦ funext fun i ↦ ?_⟩
  exact (measureReal_Ioc_prod_sub_measureReal_Ioc_prod (hB i) hab
    (levyJumpMeasure_Ioc_prod_lt_top X ω (hB i) (hB0 i) 0 b)).trans (hΦ i X ω (hc ω))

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
    (hM.hasIndepIncrements_real_Ioc_prod hB hν) (fun t ↦ hr.comp ((hv 0 t).comp hN))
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
  refine hid.congr (ae_of_all _ fun ω ↦ ?_) ?_
  · funext i
    exact (measureReal_Ioc_prod_sub_measureReal_Ioc_prod (hB i) hab
      (levyJumpMeasure_Ioc_prod_lt_top X ω (hB i) (hB0 i) 0 b)).symm
  · filter_upwards [ae_all_iff.2 fun i ↦ hM.ae_lt_top (measurableSet_Ioc.prod (hB i))
      (A := Ioc 0 b ×ˢ B i) (by
        rw [Measure.nnvolume_prod_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hν i))] with ω hω
    funext i
    exact (measureReal_Ioc_prod_sub_measureReal_Ioc_prod (hB i) hab (hω i)).symm

/-! ### The jump measure is a Poisson random measure -/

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
  have hlaw := map_levyJumpMeasure_eq_of_forall_identDistrib_measureReal hN.aemeasurable
    hM.measurable.aemeasurable (hM.ae_eq_zero (by simp [Measure.prod_prod]))
    (hM.ae_eq_zero (by simp [Measure.prod_prod, T.measure_zero]))
    (fun B hB hB0 t ↦ hM.ae_lt_top (measurableSet_Ioc.prod hB) (by
      rw [Measure.nnvolume_prod_Ioc]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (T.measure_lt_top_of_eventually_notMem hB0)))
    fun _ _ hB hB0 ↦ hX.identDistrib_levyJumpMeasure_real hc hT hM hB hB0
  exact hM.of_identDistrib hN ⟨hM.measurable.aemeasurable, hN.aemeasurable, hlaw.symm⟩

/-- The jump measure of any Lévy process, whose paths need only be càdlàg almost surely, is almost
surely equal to a Poisson random measure of intensity `ds ⊗ ν`. -/
theorem IsLevyProcess.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    ∃ N, IsPoissonRandomMeasure P N (nnvolume.prod T.levyMeasure) ∧ levyJumpMeasure X =ᵐ[P] N := by
  obtain ⟨Y, -, hY, hXY⟩ := hX.exists_cadlag_ae_forall_eq
  refine ⟨_, hY.isPoissonRandomMeasure_levyJumpMeasure (fun ω ↦ (Y ω).isCadlag)
    (Measure.map_congr (hXY.mono fun ω hω ↦ hω 1) ▸ hT), ?_⟩
  filter_upwards [hXY] with ω hω
  simp only [levyJumpMeasure_def, hω]

/-- **Finitely many jumps.** If almost surely a Lévy process has finitely many jumps up to some time
`t > 0`, its Lévy measure is finite. -/
theorem IsLevyProcess.levyMeasure_univ_lt_top_of_ae_levyJumpMeasure_lt_top (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {t : ℝ≥0} (ht : 0 < t)
    (h : ∀ᵐ ω ∂P, levyJumpMeasure X ω (Iic t ×ˢ univ) < ∞) : T.levyMeasure univ < ∞ := by
  have := hX.isProbabilityMeasure
  obtain ⟨N, hN, hXN⟩ := hX.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure hT
  by_contra! hinf
  have htop := hN.ae_eq_top (A := Iic t ×ˢ univ) (measurableSet_Iic.prod .univ)
    (by simp [Measure.prod_prod, top_le_iff.1 hinf, ht.ne'])
  obtain ⟨ω, hω, hXω, htopω⟩ := (h.and (hXN.and htop)).exists
  exact hω.ne (hXω ▸ htopω)

/-- **The probability of no jump in a set.** Let `X` be a Lévy process and `T` the Lévy–Khintchine
triplet of the law of `X 1`, with Lévy measure `ν`. For a measurable set `B` with `0 ∉ B`, no jump
`X s - X (s-)`, `s ≤ t`, lies in `B` with probability `exp (-t ν B)`. If `ν B = ∞`, this is `0` for
`t > 0` and `1` for `t = 0`. -/
theorem IsLevyProcess.measure_forall_sub_leftLim_notMem_eq_expNeg (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {B : Set ℝ} (hB : MeasurableSet B) (h0 : 0 ∉ B)
    (t : ℝ≥0) :
    P {ω | ∀ s ≤ t, X s ω - leftLim (X · ω) s ∉ B} = ENNReal.expNeg (t * T.levyMeasure B) := by
  obtain ⟨N, hN, hXN⟩ := hX.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure hT
  have hS : MeasurableSet (Iic t ×ˢ B) := measurableSet_Iic.prod hB
  calc P {ω | ∀ s ≤ t, X s ω - leftLim (X · ω) s ∉ B}
      = P {ω | N ω (Iic t ×ˢ B) = 0} := by
        refine measure_congr (eventuallyEqSet_iff.2 ?_)
        filter_upwards [hX.ae_isCadlag, hXN] with ω hc hω
        simp [← hω, hc.levyJumpMeasure_apply_eq_zero_iff hS (by simp [h0])]
    _ = ENNReal.expNeg (t * T.levyMeasure B) := by
        rw [hN.measure_apply_eq_zero_eq_expNeg hS, Measure.prod_prod, nnvolume_Iic]

/-- **The Lévy measure charges exactly the sets which the jumps hit.** Let `X` be a Lévy process and
`T` the Lévy–Khintchine triplet of the law of `X 1`, with Lévy measure `ν`. For a measurable set `B`
with `0 ∉ B`, almost surely no jump `X t - X (t-)`, `t ≥ 0`, lies in `B` if and only if
`ν B = 0`. -/
theorem IsLevyProcess.ae_forall_sub_leftLim_notMem_iff (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {B : Set ℝ} (hB : MeasurableSet B) (h0 : 0 ∉ B) :
    (∀ᵐ ω ∂P, ∀ t, X t ω - leftLim (X · ω) t ∉ B) ↔ T.levyMeasure B = 0 := by
  -- `X` is indistinguishable from a Lévy process `Y` all of whose paths are càdlàg.
  obtain ⟨Y, -, hY, hYX⟩ := hX.exists_isLevyProcess_modification
  have hc (ω : Ω) : IsCadlag fun t ↦ Y ω t := (Y ω).isCadlag
  have hXY : ∀ᵐ ω ∂P, ∀ t, X t ω = Y ω t := indist_of_ae_isRightContinuous
    (hX.ae_isCadlag.mono fun _ h ↦ h.isRightContinuous)
    (ae_of_all _ fun ω ↦ (hc ω).isRightContinuous) fun t ↦ (hYX t).symm
  have hN := hY.isPoissonRandomMeasure_levyJumpMeasure hc (Measure.map_congr (hYX 1) ▸ hT)
  -- No jump of `Y` lies in `B` if and only if the jump measure of `Y` vanishes on `[0, ∞) × B`.
  calc (∀ᵐ ω ∂P, ∀ t, X t ω - leftLim (X · ω) t ∉ B)
      ↔ ∀ᵐ ω ∂P, levyJumpMeasure (fun t ω ↦ Y ω t) ω (univ ×ˢ B) = 0 :=
        eventually_congr <| hXY.mono fun ω hω ↦ by
          rw [(hc ω).levyJumpMeasure_apply_eq_zero_iff (X := fun t ω ↦ Y ω t) (.prod .univ hB)
            (by simp [h0])]
          simp [hω]
    _ ↔ T.levyMeasure B = 0 := by
        rw [hN.ae_eq_zero_iff (MeasurableSet.univ.prod hB).nullMeasurableSet,
          Measure.prod_prod, nnvolume_univ]
        simp

end TauCeti
