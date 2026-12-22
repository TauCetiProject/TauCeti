/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Poisson.Microscopic
import TauCeti.Basic.NNReal.MonotoneAdditive
import TauCeti.Probability.Process.SimpleCountingPath

/-!
# Counting processes with unit jumps are Poisson

Let `Y : ℝ≥0 → Ω → ℕ` have independent and stationary increments, and let almost every path be
nondecreasing and right-continuous, with jumps from the left of size at most one. Then there is a
rate `r ≥ 0` such that every increment `Y t - Y s`, `s ≤ t`, has the Poisson law of mean
`r (t - s)`. No moment assumption and no value at time `0` is assumed: stationarity forces
`Y 0 = 0` almost surely.

The hypotheses are the qualitative ones that the counts of the jumps of a Lévy process in a set
bounded away from `0` satisfy; the conclusion identifies those counts as Poisson. Both the size
bound on the jumps and right-continuity are needed: twice a Poisson process, or its left-continuous
version, satisfies all the other hypotheses.

The proof verifies the microscopic conditions of
`ProbabilityTheory.HasIndepIncrements.hasLaw_sub_poissonMeasure_of_small_time`.

* The probability `P(Y h = 0)` is multiplicative in `h` and positive (by right-continuity at `0`),
  and it is nonincreasing; so `-log P(Y h = 0)` is monotone and additive, and
  `P(Y h = 0) = exp (-r h)`.
* Split `[0, 1]` into `⌊1 / h⌋` cells of length `h`. The probability that no cell increment is at
  least two is `(1 - P(Y h ≥ 2)) ^ ⌊1 / h⌋`, by independence and stationarity. On almost every
  path, no two jumps up to time `1` are closer than some `δ > 0`
  (`TauCeti.Probability.IsSimpleCountingPath.exists_pos_forall_le_add_one`), so this probability
  tends to one as `h → 0`, which forces `P(Y h ≥ 2) = o(h)`.

## Main results

* `ProbabilityTheory.HasIndepIncrements.exists_hasLaw_sub_poissonMeasure_of_jump_le_one`: a
  counting process with independent stationary increments and unit jumps is Poisson.

## References

* René L. Schilling, *An Introduction to Lévy and Feller Processes*, in *From Lévy-Type
  Processes to Parabolic SPDEs*, Birkhäuser, 2016, Theorem 8.1 (the statement, for Lévy
  processes, proved there through the strong Markov property).
* Vincent Tassion, *Applied Stochastic Processes*, ETH Zürich, Spring 2025, §9.5, microscopic
  characterization of the Poisson process.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ≥0 → Ω → ℕ}

/-- Stationarity at `s = t = 0` forces the value at time `0` to vanish almost surely. -/
private lemma ae_eval_zero_eq_zero
    (hstat : ∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P) :
    ∀ᵐ ω ∂P, Y 0 ω = 0 := by
  have h := (hstat 0 0).measure_mem_eq (s := {0}ᶜ) (MeasurableSet.of_discrete)
  simp only [add_zero, Nat.sub_self, preimage, mem_compl_iff, mem_singleton_iff, not_true_eq_false,
    ofPred_false, measure_empty] at h
  rw [ae_iff]
  exact h.symm

/-- The probability of no occurrence by time `s + t` is the product of those by times `s`
and `t`. -/
private lemma measureReal_eq_zero_add
    (hY : HasIndepIncrements Y P)
    (hstat : ∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P)
    (hmono : ∀ᵐ ω ∂P, Monotone (Y · ω)) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (s t : ℝ≥0) :
    P.real {ω | Y (s + t) ω = 0} = P.real {ω | Y s ω = 0} * P.real {ω | Y t ω = 0} := by
  have hind : IndepFun (Y s) (fun ω ↦ Y (s + t) ω - Y s ω) P := by
    refine (hY.indepFun_sub_sub (r := 0) zero_le le_self_add).congr ?_ .rfl
    filter_upwards [h0] with ω hω using by simp [hω]
  have hmul := hind.measure_inter_preimage_eq_mul {0} {0} (measurableSet_singleton _)
    (measurableSet_singleton _)
  have hst := (hstat s t).measure_mem_eq (measurableSet_singleton (0 : ℕ))
  have hae : {ω | Y (s + t) ω = 0} =ᵐ[P]
      (Y s ⁻¹' {0} ∩ (fun ω ↦ Y (s + t) ω - Y s ω) ⁻¹' {0}) := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hmono] with ω hω
    have : Y s ω ≤ Y (s + t) ω := hω le_self_add
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    omega
  rw [measureReal_congr hae, measureReal_def, hmul, hst, ENNReal.toReal_mul]
  simp only [measureReal_def, preimage, mem_singleton_iff]

/-- The probability of no occurrence by time `t` is positive. A null value at `t` would make
`P(Y (t / (n + 1)) = 0)` vanish for every `n`, while right-continuity at `0` gives
`Y (t / (n + 1)) = 0` for some `n` on almost every path. -/
private lemma measureReal_eq_zero_pos
    (hY : HasIndepIncrements Y P)
    (hstat : ∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P)
    (hmono : ∀ᵐ ω ∂P, Monotone (Y · ω)) (hrc : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
    (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (t : ℝ≥0) :
    0 < P.real {ω | Y t ω = 0} := by
  have := hY.isProbabilityMeasure
  have hpow (s : ℝ≥0) (n : ℕ) :
      P.real {ω | Y (n * s) ω = 0} = P.real {ω | Y s ω = 0} ^ n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, pow_zero, ← probReal_univ (μ := P)]
      exact measureReal_congr (by filter_upwards [h0] with ω hω using by simp [hω])
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, measureReal_eq_zero_add hY hstat hmono h0, ih, pow_succ]
  refine measureReal_nonneg.lt_of_ne fun hzero ↦ ?_
  have hnull (n : ℕ) : P {ω | Y (t / (n + 1)) ω = 0} = 0 := by
    have h := hpow (t / (n + 1)) (n + 1)
    rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity), ← hzero, eq_comm,
      pow_eq_zero_iff n.succ_ne_zero] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ n : ℕ, {ω | Y (t / (n + 1)) ω = 0} := by
    filter_upwards [h0, hrc] with ω h0ω hrcω
    rcases eq_zero_or_pos t with rfl | ht
    · exact mem_iUnion.2 ⟨0, by simpa using h0ω⟩
    have hseq : Tendsto (fun n : ℕ ↦ t / (n + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, Eventually.of_forall fun n ↦ mem_Ioi.2 (div_pos ht (by positivity))⟩
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (hseq.eventually (hrcω.eventually_eq 0)).exists
    exact mem_iUnion.2 ⟨n, hn.trans h0ω⟩
  have hfalse : ∀ᵐ _ ∂P, False := by
    filter_upwards [hcover, measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hnull)]
      with ω h₁ h₂ using h₂ h₁
  exact hfalse.exists.elim fun _ h ↦ h

/-- The probability of no occurrence by time `t` is `exp (-(r t))`, with
`r = -log P(Y 1 = 0)`. -/
private lemma measureReal_eq_zero_eq_exp
    (hY : HasIndepIncrements Y P)
    (hstat : ∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P)
    (hmono : ∀ᵐ ω ∂P, Monotone (Y · ω)) (hrc : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
    (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (t : ℝ≥0) :
    P.real {ω | Y t ω = 0} = Real.exp (-(-Real.log (P.real {ω | Y 1 ω = 0}) * t)) := by
  have := hY.isProbabilityMeasure
  have hpos := measureReal_eq_zero_pos hY hstat hmono hrc h0
  have hadd := measureReal_eq_zero_add hY hstat hmono h0
  have hg : Monotone fun t : ℝ≥0 ↦ -Real.log (P.real {ω | Y t ω = 0}) := by
    intro s t hst
    refine neg_le_neg (Real.log_le_log (hpos t) ?_)
    rw [← add_tsub_cancel_of_le hst, hadd]
    exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
  have hlin := hg.apply_eq_mul_of_map_add (fun s t ↦ by
    rw [hadd, Real.log_mul (hpos s).ne' (hpos t).ne', neg_add]) t
  rw [mul_comm, ← hlin, neg_neg, Real.exp_log (hpos t)]

/-- On a simple counting path, once the mesh `h` is small, no cell `[k h, (k + 1) h]` inside
`[0, 1]` holds an increment of two or more. -/
private lemma eventually_forall_cell_lt_two {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) :
    ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∀ k ∈ Finset.range ⌊(h : ℝ)⁻¹⌋₊,
      f ((k + 1 : ℕ) * h) - f (k * h) < 2 := by
  obtain ⟨δ, hδ, hfδ⟩ := hf.exists_pos_forall_le_add_one 1
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hpos, hlt⟩ k hk
  have hpos' : (0 : ℝ) < h := hpos
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ (h : ℝ)⁻¹ :=
    (Nat.cast_le.2 (Finset.mem_range.1 hk)).trans (Nat.floor_le (by positivity))
  have hcell : ((k + 1 : ℕ) : ℝ≥0) * h = k * h + h := by push_cast; ring
  have hle : ((k + 1 : ℕ) : ℝ≥0) * h ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one]
    calc ((k + 1 : ℕ) : ℝ) * h ≤ (h : ℝ)⁻¹ * h := by gcongr
      _ = 1 := inv_mul_cancel₀ hpos'.ne'
  rw [hcell] at hle ⊢
  have := hfδ le_self_add hle (add_lt_add_right hlt _)
  omega

variable [IsProbabilityMeasure P]

/-- Over `m` consecutive cells of length `h`, the probability that no cell increment is at
least two is `(1 - P(Y h ≥ 2)) ^ m`. -/
private lemma measureReal_cells_lt_two
    (hY : HasIndepIncrements Y P)
    (hstat : ∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P) (h : ℝ≥0) (m : ℕ) :
    P.real (⋂ k ∈ Finset.range m, {ω | Y ((k + 1 : ℕ) * h) ω - Y (k * h) ω < 2}) =
      (1 - P.real {ω | 2 ≤ Y h ω}) ^ m := by
  have hind := hY.nat (t := fun k : ℕ ↦ (k : ℝ≥0) * h)
    fun _ _ hab ↦ mul_le_mul_left (Nat.mono_cast hab) h
  have hprod := hind.measure_inter_preimage_eq_mul (Finset.range m) (sets := fun _ ↦ Iio 2)
    fun _ _ ↦ measurableSet_Iio
  have hcell (k : ℕ) : P {ω | Y ((k + 1 : ℕ) * h) ω - Y (k * h) ω < 2} =
      P {ω | Y h ω < 2} := by
    have hk := (hstat (k * h) h).measure_mem_eq (measurableSet_Iio (a := 2))
    rwa [show (k : ℝ≥0) * h + h = ((k + 1 : ℕ) : ℝ≥0) * h by push_cast; ring] at hk
  have hcompl : P.real {ω | Y h ω < 2} = 1 - P.real {ω | 2 ≤ Y h ω} := by
    rw [← probReal_compl_eq_one_sub₀ (s := {ω | 2 ≤ Y h ω})
      ((hstat 0 h).aemeasurable_snd.nullMeasurable measurableSet_Ici)]
    congr 1
    ext ω
    simp
  simp only [preimage, mem_Iio] at hprod
  rw [measureReal_def, hprod, ENNReal.toReal_prod,
    Finset.prod_congr rfl fun k _ ↦ by rw [hcell k], Finset.prod_const, Finset.card_range,
    ← measureReal_def, hcompl]

/-- On almost every path the cell event of `measureReal_cells_lt_two` with `m = ⌊1 / h⌋`
eventually holds as `h → 0`, so its probability tends to one. -/
private lemma tendsto_measureReal_cells_lt_two
    (hmeas : ∀ t, AEMeasurable (Y t) P)
    (hpath : ∀ᵐ ω ∂P, IsSimpleCountingPath (Y · ω)) :
    Tendsto (fun h : ℝ≥0 ↦ P.real (⋂ k ∈ Finset.range ⌊(h : ℝ)⁻¹⌋₊,
      {ω | Y ((k + 1 : ℕ) * h) ω - Y (k * h) ω < 2})) (𝓝[>] 0) (𝓝 1) := by
  set A := fun h : ℝ≥0 ↦ ⋂ k ∈ Finset.range ⌊(h : ℝ)⁻¹⌋₊,
    {ω | Y ((k + 1 : ℕ) * h) ω - Y (k * h) ω < 2}
  have hA (h : ℝ≥0) : NullMeasurableSet (A h) P :=
    Finset.nullMeasurableSet_biInter _ fun _ _ ↦
      ((hmeas _).sub (hmeas _)).nullMeasurable measurableSet_Iio
  have hlim := tendsto_lintegral_filter_of_dominated_convergence' (μ := P)
    (l := 𝓝[>] (0 : ℝ≥0)) (F := fun h ↦ (A h).indicator 1) (f := 1) 1
    (Eventually.of_forall fun h ↦ aemeasurable_const.indicator₀ (hA h))
    (Eventually.of_forall fun h ↦ ae_of_all _ fun ω ↦ indicator_le_self _ _ ω) (by simp)
    (by
      filter_upwards [hpath] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_forall_cell_lt_two hω] with h hh
      exact (indicator_of_mem (mem_iInter₂.2 hh) _).symm)
  simp only [lintegral_indicator_one₀ (hA _), Pi.one_apply, lintegral_const, measure_univ,
    one_mul] at hlim
  simpa only [Function.comp_def, ENNReal.toReal_one, measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim

/-- At least two occurrences by time `h` have probability `o(h)`. -/
private lemma tendsto_measureReal_two_le_div
    (hY : HasIndepIncrements Y P)
    (hstat : ∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P)
    (hpath : ∀ᵐ ω ∂P, IsSimpleCountingPath (Y · ω)) :
    Tendsto (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ Y h ω} / h) (𝓝[>] 0) (𝓝 0) := by
  set q := fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ Y h ω}
  have hA := tendsto_measureReal_cells_lt_two (fun t ↦ (hstat 0 t).aemeasurable_snd) hpath
  simp only [measureReal_cells_lt_two hY hstat] at hA
  -- `(1 - q) ^ m ≤ exp (-(m q))`, so `m q ≤ -log (1 - q) ^ m → 0` for `m = ⌊1 / h⌋`.
  have hmq : Tendsto (fun h : ℝ≥0 ↦ (⌊(h : ℝ)⁻¹⌋₊ : ℝ) * q h) (𝓝[>] 0) (𝓝 0) := by
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hA).neg
    rw [Real.log_one, neg_zero] at hlog
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
      (Eventually.of_forall fun h ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) ?_
    filter_upwards [hA.eventually (lt_mem_nhds zero_lt_one)] with h hpos
    rw [Function.comp_apply, le_neg, Real.log_le_iff_le_exp hpos, ← mul_neg,
      Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (sub_nonneg.2 measureReal_le_one) (Real.one_sub_le_exp_neg _) _
  -- For `0 < h < 1`, `1 / h < m + 1 ≤ 2 m`, so `q / h ≤ 2 m q`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hmq.const_mul 2)
    (Eventually.of_forall fun h ↦ div_nonneg measureReal_nonneg h.coe_nonneg) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨hpos, hlt⟩
  have hpos' : (0 : ℝ) < h := hpos
  have hlt' : (h : ℝ) < 1 := hlt
  have hm : (1 : ℝ) ≤ ⌊(h : ℝ)⁻¹⌋₊ := by
    exact_mod_cast Nat.le_floor (by simpa using (one_le_inv₀ hpos').2 hlt'.le)
  have hm' : (h : ℝ)⁻¹ < ⌊(h : ℝ)⁻¹⌋₊ + 1 := Nat.lt_floor_add_one _
  have hq : 0 ≤ q h := measureReal_nonneg
  rw [div_eq_mul_inv]
  nlinarith

/-- With `P(Y h = 0) = exp (-(r h))` and `P(Y h ≥ 2) = o(h)`, `P(Y h = 1) / h → r`. -/
private lemma tendsto_measureReal_eq_one_div
    (hmeas : ∀ t, AEMeasurable (Y t) P) {r : ℝ}
    (hzero : ∀ t : ℝ≥0, P.real {ω | Y t ω = 0} = Real.exp (-(r * t)))
    (htwo : Tendsto (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ Y h ω} / h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ≥0 ↦ P.real {ω | Y h ω = 1} / h) (𝓝[>] 0) (𝓝 r) := by
  have hsplit (h : ℝ≥0) : P.real {ω | Y h ω = 1} =
      (1 - Real.exp (-(r * h))) - P.real {ω | 2 ≤ Y h ω} := by
    have hunion : P.real {ω | Y h ω = 0} + P.real {ω | Y h ω = 1} =
        1 - P.real {ω | 2 ≤ Y h ω} := by
      rw [← measureReal_union₀ (t := {ω | Y h ω = 1})
        ((hmeas h).nullMeasurable (measurableSet_singleton 1))
        (Disjoint.aedisjoint (Set.disjoint_left.2 fun ω (h₀ : Y h ω = 0) (h₁ : Y h ω = 1) ↦ by
          omega)),
        ← probReal_compl_eq_one_sub₀ (s := {ω | 2 ≤ Y h ω})
          ((hmeas h).nullMeasurable measurableSet_Ici)]
      congr 1
      ext ω
      simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_le]
      omega
    rw [← hzero]
    linarith
  -- The slope of `x ↦ exp (-(r x))` at `0` from the right is `-r`.
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (-(r * x))) (-r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).neg.exp
  have hcoe : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun h hh ↦ by exact_mod_cast hh⟩
  have hslope := (hderiv.tendsto_slope_zero_right.comp hcoe).neg.sub htwo
  rw [neg_neg, sub_zero] at hslope
  refine hslope.congr fun h ↦ ?_
  simp only [Function.comp_apply, zero_add, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul,
    hsplit]
  ring

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ≥0 → Ω → ℕ}

/-- **Counting processes with unit jumps are Poisson.** Let `Y : ℝ≥0 → Ω → ℕ` have independent
and stationary increments, and let almost every path be nondecreasing and right-continuous, with
jumps from the left of size at most one (at every `t > 0` some `s < t` has `Y t ≤ Y s + 1`). Then
for some rate `r ≥ 0`, every increment `Y t - Y s` with `s ≤ t` has the Poisson law of mean
`r (t - s)`. -/
theorem HasIndepIncrements.exists_hasLaw_sub_poissonMeasure_of_jump_le_one
    (hY : HasIndepIncrements Y P)
    (hstat : ∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P)
    (hmono : ∀ᵐ ω ∂P, Monotone (Y · ω)) (hrc : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
    (hjump : ∀ᵐ ω ∂P, ∀ t > 0, ∃ s < t, Y t ω ≤ Y s ω + 1) :
    ∃ r : ℝ≥0, ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ Y t ω - Y s ω) (poissonMeasure (r * (t - s))) P := by
  have := hY.isProbabilityMeasure
  have hmeas (t : ℝ≥0) : AEMeasurable (Y t) P := (hstat 0 t).aemeasurable_snd
  have h0 := ae_eval_zero_eq_zero hstat
  have hpath : ∀ᵐ ω ∂P, IsSimpleCountingPath (Y · ω) := by
    filter_upwards [h0, hmono, hrc, hjump] with ω h₀ h₁ h₂ h₃ using ⟨h₀, h₁, h₂, h₃⟩
  have hzero := measureReal_eq_zero_eq_exp hY hstat hmono hrc h0
  set r : ℝ≥0 := ⟨-Real.log (P.real {ω | Y 1 ω = 0}),
    neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)⟩
  have htwo := tendsto_measureReal_two_le_div hY hstat hpath
  refine ⟨r, fun s t hst ↦ hY.hasLaw_sub_poissonMeasure_of_small_time h0
    (fun a b hab ↦ hmono.mono fun ω hω ↦ hω hab) hstat r
    (tendsto_measureReal_eq_one_div hmeas (r := r) hzero htwo) htwo hst⟩

end ProbabilityTheory
