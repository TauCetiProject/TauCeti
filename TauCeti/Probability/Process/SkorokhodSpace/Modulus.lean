/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology
public import TauCeti.Topology.Order.Cadlag.Modulus

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence

/-!
# The càdlàg modulus along J1 convergence

Write `w'(x, δ, T)` for `TauCeti.cadlagModulus x δ T`, the càdlàg modulus of Ethier and
Kurtz. If `x i → y` in the J1 topology along a filter and `0 < T < T'`, every strict upper
bound of `w'(y, δ, T')` is eventually a strict upper bound of `w'(x i, δ, T)`; hence
`limsup w'(x i, δ, T) ≤ w'(y, δ, T')`. At a fixed horizon (`T = T'`) this fails.
With `l = 𝓝 y`, the eventual form says that `{z | w'(z, δ, T) < c}` is a neighbourhood of `y`
whenever `w'(y, δ, T') < c`. Together with the left-continuity of `w'` in `T`
(`TauCeti.tendsto_cadlagModulus_nhdsLT`) this makes `x ↦ w'(x, δ, T)` Borel measurable, which
is what lets the tightness criteria for laws on the Skorokhod space speak of the probability
that `w'` is large.

## Main declarations

* `Filter.Tendsto.eventually_cadlagModulus_lt`: the eventual strict-bound form.
* `Filter.Tendsto.limsup_cadlagModulus_le`: the limsup form on a longer horizon.
* `TauCeti.Cadlag.measurable_cadlagModulus`: for all `δ` and `T`, `x ↦ w'(x, δ, T)` is Borel
  measurable on the J1 space, for every pseudo-emetric space of values.
* `TauCeti.Cadlag.tendsto_measure_le_cadlagModulus`: under a finite law on the J1 space, the
  probability that `w'(x, δ, T) ≥ ε` tends to `0` as `δ ↓ 0`, for `T > 0` and `ε > 0`.
* `TauCeti.Cadlag.exists_forall_measure_le_cadlagModulus_le_iff_cofinite`: for a family of finite
  laws, a common `δ` which makes these probabilities small exists as soon as there is one for all
  but finitely many laws.
* `TauCeti.Cadlag.exists_forall_map_le_cadlagModulus_le_iff_cofinite`: the same for the laws of a
  family of random paths.

Taking `T' = T + ε` gives Ethier and Kurtz's form
`limsup w'(x i, δ, T) ≤ w'(y, δ, T + ε)` for every `ε > 0`.

## Implementation notes

Measurability follows Ethier and Kurtz's remark that it comes from the limsup form and the
monotonicity of `w'` in `T`. The right limit `⨅ r > S, w'(x, δ, r)` is upper semicontinuous in `x`
by the eventual form, hence Borel. For `T > 0`, `w'(x, δ, T)` is the supremum of these right limits
over `S` in a countable dense subset of `(0, T)`: each is at most `w'(x, δ, T)` and at least
`w'(x, δ, S)`, and `w'(x, δ, S) → w'(x, δ, T)` as `S ↑ T` by left-continuity.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, (6.3), p. 122, and Lemma 6.2(b)–(c), p. 123.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*} [PseudoEMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}
  {δ T T' : ℝ≥0}

/-- **The càdlàg modulus along J1 convergence**, eventual form: if `x i → y` in the J1 topology
along `l`, `0 < T < T'` and `w'(y, δ, T') < c`, then eventually `w'(x i, δ, T) < c`. -/
theorem _root_.Filter.Tendsto.eventually_cadlagModulus_lt (hx : Tendsto x l (𝓝 y)) (hT : 0 < T)
    (hTT' : T < T') {c : ℝ≥0∞} (hc : cadlagModulus y δ T' < c) :
    ∀ᶠ i in l, cadlagModulus (x i) δ T < c := by
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1 hx
  obtain ⟨n, p, hp0, hgap, hpT', hT'p, hM⟩ := cadlagModulus_lt_iff.1 hc
  let M := ⨆ k < n, ediam (y '' Ico (p k) (p (k + 1)))
  let η := fun i ↦ ⨆ t ∈ Iic (p n), edist (x i (clocks i t)) (y t)
  have hclock (s : ℝ≥0) : Tendsto (fun i ↦ clocks i s) l (𝓝 s) := by
    refine tendsto_def.2 fun U hU ↦ ?_
    obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem s hU
    exact (hlog.eventually_lt_const hc).mono fun i hi ↦ hcU (clocks i) hi
  -- The moved partition's gaps stay larger than `δ`.
  have hgap_event : ∀ᶠ i in l, ∀ k < n, clocks i (p k) + δ < clocks i (p (k + 1)) :=
    (eventually_all_finite (Set.finite_Iio_nat n)).2 fun k hk ↦
      ((hclock (p k)).add tendsto_const_nhds).eventually_lt (hclock (p (k + 1))) (hgap k hk)
  -- The longer horizon keeps the moved partition's last point beyond `T`.
  have hT_event : ∀ᶠ i in l, T ≤ clocks i (p n) :=
    (hclock (p n)).eventually_const_le (hTT'.trans_le hT'p)
  have hη : Tendsto (fun i ↦ M + (η i + η i)) l (𝓝 M) := by
    simpa only [add_zero] using tendsto_const_nhds.add ((hstate (p n)).add (hstate (p n)))
  have hpmono : StrictMonoOn p (Iic n) :=
    strictMonoOn_Iic_of_lt_succ fun m hm ↦ le_self_add.trans_lt (hgap m hm)
  filter_upwards [hgap_event, hT_event, hη.eventually_lt_const hM] with i hgapi hTi hMi
  have hlast : p (n - 1) < p n := hpT'.trans_le hT'p
  have hbound : cadlagModulus (x i) δ (clocks i (p n)) ≤ M + (η i + η i) := by
    refine (cadlagModulus_le (p := fun k ↦ clocks i (p k))
      (by simpa [hp0, bot_eq_zero'] using (clocks i).map_bot) hgapi
      ((clocks i).strictMono hlast) le_rfl).trans (iSup₂_le fun k hk ↦ ?_)
    rw [← (clocks i).image_Ico]
    have hpk : p (k + 1) ≤ p n := hpmono.monotoneOn (Nat.succ_le_iff.2 hk) (Set.mem_Iic.2 le_rfl)
      (Nat.succ_le_iff.2 hk)
    rw [Set.image_image]
    -- Each moved interval changes oscillation by at most twice the uniform distance
    -- (Ethier and Kurtz's (6.3)).
    refine le_trans (b := ediam (y '' Ico (p k) (p (k + 1))) + (η i + η i)) ?_ ?_
    · refine ediam_image_le_iff.2 fun s hs t ht ↦ ?_
      calc
        edist (x i (clocks i s)) (x i (clocks i t)) ≤
            edist (x i (clocks i s)) (y s) + edist (y s) (y t) +
              edist (y t) (x i (clocks i t)) := edist_triangle4 _ _ _ _
        _ ≤ η i + ediam (y '' Ico (p k) (p (k + 1))) + η i := by
          gcongr
          · exact le_iSup₂_of_le s (hs.2.le.trans hpk) le_rfl
          · exact edist_le_ediam_of_mem (mem_image_of_mem y hs) (mem_image_of_mem y ht)
          · rw [edist_comm]
            exact le_iSup₂_of_le t (ht.2.le.trans hpk) le_rfl
        _ = ediam (y '' Ico (p k) (p (k + 1))) + (η i + η i) := by ac_rfl
    · gcongr
      exact le_iSup₂_of_le
        (f := fun j (_ : j < n) ↦ ediam (y '' Ico (p j) (p (j + 1)))) k hk le_rfl
  exact ((monotoneOn_cadlagModulus (x i) δ hT (hT.trans_le hTi) hTi).trans hbound).trans_lt hMi

/-- **The càdlàg modulus along J1 convergence** (Ethier and Kurtz, Lemma 6.2(b), p. 123):
if `x i → y` in the J1 topology along `l` and `0 < T < T'`, then
`limsup w'(x i, δ, T) ≤ w'(y, δ, T')`. -/
theorem _root_.Filter.Tendsto.limsup_cadlagModulus_le (hx : Tendsto x l (𝓝 y)) (δ : ℝ≥0)
    (hT : 0 < T) (hTT' : T < T') :
    limsup (fun i ↦ cadlagModulus (x i) δ T) l ≤ cadlagModulus y δ T' :=
  (limsup_le_iff).2 fun _ hc ↦ hx.eventually_cadlagModulus_lt hT hTT' hc

/-- The right limit `⨅ r > S, w'(x, δ, r)` of the modulus in the horizon is upper semicontinuous
in the path. -/
private theorem upperSemicontinuous_iInf_cadlagModulus (δ S : ℝ≥0) :
    UpperSemicontinuous fun z : Cadlag E ↦ ⨅ r ∈ Ioi S, cadlagModulus z δ r := by
  intro z c hc
  obtain ⟨r, hSr, hr⟩ := by simpa only [iInf_lt_iff, exists_prop] using hc
  obtain ⟨r', hSr', hr'r⟩ := exists_between (mem_Ioi.1 hSr)
  filter_upwards [tendsto_id.eventually_cadlagModulus_lt (zero_le.trans_lt hSr') hr'r hr]
    with w hw
  exact (iInf₂_le r' hSr').trans_lt hw

/-- **The càdlàg modulus is Borel** (Ethier and Kurtz, Lemma 6.2(c), p. 123): for all `δ` and
`T`, `x ↦ w'(x, δ, T)` is Borel measurable on the J1 space of càdlàg paths. -/
theorem measurable_cadlagModulus (δ T : ℝ≥0) :
    Measurable fun x : Cadlag E ↦ cadlagModulus x δ T := by
  rcases eq_zero_or_pos T with rfl | hT
  · simp only [cadlagModulus_zero_right]
    exact measurable_const
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  -- `w'(x, δ, T)` is the supremum of the right limits at the times of `D ∩ (0, T)`.
  have hT' : T ∈ closure (D ∩ Ioo 0 T) := by
    rw [inter_comm]
    refine closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure ?_
    rw [closure_Ioo hT.ne]
    exact right_mem_Icc.2 zero_le
  have : (𝓝[D ∩ Ioo 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hT'
  have heq : (fun x : Cadlag E ↦ cadlagModulus x δ T) =
      fun x : Cadlag E ↦ ⨆ S ∈ D ∩ Ioo 0 T, ⨅ r ∈ Ioi S, cadlagModulus x δ r := by
    ext x
    refine le_antisymm ?_ (iSup₂_le fun S hS ↦ iInf₂_le T hS.2.2)
    have hlim := (tendsto_cadlagModulus_nhdsLT (x.isCadlag.tendsto_nhdsLT_leftLim T) δ).mono_left
      (nhdsWithin_mono T fun S (hS : S ∈ D ∩ Ioo 0 T) ↦ hS.2.2)
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with S hS
    refine le_iSup₂_of_le S hS (le_iInf₂ fun r hr ↦ ?_)
    exact monotoneOn_cadlagModulus x δ hS.2.1 (hS.2.1.trans hr) (mem_Ioi.1 hr).le
  rw [heq]
  exact Measurable.biSup _ (hDc.mono inter_subset_left) fun S _ ↦
    (upperSemicontinuous_iInf_cadlagModulus δ S).measurable

/-- **A single finite law has small modulus.** For a finite measure `P` on the J1 space, every
`T > 0` and every `ε > 0`, the measure of the paths `x` with `w'(x, δ, T) ≥ ε` tends to `0` as
`δ ↓ 0`. -/
theorem tendsto_measure_le_cadlagModulus (P : Measure (Cadlag E)) [IsFiniteMeasure P]
    (hT : 0 < T) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun δ ↦ P {x | ε ≤ cadlagModulus x δ T}) (𝓝[>] 0) (𝓝 0) := by
  have hempty : ⋂ δ > (0 : ℝ≥0), {x : Cadlag E | ε ≤ cadlagModulus x δ T} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hlim := (x.isCadlag.tendsto_cadlagModulus hT).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))
    obtain ⟨δ, hδ, hδ0⟩ := ((hlim.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    exact hδ.not_ge (mem_iInter₂.1 hx δ hδ0)
  rw [← measure_empty (μ := P), ← hempty]
  exact tendsto_measure_biInter_gt
    (fun δ _ ↦ (measurableSet_le measurable_const (measurable_cadlagModulus δ T)).nullMeasurableSet)
    (fun _ _ _ hδ x hx ↦ le_trans hx (monotone_cadlagModulus x T hδ))
    ⟨1, one_pos, measure_ne_top _ _⟩

/-- **Uniform smallness of the modulus only has to be checked for all but finitely many laws.** For
finite measures `P i` on the J1 space and `T, ε, η > 0`, a `δ > 0` such that the paths `x` with
`w'(x, δ, T) ≥ ε` have measure at most `η` under every `P i` exists as soon as there is one for all
but finitely many `i`. For a sequence of measures, all but finitely many means all large `i`. -/
theorem exists_forall_measure_le_cadlagModulus_le_iff_cofinite
    {P : ι → Measure (Cadlag E)} [∀ i, IsFiniteMeasure (P i)] (hT : 0 < T) {ε η : ℝ≥0∞}
    (hε : 0 < ε) (hη : 0 < η) :
    (∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, P i {x | ε ≤ cadlagModulus x δ T} ≤ η) ↔
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in cofinite, P i {x | ε ≤ cadlagModulus x δ T} ≤ η := by
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, .of_forall h⟩, fun ⟨δ₀, hδ₀, hev⟩ ↦ ?_⟩
  -- The finitely many remaining laws are handled one at a time.
  have hfin : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ i ∈ {i | ¬ P i {x | ε ≤ cadlagModulus x δ₀ T} ≤ η},
      P i {x | ε ≤ cadlagModulus x δ T} ≤ η :=
    (eventually_all_finite (eventually_cofinite.1 hev)).2 fun i _ ↦
      (tendsto_measure_le_cadlagModulus (P i) hT hε).eventually_le_const hη
  obtain ⟨δ, hδ, hδ0, hδδ₀⟩ := (hfin.and (Ioc_mem_nhdsGT hδ₀)).exists
  refine ⟨δ, hδ0, fun i ↦ ?_⟩
  by_cases hi : P i {x | ε ≤ cadlagModulus x δ₀ T} ≤ η
  · exact le_trans (measure_mono fun x hx ↦ le_trans hx (monotone_cadlagModulus x T hδδ₀)) hi
  · exact hδ i hi

/-- **Uniform smallness of the modulus of random càdlàg paths only has to be checked for all but
finitely many of them.** Let `X i` be almost everywhere measurable random càdlàg paths under finite
measures `μ i`, and let `T, ε, η > 0`. A `δ > 0` such that, under the law of every `X i`, the paths
`x` with `w'(x, δ, T) ≥ ε` have measure at most `η` exists as soon as there is `δ > 0` such that
`w'(X i, δ, T) ≥ ε` with measure at most `η` for all but finitely many `i`. -/
theorem exists_forall_map_le_cadlagModulus_le_iff_cofinite {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    {X : ∀ i, Ω i → Cadlag E} (hX : ∀ i, AEMeasurable (X i) (μ i)) (hT : 0 < T) {ε η : ℝ≥0∞}
    (hε : 0 < ε) (hη : 0 < η) :
    (∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, (μ i).map (X i) {x | ε ≤ cadlagModulus x δ T} ≤ η) ↔
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in cofinite, μ i {ω | ε ≤ cadlagModulus (X i ω) δ T} ≤ η := by
  have hmap (i : ι) (δ : ℝ≥0) :
      (μ i).map (X i) {x | ε ≤ cadlagModulus x δ T} = μ i {ω | ε ≤ cadlagModulus (X i ω) δ T} :=
    Measure.map_apply_of_aemeasurable (hX i) (measurableSet_le measurable_const
      (measurable_cadlagModulus δ T))
  simpa only [hmap] using exists_forall_measure_le_cadlagModulus_le_iff_cofinite
    (P := fun i ↦ (μ i).map (X i)) hT hε hη

end TauCeti.Cadlag
