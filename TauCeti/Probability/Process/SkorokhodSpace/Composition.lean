/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.Separable
public import TauCeti.Probability.Process.SkorokhodSpace.TimeChange

import TauCeti.Data.Fin.Crossing
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Interpolation
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.Monotone.GeneralizedInverse

/-!
# Composition of a càdlàg path with a clock

For a half-line càdlàg path `x` and a càdlàg clock `y` with values in `ℝ≥0`, the path
`TauCeti.Cadlag.comp x y` is `t ↦ x (y t)`. This function is càdlàg when `y` is nondecreasing, or
when `x` is continuous. For other clocks it may have no left limits, and `comp x y` is then the junk
value of `TauCeti.Cadlag.ofFun`, the constant path at `x (y 0)`.

Within the pairs with a nondecreasing clock, composition is J1-continuous at `(x, y)` when `x` is
continuous, or when `y` is continuous and strictly increasing and `x` is continuous at `y 0`
(`TauCeti.Cadlag.continuousWithinAt_comp`). Neither strict monotonicity nor continuity of `x` at
`y 0` can be dropped in the second case: for `x = 1_{[1, ∞)}`, the clocks `min t (1 - 1 / n)` and
`1 - 1 / n + t` converge to `min t 1` and `1 + t`, but the compositions with `x` do not converge to
the composition with the limit. Composition is also Borel measurable on these pairs, so it preserves
convergence in law of random paths and random clocks when the limit almost surely satisfies one of
the two conditions (`MeasureTheory.TendstoInDistribution.cadlagComp`). This is how a random walk run
by a random clock, or shifted by a random time, is shown to converge.

## Main declarations

* `TauCeti.Cadlag.comp`: the composition, with `TauCeti.Cadlag.coe_comp_of_monotone` and
  `TauCeti.Cadlag.coe_comp_of_continuous` computing it.
* `Filter.Tendsto.cadlagComp_of_forall_continuousAt`, `Filter.Tendsto.cadlagComp_of_strictMono`: J1
  convergence of compositions, for an outer limit continuous at the values and left limits of the
  limit clock, and for a continuous strictly increasing limit clock.
* `TauCeti.Cadlag.continuousWithinAt_comp`: continuity of composition.
* `TauCeti.Cadlag.continuous_ofFun_smul_comp_mul`: the path `t ↦ c • x (a * t)` depends continuously
  on `(x, c, a)`.
* `TauCeti.Cadlag.measurable_comp`, `Measurable.cadlagComp`, `AEMeasurable.cadlagComp`:
  measurability.
* `MeasureTheory.TendstoInDistribution.cadlagComp`, `Filter.Tendsto.map_cadlagComp`: convergence in
  law of compositions, for random paths and for laws.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12, Lemma 1,
  p. 122, and Theorem 2.7, p. 21.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*}

/-! ### The composition -/

section Defs

variable [TopologicalSpace E]

/-- The composition `t ↦ x (y t)` of a càdlàg path `x` with a càdlàg clock `y`. If this function is
not càdlàg, which can happen when `y` is not monotone, the value is the constant path at `x (y 0)`.
-/
noncomputable def comp (x : Cadlag E) (y : Cadlag ℝ≥0) : Cadlag E :=
  ofFun (x ∘ y)

/-- The composition is the path built by `ofFun` from the composed function. -/
theorem comp_def (x : Cadlag E) (y : Cadlag ℝ≥0) : comp x y = ofFun (x ∘ y) := (rfl)

/-- The composition is the composed function whenever that function is càdlàg. -/
theorem coe_comp_of_isCadlag (x : Cadlag E) (y : Cadlag ℝ≥0) (h : IsCadlag (x ∘ y)) :
    ⇑(comp x y) = x ∘ y :=
  coe_ofFun h

/-- For a nondecreasing clock, the composition is the composed function. -/
theorem coe_comp_of_monotone (x : Cadlag E) {y : Cadlag ℝ≥0} (hy : Monotone y) :
    ⇑(comp x y) = x ∘ y :=
  coe_comp_of_isCadlag x y (x.isCadlag.comp_isCadlag_of_monotone hy y.isCadlag)

/-- For a continuous outer path, the composition with any clock is the composed function. -/
theorem coe_comp_of_continuous {x : Cadlag E} (y : Cadlag ℝ≥0) (hx : Continuous x) :
    ⇑(comp x y) = x ∘ y :=
  coe_comp_of_isCadlag x y (y.isCadlag.continuous_comp hx)

/-- If the composed function is not càdlàg, the composition is the constant path at `x (y 0)`. -/
theorem comp_of_not_isCadlag (x : Cadlag E) (y : Cadlag ℝ≥0) (h : ¬IsCadlag (x ∘ y)) :
    comp x y = const (x (y 0)) :=
  ofFun_of_not_isCadlag h

/-- The composition starts at `x (y 0)`, whether or not the composed function is càdlàg. -/
@[simp] theorem comp_apply_zero (x : Cadlag E) (y : Cadlag ℝ≥0) : comp x y 0 = x (y 0) := by
  rw [comp_def, ofFun_apply_zero, comp_apply]

/-- The composition of a constant path with a clock is constant. -/
@[simp] theorem const_comp (e : E) (y : Cadlag ℝ≥0) : comp (const e) y = const e := by
  ext t
  rw [coe_comp_of_continuous y (continuous_const.congr fun s ↦ (const_apply e s).symm),
    comp_apply, const_apply, const_apply]

/-- Composing with a constant clock freezes the path. -/
@[simp] theorem comp_const (x : Cadlag E) (s : ℝ≥0) : comp x (const s) = const (x s) := by
  ext t
  rw [coe_comp_of_monotone x fun a b _ ↦ by simp, comp_apply, const_apply, const_apply]

/-- Composing with the identity clock leaves the path unchanged. -/
@[simp] theorem comp_ofContinuous_id (x : Cadlag E) : comp x (ofContinuous (.id ℝ≥0)) = x := by
  ext t
  rw [coe_comp_of_monotone x (by simpa using monotone_id)]
  simp

/-- Composing the identity path with any clock gives this clock. -/
@[simp] theorem ofContinuous_id_comp (y : Cadlag ℝ≥0) : comp (ofContinuous (.id ℝ≥0)) y = y := by
  ext t
  rw [coe_comp_of_continuous y (by simpa using continuous_id)]
  simp

/-- The composition of nondecreasing clocks is nondecreasing. -/
theorem _root_.Monotone.cadlagComp {y z : Cadlag ℝ≥0} (hy : Monotone y) (hz : Monotone z) :
    Monotone (comp y z) := by
  rw [coe_comp_of_monotone y hz]
  exact hy.comp hz

/-- Composition is associative for nondecreasing clocks. -/
theorem comp_comp (x : Cadlag E) {y z : Cadlag ℝ≥0} (hy : Monotone y) (hz : Monotone z) :
    comp (comp x y) z = comp x (comp y z) := by
  ext t
  simp only [coe_comp_of_monotone _ hz, coe_comp_of_monotone _ hy,
    coe_comp_of_monotone _ (hy.cadlagComp hz), comp_apply]

/-- Composing with an order isomorphism of the time axis is the time change by it. -/
@[simp] theorem comp_ofContinuous_orderIso (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) :
    comp x (ofContinuous ⟨c, c.continuous⟩) = x.timeChange c := by
  ext t
  rw [coe_comp_of_monotone x (by simpa using c.monotone)]
  simp

end Defs

/-! ### Continuity -/

section Continuity

variable [PseudoEMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {x₀ : Cadlag E}
  {y : ι → Cadlag ℝ≥0} {y₀ : Cadlag ℝ≥0}

/-- **Composition with an outer limit continuous along the limit clock.** Let `x i → x₀` and
`y i → y₀` in the J1 topology, with nondecreasing clocks `y i`. If `x₀` is continuous at every value
and every left limit of `y₀`, which form the closures of the sets `y₀ '' [0, T]`, then
`comp (x i) (y i) → comp x₀ y₀`. This covers every continuous path `x₀`. -/
theorem _root_.Filter.Tendsto.cadlagComp_of_forall_continuousAt (hx : Tendsto x l (𝓝 x₀))
    (hy : Tendsto y l (𝓝 y₀)) (hmono : ∀ᶠ i in l, Monotone (y i))
    (hcont : ∀ T : ℝ≥0, ∀ s ∈ closure (y₀ '' Iic T), ContinuousAt x₀ s) :
    Tendsto (fun i ↦ comp (x i) (y i)) l (𝓝 (comp x₀ y₀)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hmono₀ : Monotone y₀ := isClosed_setOf_monotone.mem_of_tendsto hy hmono
  refine tendsto_of_forall_apply_eq (F := fun i s ↦ x i s) (f := x₀) (fun T s hs ↦ ?_) hy
    (hmono.mono fun i hi t ↦ by rw [coe_comp_of_monotone _ hi, comp_apply])
    fun t ↦ by rw [coe_comp_of_monotone _ hmono₀, comp_apply]
  exact (continuousAt_eval₂_iff.2 (hcont T s hs)).tendsto.comp
    ((hx.comp tendsto_fst).prodMk_nhds tendsto_snd)

/-- Let monotone functions `z i` converge pointwise to a strictly increasing `g`. On any finite set
`F` of positive times, time changes of vanishing log-slope can be chosen to send each `u ∈ F` to the
time at which `z i` reaches the level `g u`. -/
private theorem exists_tendsto_logSlope_apply_eq_csInf {z : ι → ℝ≥0 → ℝ≥0} {g : ℝ≥0 → ℝ≥0}
    (hz : ∀ᶠ i in l, Monotone (z i)) (hzg : ∀ t, Tendsto (fun i ↦ z i t) l (𝓝 (g t)))
    (hg : StrictMono g) (F : Finset ℝ≥0) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ (m i).logSlope) l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ u ∈ F, u ≠ 0 → m i u = sInf {s | g u ≤ z i s} := by
  classical
  let f (i : ι) (u : ℝ≥0) : ℝ≥0 := if u = 0 then 0 else sInf {s | g u ≤ z i s}
  have hf (u : ℝ≥0) : Tendsto (fun i ↦ f i u) l (𝓝 u) := by
    rcases eq_or_ne u 0 with rfl | hu
    · simpa [f] using tendsto_const_nhds
    simp only [f, hu, ite_false]
    refine tendsto_csInf_setOf_le dense_univ (fun t _ ↦ hzg t) hz (fun s hs ↦ hg hs)
      (fun s hs ↦ hg hs) ?_
    filter_upwards [(hzg (u + 1)).eventually_const_lt (hg (lt_add_one u))] with i hi
    exact ⟨u + 1, hi.le⟩
  let good (i : ι) : Prop := StrictMonoOn (f i) (insert 0 (F : Set ℝ≥0))
  have hgood : ∀ᶠ i in l, good i := by
    have hfin := F.finite_toSet.insert 0
    filter_upwards [(eventually_all_finite hfin).2 fun a _ ↦
      (eventually_all_finite hfin).2 fun b _ ↦ eventually_imp_distrib_left.2 fun hab : a < b ↦
        (hf a).eventually_lt (hf b) hab] with i hi
    exact fun a ha b hb hab ↦ hi a ha b hb hab
  -- Interpolation needs increasing targets at every index: use the identity at the other indices.
  obtain ⟨m, hm, he⟩ := F.exists_tendsto_logSlope_eqOn_of_strictMonoOn
    (f := fun i u ↦ if good i then f i u else u) (l := l)
    (fun i ↦ by
      by_cases h : good i
      · simpa only [ite_eq_left h] using h
      · simp only [ite_eq_right h]
        exact strictMono_id.strictMonoOn _)
    (fun i ↦ by simp [f])
    fun t _ ↦ (hf t).congr' (hgood.mono fun i hi ↦ by simp only [hi, ite_true])
  refine ⟨m, hm, hgood.mono fun i hi u hu hu0 ↦ ?_⟩
  rw [he i hu]
  simp only [hi, f, hu0, ite_true, ite_false]

/-- Let `x₀ ∘ g` vary by less than `ε` on `[a, b)`, and let the time change `m` send `a` and `b` to
the times at which `z` reaches `g a` and `g b`. Then on `[a, b)` the values `z (m t)` and `g t` lie
between the same levels, so `x₀` takes close values at them. For `a = 0`, where `m a = 0`, the
values of `z` below `g 0` are controlled by the values of `x₀` just before `g 0`. -/
private theorem edist_apply_le_of_mem_Ico {x₀ : ℝ≥0 → E} {z g : ℝ≥0 → ℝ≥0} (hz : Monotone z)
    (hzr : IsRightContinuous z) (hg : Continuous g) (hgm : Monotone g) {m : ℝ≥0 ≃o ℝ≥0}
    {a b t : ℝ≥0} {ε : ℝ≥0∞}
    (hosc : ∀ s ∈ Ico a b, ∀ r ∈ Ico a b, edist (x₀ (g s)) (x₀ (g r)) < ε)
    (ha : a ≠ 0 → m a = sInf {s | g a ≤ z s}) (hb : m b = sInf {s | g b ≤ z s})
    (hne : {s | g b ≤ z s}.Nonempty)
    (hinit : ∀ s ∈ Icc (z 0) (g 0), edist (x₀ s) (x₀ (g 0)) < ε) (ht : t ∈ Ico a b) :
    z (m t) < g b ∧ edist (x₀ (z (m t))) (x₀ (g t)) ≤ ε + ε := by
  have hab : a ≤ b := ht.1.trans ht.2.le
  have hlt : z (m t) < g b := by
    rw [← not_le, ← hz.csInf_setOf_le_le_iff hzr hne (OrderBot.bddBelow _), ← hb, not_le]
    exact m.strictMono ht.2
  refine ⟨hlt, ?_⟩
  rcases le_or_gt (g a) (z (m t)) with hle | hgt
  · obtain ⟨s, hs, hs'⟩ := intermediate_value_Ico hab hg.continuousOn ⟨hle, hlt⟩
    rw [← hs']
    exact (hosc s hs t ht).le.trans le_self_add
  · -- Only on the first interval can `z` take values below the lower level.
    obtain rfl : a = 0 := by
      by_contra ha0
      rw [← not_le, ← hz.csInf_setOf_le_le_iff hzr (hne.mono fun s hs ↦ (hgm hab).trans hs)
        (OrderBot.bddBelow _), ← ha ha0] at hgt
      exact hgt (m.monotone ht.1)
    exact (edist_triangle _ (x₀ (g 0)) _).trans <| add_le_add
      (hinit _ ⟨hz zero_le, hgt.le⟩).le (hosc 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩ t ht).le

/-- **Composition with a continuous strictly increasing limit clock.** Let `x i → x₀` and
`y i → y₀` in the J1 topology, with nondecreasing clocks `y i`. If `y₀` is continuous and strictly
increasing and `x₀` is continuous at `y₀ 0`, then `comp (x i) (y i) → comp x₀ y₀`. The path `x₀` may
jump, and the clocks `y i` may be discontinuous or constant on intervals. -/
theorem _root_.Filter.Tendsto.cadlagComp_of_strictMono (hx : Tendsto x l (𝓝 x₀))
    (hy : Tendsto y l (𝓝 y₀)) (hmono : ∀ᶠ i in l, Monotone (y i)) (hy₀ : Continuous y₀)
    (hsm : StrictMono y₀) (hx₀ : ContinuousAt x₀ (y₀ 0)) :
    Tendsto (fun i ↦ comp (x i) (y i)) l (𝓝 (comp x₀ y₀)) := by
  obtain ⟨r, hr, hxr⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto hx
  -- Read the clocks through the time changes aligning the outer paths, so that
  -- `x i ∘ y i = x i ∘ r i ∘ z i`.
  let z (i : ι) (t : ℝ≥0) : ℝ≥0 := (r i).symm (y i t)
  have hzr (i : ι) : IsRightContinuous (z i) :=
    (y i).isCadlag.isRightContinuous.continuous_comp (r i).symm.continuous
  have hz : ∀ᶠ i in l, Monotone (z i) := hmono.mono fun i hi ↦ (r i).symm.monotone.comp hi
  have hzy (t : ℝ≥0) : Tendsto (fun i ↦ z i t) l (𝓝 (y₀ t)) :=
    hr.tendsto_comp continuousAt_id ((continuousAt_eval_iff.2 hy₀.continuousAt).tendsto.comp hy)
  rw [(nhds_basis_logSlope _).tendsto_right_iff]
  rintro ⟨T, ε⟩ hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by simp)
  -- Cut `[0, T + 1]` where `x₀ ∘ y₀` varies by `δ / 3`, and match the cuts with the times at which
  -- the clocks `z i` reach the corresponding levels.
  obtain ⟨v, p, hp0, hpT, hp, hosc⟩ :=
    (x₀.isCadlag.comp_strictMono hsm hy₀).exists_partition_edist_lt hδ3 (T + 1)
  rw [bot_eq_zero'] at hp0
  obtain ⟨m, hm, he⟩ := exists_tendsto_logSlope_apply_eq_csInf hz hzy hsm (Finset.univ.image p)
  have hinit : ∀ᶠ i in l, Icc (z i 0) (y₀ 0) ⊆ {s | edist (x₀ s) (x₀ (y₀ 0)) < δ / 3} :=
    ((hzy 0).Icc tendsto_const_nhds).eventually
      (eventually_smallSets_subset.2 (hx₀.eventually (Metric.eball_mem_nhds _ hδ3)))
  have hxu := EMetric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 hxr _
    (Icc_bot (a := y₀ (T + 1)) ▸ isCompact_Icc)) _ hδ3
  filter_upwards [hm.eventually_lt_const hε, he, hz, hmono, hinit, hxu,
    (hzy (T + 1 + 1)).eventually_const_lt (hsm (lt_add_one (T + 1)))]
    with i hmi hei hzi hyi hii hxi hTi
  refine ⟨m i, hmi, lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) hδε⟩
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_le_and_lt_succ p (hp0.trans_le (zero_le : (0 : ℝ≥0) ≤ t))
    ((mem_Iic.1 ht |>.trans_lt (lt_add_one T)).trans_eq hpT.symm)
  have hjT : y₀ (p j.succ) ≤ y₀ (T + 1) := hsm.monotone (hpT ▸ hp.monotone (Fin.le_last _))
  have hF (k : Fin (v + 1)) : p k ∈ Finset.univ.image p :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  obtain ⟨hlt, hle⟩ := edist_apply_le_of_mem_Ico hzi (hzr i) hy₀ hsm.monotone (hosc j)
    (hei _ (hF _)) (hei _ (hF _) (zero_le.trans_lt hj.2).ne') ⟨_, hjT.trans hTi.le⟩ hii hj
  have hxz : edist (x i (y i (m i t))) (x₀ (z i (m i t))) ≤ δ / 3 := by
    rw [edist_comm]
    simpa only [z, OrderIso.apply_symm_apply] using (hxi _ (hlt.le.trans hjT)).le
  rw [coe_comp_of_monotone _ hyi, coe_comp_of_monotone _ hsm.monotone]
  calc edist (x i (y i (m i t))) (x₀ (y₀ t)) ≤ δ / 3 + (δ / 3 + δ / 3) :=
        (edist_triangle _ _ _).trans (add_le_add hxz hle)
    _ = δ := by rw [← add_assoc, ENNReal.add_thirds]

/-- **Continuity of composition.** Among the pairs with a nondecreasing clock, composition is
J1-continuous at `(x, y)` if `x` is continuous, or if `y` is continuous and strictly increasing and
`x` is continuous at `y 0`. The last condition holds when `y 0 = 0`. -/
theorem continuousWithinAt_comp {x : Cadlag E} {y : Cadlag ℝ≥0}
    (hxy : Continuous x ∨ Continuous y ∧ StrictMono y ∧ ContinuousAt x (y 0)) :
    ContinuousWithinAt (fun p : Cadlag E × Cadlag ℝ≥0 ↦ comp p.1 p.2) {p | Monotone p.2}
      (x, y) := by
  have hfst : Tendsto Prod.fst (𝓝[{p : Cadlag E × Cadlag ℝ≥0 | Monotone p.2}] (x, y)) (𝓝 x) :=
    continuousWithinAt_fst
  have hsnd : Tendsto Prod.snd (𝓝[{p : Cadlag E × Cadlag ℝ≥0 | Monotone p.2}] (x, y)) (𝓝 y) :=
    continuousWithinAt_snd
  rcases hxy with hx | ⟨hy, hsm, hx⟩
  · exact hfst.cadlagComp_of_forall_continuousAt hsnd self_mem_nhdsWithin
      fun _ _ _ ↦ hx.continuousAt
  · exact hfst.cadlagComp_of_strictMono hsnd self_mem_nhdsWithin hy hsm hx

/-- Rescaling the time and the values of a càdlàg path gives a càdlàg function. The speed `a = 0` is
allowed. -/
theorem isCadlag_smul_comp_mul {M : Type*} [SMul M E] [ContinuousConstSMul M E] (x : Cadlag E)
    (c : M) (a : ℝ≥0) : IsCadlag fun t ↦ c • x (a * t) :=
  (x.isCadlag.comp_monotone (fun _ _ h ↦ mul_le_mul_right h a)
    (continuous_const_mul a)).fun_continuous_comp (continuous_const_smul c)

/-- **Continuity of scaling.** The path `t ↦ c • x (a * t)` depends continuously on the path `x`,
the scalar `c` and the speed `a`, for the J1 topology on paths. The speed `a = 0` is allowed. By
`TauCeti.Cadlag.isCadlag_smul_comp_mul` the function is always càdlàg, so `ofFun` returns it. -/
theorem continuous_ofFun_smul_comp_mul {M : Type*} [TopologicalSpace M] [SMul M E]
    [ContinuousSMul M E] :
    Continuous fun p : Cadlag E × M × ℝ≥0 ↦ ofFun fun t ↦ p.2.1 • p.1 (p.2.2 * t) := by
  let clock (a : ℝ≥0) : Cadlag ℝ≥0 := ofContinuous ⟨(a * ·), by fun_prop⟩
  have hclock (a : ℝ≥0) : ⇑(clock a) = (a * ·) := coe_ofContinuous _
  have hmono (a : ℝ≥0) : Monotone (clock a) := hclock a ▸ fun s t hst ↦ mul_le_mul_right hst a
  have hcomp (x : Cadlag E) (a t : ℝ≥0) : comp x (clock a) t = x (a * t) := by
    rw [coe_comp_of_monotone x (hmono a), comp_apply, hclock]
  refine continuous_iff_continuousAt.2 fun ⟨x, c, a⟩ ↦ ?_
  have hfst : Tendsto (fun p : Cadlag E × M × ℝ≥0 ↦ p.1) (𝓝 (x, c, a)) (𝓝 x) :=
    continuous_fst.tendsto _
  have hclock_tendsto : Tendsto (fun p : Cadlag E × M × ℝ≥0 ↦ clock p.2.2) (𝓝 (x, c, a))
      (𝓝 (clock a)) :=
    (Continuous.cadlag_ofContinuous (f := fun a t : ℝ≥0 ↦ a * t) continuous_mul).tendsto a |>.comp
      ((continuous_snd.comp continuous_snd).tendsto (x, c, a))
  -- First let the speed vary, then the scalar.
  have hspeed : Tendsto (fun p : Cadlag E × M × ℝ≥0 ↦ comp p.1 (clock p.2.2)) (𝓝 (x, c, a))
      (𝓝 (comp x (clock a))) := by
    rcases eq_zero_or_pos a with rfl | ha
    · refine hfst.cadlagComp_of_forall_continuousAt hclock_tendsto (.of_forall fun _ ↦ hmono _)
        fun T s hs ↦ ?_
      obtain rfl : s = 0 := by
        simpa using closure_mono (t := {(0 : ℝ≥0)}) (by simp [hclock]) hs
      exact x.continuousAt_zero
    · refine hfst.cadlagComp_of_strictMono hclock_tendsto (.of_forall fun _ ↦ hmono _) ?_ ?_ ?_
      · simpa only [hclock] using continuous_const_mul a
      · simpa only [hclock] using strictMono_mul_left_of_pos ha
      · simpa only [hclock, mul_zero] using x.continuousAt_zero
  refine tendsto_of_forall_apply_eq (F := fun p e ↦ p.2.1 • e) (f := fun e ↦ c • e)
    (fun T e _ ↦ ?_) hspeed (.of_forall fun p t ↦ ?_) fun t ↦ ?_
  · have hc : Tendsto (fun q : (Cadlag E × M × ℝ≥0) × E ↦ q.1.2.1) (𝓝 (x, c, a) ×ˢ 𝓝 e) (𝓝 c) :=
      ((continuous_fst.comp continuous_snd).tendsto (x, c, a)).comp tendsto_fst
    exact hc.smul tendsto_snd
  · rw [coe_ofFun (isCadlag_smul_comp_mul _ _ _), hcomp]
  · rw [coe_ofFun (isCadlag_smul_comp_mul _ _ _), hcomp]

end Continuity

/-! ### Measurability and convergence in law -/

section Measurable

variable [PseudoEMetricSpace E] [SecondCountableTopology E]
  {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Cadlag E} {g : Ω → Cadlag ℝ≥0}

/-- The composition of a random path with a random clock is Borel measurable when all the composed
functions are càdlàg, in particular for nondecreasing clocks. -/
theorem _root_.Measurable.cadlagComp (hf : Measurable f) (hg : Measurable g)
    (h : ∀ ω, IsCadlag (f ω ∘ g ω)) : Measurable fun ω ↦ comp (f ω) (g ω) := by
  borelize E
  refine measurable_iff_eval.2 fun t ↦ ?_
  simp only [coe_comp_of_isCadlag _ _ (h _), comp_apply]
  exact measurable_eval₂.comp (hf.prodMk ((measurable_eval t).comp hg))

/-- Composition is Borel measurable on the pairs with a nondecreasing clock. -/
theorem measurable_comp :
    Measurable fun p : {p : Cadlag E × Cadlag ℝ≥0 // Monotone p.2} ↦ comp p.val.1 p.val.2 :=
  (measurable_fst.comp measurable_subtypeVal).cadlagComp (measurable_snd.comp measurable_subtypeVal)
    fun p ↦ p.val.1.isCadlag.comp_isCadlag_of_monotone p.property p.val.2.isCadlag

/-- The composition of an almost everywhere measurable random path and random clock is almost
everywhere measurable when almost all the composed functions are càdlàg, in particular for clocks
which are almost surely nondecreasing. -/
theorem _root_.AEMeasurable.cadlagComp {μ : Measure Ω} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (h : ∀ᵐ ω ∂μ, IsCadlag (f ω ∘ g ω)) :
    AEMeasurable (fun ω ↦ comp (f ω) (g ω)) μ := by
  borelize E
  refine aemeasurable_iff_eval.2 fun t ↦ ?_
  have ht : AEMeasurable (fun ω ↦ f ω (g ω t)) μ :=
    measurable_eval₂.comp_aemeasurable (hf.prodMk ((measurable_eval t).comp_aemeasurable hg))
  refine ht.congr (h.mono fun ω hω ↦ ?_)
  simp only [coe_comp_of_isCadlag _ _ hω, comp_apply]

end Measurable

section Law

variable [PseudoEMetricSpace E] [SecondCountableTopology E] {l : Filter ι} [l.IsCountablyGenerated]

/-- **Composition preserves convergence in law.** Let the pairs `(X i, Y i)` of a random càdlàg path
and a random clock converge in distribution to `(X₀, Y₀)`, with every `Y i` almost surely
nondecreasing. If almost surely `X₀` is continuous, or `Y₀` is continuous and strictly increasing
and `X₀` is continuous at `Y₀ 0`, then `comp (X i) (Y i)` converges in distribution to `comp X₀ Y₀`.
-/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlagComp {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ∀ i, Ω i → Cadlag E} {Y : ∀ i, Ω i → Cadlag ℝ≥0} {X₀ : Ω' → Cadlag E}
    {Y₀ : Ω' → Cadlag ℝ≥0}
    (h : TendstoInDistribution (fun i ω ↦ (X i ω, Y i ω)) l (fun ω ↦ (X₀ ω, Y₀ ω)) μ μ')
    (hmono : ∀ i, ∀ᵐ ω ∂μ i, Monotone (Y i ω))
    (hlim : ∀ᵐ ω ∂μ', Continuous (X₀ ω) ∨
      Continuous (Y₀ ω) ∧ StrictMono (Y₀ ω) ∧ ContinuousAt (X₀ ω) (Y₀ ω 0)) :
    TendstoInDistribution (fun i ω ↦ comp (X i ω) (Y i ω)) l (fun ω ↦ comp (X₀ ω) (Y₀ ω)) μ μ' := by
  have hmeas (i : ι) : AEMeasurable (fun ω ↦ comp (X i ω) (Y i ω)) (μ i) :=
    (measurable_fst.comp_aemeasurable (h.forall_aemeasurable i)).cadlagComp
      (measurable_snd.comp_aemeasurable (h.forall_aemeasurable i)) <|
      (hmono i).mono fun ω hω ↦ (X i ω).isCadlag.comp_isCadlag_of_monotone hω (Y i ω).isCadlag
  have hmeas₀ : AEMeasurable (fun ω ↦ comp (X₀ ω) (Y₀ ω)) μ' :=
    (measurable_fst.comp_aemeasurable h.aemeasurable_limit).cadlagComp
      (measurable_snd.comp_aemeasurable h.aemeasurable_limit) <| hlim.mono fun ω hω ↦
      hω.elim (Y₀ ω).isCadlag.continuous_comp fun hω ↦
        (X₀ ω).isCadlag.comp_strictMono hω.2.1 hω.1
  exact h.comp_of_ae_continuousWithinAt (g := fun p : Cadlag E × Cadlag ℝ≥0 ↦ comp p.1 p.2)
    (D := {p | Monotone p.2}) (.of_forall hmono) hmeas hmeas₀
    (hlim.mono fun ω ↦ continuousWithinAt_comp)

/-- **Composition preserves weak convergence of laws.** Let the laws `P i` of pairs of a càdlàg path
and a nondecreasing clock converge weakly to `Q`. If `Q`-almost every pair `(x, y)` satisfies that
`x` is continuous, or that `y` is continuous and strictly increasing and `x` is continuous at `y 0`,
then the laws of `comp x y` under `P i` converge weakly to the law of `comp x y` under `Q`. -/
theorem _root_.Filter.Tendsto.map_cadlagComp {P : ι → ProbabilityMeasure (Cadlag E × Cadlag ℝ≥0)}
    {Q : ProbabilityMeasure (Cadlag E × Cadlag ℝ≥0)} (hPQ : Tendsto P l (𝓝 Q))
    (hP : ∀ᶠ i in l, ∀ᵐ p ∂(P i : Measure (Cadlag E × Cadlag ℝ≥0)), Monotone p.2)
    (hQ : ∀ᵐ p ∂(Q : Measure (Cadlag E × Cadlag ℝ≥0)), Continuous p.1 ∨
      Continuous p.2 ∧ StrictMono p.2 ∧ ContinuousAt p.1 (p.2 0)) :
    Tendsto (fun i ↦ (P i).map fun p ↦ comp p.1 p.2) l (𝓝 (Q.map fun p ↦ comp p.1 p.2)) := by
  -- Restrict to the indices for which the clock is almost surely nondecreasing.
  let I := {i | ∀ᵐ p ∂(P i : Measure (Cadlag E × Cadlag ℝ≥0)), Monotone p.2}
  have hI : range ((↑) : I → ι) ∈ l := by
    rw [Subtype.range_coe]
    exact hP
  have hid : TendstoInDistribution (fun _ p ↦ p) (comap ((↑) : I → ι) l) (fun p ↦ p)
      (fun i ↦ (P i : Measure (Cadlag E × Cadlag ℝ≥0))) (Q : Measure (Cadlag E × Cadlag ℝ≥0)) :=
    ⟨fun _ ↦ aemeasurable_id', aemeasurable_id',
      by simpa [Function.comp_def] using hPQ.comp tendsto_comap⟩
  refine (tendsto_comap'_iff hI).1 ?_
  simpa [Function.comp_def] using (hid.cadlagComp (fun i ↦ i.property) hQ).tendsto

end Law

end TauCeti.Cadlag
