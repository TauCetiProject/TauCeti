/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrability from asymptotics at infinity and at an endpoint

On a finite-dimensional real normed space of dimension `d`, a locally integrable function which is
`O((1 + ‖x‖) ^ (-r))` at infinity for some `r > d` is integrable, for every additive Haar measure
(`MeasureTheory.LocallyIntegrable.integrable_of_isBigO_one_add_norm_rpow_neg`). This combines
Mathlib's integrability of the Japanese bracket (`integrable_one_add_norm`) with its criterion
`MeasureTheory.LocallyIntegrable.integrable_of_isBigO_cocompact`.

For a bounded scalar action and `F = O(P)`, the weighted norm `Q * ‖ψ • F‖` is integrable if
it is almost everywhere strongly measurable and `P * Q * ‖ψ‖` is integrable
(`Asymptotics.IsBigO.integrable_mul_norm_smul`). On a closed ray, local integrability of
`‖Q‖ * ‖ψ • F‖` allows the comparison and integrability assumption to hold just at infinity
(`Asymptotics.IsBigO.integrableOn_mul_norm_smul_atTop`).

On `ℝ`, `MeasureTheory.IntegrableOn.smul_of_continuousOn_of_isBigO_one` multiplies an integrable
weight on `s ⊆ [a, ∞)` by a function continuous on `[a, ∞)` and bounded at `+∞`.

On the half-line `(0, ∞)`, a function `q` with `q(t) = O(t^{a-1})` as `t → 0+` for some `a > 0`
is integrable near `0`, so `t ↦ e^{-σt} q(t)` is integrable on `(0, ∞)` exactly when `q` is
locally integrable on `(0, ∞)` and `t ↦ e^{-σt} q(t)` is integrable on `(1, ∞)`
(`TauCeti.integrableOn_exp_neg_mul_smul_iff`). This is the second form of the integrability
hypothesis of Watson's lemma `Asymptotics.hasAsymptoticExpansion_laplace`.

A function `h` locally integrable on `(0, ∞)` with `h(τ) = O(τ^(-b))` at `+∞` gives integrable
tails `τ ↦ (τ - u)^i h(τ)` on `(s, ∞)`, `s > 0`, whenever `i + 1 < b`
(`TauCeti.integrableOn_Ioi_sub_pow_smul`). For a locally integrable `h`, integrability of
`(τ - u)^j h(τ)` near `+∞` depends neither on `u` nor on the behaviour of `h` elsewhere, and passes
to all smaller powers (`TauCeti.integrableOn_Ioi_sub_pow_smul_of_integrableAtFilter`).

A locally integrable exponential weight with sufficient logarithmic growth is integrable on `ℝ`
(`TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_of_log_growth`).

A function continuous on `[a, ∞)` with `f(t) = O(t^r)` at `+∞` lies in `Lᵖ` on `(a, ∞)`
whenever `r p < -1` (`ContinuousOn.memLp_Ioi_of_isBigO_rpow`); if moreover `f` vanishes on
`(-∞, a)`, then it lies in `Lᵖ(ℝ)` (`ContinuousOn.memLp_of_forall_lt_eq_zero_of_isBigO_rpow`), in
particular for `r = -1` and `1 < p < ∞`
(`ContinuousOn.memLp_of_forall_lt_eq_zero_of_isBigO_inv`, and its reflection
`ContinuousOn.memLp_of_forall_gt_eq_zero_of_isBigO_inv` at `-∞`). On the other hand, for
`0 < p < ∞`, a function bounded below by a positive constant at `+∞` lies in no such `Lᵖ`
(`Asymptotics.IsBigO.not_memLp_Ioi`).
-/

public section

namespace MeasureTheory

open Asymptotics Filter Module Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] {f : E → F}

/-- A locally integrable function on a finite-dimensional real normed space which is
`O((1 + ‖x‖) ^ (-r))` at infinity, with `r` larger than the dimension, is integrable. -/
theorem LocallyIntegrable.integrable_of_isBigO_one_add_norm_rpow_neg
    (hf : LocallyIntegrable f μ) {r : ℝ} (hr : (finrank ℝ E : ℝ) < r)
    (ho : f =O[cocompact E] fun x ↦ (1 + ‖x‖) ^ (-r)) : Integrable f μ :=
  hf.integrable_of_isBigO_cocompact ho ((integrable_one_add_norm hr).integrableAtFilter _)

/-- If `w` is integrable on `s ⊆ [a, ∞)` and `h` is continuous on `[a, ∞)` and bounded at `+∞`
(`h =O[atTop] (1 : ℝ → ℝ)`), then `t ↦ w t • h t` is integrable on `s`. -/
theorem IntegrableOn.smul_of_continuousOn_of_isBigO_one {R E : Type*}
    [NormedRing R] [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
    {μ : Measure ℝ} {w : ℝ → R} {h : ℝ → E} {a : ℝ} {s : Set ℝ}
    (hw : IntegrableOn w s μ) (hs : s ⊆ Ici a)
    (hh_cont : ContinuousOn h (Ici a)) (hh_top : h =O[atTop] (1 : ℝ → ℝ)) :
    IntegrableOn (fun t ↦ w t • h t) s μ := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_principal.mp
    (hh_top.isBigO_principal_Ici_of_continuousOn hh_cont continuousOn_const fun _ _ ↦ by simp)
  exact hw.smul_bdd C ((hh_cont.aestronglyMeasurable measurableSet_Ici).mono_set hs)
    (ae_mono (Measure.restrict_mono hs le_rfl)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ by simpa using hC t ht))

end MeasureTheory

namespace Asymptotics

open _root_.Filter MeasureTheory Set

variable {α R E : Type*} [MeasurableSpace α] {μ : Measure α}
  [SeminormedAddGroup R] [SeminormedAddGroup E] [SMulZeroClass R E] [IsBoundedSMul R E]
  {ψ : α → R} {P Q : α → ℝ} {F : α → E}

/-- Almost everywhere domination `F = O(P)` and integrability of `P * Q * ‖ψ‖` give integrability
of the weighted norm `Q * ‖ψ • F‖` whenever it is almost everywhere strongly measurable. -/
theorem IsBigO.integrable_mul_norm_smul (hFP : F =O[ae μ] P)
    (hm : AEStronglyMeasurable (fun v ↦ Q v * ‖ψ v • F v‖) μ)
    (hΨ : Integrable (fun v ↦ P v * Q v * ‖ψ v‖) μ) :
    Integrable (fun v ↦ Q v * ‖ψ v • F v‖) μ := by
  obtain ⟨C, hC⟩ := (hFP.mul_norm_smul (Q := Q) (ψ := ψ)).bound
  exact Integrable.mono' (hΨ.norm.const_mul C) hm hC

/-- A locally integrable weighted norm `‖Q‖ * ‖ψ • F‖` on a closed ray is integrable there if
`F = O(P)` at infinity and `P * Q * ‖ψ‖` is integrable on some tail. -/
theorem IsBigO.integrableOn_mul_norm_smul_atTop [LinearOrder α] [TopologicalSpace α]
    [SecondCountableTopology α] [CompactIccSpace α] [IsMeasurablyGenerated (atTop (α := α))]
    {x : α} (hFP : F =O[atTop] P)
    (hloc : LocallyIntegrableOn (fun v ↦ ‖Q v‖ * ‖ψ v • F v‖) (Ici x) μ)
    (hΨ : IntegrableAtFilter (fun v ↦ P v * Q v * ‖ψ v‖) atTop μ) :
    IntegrableOn (fun v ↦ ‖Q v‖ * ‖ψ v • F v‖) (Ici x) μ := by
  refine hloc.integrableOn_of_isBigO_atTop ?_ hΨ
  simpa only [norm_mul, Real.norm_of_nonneg (norm_nonneg _)] using
    (hFP.mul_norm_smul (Q := Q) (ψ := ψ)).norm_left

end Asymptotics

namespace TauCeti

open Asymptotics Filter _root_.MeasureTheory Set
open scoped Topology ENNReal

/-- A locally integrable weighted factor with sufficient logarithmic growth is integrable,
including when the exponential coefficient is zero. -/
theorem integrable_one_add_abs_rpow_mul_exp_neg_of_log_growth {p a c : ℝ} {V : ℝ → ℝ}
    (ha : 0 ≤ a) (hq : p - a * c < -1)
    (hloc : LocallyIntegrable (fun x : ℝ => (1 + |x|) ^ p * Real.exp (-a * V x)) volume)
    (hGrowth : ∀ᶠ x in Filter.comap abs Filter.atTop, c * Real.log |x| ≤ V x) :
    Integrable (fun x : ℝ => (1 + |x|) ^ p * Real.exp (-a * V x)) volume := by
  let q : ℝ := p - a * c
  have hmajor : Integrable (fun x : ℝ => (1 + |x|) ^ q) volume := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < -q := by
      simp only [Module.finrank_self, Nat.cast_one]
      dsimp [q]
      linarith
    simpa only [Real.norm_eq_abs, neg_neg] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) hdim)
  have hbig : (fun x : ℝ => (1 + |x|) ^ p * Real.exp (-a * V x)) =O[Filter.comap abs atTop]
      (fun x : ℝ => (1 + |x|) ^ q) := by
    apply Asymptotics.IsBigO.of_bound (2 ^ max (a * c) 0)
    filter_upwards [hGrowth, Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop 1)]
      with x hxGrowth hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) q)]
    exact one_add_abs_rpow_mul_exp_neg_le ha hx hxGrowth
  rw [comap_abs_atTop, ← cocompact_eq_atBot_atTop] at hbig
  exact hloc.integrable_of_isBigO_cocompact hbig (hmajor.integrableAtFilter _)

/-- The two forms of the integrability hypothesis of Watson's lemma. If `q(t) = O(t^{a-1})` as
`t → 0+` with `a > 0`, then `t ↦ e^{-σt} q(t)` is integrable on `(0, ∞)` if and only if `q` is
locally integrable on `(0, ∞)` and `t ↦ e^{-σt} q(t)` is integrable on `(1, ∞)`. -/
theorem integrableOn_exp_neg_mul_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → E} {a σ : ℝ} (ha : 0 < a) (hq : q =O[𝓝[>] 0] fun t => t ^ (a - 1)) :
    IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0) ↔
      LocallyIntegrableOn q (Ioi 0) ∧ IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 1) := by
  refine ⟨fun h => ⟨?_, h.mono_set (Ioi_subset_Ioi zero_le_one)⟩, fun ⟨hloc, h1⟩ => ?_⟩
  · refine (h.locallyIntegrableOn.continuousOn_smul isOpen_Ioi.isLocallyClosed
      (g := fun t => Real.exp (σ * t)) (by fun_prop)).congr (Eventually.of_forall fun t => ?_)
    simp [smul_smul, ← Real.exp_add]
  have hloc' : LocallyIntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0) :=
    hloc.continuousOn_smul isOpen_Ioi.isLocallyClosed (by fun_prop)
  refine integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.2
    ⟨⟨Ioi 1, Ioi_mem_atTop 1, h1⟩, ?_, hloc'⟩
  have hexp : (fun t : ℝ => Real.exp (-σ * t)) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-σ * t)).tendsto 0).isBigO_one ℝ
      |>.mono nhdsWithin_le_nhds
  refine ((hexp.smul hq).congr_right fun t => one_smul ℝ _).integrableAtFilter
    ⟨Ioi 0, self_mem_nhdsWithin, hloc'.aestronglyMeasurable⟩
    ⟨Ioc 0 1, Ioc_mem_nhdsGT one_pos,
      (intervalIntegral.intervalIntegrable_rpow' (r := a - 1) (by linarith)).1⟩

/-- A function locally integrable on `(0, ∞)` and `O(t^(-b))` at `+∞`, times `(τ - u)^i` with
`i + 1 < b`, is integrable on `(s, ∞)` for `s > 0`. -/
theorem integrableOn_Ioi_sub_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hloc : LocallyIntegrableOn h (Ioi 0)) {b : ℝ}
    (hO : h =O[atTop] fun t ↦ t ^ (-b)) {i : ℕ} (hib : (i : ℝ) + 1 < b) {s : ℝ} (hs : 0 < s)
    (u : ℝ) : IntegrableOn (fun τ ↦ (τ - u) ^ i • h τ) (Ioi s) := by
  refine (LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun τ ↦ τ ^ ((i : ℝ) - b))
    ?_ ?_ (integrableAtFilter_rpow_atTop_iff.mpr (by linarith))).mono_set Ioi_subset_Ici_self
  · have hsub : Ici s ⊆ Ioi 0 := fun _ hτ ↦ hs.trans_le hτ
    exact (hloc.mono_set hsub).continuousOn_smul isClosed_Ici.isLocallyClosed
      ((continuous_id.sub continuous_const).pow i).continuousOn
  · have hlin : (fun τ : ℝ ↦ (τ - u) ^ i) =O[atTop] fun τ ↦ τ ^ i := by
      refine IsBigO.pow (IsBigO.of_bound 2 ?_) i
      filter_upwards [eventually_ge_atTop |u|, eventually_ge_atTop 0] with τ hτ hτ0
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ0]
      calc |τ - u| ≤ |τ| + |u| := abs_sub _ _
        _ ≤ 2 * τ := by rw [abs_of_nonneg hτ0]; linarith
    refine (hlin.smul hO).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    rw [smul_eq_mul, sub_eq_add_neg, Real.rpow_add hτ, Real.rpow_natCast]

/-- If `h` is locally integrable on `(0, ∞)` and `(τ - u)^j h(τ)` is integrable near `+∞` for one
`u`, then `(τ - v)^i h(τ)` is integrable on `(s, ∞)` for all `i ≤ j`, `s > 0` and `v`. -/
theorem integrableOn_Ioi_sub_pow_smul_of_integrableAtFilter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} (hloc : LocallyIntegrableOn h (Ioi 0)) {i j : ℕ} (hij : i ≤ j)
    {u : ℝ} (hint : IntegrableAtFilter (fun τ ↦ (τ - u) ^ j • h τ) atTop) {s : ℝ} (hs : 0 < s)
    (v : ℝ) : IntegrableOn (fun τ ↦ (τ - v) ^ i • h τ) (Ioi s) := by
  refine (LocallyIntegrableOn.integrableOn_of_isBigO_atTop ?_ ?_ hint).mono_set Ioi_subset_Ici_self
  · exact (hloc.mono_set fun _ hτ ↦ hs.trans_le hτ).continuousOn_smul isClosed_Ici.isLocallyClosed
      (by fun_prop)
  · refine IsBigO.smul ?_ (isBigO_refl h atTop)
    have hlin : (fun τ ↦ τ - v) =O[atTop] fun τ ↦ τ - u := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop v, eventually_ge_atTop (2 * u - v),
        eventually_ge_atTop u] with τ h₁ h₂ h₃
      rw [Real.norm_of_nonneg (sub_nonneg.2 h₁), Real.norm_of_nonneg (sub_nonneg.2 h₃)]
      linarith
    refine (hlin.pow i).trans (IsBigO.of_norm_eventuallyLE ?_)
    filter_upwards [eventually_ge_atTop (u + 1)] with τ hτ
    have hτ' : 1 ≤ τ - u := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ hτ' hij

/-- A function continuous on `[a, ∞)` with `f(t) = O(t^r)` at `+∞` lies in `Lᵖ` on `(a, ∞)`
whenever `r p < -1`. This condition forces `0 < p < ∞`, since `p.toReal = 0` otherwise. -/
theorem _root_.ContinuousOn.memLp_Ioi_of_isBigO_rpow {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a r : ℝ} {p : ℝ≥0∞} (hf : ContinuousOn f (Ici a))
    (hO : f =O[atTop] fun t ↦ t ^ r) (hrp : r * p.toReal < -1) :
    MemLp f p (volume.restrict (Ioi a)) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hrp; linarith
  have hp : p ≠ ∞ := by rintro rfl; simp at hrp; linarith
  refine (integrable_norm_rpow_iff
    ((hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hp0 hp).1 ?_
  refine (LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun t ↦ t ^ (r * p.toReal))
    ?_ ?_ (integrableAtFilter_rpow_atTop_iff.mpr hrp)).mono_set Ioi_subset_Ici_self
  · exact (hf.norm.rpow_const fun _ _ ↦ Or.inr ENNReal.toReal_nonneg).locallyIntegrableOn
      measurableSet_Ici
  · refine (hO.norm_left.rpow ENNReal.toReal_nonneg ?_).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht using Real.rpow_nonneg ht r
    · filter_upwards [eventually_ge_atTop 0] with t ht using (Real.rpow_mul ht r _).symm

/-- A function continuous on `[b, ∞)`, vanishing on `(-∞, b)` and `O(t^r)` at `+∞` lies in
`Lᵖ(ℝ)` whenever `r p < -1`. -/
theorem _root_.ContinuousOn.memLp_of_forall_lt_eq_zero_of_isBigO_rpow {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {b r : ℝ} (hc : ContinuousOn f (Ici b))
    (hb : ∀ t < b, f t = 0) (hO : f =O[atTop] fun t ↦ t ^ r) {p : ℝ≥0∞}
    (hrp : r * p.toReal < -1) : MemLp f p volume := by
  have hsupp : (Ici b).indicator f = f :=
    indicator_eq_self.2 fun t ht ↦ not_lt.1 fun htb ↦ ht (hb t htb)
  rw [← hsupp, memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet,
    ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact hc.memLp_Ioi_of_isBigO_rpow hO hrp

/-- A function continuous on `[b, ∞)`, vanishing on `(-∞, b)` and `O(t⁻¹)` at `+∞` lies in
`Lᵖ(ℝ)` for `1 < p < ∞`. -/
theorem _root_.ContinuousOn.memLp_of_forall_lt_eq_zero_of_isBigO_inv {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {b : ℝ} (hc : ContinuousOn f (Ici b))
    (hb : ∀ t < b, f t = 0) (hO : f =O[atTop] fun t ↦ t⁻¹) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p ≠ ∞) : MemLp f p volume := by
  refine hc.memLp_of_forall_lt_eq_zero_of_isBigO_rpow hb (r := -1) ?_ ?_
  · exact hO.trans_eventuallyEq
      ((eventually_gt_atTop 0).mono fun t _ ↦ (Real.rpow_neg_one t).symm)
  · have : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
    linarith

/-- A function continuous on `(-∞, b]`, vanishing on `(b, ∞)` and `O(t⁻¹)` at `-∞` lies in
`Lᵖ(ℝ)` for `1 < p < ∞`. -/
theorem _root_.ContinuousOn.memLp_of_forall_gt_eq_zero_of_isBigO_inv {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {b : ℝ} (hc : ContinuousOn f (Iic b))
    (hb : ∀ t > b, f t = 0) (hO : f =O[atBot] fun t ↦ t⁻¹) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p ≠ ∞) : MemLp f p volume := by
  have h : MemLp (fun t ↦ f (-t)) p volume := by
    refine ContinuousOn.memLp_of_forall_lt_eq_zero_of_isBigO_inv (b := -b)
      (hc.comp continuous_neg.continuousOn fun t (ht : -b ≤ t) ↦ neg_le.1 ht)
      (fun t ht ↦ hb _ (lt_neg.1 ht)) ?_ hp hp'
    simpa [Function.comp_def, inv_neg] using hO.comp_tendsto tendsto_neg_atTop_atBot
  simpa [Function.comp_def] using h.comp_measurePreserving (Measure.measurePreserving_neg volume)

/-- For `0 < p < ∞`, a function bounded below by a positive constant at `+∞`, in the sense that
`1 = O(f)`, does not lie in `Lᵖ` on any half-line `(a, ∞)`. -/
theorem _root_.Asymptotics.IsBigO.not_memLp_Ioi {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a : ℝ} {p : ℝ≥0∞} (hO : (fun _ ↦ (1 : ℝ)) =O[atTop] f) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ¬MemLp f p (volume.restrict (Ioi a)) := by
  intro hf
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  refine MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm (ε := C⁻¹ ^ p.toReal)
    (by positivity) a ?_ (hf.integrable_norm_rpow hp0 hp)
  filter_upwards [hC.bound] with t ht
  rw [norm_one] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by rwa [inv_le_iff_one_le_mul₀' hCpos])
    ENNReal.toReal_nonneg

end TauCeti
