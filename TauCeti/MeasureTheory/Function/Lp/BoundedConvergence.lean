/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bounded convergence in `L^q` and Hölder products

Multiplication by bounded functions is not continuous for convergence in the finite `Lʳ` norms
alone, and convergence in `L^∞` is too strong a demand on, for example, Sobolev maps with values in
a compact group at the critical exponent. The notion in between is
`TauCeti.BoundedTendstoLp q f f₀ l μ`: the functions `f i` and `f₀` lie in `L^q`, the `f i` are
eventually bounded in `L^q`, and `f i → f₀` in `Lʳ` for every finite `r` with `1 ≤ r ≤ q`. On a
finite measure space it follows from convergence in `L^q`, `q ≥ 1`, and is equivalent to it for
finite `q` (`TauCeti.boundedTendstoLp_of_tendsto`). For `q = ∞` it is boundedness together with
convergence in one, equivalently every, finite `Lʳ`, `r ≥ 1`
(`TauCeti.boundedTendstoLp_top_of_tendsto`).

With this notion Hölder's inequality has a uniform statement that includes the exponent `∞`: if
`1/p + 1/q = 1/r`, bounded convergence in `Lᵖ` and in `L^q` of the factors gives bounded
convergence in `Lʳ` of the products (`TauCeti.BoundedTendstoLp.bilin`). The index filter is
arbitrary.

## Main results

* `ContinuousLinearMap.tendsto_eLpNorm_bilin_of_eLpNorm_top_le`: if the `h i` are bounded in `L^∞`
  and tend to `0` in `L¹`, then `B(h i, g) → 0` in `L^q` for every `g ∈ L^q`, `q < ∞`.
* `TauCeti.BoundedTendstoLp`: bounded convergence in `L^q`.
* `TauCeti.BoundedTendstoLp.comp_tendsto`, `TauCeti.BoundedTendstoLp.mono_left`,
  `TauCeti.BoundedTendstoLp.mono_measure`: change of the index filter and of the measure.
* `TauCeti.BoundedTendstoLp.add`, `TauCeti.BoundedTendstoLp.neg`, `TauCeti.BoundedTendstoLp.sub`,
  `TauCeti.BoundedTendstoLp.clm_comp`: linear operations.
* `TauCeti.BoundedTendstoLp.bilin`: Hölder products of boundedly convergent families.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- **Multiplication by a bounded family that tends to `0` in `L¹`.** Let `B` be a continuous
bilinear map and `g ∈ L^q` with `q < ∞`. If the functions `h i` are eventually bounded in `L^∞` and
tend to `0` in `L¹`, then `x ↦ B (h i x) (g x)` tends to `0` in `L^q`. The filter is arbitrary. -/
theorem ContinuousLinearMap.tendsto_eLpNorm_bilin_of_eLpNorm_top_le {α ι 𝕜 E F G : Type*}
    [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (B : E →L[𝕜] F →L[𝕜] G) {q : ℝ≥0∞} (hq : q ≠ ∞) {l : Filter ι}
    {h : ι → α → E} {C : ℝ≥0∞} (hC : C ≠ ∞) (hhC : ∀ᶠ i in l, eLpNorm (h i) ∞ μ ≤ C)
    (hh : Tendsto (fun i ↦ eLpNorm (h i) 1 μ) l (𝓝 0)) {g : α → F} (hg : MemLp g q μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ B (h i x) (g x)) q μ) l (𝓝 0) := by
  -- The statement is about functions `h : α → E` tending to `0` along a countably generated filter,
  -- so that it can be tested on sequences.
  suffices H : Tendsto (fun h : α → E ↦ eLpNorm (fun x ↦ B (h x) (g x)) q μ)
      (comap (fun h : α → E ↦ eLpNorm h 1 μ) (𝓝 0) ⊓ 𝓟 {h | eLpNorm h ∞ μ ≤ C}) (𝓝 0) from
    H.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 hh, tendsto_principal.2 hhC⟩)
  refine tendsto_of_subseq_tendsto fun u hu ↦ ?_
  obtain ⟨hu1, huC⟩ := tendsto_inf.1 hu
  replace hu1 : Tendsto (fun n ↦ eLpNorm (u n - 0) 1 μ) atTop (𝓝 0) := by
    simpa only [sub_zero, Function.comp_def] using tendsto_comap_iff.1 hu1
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hu1).exists_seq_tendsto_ae
  refine ⟨ns, ?_⟩
  have hbd := hns.tendsto_atTop.eventually (tendsto_principal.1 huC)
  have hlim := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (g := 0) hq
    (f := fun n x ↦ B (u (ns n) x) (g x)) (C := ‖B‖₊ * C.toNNReal)
    (hbd.mono fun n hn ↦ B.aestronglyMeasurable_comp₂
      (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hC hn)) hg.aestronglyMeasurable)
    hg (hbd.mono fun n hn ↦ ?_) (hae.mono fun x hx ↦ ?_)
  · simpa only [sub_zero] using hlim
  · have hm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hC hn)
    rw [mem_ofPred_eq, eLpNorm_exponent_top hm] at hn
    filter_upwards [ae_le_eLpNormEssSup (f := u (ns n)) (μ := μ)] with x hx
    rw [Pi.zero_apply, sub_zero, ENNReal.coe_mul, ENNReal.coe_toNNReal hC]
    calc ‖B (u (ns n) x) (g x)‖ₑ ≤ ‖B (u (ns n) x)‖ₑ * ‖g x‖ₑ := (B _).le_opENorm _
      _ ≤ ‖B‖ₑ * C * ‖g x‖ₑ := by
        gcongr
        exact (B.le_opENorm _).trans (by gcongr; exact hx.trans hn)
  · simpa [Function.comp_def] using ((B.flip (g x)).continuous.tendsto _).comp hx

namespace TauCeti

variable {α ι ι' : Type*} [MeasurableSpace α] {μ ν : Measure α} {l l₁ : Filter ι} {p q r : ℝ≥0∞}
  {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- **Bounded convergence in `L^q`.** The functions `f i` and `f₀` lie in `L^q`, the `f i` are
eventually bounded in `L^q`, and `f i → f₀` in `Lʳ` for every finite `r` with `1 ≤ r ≤ q`. For
finite `q ≥ 1` the last condition includes convergence in `L^q`; for `q = ∞` convergence in `L^∞` is
not required, and for `q < 1` the condition is vacuous. -/
structure BoundedTendstoLp (q : ℝ≥0∞) (f : ι → α → E) (f₀ : α → E) (l : Filter ι)
    (μ : Measure α) : Prop where
  /-- Every member of the family is in `L^q`. -/
  memLp : ∀ i, MemLp (f i) q μ
  /-- The limit is in `L^q`. -/
  memLp_lim : MemLp f₀ q μ
  /-- The family is eventually bounded in `L^q`. -/
  exists_eLpNorm_le : ∃ C ≠ ∞, ∀ᶠ i in l, eLpNorm (f i) q μ ≤ C
  /-- The family converges in every finite `Lʳ`, `1 ≤ r ≤ q`. -/
  tendsto : ∀ r, 1 ≤ r → r ≤ q → r ≠ ∞ → Tendsto (fun i ↦ eLpNorm (f i - f₀) r μ) l (𝓝 0)

/-- A constant family in `L^q` converges boundedly. -/
theorem boundedTendstoLp_const {f : α → E} (hf : MemLp f q μ) :
    BoundedTendstoLp q (fun _ : ι ↦ f) f l μ where
  memLp _ := hf
  memLp_lim := hf
  exists_eLpNorm_le := ⟨_, hf.eLpNorm_ne_top, .of_forall fun _ ↦ le_rfl⟩
  tendsto r _ _ _ := by simp [tendsto_const_nhds]

/-- Bounded convergence in `L^q` only depends on the almost everywhere classes. -/
theorem BoundedTendstoLp.congr_ae {f g : ι → α → E} {f₀ g₀ : α → E}
    (h : BoundedTendstoLp q f f₀ l μ) (hf : ∀ i, f i =ᵐ[μ] g i) (hf₀ : f₀ =ᵐ[μ] g₀) :
    BoundedTendstoLp q g g₀ l μ where
  memLp i := (h.memLp i).ae_eq (hf i)
  memLp_lim := h.memLp_lim.ae_eq hf₀
  exists_eLpNorm_le := by simpa only [eLpNorm_congr_ae (hf _)] using h.exists_eLpNorm_le
  tendsto r h1 hrq hr :=
    (h.tendsto r h1 hrq hr).congr fun i ↦ eLpNorm_congr_ae ((hf i).sub hf₀)

/-- **Reindexing.** Bounded convergence in `L^q` along `l` gives bounded convergence along every
filter `l'` of the family reindexed by a map that tends to `l` along `l'`. -/
theorem BoundedTendstoLp.comp_tendsto {f : ι → α → E} {f₀ : α → E}
    (h : BoundedTendstoLp q f f₀ l μ) {l' : Filter ι'} {φ : ι' → ι} (hφ : Tendsto φ l' l) :
    BoundedTendstoLp q (fun i ↦ f (φ i)) f₀ l' μ where
  memLp i := h.memLp (φ i)
  memLp_lim := h.memLp_lim
  exists_eLpNorm_le := by
    obtain ⟨C, hC, hfC⟩ := h.exists_eLpNorm_le
    exact ⟨C, hC, hφ.eventually hfC⟩
  tendsto r h1 hrq hr := (h.tendsto r h1 hrq hr).comp hφ

/-- Bounded convergence in `L^q` along a filter implies bounded convergence along every finer
filter. -/
theorem BoundedTendstoLp.mono_left {f : ι → α → E} {f₀ : α → E}
    (h : BoundedTendstoLp q f f₀ l μ) (hl : l₁ ≤ l) : BoundedTendstoLp q f f₀ l₁ μ :=
  h.comp_tendsto (φ := fun i ↦ i) hl

/-- Bounded convergence in `L^q` for a measure implies bounded convergence for every smaller
measure, for instance for the restriction to a smaller set. -/
theorem BoundedTendstoLp.mono_measure {f : ι → α → E} {f₀ : α → E}
    (h : BoundedTendstoLp q f f₀ l μ) (hν : ν ≤ μ) : BoundedTendstoLp q f f₀ l ν where
  memLp i := (h.memLp i).mono_measure hν
  memLp_lim := h.memLp_lim.mono_measure hν
  exists_eLpNorm_le := by
    obtain ⟨C, hC, hfC⟩ := h.exists_eLpNorm_le
    exact ⟨C, hC, hfC.mono fun i hi ↦ (eLpNorm_mono_measure (f i) hν).trans hi⟩
  tendsto r h1 hrq hr := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto r h1 hrq hr) (fun _ ↦ zero_le) fun i ↦ eLpNorm_mono_measure (f i - f₀) hν

section Finite

variable [IsFiniteMeasure μ]

/-- On a finite measure space, bounded convergence in `L^q` implies bounded convergence in `Lᵖ` for
every `p ≤ q`. -/
theorem BoundedTendstoLp.mono_exponent {f : ι → α → E} {f₀ : α → E}
    (h : BoundedTendstoLp q f f₀ l μ) (hpq : p ≤ q) : BoundedTendstoLp p f f₀ l μ where
  memLp i := (h.memLp i).mono_exponent hpq
  memLp_lim := h.memLp_lim.mono_exponent hpq
  exists_eLpNorm_le := by
    obtain ⟨c, hc⟩ := exists_eLpNorm_le_mul_eLpNorm_of_le (E := E) (μ := μ) hpq
    obtain ⟨C, hC, hfC⟩ := h.exists_eLpNorm_le
    exact ⟨c * C, by finiteness, hfC.mono fun i hi ↦ (hc _).trans (by gcongr)⟩
  tendsto r h1 hrp hr := h.tendsto r h1 (hrp.trans hpq) hr

/-- On a finite measure space and for `q ≥ 1`, convergence in `L^q` of functions in `L^q` is bounded
convergence. For finite `q` the two are equivalent, by `TauCeti.BoundedTendstoLp.tendsto`; for
`q = ∞` convergence in `L^∞` is stronger. -/
theorem boundedTendstoLp_of_tendsto (hq : 1 ≤ q) {f : ι → α → E} {f₀ : α → E}
    (hf : ∀ i, MemLp (f i) q μ) (hf₀ : MemLp f₀ q μ)
    (h : Tendsto (fun i ↦ eLpNorm (f i - f₀) q μ) l (𝓝 0)) : BoundedTendstoLp q f f₀ l μ where
  memLp := hf
  memLp_lim := hf₀
  exists_eLpNorm_le := by
    refine ⟨1 + eLpNorm f₀ q μ, by simpa using hf₀.eLpNorm_ne_top, ?_⟩
    filter_upwards [h.eventually (ge_mem_nhds one_pos)] with i hi
    calc eLpNorm (f i) q μ = eLpNorm (f i - f₀ + f₀) q μ := by rw [sub_add_cancel]
      _ ≤ 1 + eLpNorm f₀ q μ := (eLpNorm_add_le hq).trans (by gcongr)
  tendsto _ _ hrq _ := tendsto_eLpNorm_zero_of_exponent_le hrq h

/-- On a finite measure space, a family of functions in `L^∞` that is eventually bounded in `L^∞`
and converges in `Lʳ` for one exponent `r ≥ 1` converges boundedly in `L^∞`, that is, it converges
in every finite `L^s`. -/
theorem boundedTendstoLp_top_of_tendsto (hr : 1 ≤ r) {f : ι → α → E} {f₀ : α → E}
    (hf : ∀ i, MemLp (f i) ∞ μ) (hf₀ : MemLp f₀ ∞ μ)
    (hbd : ∃ C ≠ ∞, ∀ᶠ i in l, eLpNorm (f i) ∞ μ ≤ C)
    (h : Tendsto (fun i ↦ eLpNorm (f i - f₀) r μ) l (𝓝 0)) : BoundedTendstoLp ∞ f f₀ l μ where
  memLp := hf
  memLp_lim := hf₀
  exists_eLpNorm_le := hbd
  tendsto s hs1 _ hs := by
    obtain ⟨C, hC, hfC⟩ := hbd
    have hs0 : s ≠ 0 := (one_pos.trans_le hs1).ne'
    -- Interpolate between the bound in `L^∞` and the convergence in `L¹`.
    refine tendsto_eLpNorm_of_eventually_le_of_tendsto_eLpNorm (p₀ := ∞) (p₁ := 1)
      (θ := s⁻¹.toReal) (C := C + eLpNorm f₀ ∞ μ)
      ⟨ENNReal.toReal_pos (by simpa using hs) (by simpa using hs0), ?_⟩ ?_
      (by simpa [hC] using hf₀.eLpNorm_ne_top)
      (hfC.mono fun i hi ↦ (eLpNorm_sub_le le_top).trans (by gcongr))
      (tendsto_eLpNorm_zero_of_exponent_le hr h)
    · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 hs1)
    · rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hs0)]
      simp

end Finite

/-- Bounded convergence in `L^q`, `q ≥ 1`, is compatible with addition. -/
theorem BoundedTendstoLp.add (hq : 1 ≤ q) {f g : ι → α → E} {f₀ g₀ : α → E}
    (hf : BoundedTendstoLp q f f₀ l μ) (hg : BoundedTendstoLp q g g₀ l μ) :
    BoundedTendstoLp q (fun i ↦ f i + g i) (f₀ + g₀) l μ where
  memLp i := (hf.memLp i).add (hg.memLp i)
  memLp_lim := hf.memLp_lim.add hg.memLp_lim
  exists_eLpNorm_le := by
    obtain ⟨C, hC, hfC⟩ := hf.exists_eLpNorm_le
    obtain ⟨C', hC', hgC⟩ := hg.exists_eLpNorm_le
    exact ⟨C + C', by finiteness, by
      filter_upwards [hfC, hgC] with i hi hi' using (eLpNorm_add_le hq).trans (add_le_add hi hi')⟩
  tendsto r h1 hrq hr := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hf.tendsto r h1 hrq hr).add (hg.tendsto r h1 hrq hr)) (fun _ ↦ zero_le)
      fun i ↦ ?_
    rw [add_sub_add_comm]
    exact eLpNorm_add_le h1

/-- Bounded convergence in `L^q` is compatible with negation. -/
theorem BoundedTendstoLp.neg {f : ι → α → E} {f₀ : α → E} (h : BoundedTendstoLp q f f₀ l μ) :
    BoundedTendstoLp q (fun i ↦ -f i) (-f₀) l μ where
  memLp i := (h.memLp i).neg
  memLp_lim := h.memLp_lim.neg
  exists_eLpNorm_le := by simpa only [eLpNorm_neg] using h.exists_eLpNorm_le
  tendsto r h1 hrq hr := by
    simpa only [← neg_sub', eLpNorm_neg] using h.tendsto r h1 hrq hr

/-- Bounded convergence in `L^q`, `q ≥ 1`, is compatible with subtraction. -/
theorem BoundedTendstoLp.sub (hq : 1 ≤ q) {f g : ι → α → E} {f₀ g₀ : α → E}
    (hf : BoundedTendstoLp q f f₀ l μ) (hg : BoundedTendstoLp q g g₀ l μ) :
    BoundedTendstoLp q (fun i ↦ f i - g i) (f₀ - g₀) l μ := by
  simpa only [sub_eq_add_neg] using hf.add hq hg.neg

/-- A continuous linear map of the fibres preserves bounded convergence in `L^q`. -/
theorem BoundedTendstoLp.clm_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜 F] {f : ι → α → E} {f₀ : α → E} (h : BoundedTendstoLp q f f₀ l μ)
    (L : E →L[𝕜] F) : BoundedTendstoLp q (fun i x ↦ L (f i x)) (fun x ↦ L (f₀ x)) l μ where
  memLp i := L.comp_memLp' (h.memLp i)
  memLp_lim := L.comp_memLp' h.memLp_lim
  exists_eLpNorm_le := by
    obtain ⟨C, hC, hfC⟩ := h.exists_eLpNorm_le
    exact ⟨‖L‖ₑ * C, by finiteness, hfC.mono fun i hi ↦ L.eLpNorm_comp_le.trans (by gcongr)⟩
  tendsto r h1 hrq hr := by
    have hL : Tendsto (fun i ↦ ‖L‖ₑ * eLpNorm (f i - f₀) r μ) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (h.tendsto r h1 hrq hr) (.inr eNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ ↦ zero_le)
      fun i ↦ ?_
    simpa only [Pi.sub_def, map_sub] using L.eLpNorm_comp_le (u := f i - f₀) (p := r) (μ := μ)

section Bilin

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜 G]

/-- The case `p = ∞`, `q < ∞` of `TauCeti.BoundedTendstoLp.bilin`, for convergence in `L^q`. -/
private theorem BoundedTendstoLp.tendsto_bilin_top_left (B : E →L[𝕜] F →L[𝕜] G) (hq1 : 1 ≤ q)
    (hq : q ≠ ∞) {f : ι → α → E} {f₀ : α → E} {g : ι → α → F} {g₀ : α → F}
    (hf : BoundedTendstoLp ∞ f f₀ l μ) (hg : BoundedTendstoLp q g g₀ l μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ B (f i x) (g i x) - B (f₀ x) (g₀ x)) q μ) l (𝓝 0) := by
  obtain ⟨C, hC, hfC⟩ := hf.exists_eLpNorm_le
  -- `B fᵢ gᵢ - B f g = B fᵢ (gᵢ - g) + B (fᵢ - f) g`; the first term is bounded by Hölder.
  have h₁ : Tendsto (fun i ↦ eLpNorm (fun x ↦ B (f i x) ((g i - g₀) x)) q μ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (ENNReal.Tendsto.const_mul (a := ‖B‖ₑ * C) (hg.tendsto q hq1 le_rfl hq)
        (.inr (by finiteness)))) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hfC] with i hi
    exact (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B (p := ∞) (hf.memLp i).aestronglyMeasurable
      ((hg.memLp i).sub hg.memLp_lim).aestronglyMeasurable).trans (by gcongr)
  have h₂ : Tendsto (fun i ↦ eLpNorm (fun x ↦ B ((f i - f₀) x) (g₀ x)) q μ) l (𝓝 0) := by
    refine B.tendsto_eLpNorm_bilin_of_eLpNorm_top_le hq (C := C + eLpNorm f₀ ∞ μ)
      (by simpa [hC] using hf.memLp_lim.eLpNorm_ne_top) (hfC.mono fun i hi ↦ ?_)
      (hf.tendsto 1 le_rfl le_top ENNReal.one_ne_top) hg.memLp_lim
    exact (eLpNorm_sub_le le_top).trans (by gcongr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h₁.add h₂) (fun _ ↦ zero_le) fun i ↦ ?_
  refine (eLpNorm_congr_ae (.of_forall fun x ↦ ?_)).trans_le (eLpNorm_add_le hq1)
  simp only [Pi.add_apply, sub_add_sub_cancel]

/-- **Hölder products of boundedly convergent families.** On a finite measure space let
`1/p + 1/q = 1/r` with `r ≥ 1`. If `f i → f₀` boundedly in `Lᵖ` and `g i → g₀` boundedly in `L^q`,
then `B (f i, g i) → B (f₀, g₀)` boundedly in `Lʳ`. All exponents may be infinite. -/
theorem BoundedTendstoLp.bilin [IsFiniteMeasure μ] (B : E →L[𝕜] F →L[𝕜] G)
    [ENNReal.HolderTriple p q r] (hr : 1 ≤ r) {f : ι → α → E} {f₀ : α → E} {g : ι → α → F}
    {g₀ : α → F} (hf : BoundedTendstoLp p f f₀ l μ) (hg : BoundedTendstoLp q g g₀ l μ) :
    BoundedTendstoLp r (fun i x ↦ B (f i x) (g i x)) (fun x ↦ B (f₀ x) (g₀ x)) l μ where
  memLp i := B.memLp_of_bilin r (hf.memLp i) (hg.memLp i)
  memLp_lim := B.memLp_of_bilin r hf.memLp_lim hg.memLp_lim
  exists_eLpNorm_le := by
    obtain ⟨C, hC, hfC⟩ := hf.exists_eLpNorm_le
    obtain ⟨C', hC', hgC⟩ := hg.exists_eLpNorm_le
    refine ⟨‖B‖ₑ * C * C', by finiteness, ?_⟩
    filter_upwards [hfC, hgC] with i hi hi'
    exact (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B (p := p) (q := q)
      (hf.memLp i).aestronglyMeasurable (hg.memLp i).aestronglyMeasurable).trans (by gcongr)
  tendsto s h1 hsr hs := by
    rcases eq_or_ne p ∞ with rfl | hp
    · obtain rfl : r = q := ENNReal.HolderTriple.unique ∞ q r q
      exact hf.tendsto_bilin_top_left B h1 hs (hg.mono_exponent hsr)
    rcases eq_or_ne q ∞ with rfl | hq
    · obtain rfl : r = p := ENNReal.HolderTriple.unique p ∞ r p
      exact hg.tendsto_bilin_top_left B.flip h1 hs (hf.mono_exponent hsr)
    · exact tendsto_eLpNorm_zero_of_exponent_le hsr <|
        B.tendsto_eLpNorm_bilin_sub hf.memLp_lim hg.memLp_lim
          (hf.tendsto p (hr.trans (ENNReal.HolderTriple.le p q r)) le_rfl hp)
          (hg.tendsto q (hr.trans (ENNReal.HolderTriple.le q p r)) le_rfl hq)

end Bilin

end TauCeti
