/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bounded convergence in `L^q` and Hölder products

Multiplication by bounded functions is not continuous for convergence in the finite `Lʳ` norms
alone, and convergence in `L^∞` is too strong a demand on, for example, Sobolev maps with values in
a compact group at the critical exponent. The notion in between is
`TauCeti.BoundedTendstoLp q f f₀ l μ`: the limit `f₀` lies in `L^q`, the functions `f i` eventually
lie in `L^q` and are bounded there, and `f i → f₀` in `Lʳ` for every finite `r` with `1 ≤ r ≤ q`.
On a finite measure space it follows from convergence in `L^q`, and is equivalent to it for finite
`q ≥ 1` (`TauCeti.boundedTendstoLp_of_tendsto`). For `q = ∞` it is boundedness together with
convergence in one, equivalently every, finite `Lʳ`, `r ≥ 1`
(`TauCeti.boundedTendstoLp_top_of_tendsto`).

With this notion Hölder's inequality has a uniform statement that includes the exponent `∞`: if
`1/p + 1/q = 1/r`, bounded convergence in `Lᵖ` and in `L^q` of the factors gives bounded
convergence in `Lʳ` of the products (`TauCeti.BoundedTendstoLp.bilin`). The index filter is
arbitrary.

## Main results

* `TauCeti.BoundedTendstoLp`: bounded convergence in `L^q`.
* `TauCeti.BoundedTendstoLp.comp_tendsto`, `TauCeti.BoundedTendstoLp.mono_left`,
  `TauCeti.BoundedTendstoLp.mono_measure`: change of the index filter and of the measure.
* `TauCeti.BoundedTendstoLp.add`, `TauCeti.BoundedTendstoLp.neg`, `TauCeti.BoundedTendstoLp.sub`,
  `TauCeti.BoundedTendstoLp.clm_comp`: linear operations.
* `TauCeti.BoundedTendstoLp.comp_continuous`: composition with a continuous function preserves
  bounded convergence in `L^∞` on a finite measure space.
* `TauCeti.BoundedTendstoLp.bilin`: Hölder products of boundedly convergent families.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {α ι ι' : Type*} [MeasurableSpace α] {μ ν : Measure α} {l l₁ : Filter ι} {p q r : ℝ≥0∞}
  {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- **Bounded convergence in `L^q`.** The limit `f₀` lies in `L^q`, the functions `f i` eventually
lie in `L^q` and are bounded there, and `f i → f₀` in `Lʳ` for every finite `r` with `1 ≤ r ≤ q`.
For finite `q ≥ 1` the last condition includes convergence in `L^q`; for `q = ∞` convergence in
`L^∞` is not required, and for `q < 1` the condition is vacuous. -/
structure BoundedTendstoLp (q : ℝ≥0∞) (f : ι → α → E) (f₀ : α → E) (l : Filter ι)
    (μ : Measure α) : Prop where
  /-- The members of the family are eventually in `L^q`. -/
  memLp : ∀ᶠ i in l, MemLp (f i) q μ
  /-- The limit is in `L^q`. -/
  memLp_lim : MemLp f₀ q μ
  /-- The family is eventually bounded in `L^q`. -/
  exists_eLpNorm_le : ∃ C ≠ ∞, ∀ᶠ i in l, eLpNorm (f i) q μ ≤ C
  /-- The family converges in every finite `Lʳ`, `1 ≤ r ≤ q`. -/
  tendsto : ∀ r, 1 ≤ r → r ≤ q → r ≠ ∞ → Tendsto (fun i ↦ eLpNorm (f i - f₀) r μ) l (𝓝 0)

/-- A constant family in `L^q` converges boundedly. -/
theorem boundedTendstoLp_const {f : α → E} (hf : MemLp f q μ) :
    BoundedTendstoLp q (fun _ : ι ↦ f) f l μ where
  memLp := .of_forall fun _ ↦ hf
  memLp_lim := hf
  exists_eLpNorm_le := ⟨_, hf.eLpNorm_ne_top, .of_forall fun _ ↦ le_rfl⟩
  tendsto r _ _ _ := by simp [tendsto_const_nhds]

/-- Bounded convergence in `L^q` only depends on the almost everywhere classes. -/
theorem BoundedTendstoLp.congr_ae {f g : ι → α → E} {f₀ g₀ : α → E}
    (h : BoundedTendstoLp q f f₀ l μ) (hf : ∀ᶠ i in l, f i =ᵐ[μ] g i) (hf₀ : f₀ =ᵐ[μ] g₀) :
    BoundedTendstoLp q g g₀ l μ where
  memLp := by filter_upwards [h.memLp, hf] with i hi hi' using hi.ae_eq hi'
  memLp_lim := h.memLp_lim.ae_eq hf₀
  exists_eLpNorm_le := by
    obtain ⟨C, hC, hfC⟩ := h.exists_eLpNorm_le
    exact ⟨C, hC, by
      filter_upwards [hfC, hf] with i hi hi' using (eLpNorm_congr_ae hi').symm.trans_le hi⟩
  tendsto r h1 hrq hr :=
    (h.tendsto r h1 hrq hr).congr' (hf.mono fun _ hi ↦ eLpNorm_congr_ae (hi.sub hf₀))

/-- **Reindexing.** Bounded convergence in `L^q` along `l` gives bounded convergence along every
filter `l'` of the family reindexed by a map that tends to `l` along `l'`. -/
theorem BoundedTendstoLp.comp_tendsto {f : ι → α → E} {f₀ : α → E}
    (h : BoundedTendstoLp q f f₀ l μ) {l' : Filter ι'} {φ : ι' → ι} (hφ : Tendsto φ l' l) :
    BoundedTendstoLp q (fun i ↦ f (φ i)) f₀ l' μ where
  memLp := hφ.eventually h.memLp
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
  memLp := h.memLp.mono fun _ hi ↦ hi.mono_measure hν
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
  memLp := h.memLp.mono fun _ hi ↦ hi.mono_exponent hpq
  memLp_lim := h.memLp_lim.mono_exponent hpq
  exists_eLpNorm_le := by
    obtain ⟨c, hc⟩ := exists_eLpNorm_le_mul_eLpNorm_of_le (E := E) (μ := μ) hpq
    obtain ⟨C, hC, hfC⟩ := h.exists_eLpNorm_le
    exact ⟨c * C, by finiteness, hfC.mono fun i hi ↦ (hc _).trans (by gcongr)⟩
  tendsto r h1 hrp hr := h.tendsto r h1 (hrp.trans hpq) hr

/-- On a finite measure space, convergence in `L^q` of functions that are eventually in `L^q` is
bounded convergence. For finite `q ≥ 1` the two are equivalent, by
`TauCeti.BoundedTendstoLp.tendsto`; for `q = ∞` convergence in `L^∞` is stronger. -/
theorem boundedTendstoLp_of_tendsto {f : ι → α → E} {f₀ : α → E}
    (hf : ∀ᶠ i in l, MemLp (f i) q μ) (hf₀ : MemLp f₀ q μ)
    (h : Tendsto (fun i ↦ eLpNorm (f i - f₀) q μ) l (𝓝 0)) : BoundedTendstoLp q f f₀ l μ where
  memLp := hf
  memLp_lim := hf₀
  exists_eLpNorm_le := by
    have hq := ENNReal.LpAddConst_lt_top q
    have hf₀q := hf₀.eLpNorm_ne_top
    refine ⟨ENNReal.LpAddConst q * (1 + eLpNorm f₀ q μ), by finiteness, ?_⟩
    filter_upwards [h.eventually (ge_mem_nhds one_pos)] with i hi
    calc eLpNorm (f i) q μ = eLpNorm (f i - f₀ + f₀) q μ := by rw [sub_add_cancel]
      _ ≤ ENNReal.LpAddConst q * (1 + eLpNorm f₀ q μ) := (eLpNorm_add_le' q).trans (by gcongr)
  tendsto _ _ hrq _ := tendsto_eLpNorm_zero_of_exponent_le hrq h

/-- On a finite measure space, a family of functions that is eventually in `L^∞` and bounded there
and converges in `Lʳ` for one exponent `r ≥ 1` converges boundedly in `L^∞`, that is, it converges
in every finite `L^s`. -/
theorem boundedTendstoLp_top_of_tendsto (hr : 1 ≤ r) {f : ι → α → E} {f₀ : α → E}
    (hf : ∀ᶠ i in l, MemLp (f i) ∞ μ) (hf₀ : MemLp f₀ ∞ μ)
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

section CompContinuous

variable {f : ι → α → E} {f₀ : α → E} {g : E → F}

omit [IsFiniteMeasure μ] in
/-- A function in `L^∞` takes its values almost everywhere in the closed ball whose radius is any
finite bound of its norm. -/
private theorem ae_mem_closedBall_of_eLpNorm_top_le {w : α → E} {C : ℝ≥0∞} (hw : MemLp w ∞ μ)
    (hC : C ≠ ∞) (hwC : eLpNorm w ∞ μ ≤ C) :
    ∀ᵐ x ∂μ, w x ∈ Metric.closedBall (0 : E) C.toReal := by
  rw [eLpNorm_exponent_top hw.aestronglyMeasurable] at hwC
  filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := μ)] with x hx
  rw [mem_closedBall_zero_iff, ← toReal_eNorm]
  exact ENNReal.toReal_mono hC (hx.trans hwC)

omit [IsFiniteMeasure μ] in
/-- A continuous function on a proper space maps `L^∞` into `L^∞`. -/
theorem _root_.Continuous.comp_memLp_top [ProperSpace E] (hg : Continuous g) {w : α → E}
    (hw : MemLp w ∞ μ) : MemLp (fun x ↦ g (w x)) ∞ μ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E)
    (eLpNorm w ∞ μ).toReal).exists_bound_of_continuousOn hg.continuousOn
  exact memLp_top_of_bound (hg.comp_aestronglyMeasurable hw.aestronglyMeasurable) M
    ((ae_mem_closedBall_of_eLpNorm_top_le hw hw.eLpNorm_ne_top le_rfl).mono fun x hx ↦ hM _ hx)

omit [IsFiniteMeasure μ] in
/-- On a compact set a continuous function has a modulus of continuity of the form `ε + A t` for
every `ε > 0`. -/
private theorem exists_norm_sub_le_add_mul_norm_sub {K : Set E} (hK : IsCompact K)
    (hg : ContinuousOn g K) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a ∈ K, ∀ b ∈ K, ‖g a - g b‖ ≤ ε + A * ‖a - b‖ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg) ε hε
  refine ⟨2 * |M| / δ, by positivity, fun a ha b hb ↦ ?_⟩
  rcases lt_or_ge (dist a b) δ with hab | hab
  · have h1 := hgδ a ha b hb hab
    rw [dist_eq_norm] at h1
    exact h1.le.trans (le_add_of_nonneg_right (by positivity))
  · rw [dist_eq_norm] at hab
    refine ((norm_sub_le _ _).trans ?_).trans (le_add_of_nonneg_left hε.le)
    calc ‖g a‖ + ‖g b‖ ≤ 2 * |M| := by linarith [hM a ha, hM b hb, le_abs_self M]
      _ ≤ 2 * |M| / δ * ‖a - b‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        gcongr

/-- **Composition with a continuous function preserves bounded convergence in `L^∞`.** On a finite
measure space, if `f i → f₀` boundedly in `L^∞` with values in a proper space and `g` is continuous,
then `g ∘ f i → g ∘ f₀` boundedly in `L^∞`. -/
theorem BoundedTendstoLp.comp_continuous [ProperSpace E] (h : BoundedTendstoLp ∞ f f₀ l μ)
    (hg : Continuous g) : BoundedTendstoLp ∞ (fun i x ↦ g (f i x)) (fun x ↦ g (f₀ x)) l μ := by
  obtain ⟨C, hC, hfC⟩ := h.exists_eLpNorm_le
  set C' := C + eLpNorm f₀ ∞ μ
  have hC' : C' ≠ ∞ := ENNReal.add_ne_top.2 ⟨hC, h.memLp_lim.eLpNorm_ne_top⟩
  have hcpt := isCompact_closedBall (0 : E) C'.toReal
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hg.continuousOn
  have hball : ∀ᶠ i in l, ∀ᵐ x ∂μ, f i x ∈ Metric.closedBall (0 : E) C'.toReal := by
    filter_upwards [h.memLp, hfC] with i hi hi'
    exact ae_mem_closedBall_of_eLpNorm_top_le hi hC' (hi'.trans le_self_add)
  have hball₀ := ae_mem_closedBall_of_eLpNorm_top_le h.memLp_lim hC' le_add_self
  refine boundedTendstoLp_top_of_tendsto le_rfl
    (h.memLp.mono fun _ hi ↦ hg.comp_memLp_top hi) (hg.comp_memLp_top h.memLp_lim)
    ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, ?_⟩ ?_
  · filter_upwards [h.memLp, hball] with i hi hi'
    rw [eLpNorm_exponent_top (hg.comp_memLp_top hi).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (hi'.mono fun x hx ↦ hM _ hx)
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨ε, hε, hεη⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (measure_ne_top μ Set.univ) (ENNReal.half_pos hη.ne').ne'
  obtain ⟨A, hA, hgA⟩ := exists_norm_sub_le_add_mul_norm_sub hcpt hg.continuousOn
    (NNReal.coe_pos.2 hε)
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal A * eLpNorm (f i - f₀) 1 μ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h.tendsto 1 le_rfl le_top ENNReal.one_ne_top)
      (.inr ENNReal.ofReal_ne_top)
  filter_upwards [h.memLp, hball, hlim.eventually (ge_mem_nhds (ENNReal.half_pos hη.ne'))]
    with i hi hi' hiη
  have hm := (hi.sub h.memLp_lim).aestronglyMeasurable
  calc eLpNorm ((fun x ↦ g (f i x)) - fun x ↦ g (f₀ x)) 1 μ
      ≤ ∫⁻ x, (ε + ENNReal.ofReal A * ‖(f i - f₀) x‖ₑ) ∂μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm
          ((hg.comp_memLp_top hi).sub (hg.comp_memLp_top h.memLp_lim)).aestronglyMeasurable]
        refine lintegral_mono_ae ?_
        filter_upwards [hi', hball₀] with x hx hx₀
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add ε.coe_nonneg (mul_nonneg hA (norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hgA _ hx _ hx₀)
    _ = ε * μ Set.univ + ENNReal.ofReal A * eLpNorm (f i - f₀) 1 μ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_eNorm hm]
    _ ≤ η / 2 + η / 2 := by gcongr
    _ = η := ENNReal.add_halves η

end CompContinuous

end Finite

/-- Bounded convergence in `L^q` is compatible with addition. -/
theorem BoundedTendstoLp.add {f g : ι → α → E} {f₀ g₀ : α → E}
    (hf : BoundedTendstoLp q f f₀ l μ) (hg : BoundedTendstoLp q g g₀ l μ) :
    BoundedTendstoLp q (fun i ↦ f i + g i) (f₀ + g₀) l μ where
  memLp := by filter_upwards [hf.memLp, hg.memLp] with i hi hi' using hi.add hi'
  memLp_lim := hf.memLp_lim.add hg.memLp_lim
  exists_eLpNorm_le := by
    obtain ⟨C, hC, hfC⟩ := hf.exists_eLpNorm_le
    obtain ⟨C', hC', hgC⟩ := hg.exists_eLpNorm_le
    have hq := ENNReal.LpAddConst_lt_top q
    exact ⟨ENNReal.LpAddConst q * (C + C'), by finiteness, by
      filter_upwards [hfC, hgC] with i hi hi' using (eLpNorm_add_le' q).trans (by gcongr)⟩
  tendsto r h1 hrq hr := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hf.tendsto r h1 hrq hr).add (hg.tendsto r h1 hrq hr)) (fun _ ↦ zero_le)
      fun i ↦ ?_
    rw [add_sub_add_comm]
    exact eLpNorm_add_le h1

/-- Bounded convergence in `L^q` is compatible with negation. -/
theorem BoundedTendstoLp.neg {f : ι → α → E} {f₀ : α → E} (h : BoundedTendstoLp q f f₀ l μ) :
    BoundedTendstoLp q (fun i ↦ -f i) (-f₀) l μ where
  memLp := h.memLp.mono fun _ hi ↦ hi.neg
  memLp_lim := h.memLp_lim.neg
  exists_eLpNorm_le := by simpa only [eLpNorm_neg] using h.exists_eLpNorm_le
  tendsto r h1 hrq hr := by
    simpa only [← neg_sub', eLpNorm_neg] using h.tendsto r h1 hrq hr

/-- Bounded convergence in `L^q` is compatible with subtraction. -/
theorem BoundedTendstoLp.sub {f g : ι → α → E} {f₀ g₀ : α → E}
    (hf : BoundedTendstoLp q f f₀ l μ) (hg : BoundedTendstoLp q g g₀ l μ) :
    BoundedTendstoLp q (fun i ↦ f i - g i) (f₀ - g₀) l μ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A continuous linear map of the fibres preserves bounded convergence in `L^q`. -/
theorem BoundedTendstoLp.clm_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜 F] {f : ι → α → E} {f₀ : α → E} (h : BoundedTendstoLp q f f₀ l μ)
    (L : E →L[𝕜] F) : BoundedTendstoLp q (fun i x ↦ L (f i x)) (fun x ↦ L (f₀ x)) l μ where
  memLp := h.memLp.mono fun _ hi ↦ L.comp_memLp' hi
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
    filter_upwards [hfC, hf.memLp, hg.memLp] with i hi hfi hgi
    exact (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B (p := ∞) hfi.aestronglyMeasurable
      (hgi.sub hg.memLp_lim).aestronglyMeasurable).trans (by gcongr)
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
`1/p + 1/q = 1/r`. If `f i → f₀` boundedly in `Lᵖ` and `g i → g₀` boundedly in `L^q`,
then `B (f i, g i) → B (f₀, g₀)` boundedly in `Lʳ`. All exponents may be infinite. -/
theorem BoundedTendstoLp.bilin [IsFiniteMeasure μ] (B : E →L[𝕜] F →L[𝕜] G)
    [ENNReal.HolderTriple p q r] {f : ι → α → E} {f₀ : α → E} {g : ι → α → F}
    {g₀ : α → F} (hf : BoundedTendstoLp p f f₀ l μ) (hg : BoundedTendstoLp q g g₀ l μ) :
    BoundedTendstoLp r (fun i x ↦ B (f i x) (g i x)) (fun x ↦ B (f₀ x) (g₀ x)) l μ where
  memLp := by filter_upwards [hf.memLp, hg.memLp] with i hi hi' using B.memLp_of_bilin r hi hi'
  memLp_lim := B.memLp_of_bilin r hf.memLp_lim hg.memLp_lim
  exists_eLpNorm_le := by
    obtain ⟨C, hC, hfC⟩ := hf.exists_eLpNorm_le
    obtain ⟨C', hC', hgC⟩ := hg.exists_eLpNorm_le
    refine ⟨‖B‖ₑ * C * C', by finiteness, ?_⟩
    filter_upwards [hfC, hgC, hf.memLp, hg.memLp] with i hi hi' hfi hgi
    exact (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B (p := p) (q := q)
      hfi.aestronglyMeasurable hgi.aestronglyMeasurable).trans (by gcongr)
  tendsto s h1 hsr hs := by
    rcases eq_or_ne p ∞ with rfl | hp
    · obtain rfl : r = q := ENNReal.HolderTriple.unique ∞ q r q
      exact hf.tendsto_bilin_top_left B h1 hs (hg.mono_exponent hsr)
    rcases eq_or_ne q ∞ with rfl | hq
    · obtain rfl : r = p := ENNReal.HolderTriple.unique p ∞ r p
      exact hg.tendsto_bilin_top_left B.flip h1 hs (hf.mono_exponent hsr)
    · exact tendsto_eLpNorm_zero_of_exponent_le hsr <|
        B.tendsto_eLpNorm_bilin_sub hf.memLp_lim hg.memLp_lim
          (hf.tendsto p ((h1.trans hsr).trans (ENNReal.HolderTriple.le p q r)) le_rfl hp)
          (hg.tendsto q ((h1.trans hsr).trans (ENNReal.HolderTriple.le q p r)) le_rfl hq)

end Bilin

end TauCeti
