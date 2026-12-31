/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Sets.Opens
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Uniform-integrability criteria and pseudometric Vitali convergence

For families of almost everywhere strongly measurable functions with values in a normed group, over
arbitrary measures, this file supplies norm-domination criteria for
`MeasureTheory.UniformIntegrable`, including its uniform `Lᵖ` bound: domination by another such
family, by one `Lᵖ` function, or in `p`-th power by an extended-real majorant with finite lower
integral, which need not be measurable. A criterion on the supremum of the family, countable or not,
follows from the last form. A uniform `Lᵠ` bound
also gives uniformly absolutely continuous `Lᵖ` integrals for every `p < q`. For nonnegative
real families over a finite measure, uniformly small upper-tail integrals also suffice.

For the Vitali convergence results, let `μ` be a finite measure on `X` and let `T n, T₀ : X → Y`
be almost-everywhere strongly measurable maps into a pseudometric space; no measurable structure
on `Y` is involved. Mathlib's Vitali convergence theorem
`MeasureTheory.tendstoInMeasure_iff_tendsto_Lp_finite` characterises `Lᵖ` convergence of
vector-valued functions as convergence in measure together with uniform
integrability. This file transports it to `Y`-valued maps through the real-valued distances: for
`1 ≤ p < ∞` and maps with finite `p`-th moment about a basepoint `y₀`, the distances
`dist (T n x) (T₀ x)` converge to `0` in `Lᵖ(μ)` exactly when `T n` converges to `T₀` in measure
and the family `dist (T n ·) y₀` is uniformly integrable in `Lᵖ(μ)`.

The uniform integrability of `dist (T n ·) y₀` does not depend on the basepoint `y₀`: by the
triangle inequality, changing the basepoint changes each distance by at most the constant
`dist y₀ y₁`, and constants are uniformly integrable over a finite measure. Uniform integrability is
Mathlib's `MeasureTheory.UnifIntegrable`, the predicate its Vitali theorem uses. Mathlib's stronger
`MeasureTheory.UniformIntegrable` adds a uniform `Lᵖ` bound on the family. The convergence theorem
is stated with either predicate: when the `Lᵖ` convergence of the distances is assumed, the
convergent sequence of their finite `Lᵖ` norms is bounded, and this bound upgrades
`MeasureTheory.UnifIntegrable` to `MeasureTheory.UniformIntegrable`.

## Main statements

* `MeasureTheory.unifIntegrable_of_eLpNorm_le` — a uniform `Lᵠ` bound gives uniformly
  absolutely continuous `Lᵖ` integrals for `p < q`, on arbitrary measures;
* `MeasureTheory.uniformIntegrable_of_eLpNorm_le` — on finite measures, the same bound
  also gives a uniform `Lᵖ` bound;
* `MeasureTheory.UniformIntegrable.ae_mono` — uniform integrability, including a uniform `Lᵖ`
  bound, passes to a family dominated almost everywhere in norm, even with a different codomain;
* `MeasureTheory.UniformIntegrable.eventually_forall_eLpNorm_sub_indicator_le` — truncating the
  members of a uniformly integrable family at a large level `R` changes them little in `Lᵖ`,
  uniformly over the family;
* `MeasureTheory.MemLp.uniformIntegrable_of_eNorm_le` — a family dominated almost everywhere
  in norm by one `Lᵖ` function is uniformly integrable, with a uniform `Lᵖ` bound;
* `TauCeti.uniformIntegrable_of_eNorm_rpow_le_of_lintegral_lt_top` — for a family of almost
  everywhere strongly measurable functions and `1 ≤ p < ∞`, domination of the `p`-th powers of the
  norms by an extended-real majorant with finite lower integral, which need not be measurable, gives
  uniform integrability and a uniform `Lᵖ` bound;
* `TauCeti.uniformIntegrable_of_eNorm_le_of_integrable` — a family of almost everywhere strongly
  measurable functions dominated almost everywhere in norm by one integrable extended-real majorant
  is uniformly integrable, with a uniform `L¹` bound;
* `TauCeti.uniformIntegrable_of_lintegral_iSup_eNorm_rpow_lt_top` — a family, countable or not, of
  almost everywhere strongly measurable functions, for which the supremum of the `p`-th powers of
  the norms has finite lower integral, is uniformly integrable with a uniform `Lᵖ` bound, for
  `1 ≤ p < ∞`;
* `MeasureTheory.uniformIntegrable_of_forall_exists_eLpNorm_sub_le` — a family that is
  approximated in `Lᵖ`, uniformly and up to every `ε > 0`, by uniformly integrable families is
  uniformly integrable;
* `MeasureTheory.UniformIntegrable.comp` — uniform integrability passes to reindexed families;
* `MeasureTheory.UniformIntegrable.add` — the sum of two uniformly integrable families is
  uniformly integrable, with a uniform `Lᵖ` bound;
* `MeasureTheory.UniformIntegrable.neg`, `MeasureTheory.UniformIntegrable.sub`,
  `MeasureTheory.UniformIntegrable.const_smul`, `MeasureTheory.UniformIntegrable.indicator` —
  uniform integrability, including a uniform `Lᵖ` bound, passes to termwise negatives, differences,
  multiples by one scalar and restrictions to one set;
* `TauCeti.uniformIntegrable_of_setIntegral_le` — over a finite measure, a family of
  nonnegative integrable real functions with uniformly small upper-tail integrals is uniformly
  integrable;
* `TauCeti.memLp_dist_of_memLp_dist` — two maps whose distances to a common reference map have
  finite `p`-th moment have a distance with finite `p`-th moment;
* `TauCeti.eLpNorm_dist_le_eLpNorm_dist_add`, `MeasureTheory.UnifIntegrable.dist_of_memLp_dist`
  and `MeasureTheory.UniformIntegrable.dist_of_memLp_dist` — the triangle inequality lifted to
  `Lᵖ` norms of distances and to uniform integrability, with and without the uniform `Lᵖ` bound;
* `TauCeti.unifIntegrable_dist_iff_dist` and `TauCeti.uniformIntegrable_dist_iff_dist` — uniform
  integrability of the distances to a basepoint does not depend on the basepoint;
* `TauCeti.tendsto_eLpNorm_dist_iff_tendstoInMeasure_and_unifIntegrable` — **Vitali's theorem
  for maps into a pseudometric space**: for `1 ≤ p < ∞`, `Lᵖ` convergence of `dist (T n ·) (T₀ ·)`
  to `0` is convergence in measure together with uniform integrability of `dist (T n ·) y₀`;
* `TauCeti.tendsto_eLpNorm_dist_iff_tendstoInMeasure_and_uniformIntegrable` — the same with
  `MeasureTheory.UniformIntegrable`, which also records the uniform `Lᵖ` bound;
* `TauCeti.uniformIntegrable_restrict_coe_opens_top` — restricting the measure to `(⊤ : Opens α)`
  leaves `UniformIntegrable` unchanged without rewriting inside the family.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, second edition, Birkhäuser 2008, Lemma 5.4.1, whose `Lᵖ` refinement is
  the statement proved here.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- The errors of the truncations `f i 1_{‖f i‖ ≤ R}` of a uniformly integrable family are small in
`Lᵖ` for large `R`, uniformly over the family. -/
theorem MeasureTheory.UniformIntegrable.eventually_forall_eLpNorm_sub_indicator_le
    {α β ι : Type*} [MeasurableSpace α] [NormedAddCommGroup β] {μ : Measure α} {p : ℝ≥0∞}
    {f : ι → α → β} (hf : UniformIntegrable f p μ) (hp : p ≠ 0) (hp_top : p ≠ ∞) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ i, eLpNorm (f i - {x | ‖f i x‖ ≤ R}.indicator (f i)) p μ ≤ ε := by
  obtain ⟨C, hC⟩ := hf.spec hp hp_top hε
  filter_upwards [eventually_ge_atTop (C : ℝ)] with R hR i
  have hfi := hf.aestronglyMeasurable i
  refine (eLpNorm_mono (hfi.sub (hfi.indicator₀
    (nullMeasurableSet_le hfi.norm.aemeasurable aemeasurable_const))) fun x ↦ ?_).trans (hC i)
  by_cases h : ‖f i x‖ ≤ R
  · simp [h]
  · have hCx : C ≤ ‖f i x‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hR.trans (not_le.1 h).le
    simp [h, hCx]

/-- Uniform integrability, including a uniform `Lᵖ` bound, passes to an almost everywhere
norm-dominated family. The two families may take values in different normed groups. -/
theorem MeasureTheory.UniformIntegrable.ae_mono {α β γ ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] [NormedAddCommGroup γ]
    {μ : Measure α} {p : ℝ≥0∞} {D : ι → α → γ} {V : ι → α → β}
    (hUI : UniformIntegrable D p μ) (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hle : ∀ i, ∀ᵐ x ∂μ, ‖V i x‖ₑ ≤ ‖D i x‖ₑ) : UniformIntegrable V p μ := by
  constructor
  · refine unifIntegrable_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff.1 hUI.unifIntegrable ε hε
    refine ⟨δ, hδ, fun i s hs ↦ ?_⟩
    exact (eLpNorm_mono_eNorm_ae (hV i).restrict
      ((hle i).filter_mono ae_restrict_le)).trans (hbound i s hs)
  · exact lt_of_le_of_lt (iSup_le fun i ↦ (eLpNorm_mono_eNorm_ae (hV i) (hle i)).trans
      (le_iSup (fun i ↦ eLpNorm (D i) p μ) i)) hUI.iSup_eLpNorm_lt

/-- A family that can be approximated in `Lᵖ`, uniformly and up to every `ε > 0`, by uniformly
integrable families is uniformly integrable, including the uniform `Lᵖ` bound. All exponents and
arbitrary measures are allowed. -/
theorem MeasureTheory.uniformIntegrable_of_forall_exists_eLpNorm_sub_le {α β ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] {μ : Measure α} {p : ℝ≥0∞} {f : ι → α → β}
    (h : ∀ ε > 0, ∃ g : ι → α → β, UniformIntegrable g p μ ∧ ∀ i, eLpNorm (f i - g i) p μ ≤ ε) :
    UniformIntegrable f p μ := by
  have hle (g : ι → α → β) (i : ι) (s : Set α) : eLpNorm (f i) p (μ.restrict s) ≤
      p.LpAddConst * (eLpNorm (f i - g i) p μ + eLpNorm (g i) p (μ.restrict s)) := by
    calc eLpNorm (f i) p (μ.restrict s) = eLpNorm (f i - g i + g i) p (μ.restrict s) := by
          rw [sub_add_cancel]
      _ ≤ p.LpAddConst * (eLpNorm (f i - g i) p (μ.restrict s) + eLpNorm (g i) p (μ.restrict s)) :=
          eLpNorm_add_le' p
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  constructor
  · refine unifIntegrable_iff.2 fun ε hε ↦ ?_
    have hε' : 0 < ε / p.LpAddConst / 2 :=
      ENNReal.half_pos (ENNReal.div_pos hε.ne' p.LpAddConst_lt_top.ne).ne'
    obtain ⟨g, hg, hfg⟩ := h _ hε'
    obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff.1 hg.unifIntegrable _ hε'
    refine ⟨δ, hδ, fun i s hs ↦ (hle g i s).trans ?_⟩
    grw [hfg i, hbound i s hs, ENNReal.add_halves, ENNReal.mul_div_le]
  · obtain ⟨g, hg, hfg⟩ := h 1 one_pos
    refine (iSup_le fun i ↦ ?_).trans_lt (ENNReal.mul_lt_top p.LpAddConst_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hg.iSup_eLpNorm_lt⟩))
    have := hle g i univ
    rw [Measure.restrict_univ] at this
    grw [this, hfg i, le_iSup (fun i ↦ eLpNorm (g i) p μ) i]

/-- Uniform integrability, including a uniform `Lᵖ` bound, passes to a reindexed family. -/
protected theorem MeasureTheory.UniformIntegrable.comp {α β ι ι' : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} {p : ℝ≥0∞} {f : ι → α → β} (g : ι' → ι)
    (hf : UniformIntegrable f p μ) : UniformIntegrable (f ∘ g) p μ :=
  ⟨hf.unifIntegrable.comp g,
    (iSup_comp_le (fun i ↦ eLpNorm (f i) p μ) g).trans_lt hf.iSup_eLpNorm_lt⟩

/-- The sum of two uniformly integrable families is uniformly integrable, including the uniform
`Lᵖ` bound. All exponents and arbitrary measures are allowed. -/
protected theorem MeasureTheory.UniformIntegrable.add {α β ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} {p : ℝ≥0∞} {f g : ι → α → β}
    (hf : UniformIntegrable f p μ) (hg : UniformIntegrable g p μ) :
    UniformIntegrable (f + g) p μ := by
  refine ⟨hf.unifIntegrable.add hg.unifIntegrable, lt_of_le_of_lt (iSup_le fun i ↦ ?_)
    (ENNReal.mul_lt_top p.LpAddConst_lt_top
      (ENNReal.add_lt_top.2 ⟨hf.iSup_eLpNorm_lt, hg.iSup_eLpNorm_lt⟩))⟩
  refine (eLpNorm_add_le' p).trans ?_
  gcongr
  exacts [le_iSup (fun i ↦ eLpNorm (f i) p μ) i, le_iSup (fun i ↦ eLpNorm (g i) p μ) i]

/-- Uniform integrability, including a uniform `Lᵖ` bound, passes to differences of families. -/
protected theorem MeasureTheory.UniformIntegrable.sub {α β ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} {p : ℝ≥0∞} {f g : ι → α → β}
    (hf : UniformIntegrable f p μ) (hg : UniformIntegrable g p μ) :
    UniformIntegrable (f - g) p μ := by
  rw [sub_eq_add_neg]
  exact hf.add ⟨hg.unifIntegrable.neg, by
    simpa only [Pi.neg_apply, eLpNorm_neg] using hg.iSup_eLpNorm_lt⟩

namespace MeasureTheory.UniformIntegrable

variable {α β ι : Type*} [MeasurableSpace α] [NormedAddCommGroup β] {μ : Measure α} {p : ℝ≥0∞}
  {f : ι → α → β}

/-- The termwise negative of a uniformly integrable family is uniformly integrable. -/
protected theorem neg (hf : UniformIntegrable f p μ) : UniformIntegrable (-f) p μ :=
  ⟨hf.unifIntegrable.neg, by simpa only [Pi.neg_apply, eLpNorm_neg] using hf.iSup_eLpNorm_lt⟩

/-- Multiplying every member of a uniformly integrable family by one scalar gives a uniformly
integrable family. -/
protected theorem const_smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 β]
    [IsBoundedSMul 𝕜 β] (hf : UniformIntegrable f p μ) (c : 𝕜) :
    UniformIntegrable (c • f) p μ := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) hf.unifIntegrable (.inr eNorm_ne_top))
    (fun _ ↦ zero_le) fun ε ↦ ?_, ?_⟩
  · simp only [ENNReal.mul_iSup]
    exact iSup_mono fun i ↦ iSup₂_mono fun s _ ↦ eLpNorm_const_smul_le
  · refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (eNorm_lt_top (x := c)) hf.iSup_eLpNorm_lt)
    rw [ENNReal.mul_iSup]
    exact iSup_mono fun i ↦ eLpNorm_const_smul_le

/-- Restricting every member of a uniformly integrable family to one null-measurable set gives a
uniformly integrable family. -/
protected theorem indicator (hf : UniformIntegrable f p μ) {s : Set α}
    (hs : NullMeasurableSet s μ) : UniformIntegrable (fun i ↦ s.indicator (f i)) p μ :=
  ⟨hf.unifIntegrable.indicator hs, (iSup_mono fun i ↦ eLpNorm_indicator_le (f i) hs).trans_lt
    hf.iSup_eLpNorm_lt⟩

end MeasureTheory.UniformIntegrable

/-- A family dominated almost everywhere in norm by one `Lᵖ` function is uniformly integrable
in `Lᵖ`, including a uniform bound on its `Lᵖ` norms, for `1 ≤ p < ∞`. -/
theorem MeasureTheory.MemLp.uniformIntegrable_of_eNorm_le {α β γ ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] [NormedAddCommGroup γ]
    {μ : Measure α} {p : ℝ≥0∞} {D : α → γ} {V : ι → α → β}
    (hD : MemLp D p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hle : ∀ i, ∀ᵐ x ∂μ, ‖V i x‖ₑ ≤ ‖D x‖ₑ) : UniformIntegrable V p μ :=
  (uniformIntegrable_const hp hp_top hD).ae_mono hV hle

/-- A family uniformly bounded in `Lᵠ` has uniformly absolutely continuous `Lᵖ` integrals
when `p < q`. Neither finiteness of the measure nor `q < ∞` is required. -/
theorem MeasureTheory.unifIntegrable_of_eLpNorm_le {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α} {p q C : ℝ≥0∞} {u : ι → α → E}
    (hpq : p < q) (hC : C ≠ ∞)
    (h : ∀ i, eLpNorm (u i) q ν ≤ C) :
    UnifIntegrable u p ν := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine unifIntegrable_iff.2 fun ε hε ↦ ⟨1, one_pos, fun i s _ ↦ ?_⟩
    have hi : MemLp (u i) q ν :=
      (memLp_iff_eLpNorm_of_pos (zero_le.trans_lt hpq)).mpr ((h i).trans_lt hC.lt_top)
    rw [eLpNorm_exponent_zero hi.aestronglyMeasurable.restrict]
    exact hε.le
  have hp := pos_iff_ne_zero.mpr hp0
  have hp' : p ≠ ∞ := (hpq.trans_le le_top).ne
  have hpos : 0 < 1 / p.toReal - 1 / q.toReal := by
    by_cases hq : q = ∞
    · simp [hq, ENNReal.toReal_pos hp.ne' hp']
    · exact sub_pos.2 (one_div_lt_one_div_of_lt (ENNReal.toReal_pos hp.ne' hp')
        ((ENNReal.toReal_lt_toReal hp' hq).2 hpq))
  have hlim : Tendsto (fun t : ℝ≥0∞ ↦ C * t ^ (1 / p.toReal - 1 / q.toReal)) (𝓝 0) (𝓝 0) := by
    have ht := (ENNReal.continuous_rpow_const (y := 1 / p.toReal - 1 / q.toReal)).continuousAt
      (x := (0 : ℝ≥0∞))
    have hm := ENNReal.Tendsto.const_mul (a := C) ht (Or.inr hC)
    simpa only [ENNReal.zero_rpow_of_pos hpos, mul_zero] using hm
  refine unifIntegrable_iff.2 fun ε hε ↦ ?_
  have hev := ENNReal.tendsto_nhds_zero.1 hlim ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.1 hev
  refine ⟨δ, hδ, fun i s hsmall ↦ ?_⟩
  have hLp : MemLp (u i) q ν :=
      (memLp_iff_eLpNorm_of_pos (zero_le.trans_lt hpq)).mpr ((h i).trans_lt hC.lt_top)
  calc
    eLpNorm (u i) p (ν.restrict s) ≤
        eLpNorm (u i) q (ν.restrict s) * (ν s) ^ (1 / p.toReal - 1 / q.toReal) := by
      rw [← Measure.restrict_apply_univ]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le hLp.aestronglyMeasurable.restrict
    _ ≤ C * (ν s) ^ (1 / p.toReal - 1 / q.toReal) :=
      mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (h i)) le_rfl
    _ ≤ ε := hδε (x := ν s) hsmall

/-- On a finite measure space a uniform `Lᵠ` bound gives uniform integrability in `Lᵖ`,
including a uniform `Lᵖ` bound, whenever `p < q`. The case `q = ∞` is allowed. -/
theorem MeasureTheory.uniformIntegrable_of_eLpNorm_le {α β ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ι → α → β} {p q C : ℝ≥0∞} (hpq : p < q) (hC : C ≠ ∞)
    (hbound : ∀ i, eLpNorm (f i) q μ ≤ C) : UniformIntegrable f p μ := by
  refine ⟨unifIntegrable_of_eLpNorm_le hpq hC hbound, ?_⟩
  have hf i : AEStronglyMeasurable (f i) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top ((hbound i).trans_lt hC.lt_top).ne
  rcases eq_zero_or_pos p with rfl | hp
  · exact lt_of_le_of_lt (iSup_le fun i ↦ (eLpNorm_exponent_zero (hf i)).le)
      ENNReal.zero_lt_top
  have ha : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    rw [sub_nonneg, one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hp.ne') (ENNReal.inv_le_inv.2 hpq.le)
  refine lt_of_le_of_lt (iSup_le fun i ↦ ?_)
    (ENNReal.mul_lt_top hC.lt_top
      (ENNReal.rpow_lt_top_of_nonneg ha (measure_lt_top μ univ).ne))
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le (hf i)).trans
    (mul_le_mul' (hbound i) le_rfl)

namespace TauCeti

/-- A family of almost everywhere nonnegative integrable real functions on a finite measure
space is uniformly integrable when its integrals over the upper tails `{C ≤ f i}` are uniformly
small for large `C`. This is the real-integral form of `MeasureTheory.uniformIntegrable_of`. -/
theorem uniformIntegrable_of_setIntegral_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hnn : ∀ i, 0 ≤ᵐ[μ] f i)
    (h : ∀ ε > 0, ∃ C : ℝ, ∀ i, ∫ x in {x | C ≤ f i x}, f i x ∂μ ≤ ε) :
    UniformIntegrable f 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun i ↦ (hf i).aestronglyMeasurable)
    fun ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨0, fun _ ↦ le_top⟩
  obtain ⟨C, hC⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
  refine ⟨C.toNNReal, fun i ↦ ?_⟩
  set T := {x | C ≤ f i x}
  have hT : NullMeasurableSet T μ :=
    nullMeasurableSet_le aemeasurable_const (hf i).aemeasurable
  calc eLpNorm ({x | C.toNNReal ≤ ‖f i x‖₊}.indicator (f i)) 1 μ
      = ∫⁻ x, ‖{x | C.toNNReal ≤ ‖f i x‖₊}.indicator (f i) x‖ₑ ∂μ :=
        eLpNorm_one_eq_lintegral_eNorm ((hf i).aestronglyMeasurable.indicator₀
          (nullMeasurableSet_le aemeasurable_const (hf i).aemeasurable.nnNorm))
    _ ≤ ∫⁻ x, T.indicator (fun x ↦ ENNReal.ofReal (f i x)) x ∂μ := by
        refine lintegral_mono_ae ((hnn i).mono fun x hx ↦ ?_)
        by_cases hxS : x ∈ {x | C.toNNReal ≤ ‖f i x‖₊}
        · have hxT : x ∈ T := by
            have hle : (C.toNNReal : ℝ) ≤ ‖f i x‖ := by
              simpa [← NNReal.coe_le_coe, coe_nnNorm] using hxS
            rw [Real.norm_of_nonneg hx] at hle
            exact (Real.le_coe_toNNReal C).trans hle
          rw [indicator_of_mem hxS, indicator_of_mem hxT, Real.eNorm_eq_ofReal hx]
        · rw [indicator_of_notMem hxS, eNorm_zero]
          exact bot_le
    _ = ∫⁻ x in T, ENNReal.ofReal (f i x) ∂μ := lintegral_indicator₀ hT _
    _ = ENNReal.ofReal (∫ x in T, f i x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hf i).integrableOn
          (ae_restrict_of_ae (hnn i))).symm
    _ ≤ ε := (ENNReal.ofReal_le_ofReal (hC i)).trans (ENNReal.ofReal_toReal hε_top).le

/-- A family of almost everywhere strongly measurable functions, whose `p`-th powers of norms are
dominated almost everywhere by an extended-real majorant with finite lower integral, is uniformly
integrable with a uniform `Lᵖ` bound, for `1 ≤ p < ∞`. The majorant need not be measurable, the
measure need not be finite, and the index type may be arbitrary. -/
theorem uniformIntegrable_of_eNorm_rpow_le_of_lintegral_lt_top {α β ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] {μ : Measure α} {p : ℝ≥0∞}
    {V : ι → α → β} {G : α → ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hV : ∀ i, AEStronglyMeasurable (V i) μ) (hfin : ∫⁻ x, G x ∂μ < ∞)
    (hle : ∀ i, ∀ᵐ x ∂μ, ‖V i x‖ₑ ^ p.toReal ≤ G x) : UniformIntegrable V p μ := by
  -- A measurable minorant `g` of `G` with the same integral dominates almost everywhere every
  -- measurable minorant of `G`, in particular the `p`-th power of the norm of each `V i`.
  obtain ⟨g, hg, hgG, hg_eq⟩ := exists_measurable_le_lintegral_eq (μ := μ) G
  have hle_g (i : ι) : ∀ᵐ x ∂μ, ‖V i x‖ₑ ^ p.toReal ≤ g x := by
    have hmax : g =ᵐ[μ] fun x ↦ max (g x) (‖V i x‖ₑ ^ p.toReal) :=
      ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun _ ↦ le_max_left _ _) (hg_eq ▸ hfin.ne)
        (hg.aemeasurable.max ((hV i).eNorm.pow_const _)) <|
        hg_eq ▸ lintegral_mono_ae ((hle i).mono fun x hx ↦ max_le (hgG x) hx)
    filter_upwards [hmax] with x hx
    exact hx ▸ le_max_right _ _
  rw [hg_eq] at hfin
  have hp_zero : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
  have hfinite : ∀ᵐ x ∂μ, g x ^ p.toReal⁻¹ ≠ ∞ :=
    (ae_lt_top hg hfin.ne).mono fun x hx ↦
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp_pos.le) hx.ne
  have hD : MemLp (fun x ↦ (g x ^ p.toReal⁻¹).toReal) p μ := by
    apply (memLp_iff_lintegral_rpow_eNorm_lt_top hp_zero hp_top
      (hg.pow_const _).ennreal_toReal.aestronglyMeasurable).2
    exact lt_of_eq_of_lt (lintegral_congr_ae <| hfinite.mono fun x hx ↦ by
      simp only [Real.eNorm_toReal hx, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne',
        ENNReal.rpow_one]) hfin
  exact hD.uniformIntegrable_of_eNorm_le hp hp_top hV fun i ↦ by
    filter_upwards [hfinite, hle_g i] with x hx hi
    rw [Real.eNorm_toReal hx]
    exact (ENNReal.le_rpow_inv_iff hp_pos).2 hi

/-- A family of almost everywhere strongly measurable functions, dominated almost everywhere in norm
by one integrable function with values in `[0, ∞]`, is uniformly integrable, with a uniform `L¹`
bound. The measure need not be finite, and the index type may be arbitrary. -/
theorem uniformIntegrable_of_eNorm_le_of_integrable {α β ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} {V : ι → α → β} {G : α → ℝ≥0∞} (hG : Integrable G μ)
    (hV : ∀ i, AEStronglyMeasurable (V i) μ) (hle : ∀ i, ∀ᵐ x ∂μ, ‖V i x‖ₑ ≤ G x) :
    UniformIntegrable V 1 μ :=
  uniformIntegrable_of_eNorm_rpow_le_of_lintegral_lt_top le_rfl ENNReal.one_ne_top hV
    (by simpa only [hasFiniteIntegral_def, eNorm_eq_self] using hG.hasFiniteIntegral)
    (by simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using hle)

/-- A family of almost everywhere strongly measurable functions is uniformly integrable in `Lᵖ`,
with a uniform `Lᵖ` bound, if the supremum of the `p`-th powers of its norms has finite lower
integral, for `1 ≤ p < ∞`. The family need not be countable, so this supremum need not be
measurable, and the measure need not be finite. -/
theorem uniformIntegrable_of_lintegral_iSup_eNorm_rpow_lt_top {α β ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] {μ : Measure α} {p : ℝ≥0∞}
    {V : ι → α → β} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hfin : ∫⁻ x, ⨆ i, ‖V i x‖ₑ ^ p.toReal ∂μ < ∞) : UniformIntegrable V p μ :=
  uniformIntegrable_of_eNorm_rpow_le_of_lintegral_lt_top hp hp_top hV hfin fun i ↦
    ae_of_all _ fun x ↦ le_iSup (fun j ↦ ‖V j x‖ₑ ^ p.toReal) i

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- The triangle inequality `dist a c ≤ dist a b + dist b c` between norms of real numbers, in
the form `MeasureTheory.eLpNorm_mono_ae` and `MeasureTheory.UnifIntegrable.ae_mono` consume. -/
private theorem norm_dist_le_norm_dist_add_dist (a b c : Y) :
    ‖dist a c‖ ≤ ‖dist a b + dist b c‖ := by
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (by positivity)]
  exact dist_triangle a b c

/-- The triangle inequality `dist a b ≤ dist a c + dist b c` between norms of real numbers, in
the form `MeasureTheory.MemLp.of_le` and `MeasureTheory.UnifIntegrable.ae_mono` consume. -/
private theorem norm_dist_le_norm_dist_add_dist_right (a b c : Y) :
    ‖dist a b‖ ≤ ‖dist a c + dist b c‖ := by
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (by positivity)]
  exact dist_triangle_right a b c

variable [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}

section MemLp

variable {T T₀ : X → Y}

/-- Two almost-everywhere strongly measurable maps `T T₀ : X → Y` whose distances to a common
reference map `S : X → Y` have finite `p`-th moment have a distance with finite `p`-th moment. For
a constant `S` this is finiteness of the `p`-th moments about a basepoint. -/
theorem memLp_dist_of_memLp_dist {S : X → Y} (hT : AEStronglyMeasurable T μ)
    (hT₀ : AEStronglyMeasurable T₀ μ) (hTp : MemLp (fun x ↦ dist (T x) (S x)) p μ)
    (hT₀p : MemLp (fun x ↦ dist (T₀ x) (S x)) p μ) :
    MemLp (fun x ↦ dist (T x) (T₀ x)) p μ :=
  (hTp.add hT₀p).of_le (hT.dist hT₀) <|
    ae_of_all _ fun x ↦ norm_dist_le_norm_dist_add_dist_right (T x) (T₀ x) (S x)

/-- The triangle inequality for `Lᵖ` norms of distances: for `1 ≤ p`, a map `S : X → Y` and
almost-everywhere strongly measurable maps `T S' : X → Y`, the `Lᵖ(μ)` norm of
`dist (T ·) (S' ·)` is at most the sum of those of `dist (T ·) (S ·)` and `dist (S ·) (S' ·)`. -/
theorem eLpNorm_dist_le_eLpNorm_dist_add {S S' : X → Y} (hp : 1 ≤ p)
    (hT : AEStronglyMeasurable T μ) (hS' : AEStronglyMeasurable S' μ) :
    eLpNorm (fun x ↦ dist (T x) (S' x)) p μ ≤
      eLpNorm (fun x ↦ dist (T x) (S x)) p μ + eLpNorm (fun x ↦ dist (S x) (S' x)) p μ :=
  (eLpNorm_add_le (f := fun x ↦ dist (T x) (S x)) (g := fun x ↦ dist (S x) (S' x)) hp).trans'
    (eLpNorm_mono_ae (hT.dist hS') <| ae_of_all _ fun x ↦
      norm_dist_le_norm_dist_add_dist (T x) (S x) (S' x))

/-- Uniform integrability in `Lᵖ(μ)` of the distances `dist (T i ·) (S ·)` from almost-everywhere
strongly measurable maps `T i` to a reference map `S` passes to any almost-everywhere strongly
measurable reference map `S'` with `dist (S ·) (S' ·)` of finite `p`-th moment, for `1 ≤ p < ∞`:
by the triangle inequality, changing the reference map changes each distance by at most the fixed
`Lᵖ` function `dist (S ·) (S' ·)`, and a single `Lᵖ` function is uniformly integrable. -/
theorem _root_.MeasureTheory.UnifIntegrable.dist_of_memLp_dist {ι : Type*} {T : ι → X → Y}
    {S S' : X → Y} (h : UnifIntegrable (fun i x ↦ dist (T i x) (S x)) p μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hT : ∀ i, AEStronglyMeasurable (T i) μ) (hS' : AEStronglyMeasurable S' μ)
    (hSS' : MemLp (fun x ↦ dist (S x) (S' x)) p μ) :
    UnifIntegrable (fun i x ↦ dist (T i x) (S' x)) p μ :=
  (h.add (unifIntegrable_const hp hp' hSS')).ae_mono
    (fun i ↦ (hT i).dist hS') fun i ↦ ae_of_all _ fun x ↦
      eNorm_le_iff_norm_le.2 (norm_dist_le_norm_dist_add_dist (T i x) (S x) (S' x))

/-- Uniform integrability in `Lᵖ(μ)` with a uniform `Lᵖ` bound of the distances `dist (T i ·) (S ·)`
from almost-everywhere strongly measurable maps `T i` to a reference map `S` passes to any
almost-everywhere strongly measurable reference map `S'` with `dist (S ·) (S' ·)` of finite `p`-th
moment, for `1 ≤ p < ∞`: the uniform bound grows by the `Lᵖ` norm of `dist (S ·) (S' ·)`. -/
theorem _root_.MeasureTheory.UniformIntegrable.dist_of_memLp_dist {ι : Type*} {T : ι → X → Y}
    {S S' : X → Y} (h : UniformIntegrable (fun i x ↦ dist (T i x) (S x)) p μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hT : ∀ i, AEStronglyMeasurable (T i) μ) (hS' : AEStronglyMeasurable S' μ)
    (hSS' : MemLp (fun x ↦ dist (S x) (S' x)) p μ) :
    UniformIntegrable (fun i x ↦ dist (T i x) (S' x)) p μ := by
  refine ⟨h.unifIntegrable.dist_of_memLp_dist hp hp' hT hS' hSS', ?_⟩
  refine lt_of_le_of_lt (iSup_le fun i ↦
    (eLpNorm_dist_le_eLpNorm_dist_add (S := S) hp (hT i) hS').trans
      (add_le_add (le_iSup (fun j ↦ eLpNorm (fun x ↦ dist (T j x) (S x)) p μ) i) le_rfl)) ?_
  exact ENNReal.add_lt_top.2 ⟨h.iSup_eLpNorm_lt, hSS'.eLpNorm_lt_top⟩

end MemLp

section Basepoint

variable [IsFiniteMeasure μ] {ι : Type*} {T : ι → X → Y} {y₀ y₁ : Y}

/-- Uniform integrability in `Lᵖ(μ)` of the distances `dist (T i ·) y₀` does not depend on the
basepoint `y₀`, for `1 ≤ p < ∞`, a finite measure `μ` and almost-everywhere strongly measurable
maps `T i`: changing the basepoint changes each distance by at most the constant `dist y₀ y₁`. -/
theorem unifIntegrable_dist_iff_dist (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hT : ∀ i, AEStronglyMeasurable (T i) μ) :
    UnifIntegrable (fun i x ↦ dist (T i x) y₀) p μ ↔
      UnifIntegrable (fun i x ↦ dist (T i x) y₁) p μ := by
  suffices key : ∀ y₀ y₁ : Y, UnifIntegrable (fun i x ↦ dist (T i x) y₀) p μ →
      UnifIntegrable (fun i x ↦ dist (T i x) y₁) p μ from ⟨key y₀ y₁, key y₁ y₀⟩
  intro y₀ y₁ h
  exact h.dist_of_memLp_dist hp hp' hT aestronglyMeasurable_const (memLp_const (dist y₀ y₁))

/-- Uniform integrability in `Lᵖ(μ)` with a uniform `Lᵖ` bound of the distances `dist (T i ·) y₀`
does not depend on the basepoint `y₀`, for `1 ≤ p < ∞`, a finite measure `μ` and
almost-everywhere strongly measurable maps `T i`. -/
theorem uniformIntegrable_dist_iff_dist (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hT : ∀ i, AEStronglyMeasurable (T i) μ) :
    UniformIntegrable (fun i x ↦ dist (T i x) y₀) p μ ↔
      UniformIntegrable (fun i x ↦ dist (T i x) y₁) p μ := by
  suffices key : ∀ y₀ y₁ : Y, UniformIntegrable (fun i x ↦ dist (T i x) y₀) p μ →
      UniformIntegrable (fun i x ↦ dist (T i x) y₁) p μ from ⟨key y₀ y₁, key y₁ y₀⟩
  intro y₀ y₁ h
  exact h.dist_of_memLp_dist hp hp' hT aestronglyMeasurable_const (memLp_const (dist y₀ y₁))

end Basepoint

section Vitali

variable [IsFiniteMeasure μ] {T : ℕ → X → Y} {T₀ : X → Y} {y₀ : Y}

/-- **Vitali's convergence theorem for maps into a pseudometric space.** Let `1 ≤ p < ∞`, let
`μ` be a finite measure, and let the almost-everywhere strongly measurable maps
`T n, T₀ : X → Y` have finite `p`-th moment about a point `y₀`. Then `dist (T n x) (T₀ x)` tends
to `0` in `Lᵖ(μ)` if and only if `T n` converges to `T₀` in `μ`-measure and the family
`dist (T n ·) y₀` is uniformly integrable in `Lᵖ(μ)`. -/
theorem tendsto_eLpNorm_dist_iff_tendstoInMeasure_and_unifIntegrable (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hT : ∀ n, AEStronglyMeasurable (T n) μ) (hT₀ : AEStronglyMeasurable T₀ μ)
    (hTp : ∀ n, MemLp (fun x ↦ dist (T n x) y₀) p μ) (hT₀p : MemLp (fun x ↦ dist (T₀ x) y₀) p μ) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ dist (T n x) (T₀ x)) p μ) atTop (𝓝 0) ↔
      TendstoInMeasure μ T atTop T₀ ∧ UnifIntegrable (fun n x ↦ dist (T n x) y₀) p μ := by
  -- convergence in measure of the maps is convergence in measure of their distances to `0`
  have key : TendstoInMeasure μ T atTop T₀ ↔
      TendstoInMeasure μ (fun n x ↦ dist (T n x) (T₀ x)) atTop 0 := by
    simp only [tendstoInMeasure_iff_dist, Pi.zero_apply, Real.dist_0_eq_abs, abs_dist]
  have hdp : ∀ n, MemLp (fun x ↦ dist (T n x) (T₀ x)) p μ := fun n ↦
    memLp_dist_of_memLp_dist (hT n) hT₀ (hTp n) hT₀p
  -- Vitali's theorem for the distances, then transport of uniform integrability between the
  -- reference maps `T₀` and `fun _ ↦ y₀`
  have hV := tendstoInMeasure_iff_tendsto_Lp_finite hp hp' hdp (MemLp.zero (p := p) (μ := μ))
  simp only [sub_zero] at hV
  rw [← hV, key]
  refine and_congr_right fun _ ↦ ⟨fun hui ↦ ?_, fun hui ↦ ?_⟩
  · exact hui.dist_of_memLp_dist hp hp' hT aestronglyMeasurable_const hT₀p
  · exact hui.dist_of_memLp_dist hp hp' hT hT₀ (by simpa only [dist_comm] using hT₀p)

/-- **Vitali's convergence theorem for maps into a pseudometric space**, with
`MeasureTheory.UniformIntegrable`: under the hypotheses of
`TauCeti.tendsto_eLpNorm_dist_iff_tendstoInMeasure_and_unifIntegrable`, `dist (T n x) (T₀ x)`
tends to `0` in `Lᵖ(μ)` if and only if `T n` converges to `T₀` in `μ`-measure and the family
`dist (T n ·) y₀` is uniformly integrable in `Lᵖ(μ)` with a uniform `Lᵖ` bound. -/
theorem tendsto_eLpNorm_dist_iff_tendstoInMeasure_and_uniformIntegrable (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hT : ∀ n, AEStronglyMeasurable (T n) μ) (hT₀ : AEStronglyMeasurable T₀ μ)
    (hTp : ∀ n, MemLp (fun x ↦ dist (T n x) y₀) p μ) (hT₀p : MemLp (fun x ↦ dist (T₀ x) y₀) p μ) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ dist (T n x) (T₀ x)) p μ) atTop (𝓝 0) ↔
      TendstoInMeasure μ T atTop T₀ ∧ UniformIntegrable (fun n x ↦ dist (T n x) y₀) p μ := by
  refine ⟨fun hL ↦ ?_, fun ⟨hTm, hui⟩ ↦
    (tendsto_eLpNorm_dist_iff_tendstoInMeasure_and_unifIntegrable hp hp' hT hT₀ hTp hT₀p).2
      ⟨hTm, hui.unifIntegrable⟩⟩
  obtain ⟨hTm, hui⟩ :=
    (tendsto_eLpNorm_dist_iff_tendstoInMeasure_and_unifIntegrable hp hp' hT hT₀ hTp hT₀p).1 hL
  have hdp : ∀ n, MemLp (fun x ↦ dist (T n x) (T₀ x)) p μ := fun n ↦
    memLp_dist_of_memLp_dist (hT n) hT₀ (hTp n) hT₀p
  -- the convergent sequence of finite `Lᵖ` norms of the distances is bounded
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ n, eLpNorm (fun x ↦ dist (T n x) (T₀ x)) p μ ≤ C := by
    have ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ dist (T n x) (T₀ x)) p μ).toNNReal) atTop
        (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hL
    obtain ⟨C, hC⟩ := ht.bddAbove_range
    exact ⟨C, fun n ↦ by
      rw [← ENNReal.coe_toNNReal (hdp n).eLpNorm_ne_top]
      exact ENNReal.coe_le_coe.2 (hC ⟨n, rfl⟩)⟩
  -- the distances to the reference map `T₀` are uniformly integrable with the bound `C`, and the
  -- reference map transports to the basepoint `y₀`
  have hui' : UniformIntegrable (fun n x ↦ dist (T n x) (T₀ x)) p μ :=
    ⟨hui.dist_of_memLp_dist hp hp' hT hT₀ (by simpa only [dist_comm] using hT₀p),
      (iSup_le hC).trans_lt ENNReal.coe_lt_top⟩
  exact ⟨hTm, hui'.dist_of_memLp_dist hp hp' hT aestronglyMeasurable_const hT₀p⟩

end Vitali

/-- Restricting a measure to `(⊤ : TopologicalSpace.Opens α)` leaves `UniformIntegrable` unchanged,
without rewriting inside the family `f`. -/
theorem uniformIntegrable_restrict_coe_opens_top {α β ι : Type*} {_ : MeasurableSpace α}
    [TopologicalSpace α] [NormedAddCommGroup β] {f : ι → α → β} {p : ℝ≥0∞} {μ : Measure α} :
    UniformIntegrable f p (μ.restrict ((⊤ : TopologicalSpace.Opens α) : Set α)) ↔
      UniformIntegrable f p μ := by
  rw [μ.restrict_coe_opens_top]

end TauCeti
