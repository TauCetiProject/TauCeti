/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.MeasureTheory.Integral.MaximalFunction.WeightedUncentered
-- `Mathlib.MeasureTheory.Function.SimpleFuncDenseLp` is imported privately: it supplies
-- `MeasureTheory.MemLp.exists_simpleFunc_eLpNorm_sub_lt`, used only in a proof.
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
-- `TauCeti.MeasureTheory.Function.StronglyMeasurable.LpInfty` is imported privately: it supplies
-- `TauCeti.stronglyMeasurable_lp_infty_of_forall_dist_lt`, used only in a proof.
import TauCeti.MeasureTheory.Function.StronglyMeasurable.LpInfty

/-!
# Coordinatewise uncentred maximal functions of `ℓ^∞`-valued functions

For `f : E → ℓ^∞(ι; G)` each coordinate `y ↦ f y i` has an uncentred maximal function
`M_u (f · i)` (`TauCeti.uncenteredMaximalFunction`). This file shows that for `f ∈ Lᵖ`,
`1 ≤ p < ∞`, on a finite-dimensional real normed space with an additive Haar measure, the
coordinatewise maximal functions are the coordinates of an almost everywhere strongly measurable
`ℓ^∞(ι; ℝ)`-valued function
(`TauCeti.exists_aestronglyMeasurable_lp_uncenteredMaximalFunction`). For `1 < p < ∞` this
function belongs to Bochner `Lᵖ`, with norm at most `3 ^ (n / p) p / (p - 1)` times that of `f`
in dimension `n` (`TauCeti.exists_memLp_lp_uncenteredMaximalFunction`).

Measurability is the point: `ℓ^∞(ι; ℝ)` is not separable, and a map into it with measurable
coordinates need not be strongly measurable. For a simple function `s` with values `c₁, …, cₘ`,
the `i`-th coordinate maximal function at `x` is `Φₓ (‖c₁ i‖, …, ‖cₘ i‖)`, where `Φₓ` is the
uncentred maximal function of the simple real function with the values `t₁, …, tₘ` on the level
sets of `s`. Each `Φₓ` is `1`-Lipschitz for the sup norm on `ℝᵐ`, and the tuples of coordinates
lie in a bounded, hence totally bounded, subset of `ℝᵐ`, so
`TauCeti.stronglyMeasurable_lp_infty_of_forall_dist_lt` applies. For general `f`, choose simple
functions `sₙ` with `‖f - sₙ‖_p → 0`. Sublinearity bounds the distance between the coordinate
maximal functions of `f` and `sₙ` uniformly in the coordinate by `M_u (f - sₙ)`, which tends to
`0` almost everywhere along a subsequence
(`TauCeti.exists_seq_tendsto_ae_uncenteredMaximalFunction`): the strong-type `(p, p)` bound for
`p > 1` and the weak-type `(1, 1)` bound for `p = 1` give convergence in measure.

The cubes of `Fin d → ℝ` are the balls of its sup norm, so for `E = Fin d → ℝ` and Lebesgue
measure the coordinatewise maximal functions are the uncentred cube maximal functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Section 3.2, pp. 193–196, and the errata to that volume.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

section Coordinates

variable {X ι G : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup G]
  {μ : Measure X}

/-- The uncentred maximal function of a coordinate of an `ℓ^∞`-valued function is at most that of
the function. -/
theorem uncenteredMaximalFunction_lp_apply_le (u : X → lp (fun _ : ι ↦ G) ∞) (i : ι) (x : X) :
    uncenteredMaximalFunction μ (fun y ↦ u y i) x ≤ uncenteredMaximalFunction μ u x :=
  uncenteredMaximalFunction_mono_ae (.of_forall fun y ↦ eNorm_le_iff_norm_le.2 <|
    lp.norm_apply_le_norm ENNReal.top_ne_zero (u y) i)

end Coordinates

section Simple

variable {X ι G : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup G]

/-- The coordinatewise uncentred maximal functions of a simple `ℓ^∞`-valued function are the
coordinates of a strongly measurable `ℓ^∞`-valued function. -/
private theorem exists_stronglyMeasurable_uncenteredMaximalFunction_simpleFunc (μ : Measure X)
    (s : SimpleFunc X (lp (fun _ : ι ↦ G) ∞)) :
    ∃ g : X → lp (fun _ : ι ↦ ℝ) ∞, StronglyMeasurable g ∧
      ∀ x i, g x i = (uncenteredMaximalFunction μ (fun y ↦ s y i) x).toReal := by
  classical
  -- A real function `t` on the finitely many values of `s`, extended by zero.
  let ext : (s.range → ℝ) → lp (fun _ : ι ↦ G) ∞ → ℝ := fun t c ↦
    if h : c ∈ s.range then t ⟨c, h⟩ else 0
  have hext (t : s.range → ℝ) (c) : ‖ext t c‖ ≤ ‖t‖ := by
    by_cases h : c ∈ s.range
    · simpa only [ext, h, ↓reduceDIte] using norm_le_pi_norm t ⟨c, h⟩
    · simpa only [ext, h, ↓reduceDIte, norm_zero] using norm_nonneg t
  have hext_sub (t t' : s.range → ℝ) (c) : ext t c - ext t' c = ext (t - t') c := by
    by_cases h : c ∈ s.range <;> simp only [ext, h, ↓reduceDIte, Pi.sub_apply, sub_zero]
  -- A function bounded by `‖t‖` has uncentred maximal function at most `‖t‖`.
  have hle (x : X) {u : X → ℝ} {t : s.range → ℝ} (hu : ∀ y, ‖u y‖ ≤ ‖t‖) :
      uncenteredMaximalFunction μ u x ≤ ‖t‖ₑ :=
    (uncenteredMaximalFunction_mono_ae (g := fun _ : X ↦ t) (.of_forall fun y ↦
      eNorm_le_iff_norm_le.2 (hu y))).trans (uncenteredMaximalFunction_const_le μ t x)
  -- `Mt x t` is the uncentred maximal function at `x` of `t ∘ s`; it is `1`-Lipschitz in `t`.
  let Mt : X → (s.range → ℝ) → ℝ≥0∞ := fun x t ↦ uncenteredMaximalFunction μ (s.map (ext t)) x
  have hMt_le (x t) : Mt x t ≤ ‖t‖ₑ := hle x fun y ↦ hext t (s y)
  have hdist (x) (t t' : s.range → ℝ) : dist (Mt x t).toReal (Mt x t').toReal ≤ dist t t' := by
    have hsub := hle x (u := ⇑(s.map (ext t)) - ⇑(s.map (ext t'))) (t := t - t') fun y ↦ by
      simpa only [Pi.sub_apply, SimpleFunc.map_apply, hext_sub] using hext (t - t') (s y)
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_toReal_uncenteredMaximalFunction_sub_le (s.map _).measurable.eNorm.aemeasurable
      (s.map _).measurable.eNorm.aemeasurable (ne_top_of_le_ne_top eNorm_ne_top (hMt_le x t))
      (ne_top_of_le_ne_top eNorm_ne_top hsub)).trans
      ((ENNReal.toReal_mono eNorm_ne_top hsub).trans_eq (toReal_eNorm _))
  -- The `i`-th coordinates of the values of `s`, as a bounded family in `s.range → ℝ`.
  let τ : ι → s.range → ℝ := fun i c ↦ ‖(c : lp (fun _ : ι ↦ G) ∞) i‖
  have hτ (i) : ‖τ i‖ ≤ ∑ c ∈ s.range, ‖c‖ := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun c _ ↦ norm_nonneg c)).2 fun c ↦ ?_
    rw [norm_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ i).trans
      (Finset.single_le_sum (fun c _ ↦ norm_nonneg c) c.property)
  have hτb : TotallyBounded (range τ) :=
    (isBounded_iff_forall_norm_le.2 ⟨_, forall_mem_range.2 hτ⟩).isCompact_closure.totallyBounded
      |>.subset subset_closure
  have hMt_eq (x i) : Mt x (τ i) = uncenteredMaximalFunction μ (fun y ↦ s y i) x :=
    uncenteredMaximalFunction_congr_ae (.of_forall fun y ↦ by simp [ext, τ])
  let g : X → lp (fun _ : ι ↦ ℝ) ∞ := fun x ↦ ⟨fun i ↦ (Mt x (τ i)).toReal,
    memℓp_infty_iff.2 ⟨∑ c ∈ s.range, ‖c‖, forall_mem_range.2 fun i ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono eNorm_ne_top (hMt_le x (τ i))).trans
        ((toReal_eNorm (τ i)).trans_le (hτ i))⟩⟩
  refine ⟨g, stronglyMeasurable_lp_infty_of_forall_dist_lt (fun i ↦ ?_) hτb
    fun x ε hε ↦ ⟨ε, hε, fun i j hij ↦ (hdist x _ _).trans_lt hij⟩,
    fun x i ↦ congrArg ENNReal.toReal (hMt_eq x i)⟩
  exact (measurable_uncenteredMaximalFunction μ _).ennreal_toReal.stronglyMeasurable

end Simple

section Haar

variable {E ι G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup G]

/-- A function `g : E → ℓ^∞(ι; ℝ)` whose coordinates are almost everywhere the real coordinate
maximal functions of some `f ∈ Lᵖ(E; ℓ^∞(ι; G))`, `1 ≤ p < ∞`, is almost everywhere strongly
measurable. -/
private theorem aestronglyMeasurable_of_apply_eq_toReal_uncenteredMaximalFunction {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : E → lp (fun _ : ι ↦ G) ∞} (hf : MemLp f p μ)
    {g : E → lp (fun _ : ι ↦ ℝ) ∞}
    (hg : ∀ᵐ x ∂μ, ∀ i, g x i = (uncenteredMaximalFunction μ (fun y ↦ f y i) x).toReal) :
    AEStronglyMeasurable g μ := by
  -- Simple functions `s n` approximating `f` in `Lᵖ`, whose maximal functions `M_u (f - s n)`
  -- tend to `0` almost everywhere along a subsequence `ns`, and the strongly measurable
  -- functions `G n` carrying the coordinatewise maximal functions of `s n`.
  choose s hs _ using fun n : ℕ ↦ hf.exists_simpleFunc_eLpNorm_sub_lt hp_top
    (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  obtain ⟨ns, -, hns⟩ := exists_seq_tendsto_ae_uncenteredMaximalFunction (μ := μ) hp hp_top
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ (hs n).le)
  choose G hG hGi using fun n ↦ exists_stronglyMeasurable_uncenteredMaximalFunction_simpleFunc μ
    (s n)
  -- Sublinearity bounds the distance from `G n x` to `g x` by `M_u (f - s n) x`.
  have hGg (n : ℕ) (x : E)
      (hx : ∀ i, g x i = (uncenteredMaximalFunction μ (fun y ↦ f y i) x).toReal)
      (hfx : uncenteredMaximalFunction μ f x < ∞)
      (hn : uncenteredMaximalFunction μ (f - ⇑(s n)) x < ∞) :
      ‖G n x - g x‖ ≤ (uncenteredMaximalFunction μ (f - ⇑(s n)) x).toReal := by
    refine lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun i ↦ ?_
    have hi := uncenteredMaximalFunction_lp_apply_le (μ := μ) (f - ⇑(s n)) i x
    rw [FunLike.coe_sub, Pi.sub_apply, hGi, hx, Real.norm_eq_abs, abs_sub_comm]
    exact (abs_toReal_uncenteredMaximalFunction_sub_le
      ((lp.lipschitzWith_one_eval ∞ i).continuous.comp_aestronglyMeasurable
        hf.aestronglyMeasurable).eNorm
      ((lp.lipschitzWith_one_eval ∞ i).continuous.comp_stronglyMeasurable
        (s n).stronglyMeasurable).eNorm.aemeasurable
      ((uncenteredMaximalFunction_lp_apply_le f i x).trans_lt hfx).ne (hi.trans_lt hn).ne).trans
      (ENNReal.toReal_mono hn.ne hi)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hG (ns k)).aestronglyMeasurable) ?_
  filter_upwards [hns, hg,
    ae_uncenteredMaximalFunction_lt_top_of_eLpNorm_ne_top μ f hf.eLpNorm_ne_top hp]
    with x hx hgx hfx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx)
  filter_upwards [hx.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with k hk
  exact hGg _ x hgx hfx hk

/-- **Coordinatewise maximal functions of an `ℓ^∞`-valued `Lᵖ` function.** For `1 ≤ p < ∞` and
`f ∈ Lᵖ(E; ℓ^∞(ι; G))`, the uncentred maximal functions of the coordinates of `f` are, almost
everywhere, the coordinates of an almost everywhere strongly measurable function
`g : E → ℓ^∞(ι; ℝ)` whose norm is at most the uncentred maximal function of `‖f‖`. -/
theorem exists_aestronglyMeasurable_lp_uncenteredMaximalFunction {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {f : E → lp (fun _ : ι ↦ G) ∞} (hf : MemLp f p μ) :
    ∃ g : E → lp (fun _ : ι ↦ ℝ) ∞, AEStronglyMeasurable g μ ∧ ∀ᵐ x ∂μ,
      ‖g x‖ₑ ≤ uncenteredMaximalFunction μ f x ∧
      ∀ i, 0 ≤ g x i ∧ ‖g x i‖ₑ = uncenteredMaximalFunction μ (fun y ↦ f y i) x := by
  classical
  have hMf := ae_uncenteredMaximalFunction_lt_top_of_eLpNorm_ne_top μ f hf.eLpNorm_ne_top hp
  -- The real coordinate maximal functions where `M_u f` is finite, and `0` elsewhere.
  let g : E → lp (fun _ : ι ↦ ℝ) ∞ := fun x ↦
    if hx : uncenteredMaximalFunction μ f x < ∞ then
      ⟨fun i ↦ (uncenteredMaximalFunction μ (fun y ↦ f y i) x).toReal,
        memℓp_infty_iff.2 ⟨(uncenteredMaximalFunction μ f x).toReal, forall_mem_range.2 fun i ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono hx.ne (uncenteredMaximalFunction_lp_apply_le f i x)⟩⟩
    else 0
  have hg (x : E) (hx : uncenteredMaximalFunction μ f x < ∞) (i : ι) :
      g x i = (uncenteredMaximalFunction μ (fun y ↦ f y i) x).toReal := by
    simp only [g, hx, ↓reduceDIte]
    rfl
  refine ⟨g, aestronglyMeasurable_of_apply_eq_toReal_uncenteredMaximalFunction hp hp_top hf
    (hMf.mono fun x hx ↦ hg x hx), ?_⟩
  filter_upwards [hMf] with x hx
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← ofReal_norm, ← ENNReal.ofReal_toReal hx.ne]
    refine ENNReal.ofReal_le_ofReal (lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun i ↦ ?_)
    rw [hg x hx, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hx.ne (uncenteredMaximalFunction_lp_apply_le f i x)
  · rw [hg x hx, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((uncenteredMaximalFunction_lp_apply_le f i x).trans_lt hx).ne]
    exact ⟨ENNReal.toReal_nonneg, rfl⟩

/-- **The `ℓ^∞`-valued maximal inequality for coordinatewise uncentred maximal functions.** For
`1 < p < ∞` and `f ∈ Lᵖ(E; ℓ^∞(ι; G))` on a real normed space of dimension `n` with an additive
Haar measure, the uncentred maximal functions of the coordinates of `f` are, almost everywhere,
the coordinates of a function `g ∈ Lᵖ(E; ℓ^∞(ι; ℝ))` with
`‖g‖_p ≤ 3 ^ (n / p) p / (p - 1) ‖f‖_p`. -/
theorem exists_memLp_lp_uncenteredMaximalFunction {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : E → lp (fun _ : ι ↦ G) ∞} (hf : MemLp f p μ) :
    ∃ g : E → lp (fun _ : ι ↦ ℝ) ∞, MemLp g p μ ∧
      eLpNorm g p μ ≤ ENNReal.ofReal (3 ^ ((finrank ℝ E : ℝ) / p.toReal) *
        (p.toReal / (p.toReal - 1))) * eLpNorm f p μ ∧
      ∀ᵐ x ∂μ, ∀ i, 0 ≤ g x i ∧ ‖g x i‖ₑ = uncenteredMaximalFunction μ (fun y ↦ f y i) x := by
  obtain ⟨g, hgm, hg⟩ := exists_aestronglyMeasurable_lp_uncenteredMaximalFunction hp.le hp_top hf
  have hle : eLpNorm g p μ ≤ ENNReal.ofReal (3 ^ ((finrank ℝ E : ℝ) / p.toReal) *
      (p.toReal / (p.toReal - 1))) * eLpNorm f p μ :=
    (eLpNorm_mono_eNorm_ae hgm (hg.mono fun x hx ↦ hx.1.trans_eq (eNorm_eq_self _).symm)).trans
      (eLpNorm_uncenteredMaximalFunction_le μ f hp hp_top)
  exact ⟨g, (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)), hle,
    hg.mono fun _ hx ↦ hx.2⟩

end Haar

end TauCeti
