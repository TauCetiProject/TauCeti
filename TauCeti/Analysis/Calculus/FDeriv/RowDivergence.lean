/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The row divergence of a matrix field

For a matrix field `K : ℝⁿ → Matrix ι ι ℝ`, its row divergence is the vector field
`gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ`, written with `fderiv` as
`g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)`. This file records two
facts about any field `g` given by this formula, with no differentiability assumed on `K`
(`fderiv` is `0` where `K` is not differentiable). The field `g` is measurable, since derivatives
are, and when the entries of `K` are `L`-Lipschitz on a neighbourhood of `x`, each partial
derivative is bounded by `L`, so `‖g x‖ ≤ n² L`.

For a family `K : α → ℝⁿ → Matrix ι ι ℝ` of matrix fields depending on a parameter `t`, such as
time, the row divergences of the fields `K t` should depend measurably on `(t, x)` jointly.
Mathlib's `measurable_fderiv_with_param` gives this when `K` is jointly continuous; here `K` is only
assumed jointly measurable. The row divergence is then replaced by the limit of the difference
quotients `(n + 1) (Kᵢⱼ(t, x + eⱼ / (n + 1)) - Kᵢⱼ(t, x))`, where it exists, which is jointly
measurable (`MeasureTheory.StronglyMeasurable.limUnder`) and is the row divergence wherever `K t` is
differentiable.

## Main results

* `TauCeti.aestronglyMeasurable_of_ae_eq_sum_fderiv`: a field that agrees almost everywhere with
  the row divergence of a matrix field is almost everywhere strongly measurable.
* `TauCeti.norm_le_of_eq_sum_fderiv_of_lipschitzOnWith`: the row divergence of a matrix field
  with `L`-Lipschitz entries is bounded by `n² L`.
* `TauCeti.exists_stronglyMeasurable_uncurry_eq_sum_fderiv`: a jointly measurable family of matrix
  fields has a jointly measurable row divergence, with the same bound.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- A field that agrees almost everywhere with the row divergence of a matrix field is almost
everywhere strongly measurable: derivatives are measurable. -/
theorem aestronglyMeasurable_of_ae_eq_sum_fderiv {μ : Measure (EuclideanSpace ℝ ι)}
    (hg : ∀ᵐ x ∂μ, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)) :
    AEStronglyMeasurable g μ := by
  have hm : Measurable fun x ↦ (EuclideanSpace.equiv ι ℝ).symm fun i ↦
      ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.2 fun i ↦ Finset.measurable_fun_sum _ fun j _ ↦
        measurable_fderiv_apply_const ℝ _ _)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hg] with x hx
  ext i
  simp [hx i]

omit [DecidableEq ι] in
/-- A vector of `ℝⁿ` whose coordinates are sums `∑ⱼ Gᵢⱼ` of `n` terms of size at most `L` has norm
at most `n² L`. -/
private theorem norm_le_of_eq_sum_of_norm_le {v : EuclideanSpace ℝ ι} {G : ι → ι → ℝ} {L : ℝ}
    (hv : ∀ i, v i = ∑ j, G i j) (hG : ∀ i j, ‖G i j‖ ≤ L) : ‖v‖ ≤ Fintype.card ι ^ 2 * L :=
  calc ‖v‖ ≤ ∑ i, ‖v i‖ := PiLp.norm_le_sum_norm _
    _ ≤ ∑ _i : ι, ∑ _j : ι, L := Finset.sum_le_sum fun i _ ↦ by
        rw [hv i]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hG i j)
    _ = Fintype.card ι ^ 2 * L := by simp [Finset.sum_const, Finset.card_univ, sq, mul_assoc]

/-- The row divergence `gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ` of a matrix field whose entries are `L`-Lipschitz on a
neighbourhood `s` of `x` is bounded at `x` by `n² L`, since each partial derivative is bounded by
`L`. -/
theorem norm_le_of_eq_sum_fderiv_of_lipschitzOnWith {L : ℝ≥0} {s : Set (EuclideanSpace ℝ ι)}
    (hK : ∀ i j, LipschitzOnWith L (fun x ↦ K x i j) s) {x : EuclideanSpace ℝ ι} (hs : s ∈ 𝓝 x)
    (hg : ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)) :
    ‖g x‖ ≤ Fintype.card ι ^ 2 * L := by
  have hentry : ∀ i j, ‖fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)‖ ≤ L :=
    fun i j ↦ ((fderiv ℝ (fun y ↦ K y i j) x).le_opNorm _).trans <| by
      simpa using norm_fderiv_le_of_lipschitzOn ℝ hs (hK i j)
  exact norm_le_of_eq_sum_of_norm_le hg hentry

/-- At a point of differentiability of `f`, the difference quotients
`(n + 1) (f (x + v / (n + 1)) - f x)` converge to `Df(x) v`. -/
private theorem tendsto_natCast_add_one_mul_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) atTop
      (𝓝 (fderiv ℝ f x v)) := by
  have hc : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) + 1‖) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr' (.of_forall fun n ↦
      (Real.norm_of_nonneg (by positivity)).symm)
  simpa [smul_eq_mul] using hf.hasFDerivAt.lim v hc

/-- A limit of the difference quotients `(n + 1) (f (x + v / (n + 1)) - f x)` along a unit vector
`v`, of a function `f` that is `L`-Lipschitz near `x`, is at most `L` in absolute value. -/
private theorem abs_le_of_tendsto_natCast_add_one_mul_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x v : E} {L : ℝ≥0} {s : Set E} (hs : s ∈ 𝓝 x)
    (hf : LipschitzOnWith L f s) (hv : ‖v‖ = 1) {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) atTop
      (𝓝 c)) :
    |c| ≤ L := by
  have hshift : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v)
  refine le_of_tendsto hc.abs ((hshift.eventually_mem hs).mono fun n hn ↦ ?_)
  have hd := hf.dist_le_mul _ hn x (mem_of_mem_nhds hs)
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
    Real.norm_of_nonneg (by positivity)] at hd
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn1]
  calc ((n : ℝ) + 1) * |f (x + ((n : ℝ) + 1)⁻¹ • v) - f x|
      ≤ ((n : ℝ) + 1) * (L * ((n : ℝ) + 1)⁻¹) := by gcongr
    _ = L := by field_simp

/-- **A jointly measurable row divergence of a family of matrix fields.** Let
`K : α → ℝⁿ → Matrix ι ι ℝ` have jointly measurable entries. There is a jointly strongly measurable
`g : α → ℝⁿ → ℝⁿ` such that `g t x` is the row divergence `gᵢ = ∑ⱼ ∂ⱼ (K t)ᵢⱼ` at every `x` at
which the entries of `K t` are differentiable, and `‖g t x‖ ≤ n² L` whenever the entries of `K t`
are `L`-Lipschitz on a neighbourhood of `x`. No continuity of `K` in the parameter is needed. -/
theorem exists_stronglyMeasurable_uncurry_eq_sum_fderiv {α : Type*} [MeasurableSpace α]
    {K : α → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hK : ∀ i j, Measurable fun p : α × EuclideanSpace ℝ ι ↦ K p.1 p.2 i j) :
    ∃ g : α → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, StronglyMeasurable (Function.uncurry g) ∧
      (∀ t x, (∀ i j, DifferentiableAt ℝ (fun y ↦ K t y i j) x) → ∀ i,
        g t x i = ∑ j, fderiv ℝ (fun y ↦ K t y i j) x (EuclideanSpace.single j 1)) ∧
      ∀ t x {L : ℝ≥0} {s : Set (EuclideanSpace ℝ ι)}, s ∈ 𝓝 x →
        (∀ i j, LipschitzOnWith L (fun y ↦ K t y i j) s) → ‖g t x‖ ≤ Fintype.card ι ^ 2 * L := by
  classical
  -- The difference quotients of the entries in the coordinate directions.
  set q : ι → ι → ℕ → α × EuclideanSpace ℝ ι → ℝ := fun i j n p ↦
    ((n : ℝ) + 1) * (K p.1 (p.2 + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) i j - K p.1 p.2 i j)
  have hq (i j : ι) (n : ℕ) : StronglyMeasurable (q i j n) := by
    have hshift : Measurable fun p : α × EuclideanSpace ℝ ι ↦
        (p.1, p.2 + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j (1 : ℝ)) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    exact ((((hK i j).comp hshift).sub (hK i j)).const_mul _).stronglyMeasurable
  -- Their limits where they converge, and `0` elsewhere.
  set G : ι → ι → α × EuclideanSpace ℝ ι → ℝ := fun i j ↦
    {p | ∃ c, Tendsto (q i j · p) atTop (𝓝 c)}.piecewise (fun p ↦ limUnder atTop (q i j · p)) 0
  have hG (i j : ι) : StronglyMeasurable (G i j) :=
    (StronglyMeasurable.limUnder (hq i j)).piecewise
      (StronglyMeasurable.measurableSet_exists_tendsto (hq i j)) stronglyMeasurable_const
  have hGlim {i j : ι} {p : α × EuclideanSpace ℝ ι} {c : ℝ} (hc : Tendsto (q i j · p) atTop (𝓝 c)) :
      G i j p = c := by
    have hp : p ∈ {p | ∃ c, Tendsto (q i j · p) atTop (𝓝 c)} := ⟨c, hc⟩
    simp only [G, Set.piecewise_eq_of_mem _ _ _ hp]
    exact hc.limUnder_eq
  refine ⟨fun t x ↦ WithLp.toLp 2 fun i ↦ ∑ j, G i j (t, x), ?_, ?_, ?_⟩
  · exact ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i ↦
      Finset.measurable_fun_sum _ fun j _ ↦ (hG i j).measurable)).stronglyMeasurable
  · -- At a point of differentiability the difference quotients converge to the partial derivatives.
    exact fun t x hdiff i ↦ Finset.sum_congr rfl fun j _ ↦
      hGlim (tendsto_natCast_add_one_mul_sub (hdiff i j) _)
  · -- Near a point where the entries are `L`-Lipschitz, the difference quotients are bounded by
    -- `L`.
    intro t x L s hs hKL
    have hentry (i j : ι) : ‖G i j (t, x)‖ ≤ L := by
      rw [Real.norm_eq_abs]
      by_cases hconv : ∃ c, Tendsto (q i j · (t, x)) atTop (𝓝 c)
      · obtain ⟨c, hc⟩ := hconv
        rw [hGlim hc]
        exact abs_le_of_tendsto_natCast_add_one_mul_sub hs (hKL i j) (by simp) hc
      · have hp : (t, x) ∉ {p | ∃ c, Tendsto (q i j · p) atTop (𝓝 c)} := hconv
        have hG0 : G i j (t, x) = 0 := Set.piecewise_eq_of_notMem _ _ _ hp
        rw [hG0, abs_zero]
        exact L.coe_nonneg
    exact norm_le_of_eq_sum_of_norm_le (fun i ↦ rfl) hentry

end TauCeti
