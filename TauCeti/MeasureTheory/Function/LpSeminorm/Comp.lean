/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Precomposition by a map with dominated pushforward

Let `f : α → β` be almost everywhere measurable for `μ`. If `μ.map f ≤ C • ν`, then
`eLpNorm (g ∘ f) p μ ≤ C ^ (1/p) * eLpNorm g p ν` for every `p`
(`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`). The codomain only needs a continuous
extended norm. For a normed vector space codomain, `C < ⊤`, and `1 ≤ p`, this estimate gives
boundedness of precomposition from `Lᵖ(ν)` to `Lᵖ(μ)`, with norm at most `C ^ (1/p)`.

For a measure-preserving measurable embedding the bound is an equality, also after restricting to
the preimage of an arbitrary set (`MeasureTheory.MeasurePreserving.eLpNorm_comp_restrict_preimage`).

The same domination pushes integrals over balls forward along a Lipschitz map:
`∫_{B(c, s)} g ∘ Φ dμ ≤ K ∫_{B(Φ c, L s)} g dν` when `Φ` is `L`-Lipschitz and `μ.map Φ ≤ K • ν`
(`LipschitzWith.setLIntegral_ball_comp_le_of_map_le`). If moreover the ball `B(Φ c, L s)` has
`ν`-measure at most `D` times the `μ`-measure of `B(c, s)`, the averages satisfy
`⨍_{B(c, s)} g ∘ Φ dμ ≤ K D ⨍_{B(Φ c, L s)} g dν`
(`LipschitzWith.setLAverage_ball_comp_le_of_map_le`).

For `p = ∞` no bound on the pushforward is needed: precomposition with a quasi-measure-preserving
map, such as the projection `Prod.fst` from a product of σ-finite measures, preserves `L^∞`
(`MeasureTheory.MemLp.comp_quasiMeasurePreserving_top`). For an arbitrary measure on a product, a
bounded function of the first coordinate is still in `L^∞` (`MeasureTheory.memLp_top_comp_fst`).
Conversely, pushing forward along `f ∈ Lᵖ(μ)` makes the identity lie in `Lᵖ(μ.map f)` on any Borel
pseudometrizable codomain, with no separability assumption (`MeasureTheory.MemLp.id_map`).

## Main declarations

* `MeasureTheory.eLpNorm_comp_le_of_map_le_smul`: the `eLpNorm` bound for precomposition.
* `LipschitzWith.setLIntegral_ball_comp_le_of_map_le`,
  `LipschitzWith.setLAverage_ball_comp_le_of_map_le`: pushing a ball integral, respectively a ball
  average, forward along a Lipschitz map with dominated pushforward.
* `MeasureTheory.MeasurePreserving.eLpNorm_comp_restrict_preimage`,
  `MeasureTheory.MeasurePreserving.memLp_comp_restrict_preimage_iff`: a measure-preserving
  measurable embedding `f` identifies the `Lᵖ` seminorm of `g ∘ f` on `f ⁻¹' s` with that of `g`
  on `s`.
* `MeasureTheory.MeasurePreserving.eLpNorm_comp_restrict_le_of_mapsTo`: a measure-preserving map
  sending `s` into a measurable set `t` satisfies `‖g ∘ f‖_{Lᵖ(s)} ≤ ‖g‖_{Lᵖ(t)}`.
* `MeasureTheory.MemLp.comp_quasiMeasurePreserving_top`: precomposition with a
  quasi-measure-preserving map preserves `L^∞`.
* `MeasureTheory.memLp_top_comp_fst`: for any measure on a product, a bounded function of the
  first coordinate is in `L^∞`.
* `MeasureTheory.memLp_comp_eval_eval`: for a finite measure on the paths in a finite space with
  measurable singletons, a function of two coordinates of the path is in every `Lᵖ`.
* `MeasureTheory.MemLp.id_map`: if `f ∈ Lᵖ(μ)` takes values in a Borel pseudometrizable space,
  then `id ∈ Lᵖ(μ.map f)`.
* `ContinuousLinearMap.eLpNorm_comp_le`: postcomposition with a continuous semilinear map scales
  `eLpNorm` by at most its operator norm, with no measurability assumption.
* `ContinuousLinearMap.eLpNorm_comp_le_eLpNorm_comp_add_mul_eLpNorm_sub`: for `1 ≤ p`,
  `‖A ∘ f‖_p ≤ ‖A ∘ g‖_p + ‖A‖ ‖f - g‖_p`.
* `MeasureTheory.MemLp.comp_of_norm_le_mul_one_add`: over a finite measure, postcomposition with a
  strongly measurable map of linear growth preserves `Lᵖ`.
* `LipschitzWith.comp_memLp_of_isFiniteMeasure`: over a finite measure, postcomposition with a
  Lipschitz map preserves `Lᵖ`.
* `MeasureTheory.MeasurePreserving.eLpNorm_clm_comp_restrict_le_of_mapsTo`: for a
  measure-preserving map sending `s` into a measurable set `t` and a continuous semilinear map `L`
  of norm at most `κ`, `‖L ∘ g ∘ f‖_{Lᵖ(s)} ≤ κ ‖g‖_{Lᵖ(t)}`.
* `Isometry.eLpNorm_comp_of_map_zero`, `LinearIsometry.eLpNorm_comp`,
  `LinearIsometryEquiv.eLpNorm_comp`: postcomposition with an isometry fixing zero, such as a
  linear isometry, preserves `eLpNorm`.
* `Homeomorph.memLp_comp_restrict_of_forall_isCompact`: precomposition with a measure-preserving
  homeomorphism preserves `Lᵖ` integrability on compact subsets.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε]
  [ContinuousENorm ε] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ε}

/-- **`eLpNorm` bound for precomposition.** If `f` pushes `μ` forward to at most `C • ν`, then
`eLpNorm (g ∘ f) p μ ≤ C ^ (1/p) * eLpNorm g p ν`. No measurability assumption on `g` is
needed: its `eLpNorm` is infinite when it is not almost everywhere strongly measurable. -/
theorem eLpNorm_comp_le_of_map_le_smul {C : ℝ≥0∞} (hf : AEMeasurable f μ) (hmap : μ.map f ≤ C • ν)
    (p : ℝ≥0∞) :
    eLpNorm (g ∘ f) p μ ≤ C ^ (1 / p).toReal * eLpNorm g p ν := by
  by_cases hg : AEStronglyMeasurable g ν
  · rw [← eLpNorm_map_measure (hg.mono_ac (Measure.absolutelyContinuous_of_le_smul hmap)) hf]
    exact eLpNorm_le_of_measure_le_smul hmap
  rcases eq_or_ne C 0 with rfl | hC
  · -- `μ.map f ≤ 0` forces `μ = 0`.
    have hμ : μ = 0 := (Measure.map_eq_zero_iff hf).1 (le_antisymm (by simpa using hmap) bot_le)
    simp [hμ]
  simp [eLpNorm_of_not_aestronglyMeasurable hg, hC]

/-- **Measure-preserving change of variables on a preimage.** If `f` is a measurable embedding
carrying `μ` to `ν`, then the `Lᵖ` seminorm of `g ∘ f` on `f ⁻¹' s` is that of `g` on `s`. Neither
`g` nor `s` needs to be measurable. -/
theorem MeasurePreserving.eLpNorm_comp_restrict_preimage (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) (g : β → ε) (p : ℝ≥0∞) (s : Set β) :
    eLpNorm (g ∘ f) p (μ.restrict (f ⁻¹' s)) = eLpNorm g p (ν.restrict s) := by
  rw [← he.eLpNorm_map_measure, (hf.restrict_preimage_emb he s).map_eq]

/-- **Measure-preserving change of variables in `Lᵖ` on a preimage.** If `f` is a measurable
embedding carrying `μ` to `ν`, then `g ∘ f` is `Lᵖ` on `f ⁻¹' s` exactly when `g` is `Lᵖ` on
`s`. -/
theorem MeasurePreserving.memLp_comp_restrict_preimage_iff (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) {g : β → ε} {p : ℝ≥0∞} {s : Set β} :
    MemLp (g ∘ f) p (μ.restrict (f ⁻¹' s)) ↔ MemLp g p (ν.restrict s) := by
  rw [← he.memLp_map_measure_iff, (hf.restrict_preimage_emb he s).map_eq]

/-- **Measure-preserving change of variables into a set.** If `f` carries `μ` to `ν` and maps `s`
into a measurable set `t`, then `eLpNorm (g ∘ f) p (μ.restrict s) ≤ eLpNorm g p (ν.restrict t)`.
No measurability assumption on `g` is needed. -/
theorem MeasurePreserving.eLpNorm_comp_restrict_le_of_mapsTo (hf : MeasurePreserving f μ ν)
    {s : Set α} {t : Set β} (ht : MeasurableSet t) (h : Set.MapsTo f s t) (g : β → ε)
    (p : ℝ≥0∞) :
    eLpNorm (g ∘ f) p (μ.restrict s) ≤ eLpNorm g p (ν.restrict t) := by
  have hf' := hf.restrict_preimage ht
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono (s' := f ⁻¹' t) h le_rfl)).trans ?_
  simpa using eLpNorm_comp_le_of_map_le_smul (C := 1) hf'.measurable.aemeasurable
    (by rw [hf'.map_eq, one_smul]) p

/-- **Precomposition preserves `L^∞`.** If `g ∈ L^∞(ν)` and `f` is quasi-measure-preserving
from `μ` to `ν`, then `g ∘ f ∈ L^∞(μ)`. -/
theorem MemLp.comp_quasiMeasurePreserving_top (hg : MemLp g ∞ ν)
    (hf : QuasiMeasurePreserving f μ ν) : MemLp (g ∘ f) ∞ μ := by
  have hgm := hg.aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_exponent_top hgm] at hg
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero,
    eLpNorm_exponent_top (hgm.comp_quasiMeasurePreserving hf)]
  exact (eLpNormEssSup_le_of_ae_eNorm_bound (hf.ae ae_le_eLpNormEssSup)).trans_lt hg

/-- **Bounded functions of the first coordinate are in `L^∞`.** For every measure `μ` on a
product, if `g` is almost everywhere strongly measurable and bounded by `C` for the first
marginal `μ.map Prod.fst`, then `(x, y) ↦ g x` lies in `L^∞(μ)`. -/
theorem memLp_top_comp_fst {E : Type*} [NormedAddCommGroup E] {μ : Measure (α × β)}
    {g : α → E} (hg : AEStronglyMeasurable g (μ.map Prod.fst)) {C : ℝ}
    (hC : ∀ᵐ x ∂μ.map Prod.fst, ‖g x‖ ≤ C) : MemLp (fun z ↦ g z.1) ∞ μ :=
  memLp_top_of_bound (hg.comp_measurable measurable_fst) C
    (ae_of_ae_map measurable_fst.aemeasurable hC)

/-- **Pushforward into `Lᵖ` of the law.** If `f` lies in `Lᵖ(μ)` with values in a Borel
pseudometrizable space, then the identity lies in `Lᵖ(μ.map f)`. No separability assumption on the
codomain is needed. -/
theorem MemLp.id_map [TopologicalSpace.PseudoMetrizableSpace ε] [MeasurableSpace ε] [BorelSpace ε]
    {f : α → ε} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp id p (μ.map f) :=
  (memLp_map_measure_iff hf.aestronglyMeasurable.aestronglyMeasurable_id_map hf.aemeasurable).mpr hf

/-- **Functions of two coordinates of a finite-valued process.** Let `S` be a finite space with
measurable singletons. Under any finite measure on the paths `ι → S`, every function of two
coordinates of the path is in every `Lᵖ`. -/
theorem memLp_comp_eval_eval {ι S E : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure (ι → S)} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    {p : ℝ≥0∞} (F : S × S → E) (i j : ι) : MemLp (fun ω : ι → S ↦ F (ω i, ω j)) p μ :=
  MemLp.comp_of_map (f := fun ω : ι → S ↦ (ω i, ω j)) (g := F) .of_discrete
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable

/-- **`eLpNorm` bound for postcomposition.** A continuous semilinear map of the codomain scales
`eLpNorm` by at most its operator norm. No measurability assumption is needed: a function that
is not almost everywhere strongly measurable has infinite `eLpNorm`. -/
theorem _root_.ContinuousLinearMap.eLpNorm_comp_le {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] {u : α → E}
    {p : ℝ≥0∞} (A : E →SL[σ₁₂] F) :
    eLpNorm (fun x => A (u x)) p μ ≤ ‖A‖ₑ * eLpNorm u p μ := by
  by_cases hu : AEStronglyMeasurable u μ
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (A.continuous.comp_aestronglyMeasurable hu)
      (.of_forall fun x => A.le_opENorm (u x))
  by_cases hA : ‖A‖ₑ = 0
  · -- Each `A (u x)` has norm zero, so is inseparable from `0`: `A ∘ u` is thus a.e. strongly
    -- measurable, like the constant function `0`, with `eLpNorm` zero.
    have h0 (x : α) : ‖A (u x)‖ₑ = 0 := by simpa [hA] using A.le_opENorm (u x)
    have hm : AEStronglyMeasurable (fun x => A (u x)) μ :=
      aestronglyMeasurable_const.congr_inseparable (.of_forall fun x ↦ (inseparable_zero_iff_norm.2
        (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_eq_zero] using h0 x)).symm)
    simp [eLpNorm_zero_of_ae_eNorm_zero' hm (.of_forall h0)]
  rw [eLpNorm_of_not_aestronglyMeasurable hu, ENNReal.mul_top hA]
  exact le_top

/-- **Comparing two postcompositions by a continuous semilinear map.** For `1 ≤ p`, `A ∘ f` is
controlled in `Lᵖ` by `A ∘ g` and by `f - g`:
`‖A ∘ f‖_p ≤ ‖A ∘ g‖_p + ‖A‖ ‖f - g‖_p`. No measurability assumption is needed. -/
theorem _root_.ContinuousLinearMap.eLpNorm_comp_le_eLpNorm_comp_add_mul_eLpNorm_sub
    {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F]
    {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] {f g : α → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : E →SL[σ₁₂] F) :
    eLpNorm (fun x => A (f x)) p μ ≤ eLpNorm (fun x => A (g x)) p μ + ‖A‖ₑ * eLpNorm (f - g) p μ :=
  calc eLpNorm (fun x => A (f x)) p μ
      = eLpNorm ((fun x => A (g x)) + fun x => A ((f - g) x)) p μ := by
        congr 1
        ext x
        simp
    _ ≤ _ := (eLpNorm_add_le hp).trans (add_le_add le_rfl A.eLpNorm_comp_le)

/-- **Postcomposition with a map of linear growth.** A strongly measurable map `v` that grows at
most linearly, `‖v x‖ ≤ C (1 + ‖x‖)`, maps `Lᵖ` into `Lᵖ` over a finite measure: for
`u ∈ Lᵖ(μ; E)`, the function `v ∘ u` lies in `Lᵖ(μ; F)`. -/
theorem MemLp.comp_of_norm_le_mul_one_add {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [IsFiniteMeasure μ] {p : ℝ≥0∞} {u : α → E} {v : E → F}
    {C : ℝ} (hu : MemLp u p μ) (hv : StronglyMeasurable v) (hvC : ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖)) :
    MemLp (fun a ↦ v (u a)) p μ := by
  have hbound : MemLp (fun a ↦ C * (1 + ‖u a‖)) p μ :=
    ((memLp_const (1 : ℝ)).add hu.norm).const_mul C
  refine hbound.of_le (hv.aestronglyMeasurable.comp_aemeasurable hu.aemeasurable)
    (.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hvC (u a)).trans (le_abs_self _)

/-- **Postcomposition with a Lipschitz map.** Over a finite measure, a `K`-Lipschitz map `g`
sends `Lᵖ` into `Lᵖ`, whatever its value at `0`: for `u ∈ Lᵖ(μ; E)`, the function `g ∘ u` lies in
`Lᵖ(μ; F)`. Mathlib's `LipschitzWith.comp_memLp` needs `g 0 = 0` instead of a finite measure. -/
theorem _root_.LipschitzWith.comp_memLp_of_isFiniteMeasure {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [IsFiniteMeasure μ] {p : ℝ≥0∞}
    {K : ℝ≥0} {g : E → F} (hg : LipschitzWith K g) {u : α → E} (hu : MemLp u p μ) :
    MemLp (fun x ↦ g (u x)) p μ := by
  have hm : AEStronglyMeasurable (fun x ↦ g (u x)) μ :=
    hg.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  refine ((hu.norm.const_mul K).add (memLp_const ‖g 0‖)).of_le hm (.of_forall fun x ↦ ?_)
  have h := hg.norm_sub_le (u x) 0
  rw [sub_zero] at h
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  linarith [norm_sub_norm_le (g (u x)) (g 0)]

/-- **Weighted measure-preserving change of variables into a set.** If `f` carries `μ` to `ν` and
maps `s` into a measurable set `t`, and `L` is a continuous semilinear map of norm at most `κ`,
then `‖L ∘ g ∘ f‖_{Lᵖ(μ|s)} ≤ κ ‖g‖_{Lᵖ(ν|t)}`. No measurability assumption on `g` is needed. -/
theorem MeasurePreserving.eLpNorm_clm_comp_restrict_le_of_mapsTo {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ₁₂ : 𝕜 →+* 𝕜₂}
    [RingHomIsometric σ₁₂] (hf : MeasurePreserving f μ ν) {s : Set α} {t : Set β}
    (ht : MeasurableSet t) (h : Set.MapsTo f s t) {L : E →SL[σ₁₂] F} {κ : ℝ≥0} (hL : ‖L‖ ≤ κ)
    (g : β → E) (p : ℝ≥0∞) :
    eLpNorm (fun x => L (g (f x))) p (μ.restrict s) ≤ κ * eLpNorm g p (ν.restrict t) :=
  L.eLpNorm_comp_le.trans (mul_le_mul' (eNorm_le_coe.2 (NNReal.coe_le_coe.1 hL))
    (hf.eLpNorm_comp_restrict_le_of_mapsTo ht h g p))

end MeasureTheory

open MeasureTheory Set

/-- **Pushing a ball integral forward.** If `Φ` is `L`-Lipschitz, `L ≠ 0`, and `Φ_* μ ≤ K ν`, then
`∫_{B(c, s)} g ∘ Φ dμ ≤ K ∫_{B(Φ c, L s)} g dν` for every measurable `g ≥ 0`. -/
theorem LipschitzWith.setLIntegral_ball_comp_le_of_map_le {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y} {Φ : X → Y} {L : ℝ≥0} {K : ℝ≥0∞}
    (hΦ : LipschitzWith L Φ) (hL : L ≠ 0) (hmap : μ.map Φ ≤ K • ν) {g : Y → ℝ≥0∞}
    (hg : Measurable g) (c : X) (s : ℝ) :
    ∫⁻ x in Metric.ball c s, g (Φ x) ∂μ ≤ K * ∫⁻ y in Metric.ball (Φ c) (L * s), g y ∂ν := by
  calc ∫⁻ x in Metric.ball c s, g (Φ x) ∂μ
      ≤ ∫⁻ x in Φ ⁻¹' Metric.ball (Φ c) (L * s), g (Φ x) ∂μ :=
        lintegral_mono_set (hΦ.mapsTo_ball hL c s)
    _ = ∫⁻ y in Metric.ball (Φ c) (L * s), g y ∂μ.map Φ :=
        (setLIntegral_map Metric.isOpen_ball.measurableSet hg hΦ.continuous.measurable).symm
    _ ≤ ∫⁻ y in Metric.ball (Φ c) (L * s), g y ∂(K • ν) :=
        lintegral_mono' (Measure.restrict_mono subset_rfl hmap) le_rfl
    _ = K * ∫⁻ y in Metric.ball (Φ c) (L * s), g y ∂ν := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- **Pushing a ball average forward.** If `Φ` is `L`-Lipschitz, `L ≠ 0`, `Φ_* μ ≤ K ν`, and
`ν (B(Φ c, L s)) ≤ D μ (B(c, s))`, then `⨍_{B(c, s)} g ∘ Φ dμ ≤ K D ⨍_{B(Φ c, L s)} g dν` for every
measurable `g ≥ 0`. -/
theorem LipschitzWith.setLAverage_ball_comp_le_of_map_le {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y} {Φ : X → Y} {L : ℝ≥0} {K : ℝ≥0∞} {D : ℝ≥0}
    (hΦ : LipschitzWith L Φ) (hL : L ≠ 0) (hmap : μ.map Φ ≤ K • ν) {g : Y → ℝ≥0∞}
    (hg : Measurable g) {c : X} {s : ℝ}
    (hD : ν (Metric.ball (Φ c) (L * s)) ≤ D * μ (Metric.ball c s)) :
    ⨍⁻ x in Metric.ball c s, g (Φ x) ∂μ ≤ K * D * ⨍⁻ y in Metric.ball (Φ c) (L * s), g y ∂ν := by
  set A := ⨍⁻ y in Metric.ball (Φ c) (L * s), g y ∂ν
  rcases eq_or_ne (μ (Metric.ball c s)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ (Metric.ball c s)) ⊤ with htop | htop
  · simp [setLAverage_eq, htop]
  have hν : ν (Metric.ball (Φ c) (L * s)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top htop) hD
  have hint := hΦ.setLIntegral_ball_comp_le_of_map_le hL hmap hg c s
  rw [← measure_mul_setLAverage _ hν] at hint
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  calc (μ (Metric.ball c s))⁻¹ * ∫⁻ x in Metric.ball c s, g (Φ x) ∂μ
      ≤ (μ (Metric.ball c s))⁻¹ * (K * (ν (Metric.ball (Φ c) (L * s)) * A)) := by gcongr
    _ ≤ (μ (Metric.ball c s))⁻¹ * (K * (D * μ (Metric.ball c s) * A)) := by gcongr
    _ = K * D * A * ((μ (Metric.ball c s))⁻¹ * μ (Metric.ball c s)) := by ring
    _ = K * D * A := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- **`eLpNorm` is invariant under postcomposition with an isometry fixing zero.** No measurability
assumption is needed: `u` and `f ∘ u` are almost everywhere strongly measurable together, since `f`
is an embedding. -/
theorem Isometry.eLpNorm_comp_of_map_zero {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [SeminormedAddCommGroup G] {f : F → G} (hf : Isometry f)
    (hf0 : f 0 = 0) (u : α → F) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => f (u x)) p μ = eLpNorm u p μ := by
  have hm : AEStronglyMeasurable (fun x => f (u x)) μ ↔ AEStronglyMeasurable u μ :=
    hf.isEmbedding.aestronglyMeasurable_comp_iff
  by_cases hu : AEStronglyMeasurable u μ
  · refine eLpNorm_congr_eNorm_ae (hm.2 hu) hu (ae_of_all _ fun x => ?_)
    rw [← ofReal_norm, ← ofReal_norm, hf.norm_map_of_map_zero hf0]
  · rw [eLpNorm_of_not_aestronglyMeasurable hu, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 hu)]

variable {α R R₂ F G : Type*} [MeasurableSpace α] [Semiring R] [Semiring R₂] {σ : R →+* R₂}
  {σ' : R₂ →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [NormedAddCommGroup F] [Module R F] [SeminormedAddCommGroup G] [Module R₂ G]

/-- **`eLpNorm` is invariant under postcomposition with a linear isometry.** -/
@[simp]
theorem LinearIsometry.eLpNorm_comp (L : F →ₛₗᵢ[σ] G) (u : α → F) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => L (u x)) p μ = eLpNorm u p μ :=
  L.isometry.eLpNorm_comp_of_map_zero L.map_zero u p μ

/-- **`eLpNorm` is invariant under postcomposition with a linear isometric equivalence.** -/
@[simp]
theorem LinearIsometryEquiv.eLpNorm_comp (L : F ≃ₛₗᵢ[σ] G) (u : α → F) (p : ℝ≥0∞)
    (μ : Measure α) : eLpNorm (fun x => L (u x)) p μ = eLpNorm u p μ :=
  L.toLinearIsometry.eLpNorm_comp u p μ

namespace Homeomorph

variable {α β ε : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [TopologicalSpace ε] [ContinuousENorm ε]
  {μ : Measure α} {ν : Measure β}

/-- **Local `Lᵖ` integrability under a measure-preserving homeomorphism.** If `g` lies in `Lᵖ(ν)`
on every compact subset of `U` and the homeomorphism `e` carries `μ` to `ν`, then `g ∘ e` lies in
`Lᵖ(μ)` on every compact subset of `e⁻¹(U)`. -/
theorem memLp_comp_restrict_of_forall_isCompact (e : α ≃ₜ β) (he : MeasurePreserving e μ ν)
    {U : Set β} {g : β → ε} {p : ℝ≥0∞}
    (hg : ∀ K, IsCompact K → K ⊆ U → MemLp g p (ν.restrict K)) {K : Set α} (hK : IsCompact K)
    (hKU : K ⊆ e ⁻¹' U) : MemLp (g ∘ e) p (μ.restrict K) := by
  rw [← e.preimage_image K]
  exact (hg _ (hK.image e.continuous) (image_subset_iff.2 hKU)).comp_measurePreserving
    (he.restrict_preimage_emb e.measurableEmbedding _)

end Homeomorph
