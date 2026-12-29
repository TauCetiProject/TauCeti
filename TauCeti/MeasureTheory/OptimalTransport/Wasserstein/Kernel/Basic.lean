/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.MeasureTheory.Function.Lp.Kernel
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Compact
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Duality
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# The Wasserstein distance under Markov kernels

For Markov kernels `κ` and `η` into a common metric space, the `p`-Wasserstein distance of the two
mixtures `κ ∘ₘ μ` and `η ∘ₘ ν` is controlled by the pointwise distances of the kernels,
integrated against any coupling `π` of the sources:

`W_p (κ ∘ₘ μ, η ∘ₘ ν) ≤ ‖(x, x') ↦ W_p (κ x, η x')‖_{L^p (π)}`,

for every finite exponent `1 ≤ p < ∞`. In particular a Markov kernel whose laws satisfy the
pointwise Wasserstein-Lipschitz bound `W_p (κ x, κ y) ≤ L d(x, y)` satisfies the pairwise
inequality `W_p (κ ∘ₘ μ, κ ∘ₘ ν) ≤ L W_p (μ, ν)` when both mixtures have finite `p`-moment.
This is the Wasserstein contraction estimate for Markov kernels that underlies Wasserstein
contraction of Markov chains and coarse Ricci curvature.

The ground space `Y` is a separable pseudometric space whose measurable structure is
standard Borel and contains the open sets, for instance a Polish metric space with its Borel
σ-algebra. The two-kernel estimate only requires measurable source spaces; the Lipschitz
corollary also requires an extended pseudometric on the source. Both mixtures are assumed to
have finite `p`-moment. Into a Polish space, strong duality with bounded continuous potentials gives
both estimates for every exponent `0 ≤ p ≤ ∞` and without conditions on the moments.

A Markov kernel that multiplies the Wasserstein distance between probability measures by at most
`c` moves the law of its chain towards any probability measure `ν` up to the *one-step defect*
`W_p (κ ∘ₘ ν, ν)` of `ν`, which vanishes when `ν` is invariant: by induction from the triangle
inequality,

`W_p ((κ ^ k) ∘ₘ μ, ν) ≤ c ^ k W_p (μ, ν) + (∑ i < k, c ^ i) W_p (κ ∘ₘ ν, ν)`.

For an invariant law `π` at finite distance from `ν` the same argument gives
`(1 - c) W_p (π, ν) ≤ W_p (κ ∘ₘ ν, ν)`, which bounds the distance from `π` to `ν` by the one-step
defect of `ν` when `c < 1`. These two statements need only the triangle inequality, so they hold
for every exponent `1 ≤ p` on a standard Borel extended pseudometric space with measurable distance.

## Main statements

* `TauCeti.wassersteinEDist_comp_le_eLpNorm` — the Wasserstein distance of two mixtures is at most
  the `L^p (π)` seminorm of any almost-everywhere bound on the pointwise distances of the kernels;
* `TauCeti.wassersteinEDist_comp_le_mul` — a Markov kernel with `W_p (κ x, κ y) ≤ L d(x, y)`
  satisfies `W_p (κ ∘ₘ μ, κ ∘ₘ ν) ≤ L W_p (μ, ν)`;
* `TauCeti.wassersteinEDist_comp_le_eLpNorm_of_polishSpace`,
  `TauCeti.wassersteinEDist_comp_le_mul_of_polishSpace` — the same into a Polish space, for every
  exponent `0 ≤ p ≤ ∞` and without conditions on the moments;
* `ProbabilityTheory.Kernel.wassersteinEDist_pow_comp_le` — on a bounded space, iterating gives
  `W_p ((κ ^ t) ∘ₘ μ, (κ ^ t) ∘ₘ ν) ≤ L ^ t W_p (μ, ν)` for a Markov kernel `κ` on it.
* `ProbabilityTheory.Kernel.wassersteinEDist_pow_comp_le_add` — the law after `k` steps is within
  `c ^ k W_p (μ, ν)` plus a geometric sum times the one-step defect of `ν` from `ν`;
* `ProbabilityTheory.Kernel.Invariant.one_sub_mul_wassersteinEDist_le` — the distance from an
  invariant law to `ν`, multiplied by `1 - c`, is at most the one-step defect of `ν`.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Chapters 4 and 5,
  for the gluing argument and the measurable selection of optimal plans that it replaces.
* Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, J. Funct. Anal. 256 (2009),
  810--864, for the contraction of Wasserstein distances by Markov kernels.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

universe u u' v

variable {X : Type u} {X' : Type u'} {Y : Type v} [MeasurableSpace X] [MeasurableSpace X']
  [MeasurableSpace Y] {p : ℝ≥0∞}

variable [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace.SeparableSpace Y]

/- The classical argument glues the source coupling with a measurable family of near-optimal
couplings of `κ x` and `η x'`, which requires a measurable selection theorem. We avoid it by
duality. First, quantize the target: measurable maps `Q₁`, `Q₂` with values in a common finite set
move `κ ∘ₘ μ` and `η ∘ₘ ν` by a small `L^p` displacement
(`TauCeti.exists_eLpNorm_edist_le`), which reduces the problem to the mixtures of the quantized
kernels. These mixtures live on a finite subspace, where strong Kantorovich duality holds
(`TauCeti.exists_continuous_forall_add_le_transportCost_le`). Integrating a dual pair `(φ, ψ)`
first against the kernels and then against `π` turns its dual value into
`∫ (Φ x + Ψ x') dπ`, and weak duality for the pair `(κ x, η x')` bounds each `Φ x + Ψ x'` by the
`p`-th power of `W_p (κ x, η x')` plus the quantization displacements
(`TauCeti.ofReal_integral_add_integral_le_wassersteinEDist_add_rpow`). -/

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace.SeparableSpace Y] in
/-- The dual value of two potentials for two mixtures is the integral, against a coupling of the
sources, of their dual values for the pairs of kernel laws. -/
private theorem kantorovichDualValue_comp_comp_eq_integral {μ : Measure X} {ν : Measure X'}
    {κ : Kernel X Y} {η : Kernel X' Y} {π : Measure (X × X')} (hπ : IsCoupling π μ ν)
    {f₁ f₂ : Y → ℝ} (hf₁ : Integrable f₁ (κ ∘ₘ μ)) (hf₂ : Integrable f₂ (η ∘ₘ ν)) :
    kantorovichDualValue (κ ∘ₘ μ) (η ∘ₘ ν) f₁ f₂ =
      ∫ z, ((∫ y, f₁ y ∂κ z.1) + ∫ y, f₂ y ∂η z.2) ∂π := by
  -- a mixture is the composition of its kernel with a constant kernel, so integrals against
  -- it are iterated integrals
  rw [Measure.comp_eq_comp_const_apply] at hf₁ hf₂
  have hF₁ : Integrable (fun x ↦ ∫ y, f₁ y ∂κ x) μ := by
    simpa only [Kernel.const_apply] using hf₁.integral_comp
  have hF₂ : Integrable (fun x ↦ ∫ y, f₂ y ∂η x) ν := by
    simpa only [Kernel.const_apply] using hf₂.integral_comp
  rw [kantorovichDualValue_def, Measure.comp_eq_comp_const_apply, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp hf₁, Kernel.integral_comp hf₂, Kernel.const_apply, Kernel.const_apply,
    ← kantorovichDualValue_def, kantorovichDualValue_eq_integral hπ hF₁ hF₂]

/-- **Duality on a finite subspace.** For measurable maps `q₁`, `q₂` into a finite subspace `t`, if
the distance of the kernel laws, enlarged by the two displacements of `q₁` and `q₂`, is almost
everywhere at most `G`, then the Wasserstein distance of the quantized mixtures is at most the
`L^p (π)` seminorm of `G`. This is strong Kantorovich duality for the quantized mixtures combined
with weak duality for each pair of kernel laws. -/
private theorem wassersteinEDist_map_comp_map_comp_le_eLpNorm (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ : Measure X} {ν : Measure X'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ : Kernel X Y} {η : Kernel X' Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {π : Measure (X × X')} (hπ : IsCoupling π μ ν) {t : Finset Y} {q₁ q₂ : Y → (t : Set Y)}
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂) {G : X × X' → ℝ≥0∞} (hG : AEMeasurable G π)
    (hκη : ∀ᵐ z ∂π, wassersteinEDist p (κ z.1) (η z.2) +
      (eLpNorm (fun y ↦ edist y (q₁ y : Y)) p (κ z.1) +
        eLpNorm (fun y ↦ edist y (q₂ y : Y)) p (η z.2)) ≤ G z) :
    wassersteinEDist p ((κ ∘ₘ μ).map q₁) ((η ∘ₘ ν).map q₂) ≤ eLpNorm G p π := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set α := (κ ∘ₘ μ).map q₁
  set β := (η ∘ₘ ν).map q₂
  have : IsProbabilityMeasure α := inferInstanceAs (IsProbabilityMeasure ((κ ∘ₘ μ).map q₁))
  have : IsProbabilityMeasure β := inferInstanceAs (IsProbabilityMeasure ((η ∘ₘ ν).map q₂))
  refine (ENNReal.rpow_le_rpow_iff hr).1 ?_
  rw [wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp,
    eLpNorm_rpow_eq_lintegral hp0 hp hG]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set c : ↥(t : Set Y) × ↥(t : Set Y) → ℝ := fun z ↦ dist z.1 z.2 ^ p.toReal
  have hc : Continuous c := continuous_dist.rpow_const fun _ ↦ Or.inr hr.le
  obtain ⟨φ, ψ, hφc, hψc, hfeas, hle⟩ := exists_continuous_forall_add_le_transportCost_le
    (μ := α) (ν := β) hc (fun _ ↦ by positivity) (NNReal.coe_pos.2 hε)
  have hcost : (fun z : ↥(t : Set Y) × ↥(t : Set Y) ↦ edist z.1 z.2 ^ p.toReal)
      = fun z ↦ ENNReal.ofReal (c z) := by
    funext z
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr.le]
  rw [hcost]
  refine hle.trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_coe_nnreal]
  gcongr
  -- the potentials, read through the quantizers, are bounded and measurable
  obtain ⟨Cφ, hCφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨Cψ, hCψ⟩ := isCompact_univ.exists_bound_of_continuousOn hψc.continuousOn
  have hf₁ (ρ : Measure Y) [IsFiniteMeasure ρ] : Integrable (fun y ↦ φ (q₁ y)) ρ :=
    .of_bound (hφc.measurable.comp hq₁).aestronglyMeasurable Cφ
      (.of_forall fun y ↦ hCφ _ (mem_univ _))
  have hf₂ (ρ : Measure Y) [IsFiniteMeasure ρ] : Integrable (fun y ↦ ψ (q₂ y)) ρ :=
    .of_bound (hψc.measurable.comp hq₂).aestronglyMeasurable Cψ
      (.of_forall fun y ↦ hCψ _ (mem_univ _))
  -- integrating the potentials against the kernels turns the dual value into an integral
  -- against the source coupling
  have hvalue : kantorovichDualValue α β φ ψ =
      ∫ z, ((∫ y, φ (q₁ y) ∂κ z.1) + ∫ y, ψ (q₂ y) ∂η z.2) ∂π := by
    rw [kantorovichDualValue_def,
      integral_map hq₁.aemeasurable hφc.aestronglyMeasurable,
      integral_map hq₂.aemeasurable hψc.aestronglyMeasurable, ← kantorovichDualValue_def,
      kantorovichDualValue_comp_comp_eq_integral hπ (hf₁ _) (hf₂ _)]
  rw [hvalue]
  refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
    (lintegral_mono_ae (hκη.mono fun z hz ↦ ?_))
  -- pointwise, weak duality for the pair of kernel laws
  refine (ofReal_integral_add_integral_le_wassersteinEDist_add_rpow hp1 hp
    (measurable_subtypeVal.comp hq₁) (measurable_subtypeVal.comp hq₂)
    (fun y y' ↦ hfeas (q₁ y) (q₂ y')) (hf₁ _) (hf₂ _)).trans (ENNReal.rpow_le_rpow hz hr.le)

/-- **The quantized estimate.** For quantizers `Q₁`, `Q₂` with values in a common finite set, the
Wasserstein distance of the quantized mixtures is at most the `L^p (π)` seminorm of a bound on the
pointwise distances of the kernels, enlarged by the two quantization displacements. -/
private theorem wassersteinEDist_map_comp_map_comp_le (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ : Measure X} {ν : Measure X'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ : Kernel X Y} {η : Kernel X' Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {π : Measure (X × X')} (hπ : IsCoupling π μ ν) {g : X × X' → ℝ≥0∞} (hg : AEMeasurable g π)
    (hκη : ∀ᵐ z ∂π, wassersteinEDist p (κ z.1) (η z.2) ≤ g z)
    {t : Finset Y} {Q₁ Q₂ : Y → Y} (hQ₁ : Measurable Q₁) (hQ₂ : Measurable Q₂)
    (hQ₁t : ∀ y, Q₁ y ∈ t) (hQ₂t : ∀ y, Q₂ y ∈ t) :
    wassersteinEDist p ((κ ∘ₘ μ).map Q₁) ((η ∘ₘ ν).map Q₂) ≤
      eLpNorm g p π + (eLpNorm (fun y ↦ edist y (Q₁ y)) p (κ ∘ₘ μ) +
        eLpNorm (fun y ↦ edist y (Q₂ y)) p (η ∘ₘ ν)) := by
  -- the quantizers, read as maps to the finite subspace `t`
  let q₁ : Y → (t : Set Y) := fun y ↦ ⟨Q₁ y, Finset.mem_coe.2 (hQ₁t y)⟩
  let q₂ : Y → (t : Set Y) := fun y ↦ ⟨Q₂ y, Finset.mem_coe.2 (hQ₂t y)⟩
  have hq₁ : Measurable q₁ := hQ₁.subtype_mk
  have hq₂ : Measurable q₂ := hQ₂.subtype_mk
  set α := (κ ∘ₘ μ).map q₁
  set β := (η ∘ₘ ν).map q₂
  have : IsProbabilityMeasure α := inferInstanceAs (IsProbabilityMeasure ((κ ∘ₘ μ).map q₁))
  have : IsProbabilityMeasure β := inferInstanceAs (IsProbabilityMeasure ((η ∘ₘ ν).map q₂))
  -- the quantization displacement at each source point
  have hd₁ : Measurable fun y ↦ edist y (Q₁ y) := measurable_id.edist hQ₁
  have hd₂ : Measurable fun y ↦ edist y (Q₂ y) := measurable_id.edist hQ₂
  set e₁ : X → ℝ≥0∞ := fun x ↦ eLpNorm (fun y ↦ edist y (Q₁ y)) p (κ x)
  set e₂ : X' → ℝ≥0∞ := fun x ↦ eLpNorm (fun y ↦ edist y (Q₂ y)) p (η x)
  have he₁ : Measurable e₁ := measurable_eLpNorm_kernel κ hd₁.stronglyMeasurable
  have he₂ : Measurable e₂ := measurable_eLpNorm_kernel η hd₂.stronglyMeasurable
  -- the inclusion of `t` is an isometry, so it does not increase the distance
  have hα : α.map (↑) = (κ ∘ₘ μ).map Q₁ := Measure.map_map measurable_subtypeVal hq₁
  have hβ : β.map (↑) = (η ∘ₘ ν).map Q₂ := Measure.map_map measurable_subtypeVal hq₂
  have hincl : wassersteinEDist p ((κ ∘ₘ μ).map Q₁) ((η ∘ₘ ν).map Q₂) ≤
      wassersteinEDist p α β := by
    rw [← hα, ← hβ]
    simpa using wassersteinEDist_map_le_mul measurable_edist measurable_subtypeVal
      isometry_subtypeVal.lipschitzWith α β (p := p)
  -- on the finite subspace, strong duality compares the distance with the source coupling
  set G : X × X' → ℝ≥0∞ := fun z ↦ g z + (e₁ z.1 + e₂ z.2)
  have hGm : AEMeasurable G π :=
    hg.add ((he₁.comp measurable_fst).add (he₂.comp measurable_snd)).aemeasurable
  have hdual : wassersteinEDist p α β ≤ eLpNorm G p π :=
    wassersteinEDist_map_comp_map_comp_le_eLpNorm hp1 hp hπ hq₁ hq₂ hGm
      (hκη.mono fun z hz ↦ add_le_add_left hz _)
  -- Minkowski's inequality splits the bound into its three contributions
  calc wassersteinEDist p ((κ ∘ₘ μ).map Q₁) ((η ∘ₘ ν).map Q₂)
      ≤ eLpNorm G p π := hincl.trans hdual
    _ ≤ eLpNorm g p π + (eLpNorm (fun z : X × X' ↦ e₁ z.1) p π +
          eLpNorm (fun z : X × X' ↦ e₂ z.2) p π) :=
        (eLpNorm_add_le hp1).trans (add_le_add le_rfl (eLpNorm_add_le hp1))
    _ = _ := by
        have h₁ : eLpNorm (fun z : X × X' ↦ e₁ z.1) p π = eLpNorm e₁ p μ :=
          eLpNorm_comp_measurePreserving he₁.aestronglyMeasurable hπ.measurePreserving_fst
        have h₂ : eLpNorm (fun z : X × X' ↦ e₂ z.2) p π = eLpNorm e₂ p ν :=
          eLpNorm_comp_measurePreserving he₂.aestronglyMeasurable hπ.measurePreserving_snd
        rw [h₁, h₂, eLpNorm_eLpNorm_kernel κ μ hd₁.aestronglyMeasurable,
          eLpNorm_eLpNorm_kernel η ν hd₂.aestronglyMeasurable]

variable [StandardBorelSpace Y]

/-- **The Wasserstein distance of two mixtures.** For Markov kernels `κ` and `η` into a
separable pseudometric space with a standard Borel measurable structure, probability
measures `μ` and `ν` whose mixtures have finite `p`-moment, and a finite exponent `1 ≤ p < ∞`,
the Wasserstein distance of the mixtures `κ ∘ₘ μ` and `η ∘ₘ ν` is at most the `L^p (π)` seminorm
of any `π`-almost-everywhere bound `g` on the pointwise distance
`(x, x') ↦ W_p (κ x, η x')`, for every coupling `π` of `μ` and `ν`. -/
theorem wassersteinEDist_comp_le_eLpNorm (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ : Measure X} {ν : Measure X'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ : Kernel X Y} {η : Kernel X' Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκμ : HasFiniteMoment p (κ ∘ₘ μ)) (hην : HasFiniteMoment p (η ∘ₘ ν))
    {π : Measure (X × X')} (hπ : IsCoupling π μ ν) {g : X × X' → ℝ≥0∞}
    (hκη : ∀ᵐ z ∂π, wassersteinEDist p (κ z.1) (η z.2) ≤ g z) :
    wassersteinEDist p (κ ∘ₘ μ) (η ∘ₘ ν) ≤ eLpNorm g p π := by
  -- a bound that is not almost everywhere measurable has infinite seminorm
  by_cases hg : AEStronglyMeasurable g π
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hg]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2 / 2 with hδ
  have hδ0 : δ ≠ 0 :=
    (ENNReal.half_pos (ENNReal.half_pos (by exact_mod_cast hε.ne')).ne').ne'
  have hδε : δ + δ + (δ + δ) = ε := by rw [hδ, ENNReal.add_halves, ENNReal.add_halves]
  -- quantize both mixtures onto a common finite set, with displacement at most `δ`
  obtain ⟨s₁, Q₁, hQ₁, hQ₁s, h₁⟩ := exists_eLpNorm_edist_le hp1 hp hκμ hδ0
  obtain ⟨s₂, Q₂, hQ₂, hQ₂s, h₂⟩ := exists_eLpNorm_edist_le hp1 hp hην hδ0
  classical
  have hmid := wassersteinEDist_map_comp_map_comp_le hp1 hp hπ hg.aemeasurable hκη hQ₁ hQ₂
    (t := s₁ ∪ s₂) (fun y ↦ Finset.mem_union_left _ (hQ₁s y))
    (fun y ↦ Finset.mem_union_right _ (hQ₂s y))
  calc wassersteinEDist p (κ ∘ₘ μ) (η ∘ₘ ν)
      ≤ wassersteinEDist p (κ ∘ₘ μ) ((κ ∘ₘ μ).map Q₁) +
          (wassersteinEDist p ((κ ∘ₘ μ).map Q₁) ((η ∘ₘ ν).map Q₂) +
            wassersteinEDist p ((η ∘ₘ ν).map Q₂) (η ∘ₘ ν)) :=
        (wassersteinEDist_triangle measurable_edist hp1 _ ((κ ∘ₘ μ).map Q₁) _).trans
          (by gcongr; exact wassersteinEDist_triangle measurable_edist hp1 _ ((η ∘ₘ ν).map Q₂) _)
    _ ≤ δ + ((eLpNorm g p π + (δ + δ)) + δ) := by
        rw [wassersteinEDist_comm measurable_edist p ((η ∘ₘ ν).map Q₂)]
        gcongr
        · exact (wassersteinEDist_map_le measurable_edist.aestronglyMeasurable
            hQ₁.aemeasurable p).trans h₁
        · exact hmid.trans (by gcongr)
        · exact (wassersteinEDist_map_le measurable_edist.aestronglyMeasurable
            hQ₂.aemeasurable p).trans h₂
    _ = eLpNorm g p π + ε := by
        rw [← hδε]
        ring

omit [OpensMeasurableSpace Y] [TopologicalSpace.SeparableSpace Y] [StandardBorelSpace Y] in
/-- If every coupling of the sources bounds the distance of the mixtures by the `L^p` seminorm of a
bound on the distances of the kernel laws, then a kernel with `W_p (κ x, κ y) ≤ L d(x, y)`
multiplies distances by at most `L`. -/
private theorem wassersteinEDist_comp_le_mul_of_forall_isCoupling [PseudoEMetricSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {κ : Kernel X Y} {L : ℝ≥0}
    (hκ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ L * edist x y)
    (h : ∀ (π : Measure (X × X)) (g : X × X → ℝ≥0∞), IsCoupling π μ ν →
      (∀ z, wassersteinEDist p (κ z.1) (κ z.2) ≤ g z) →
      wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ eLpNorm g p π) :
    wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ L * wassersteinEDist p μ ν := by
  rcases eq_or_ne L 0 with rfl | hL
  · simpa using h _ 0 (isCoupling_prod μ ν) fun z ↦ by simpa using hκ z.1 z.2
  -- every coupling of the sources bounds the mixtures, with its objective scaled by `L`
  have hcoupling : ∀ π, IsCoupling π μ ν → wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤
      L * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
    intro π hπ
    by_cases hd : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) π
    swap
    · simp [eLpNorm_of_not_aestronglyMeasurable hd, hL]
    refine (h π (fun z ↦ L * edist z.1 z.2) hπ fun z ↦ hκ z.1 z.2).trans ?_
    exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (hd.aemeasurable.const_mul _).aestronglyMeasurable (.of_forall fun z ↦ by simp) p
  by_contra hbound
  have hsource : wassersteinEDist p μ ν < wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) / L := by
    refine (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hL))
      (Or.inl ENNReal.coe_ne_top)).2 ?_
    simpa only [mul_comm] using lt_of_not_ge hbound
  obtain ⟨π, hπ, hπlt⟩ := wassersteinEDist_lt_iff.1 hsource
  have hobj : L * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π <
      wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) := by
    simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hπlt
  exact (hcoupling π hπ).not_gt hobj

/-- **Wasserstein-Lipschitz Markov kernels.** If the laws of a Markov kernel `κ` into a
separable pseudometric space with a standard Borel measurable structure satisfy
`W_p (κ x, κ y) ≤ L d(x, y)` for a finite exponent `1 ≤ p < ∞`, then
`W_p (κ ∘ₘ μ, κ ∘ₘ ν) ≤ L W_p (μ, ν)` for all probability measures `μ` and `ν` whose mixtures have
finite `p`-moment. -/
theorem wassersteinEDist_comp_le_mul [PseudoEMetricSpace X] (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ : Kernel X Y} [IsMarkovKernel κ]
    (hκμ : HasFiniteMoment p (κ ∘ₘ μ)) (hκν : HasFiniteMoment p (κ ∘ₘ ν)) {L : ℝ≥0}
    (hκ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ L * edist x y) :
    wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ L * wassersteinEDist p μ ν :=
  wassersteinEDist_comp_le_mul_of_forall_isCoupling hκ fun _ _ hπ hg ↦
    wassersteinEDist_comp_le_eLpNorm hp1 hp hκμ hκν hπ (.of_forall hg)

section Polish

variable {Y : Type*} [PseudoMetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure X'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {κ : Kernel X Y} {η : Kernel X' Y} [IsMarkovKernel κ] [IsMarkovKernel η]

/-- The case of a finite positive exponent in `wassersteinEDist_comp_le_eLpNorm_of_polishSpace`:
integrate bounded continuous dual potentials against the kernels and the source coupling, and apply
weak duality to each pair of kernel laws. -/
private theorem wassersteinEDist_comp_le_eLpNorm_of_polishSpace_of_ne_top (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {π : Measure (X × X')} (hπ : IsCoupling π μ ν) {g : X × X' → ℝ≥0∞}
    (hg : AEMeasurable g π) (hκη : ∀ᵐ z ∂π, wassersteinEDist p (κ z.1) (η z.2) ≤ g z) :
    wassersteinEDist p (κ ∘ₘ μ) (η ∘ₘ ν) ≤ eLpNorm g p π := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine (ENNReal.rpow_le_rpow_iff hr).1 ?_
  rw [wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp,
    eLpNorm_rpow_eq_lintegral hp0 hp hg]
  have hc : Continuous fun z : Y × Y ↦ edist z.1 z.2 ^ p.toReal :=
    ENNReal.continuous_rpow_const.comp continuous_edist
  refine (isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
    hc.lowerSemicontinuous).2 ?_
  rintro _ ⟨φ, ψ, hfeas, rfl⟩
  rw [kantorovichDualValue_comp_comp_eq_integral hπ (φ.integrable _) (ψ.integrable _)]
  refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
    (lintegral_mono_ae (hκη.mono fun z hz ↦ ?_))
  refine le_trans ?_ (ENNReal.rpow_le_rpow hz hr.le)
  rw [wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp, ← kantorovichDualValue_def]
  exact hfeas.ofReal_kantorovichDualValue_le_transportCost (φ.integrable _) (ψ.integrable _)

/-- **The Wasserstein distance of two mixtures in a Polish space.** For Markov kernels `κ` and `η`
into a Polish space and every exponent `0 ≤ p ≤ ∞`, the Wasserstein distance of the mixtures
`κ ∘ₘ μ` and `η ∘ₘ ν` is at most the `L^p (π)` seminorm of any `π`-almost-everywhere bound `g` on
the pointwise distance `(x, x') ↦ W_p (κ x, η x')`, for every coupling `π` of `μ` and `ν`. Unlike in
`TauCeti.wassersteinEDist_comp_le_eLpNorm`, the mixtures need not have finite moments. -/
theorem wassersteinEDist_comp_le_eLpNorm_of_polishSpace {π : Measure (X × X')}
    (hπ : IsCoupling π μ ν) {g : X × X' → ℝ≥0∞}
    (hκη : ∀ᵐ z ∂π, wassersteinEDist p (κ z.1) (η z.2) ≤ g z) :
    wassersteinEDist p (κ ∘ₘ μ) (η ∘ₘ ν) ≤ eLpNorm g p π := by
  -- a bound that is not almost everywhere measurable has infinite seminorm
  by_cases hg : AEStronglyMeasurable g π
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hg]
  have hfin {q : ℝ≥0∞} (hq : q ≠ ∞) (hqp : q ≤ p) :
      wassersteinEDist q (κ ∘ₘ μ) (η ∘ₘ ν) ≤ eLpNorm g q π := by
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [wassersteinEDist_exponent_zero measurable_edist ⟨_, isCoupling_prod _ _⟩]
      exact zero_le
    · exact wassersteinEDist_comp_le_eLpNorm_of_polishSpace_of_ne_top hq0 hq hπ hg.aemeasurable
        (hκη.mono fun z hz ↦ (wassersteinEDist_mono_exponent hqp _ _).trans hz)
  rcases eq_or_ne p ∞ with rfl | hp
  · -- `W_∞` is the supremum of the distances for finite exponents
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    rw [wassersteinEDist_top_eq_iSup]
    exact iSup_le fun q ↦ (hfin ENNReal.coe_ne_top le_top).trans
      (eLpNorm_le_eLpNorm_of_exponent_le le_top)
  · exact hfin hp le_rfl

/-- **Wasserstein-Lipschitz Markov kernels into Polish spaces**, for every exponent `0 ≤ p ≤ ∞`. If
the laws of a Markov kernel `κ` satisfy `W_p (κ x, κ y) ≤ L d(x, y)`, then
`W_p (κ ∘ₘ μ, κ ∘ₘ ν) ≤ L W_p (μ, ν)` for all probability measures `μ` and `ν`. Unlike in
`TauCeti.wassersteinEDist_comp_le_mul`, the mixtures need not have finite moments. -/
theorem wassersteinEDist_comp_le_mul_of_polishSpace [PseudoEMetricSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {κ : Kernel X Y} [IsMarkovKernel κ] {L : ℝ≥0}
    (hκ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ L * edist x y) :
    wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ L * wassersteinEDist p μ ν :=
  wassersteinEDist_comp_le_mul_of_forall_isCoupling hκ fun _ _ hπ hg ↦
    wassersteinEDist_comp_le_eLpNorm_of_polishSpace hπ (.of_forall hg)

end Polish

end TauCeti

namespace ProbabilityTheory.Kernel

open TauCeti

section Defect

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [StandardBorelSpace X]
  {p c : ℝ≥0∞}

/-- **Contraction up to the one-step defect.** Let `κ` be a Markov kernel that multiplies the
`p`-Wasserstein distance between any two probability measures by at most `c`, with `1 ≤ p`. For
probability measures `μ` and `ν`, the law after `k` steps from `μ` is within
`c ^ k * W_p (μ, ν)` of `ν`, up to the geometric sum `∑ i < k, c ^ i` times the one-step defect
`W_p (κ ∘ₘ ν, ν)` of `ν`. -/
theorem wassersteinEDist_pow_comp_le_add (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp : 1 ≤ p) (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ c * wassersteinEDist p μ ν)
    (k : ℕ) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p ((κ ^ k) ∘ₘ μ) ν ≤
      c ^ k * wassersteinEDist p μ ν +
        (∑ i ∈ Finset.range k, c ^ i) * wassersteinEDist p (κ ∘ₘ ν) ν := by
  induction k with
  | zero => simp [one_def]
  | succ k ih =>
    calc wassersteinEDist p ((κ ^ (k + 1)) ∘ₘ μ) ν
        ≤ wassersteinEDist p (κ ∘ₘ ((κ ^ k) ∘ₘ μ)) (κ ∘ₘ ν) +
            wassersteinEDist p (κ ∘ₘ ν) ν := by
          rw [pow_succ', mul_def, ← Measure.comp_assoc]
          exact wassersteinEDist_triangle hd hp _ _ _
      _ ≤ c * (c ^ k * wassersteinEDist p μ ν +
            (∑ i ∈ Finset.range k, c ^ i) * wassersteinEDist p (κ ∘ₘ ν) ν) +
            wassersteinEDist p (κ ∘ₘ ν) ν := by
          gcongr
          exact (hκ _ _).trans (by gcongr)
      _ = c ^ (k + 1) * wassersteinEDist p μ ν +
            (∑ i ∈ Finset.range (k + 1), c ^ i) * wassersteinEDist p (κ ∘ₘ ν) ν := by
          rw [geom_sum_succ, pow_succ']
          ring

/-- **Distance from an invariant law.** Let `π` be invariant under a finite kernel `κ`, let `ν` be
a finite measure at finite `p`-Wasserstein distance from `π`, with `1 ≤ p`, and suppose that `κ`
multiplies this distance by at most `c`. Then `(1 - c) * W_p (π, ν)` is at most the one-step
defect `W_p (κ ∘ₘ ν, ν)` of `ν`; for `c < 1` this bounds the distance from `π` to `ν`. -/
theorem Invariant.one_sub_mul_wassersteinEDist_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp : 1 ≤ p) {κ : Kernel X X}
    [IsFiniteKernel κ] {π ν : Measure X} [IsFiniteMeasure ν] (hπ : κ.Invariant π)
    (hκ : wassersteinEDist p (κ ∘ₘ π) (κ ∘ₘ ν) ≤ c * wassersteinEDist p π ν)
    (hπν : wassersteinEDist p π ν ≠ ∞) :
    (1 - c) * wassersteinEDist p π ν ≤ wassersteinEDist p (κ ∘ₘ ν) ν := by
  have hle : wassersteinEDist p π ν ≤
      c * wassersteinEDist p π ν + wassersteinEDist p (κ ∘ₘ ν) ν :=
    calc wassersteinEDist p π ν = wassersteinEDist p (κ ∘ₘ π) ν := by rw [hπ.def]
      _ ≤ _ := wassersteinEDist_triangle hd hp _ (κ ∘ₘ ν) _
      _ ≤ _ := by gcongr
  rw [ENNReal.sub_mul fun _ _ ↦ hπν, one_mul]
  exact tsub_le_iff_left.2 hle

end Defect

variable {S : Type*} [MeasurableSpace S] [PseudoMetricSpace S] [OpensMeasurableSpace S]
  [TopologicalSpace.SeparableSpace S] [StandardBorelSpace S] [BoundedSpace S] {p : ℝ≥0∞}
  {c : ℝ≥0}

/-- **Contraction of the `t`-step laws.** On a bounded separable pseudometric space with a standard
Borel measurable structure containing the open sets, if the rows of a Markov kernel `κ` satisfy
`W_p (κ x, κ y) ≤ c * edist x y` for all pairs, with `1 ≤ p < ∞`, then
`W_p ((κ ^ t) ∘ₘ μ, (κ ^ t) ∘ₘ ν) ≤ c ^ t * W_p (μ, ν)` for all probability measures `μ` and `ν`. -/
theorem wassersteinEDist_pow_comp_le (κ : Kernel S S) [IsMarkovKernel κ] (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (hκ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ c * edist x y) (t : ℕ)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p ((κ ^ t : Kernel S S) ∘ₘ μ) ((κ ^ t : Kernel S S) ∘ₘ ν) ≤
      c ^ t * wassersteinEDist p μ ν := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure μ
  induction t with
  | zero => simp [one_def]
  | succ t ih =>
    rw [pow_succ', mul_def, ← Measure.comp_assoc, ← Measure.comp_assoc, pow_succ', mul_assoc]
    exact (wassersteinEDist_comp_le_mul hp1 hp (hasFiniteMoment_of_boundedSpace _)
      (hasFiniteMoment_of_boundedSpace _) hκ).trans (by gcongr)

end ProbabilityTheory.Kernel
