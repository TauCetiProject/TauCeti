/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Group.Pointwise
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Approximate identities and mollified measures

An approximate identity is a family of kernels `φ i : G → ℝ` that are nonnegative, have integral
`1`, and whose supports shrink to `0`, as for Mathlib's `convolution_tendsto_right`. This file
proves that convolution with such a family approximates a function uniformly on a set `s` when the
function is uniformly continuous on a neighbourhood of `s`
(`MeasureTheory.tendstoUniformlyOn_convolution_lsmul`), and that it mollifies a measure `ν` on an
open set `Ω` into functions `x ↦ ∫ φ i (x - t) dν(t)` that converge to `ν` against every continuous
function `g` with compact support in `Ω` (`MeasureTheory.tendsto_integral_integral_sub_smul`): the
mollified measures converge vaguely. The pairing of a mollified measure with `g` is computed by
Fubini (`MeasureTheory.integral_integral_sub_smul_swap`).

No symmetry or smoothness of the kernels is assumed, so the results apply to normalized bumps
(`ContDiffBump.normed`) and to radial kernels alike. Radial kernels are the ones that mollify
subharmonic functions from above.

Mollifying a locally finite measure with a smooth compactly supported kernel gives a smooth
function, whose support is compact when the measure is carried by a compact set.

Measures whose mass asymptotically lies in closed balls shrinking to a point concentrate at that
point, which is how approximate identities given by measures are usually recognized.

For a finite measure on the whole space, dilating an integrable real or complex kernel
gives weak convergence against bounded continuous tests, with the mass of the kernel as factor.
This applies even to kernels with full support, such as Poisson kernels.

## Main declarations

* `MeasureTheory.tendstoUniformlyOn_convolution_lsmul`: `φ i ⋆ g → g` uniformly on a set `s` for
  `g` uniformly continuous on a neighbourhood of `s`.
* `MeasureTheory.tendstoUniformly_convolution_lsmul`: the global case.
* `MeasureTheory.integral_sub_smul_eq_zero_of_notMem_cthickening`: a translated kernel pairs to
  `0` with `g` when the translation is far from the support of `g`.
* `MeasureTheory.integral_integral_sub_smul_swap`:
  `∫ (∫ φ (x - t) dν(t)) • g x dx = ∫ ∫ φ (x - t) • g x dx dν(t)`.
* `MeasureTheory.tendsto_integral_integral_sub_smul`: the mollified measures converge vaguely.
* `HasCompactSupport.contDiff_integral_sub`, `HasCompactSupport.integral_sub_of_ae_mem`: the
  mollified measure `x ↦ ∫ φ (x - t) dν(t)` is smooth, and compactly supported when `ν` is carried
  by a compact set.
* `MeasureTheory.tendsto_measure_of_mem_nhds_of_tendsto_closedBall`: measures whose mass
  asymptotically lies in closed balls shrinking to `x` concentrate at `x`.
* `MeasureTheory.tendsto_integral_integral_sub_smul_of_dilation`: dilations of an integrable
  kernel recover a finite measure up to the mass of the kernel.
-/

public section

open ContinuousLinearMap Filter Function Metric Set
open scoped Convolution ENNReal Topology

namespace MeasureTheory

variable {G F : Type*} [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type*} {l : Filter ι}

/-- **Concentration on shrinking balls.** Let the total masses of the measures `m i`, and the masses
they give to the closed balls of radius `r i` centred at `x`, tend to the same limit `c`. If
`r i → 0`, then the mass that `m i` gives to each neighbourhood of `x` tends to `c`. -/
theorem tendsto_measure_of_mem_nhds_of_tendsto_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {m : ι → Measure X} {x : X} {r : ι → ℝ} {c : ℝ≥0∞}
    (hr : Tendsto r l (𝓝 0)) (hm : Tendsto (fun i ↦ m i univ) l (𝓝 c))
    (hball : Tendsto (fun i ↦ m i (closedBall x (r i))) l (𝓝 c)) {U : Set X} (hU : U ∈ 𝓝 x) :
    Tendsto (fun i ↦ m i U) l (𝓝 c) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hball hm ?_
    (.of_forall fun i ↦ measure_mono (subset_univ U))
  filter_upwards [hr.eventually_lt_const hδ] with i hi
  exact measure_mono ((closedBall_subset_ball hi).trans hδU)

section FiniteMeasure

variable {E : Type*} [MeasurableSpace E] {ρ : Measure E}

/-- **Mollified measures are smooth.** For a locally finite measure `ν` and a `C^n` function `φ`
with compact support, the function `x ↦ ∫ t, φ (x - t) ∂ν` is `C^n`. -/
theorem _root_.HasCompactSupport.contDiff_integral_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {φ : E → F} {n : ℕ∞}
    (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ n φ) (ν : Measure E) [IsLocallyFiniteMeasure ν] :
    ContDiff ℝ n fun x ↦ ∫ t, φ (x - t) ∂ν := by
  have h : (fun x ↦ ∫ t, φ (x - t) ∂ν) = (fun _ ↦ (1 : ℝ)) ⋆[lsmul ℝ ℝ, ν] φ := by
    ext x
    simp only [convolution_lsmul, one_smul]
  rw [h]
  exact hφc.contDiff_convolution_right (lsmul ℝ ℝ) (locallyIntegrable_const 1) hφ

/-- If a measure `ν` is carried by a compact set and `φ` has compact support, then the function
`x ↦ ∫ t, φ (x - t) ∂ν` has compact support. -/
theorem _root_.HasCompactSupport.integral_sub_of_ae_mem {E : Type*} [AddGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [MeasurableSpace E] {φ : E → F}
    (hφc : HasCompactSupport φ) {ν : Measure E} {K : Set E} (hK : IsCompact K)
    (hν : ∀ᵐ t ∂ν, t ∈ K) : HasCompactSupport fun x ↦ ∫ t, φ (x - t) ∂ν := by
  refine .intro (hφc.isCompact.add hK) fun x hx ↦ integral_eq_zero_of_ae (hν.mono fun t ht ↦ ?_)
  exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨x - t, h, t, ht, sub_add_cancel x t⟩

/-- Convolving an integrable vector-valued kernel with a finite measure gives an
integrable function for any s-finite right-invariant reference measure. -/
theorem Integrable.integral_comp_sub [AddGroup E] [MeasurableAdd₂ E] [MeasurableNeg E]
    [SFinite ρ] [ρ.IsAddRightInvariant] {k : E → F} (hk : Integrable k ρ)
    (ν : Measure E) [IsFiniteMeasure ν] :
    Integrable (fun x ↦ ∫ a, k (x - a) ∂ν) ρ :=
  ((measurePreserving_prod_sub ν ρ).integrable_comp_of_integrable
    (hk.comp_snd ν)).integral_prod_right

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Pairing against a finite measure.** Move the translations from the integrable
kernel onto the essentially bounded test. Neither function needs compact support. -/
theorem integral_integral_sub_smul_eq_integral_smul_integral_add
    [AddGroup E] [MeasurableAdd₂ E] [MeasurableNeg E] [SFinite ρ]
    [ρ.IsAddRightInvariant] {k : E → 𝕜} (hk : Integrable k ρ)
    (ν : Measure E) [IsFiniteMeasure ν] {g : E → F}
    (hg : AEStronglyMeasurable g ρ) {B : ℝ} (hB : ∀ᵐ x ∂ρ, ‖g x‖ ≤ B) :
    (∫ x, (∫ a, k (x - a) ∂ν) • g x ∂ρ) = ∫ z, k z • ∫ a, g (z + a) ∂ν ∂ρ := by
  have hi : Integrable (uncurry fun a x ↦ k (x - a) • g x) (ν.prod ρ) :=
    ((measurePreserving_prod_sub ν ρ).integrable_comp_of_integrable
      (hk.comp_snd ν)).smul_bdd B hg.comp_snd (Measure.quasiMeasurePreserving_snd.ae hB)
  have hj : Integrable (uncurry fun a z ↦ k z • g (z + a)) (ν.prod ρ) := by
    simpa only [comp_def, uncurry, add_sub_cancel_right] using!
      (measurePreserving_prod_add_right ν ρ).integrable_comp_of_integrable hi
  simp_rw [← integral_smul_const, ← integral_smul]
  rw [← integral_integral_swap hi, ← integral_integral_swap hj]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  rw [← integral_add_right_eq_self (μ := ρ) (fun x ↦ k (x - a) • g x) a]
  simp only [add_sub_cancel_right]

variable [NormedAddCommGroup E] [BorelSpace E]

/-- **Dilations of an integrable kernel recover a finite measure** multiplied by
the integral of the kernel, against every bounded continuous Banach-valued test.
The kernel may be real or complex and have unbounded support. -/
theorem tendsto_integral_integral_sub_smul_of_dilation [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ρ.IsAddHaarMeasure] {k : E → 𝕜} (hk : Integrable k ρ)
    (ν : Measure E) [IsFiniteMeasure ν] {g : E → F}
    (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun ε : ℝ ↦ ∫ x, (∫ a, (ε ^ Module.finrank ℝ E)⁻¹ • k (ε⁻¹ • (x - a)) ∂ν) •
      g x ∂ρ) (𝓝[>] 0) (𝓝 ((∫ z, k z ∂ρ) • ∫ a, g a ∂ν)) := by
  let f : E → F := fun z ↦ ∫ a, g (z + a) ∂ν
  have hf : Continuous f := continuous_of_dominated
    (fun z ↦ (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun z ↦ ae_of_all _ fun a ↦ hB (z + a)) (integrable_const B)
    (ae_of_all _ fun a ↦ hg.comp (continuous_id.add continuous_const))
  have hfB : ∀ᵐ z ∂ρ, ‖f z‖ ≤ B * ν.real univ :=
    ae_of_all _ fun z ↦ norm_integral_le_of_norm_le_const (ae_of_all _ fun a ↦ hB (z + a))
  have ht := TauCeti.tendsto_integral_comp_inv_smul_smul hk hf.aestronglyMeasurable hfB
    hf.continuousAt
  have hf₀ : f 0 = ∫ a, g a ∂ν := by simp [f]
  rw [hf₀] at ht
  exact ht.congr fun ε ↦ (integral_integral_sub_smul_eq_integral_smul_integral_add
    (hk.inv_pow_finrank_smul_comp_inv_smul ε) ν hg.aestronglyMeasurable (ae_of_all _ hB)).symm

end FiniteMeasure

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup G]

/-- **Approximate identities converge uniformly on a set.** Let `φ i` be nonnegative kernels of
integral `1` whose supports shrink to `0`. Then `φ i ⋆ g → g` uniformly on a set `s` when `g` is
uniformly continuous on a `δ`-neighbourhood of `s`. Only the values on that neighbourhood matter,
so `g` need not be continuous or measurable elsewhere. -/
theorem tendstoUniformlyOn_convolution_lsmul [BorelSpace G] [SecondCountableTopology G]
    [CompleteSpace F] [μ.IsAddLeftInvariant] [SFinite μ]
    {φ : ι → G → ℝ}
    (hφ0 : ∀ᶠ i in l, ∀ x, 0 ≤ φ i x) (hφ1 : ∀ᶠ i in l, ∫ x, φ i x ∂μ = 1)
    (hφs : Tendsto (fun i ↦ support (φ i)) l (𝓝 0).smallSets) {g : G → F} {s : Set G} {δ : ℝ}
    (hδ : 0 < δ) (hg : UniformContinuousOn g (thickening δ s)) :
    TendstoUniformlyOn (fun i ↦ φ i ⋆[lsmul ℝ ℝ, μ] g) g l s := by
  -- Cut `g` off outside the `δ`-neighbourhood of `s`, to make it measurable.
  set g' : G → F := (thickening δ s).indicator g
  have hmg' : AEStronglyMeasurable g' μ :=
    (aestronglyMeasurable_indicator_iff isOpen_thickening.measurableSet).2
      (hg.continuousOn.aestronglyMeasurable isOpen_thickening.measurableSet)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuousOn_iff.1 hg (ε / 2) (half_pos hε)
  filter_upwards [hφ0, hφ1, tendsto_smallSets_iff.1 hφs _ (ball_mem_nhds 0 (lt_min hη hδ))]
    with i h0 h1 hs x hx
  have hxy {y : G} (hy : y ∈ ball x (min η δ)) : y ∈ thickening δ s :=
    mem_thickening_iff.2 ⟨x, hx, (mem_ball.1 hy).trans_le (min_le_right _ _)⟩
  -- The convolution at `x` only reads `g` on `ball x (min η δ)`, where `g = g'`.
  have heq : (φ i ⋆[lsmul ℝ ℝ, μ] g) x = (φ i ⋆[lsmul ℝ ℝ, μ] g') x := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : φ i t = 0
    · simp [ht]
    have ht' : x - t ∈ ball x (min η δ) := by
      simpa [dist_eq_norm] using mem_ball_zero_iff.1 (hs ht)
    simp [g', indicator_of_mem (hxy ht')]
  rw [dist_comm, heq]
  refine (dist_convolution_le (half_pos hε).le hs h0 h1 hmg' fun y hy ↦ ?_).trans_lt
    (half_lt_self hε)
  rw [show g' y = g y from indicator_of_mem (hxy hy) g]
  exact (hgη y (hxy hy) x (self_subset_thickening hδ s hx)
    ((mem_ball.1 hy).trans_le (min_le_left _ _))).le

/-- **Approximate identities converge uniformly.** Let `φ i` be nonnegative kernels of integral
`1` whose supports shrink to `0`. Then `φ i ⋆ g → g` uniformly for every uniformly continuous
`g`. -/
theorem tendstoUniformly_convolution_lsmul [BorelSpace G] [SecondCountableTopology G]
    [CompleteSpace F] [μ.IsAddLeftInvariant] [SFinite μ]
    {φ : ι → G → ℝ}
    (hφ0 : ∀ᶠ i in l, ∀ x, 0 ≤ φ i x) (hφ1 : ∀ᶠ i in l, ∫ x, φ i x ∂μ = 1)
    (hφs : Tendsto (fun i ↦ support (φ i)) l (𝓝 0).smallSets) {g : G → F}
    (hg : UniformContinuous g) :
    TendstoUniformly (fun i ↦ φ i ⋆[lsmul ℝ ℝ, μ] g) g l :=
  tendstoUniformlyOn_univ.1 <|
    tendstoUniformlyOn_convolution_lsmul hφ0 hφ1 hφs one_pos hg.uniformContinuousOn

omit [MeasurableSpace G] in
/-- A kernel `φ` supported in `closedBall 0 R`, translated by a point `t` farther than `R` from the
support of `g`, vanishes wherever `g` does not: `φ (x - t) • g x = 0` for every `x`. -/
theorem sub_smul_eq_zero_of_notMem_cthickening {φ : G → ℝ} {R : ℝ}
    (hφs : support φ ⊆ closedBall 0 R) {g : G → F} {t : G} (ht : t ∉ cthickening R (tsupport g))
    (x : G) : φ (x - t) • g x = 0 := by
  refine smul_eq_zero.2 (or_iff_not_imp_right.2 fun hx ↦ by_contra fun h ↦ ht ?_)
  simpa using TauCeti.sub_mem_cthickening (subset_tsupport _ hx) (hφs h)

/-- A kernel `φ` supported in `closedBall 0 R`, translated by a point `t` farther than `R` from the
support of `g`, has product `0` with `g`: `∫ φ (x - t) • g x dx = 0`. -/
theorem integral_sub_smul_eq_zero_of_notMem_cthickening {φ : G → ℝ} {R : ℝ}
    (hφs : support φ ⊆ closedBall 0 R) {g : G → F} {t : G} (ht : t ∉ cthickening R (tsupport g)) :
    ∫ x, φ (x - t) • g x ∂μ = 0 :=
  integral_eq_zero_of_ae (.of_forall (sub_smul_eq_zero_of_notMem_cthickening hφs ht))

end SeminormedAddCommGroup

variable [NormedAddCommGroup G] [ProperSpace G] [BorelSpace G] [CompleteSpace F]

omit [MeasurableSpace G] [BorelSpace G] in
/-- The points of an open set `Ω` in a closed neighbourhood of a compact set `K`, contained in `Ω`,
form a compact subset of `Ω`. -/
private theorem isCompact_preimage_val_cthickening {Ω : TopologicalSpace.Opens G} {K : Set G}
    (hK : IsCompact K) {R : ℝ} (hRΩ : cthickening R K ⊆ Ω) :
    IsCompact (((↑) : Ω → G) ⁻¹' cthickening R K) :=
  (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hRΩ)).2 hK.cthickening

/-- **Pairing a mollified measure with a function.** Let `ν` be a measure on an open set `Ω`, finite
on compact sets, `g` continuous with compact support, and `φ` continuous with support in
`closedBall 0 R`, where the closed `R`-neighbourhood of the support of `g` lies in `Ω`. Then
`∫ (∫ φ (x - t) dν(t)) • g x dx = ∫ (∫ φ (x - t) • g x dx) dν(t)`. -/
theorem integral_integral_sub_smul_swap {Ω : TopologicalSpace.Opens G} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ] {g : G → F} (hg : Continuous g)
    (hgc : HasCompactSupport g) {φ : G → ℝ} (hφ : Continuous φ) {R : ℝ}
    (hφs : support φ ⊆ closedBall 0 R) (hRΩ : cthickening R (tsupport g) ⊆ Ω) :
    ∫ x, (∫ t, φ (x - t) ∂ν) • g x ∂μ = ∫ t, ∫ x, φ (x - t) • g x ∂μ ∂ν := by
  -- Only the `t` in the closed `R`-neighbourhood `s` of the support of `g` contribute.
  set s : Set Ω := (↑) ⁻¹' cthickening R (tsupport g)
  have hs : IsCompact s := isCompact_preimage_val_cthickening hgc.isCompact hRΩ
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
  have hφc : HasCompactSupport φ :=
    .intro (isCompact_closedBall 0 R) fun y hy ↦ by_contra fun h ↦ hy (hφs h)
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  have hint : Integrable (Function.uncurry fun x (t : Ω) ↦ φ (x - t) • g x)
      (μ.prod (ν.restrict s)) := by
    refine Integrable.mono' (((hg.integrable_of_hasCompactSupport hgc).norm.const_mul M).comp_fst
      _) ((hφ.comp (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))).smul
          (hg.comp continuous_fst)).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_smul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun (t : Ω) (ht : t ∉ s) ↦
    integral_sub_smul_eq_zero_of_notMem_cthickening (μ := μ) (g := g) hφs ht]
  calc ∫ x, (∫ t, φ (x - t) ∂ν) • g x ∂μ
      = ∫ x, ∫ t in s, φ (x - t) • g x ∂ν ∂μ := by
        congr 1 with x
        rw [← integral_smul_const _ (g x)]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun (t : Ω) ht ↦
          sub_smul_eq_zero_of_notMem_cthickening hφs ht x).symm
    _ = ∫ t in s, ∫ x, φ (x - t) • g x ∂μ ∂ν := integral_integral_swap hint

variable [μ.IsAddHaarMeasure]

/-- **Mollified measures converge vaguely.** Let `ν` be a measure on an open set `Ω`, finite on
compact sets, and let `φ i` be continuous nonnegative kernels of integral `1` whose supports shrink
to `0`. The mollifications `x ↦ ∫ φ i (x - t) dν(t)` of `ν` converge to `ν` against every
continuous `g` with compact support in `Ω`: `∫ (∫ φ i (x - t) dν(t)) • g x dx → ∫ g dν`. -/
theorem tendsto_integral_integral_sub_smul {Ω : TopologicalSpace.Opens G} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] {g : G → F} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgΩ : tsupport g ⊆ Ω) {φ : ι → G → ℝ} (hφc : ∀ᶠ i in l, Continuous (φ i))
    (hφ0 : ∀ᶠ i in l, ∀ x, 0 ≤ φ i x) (hφ1 : ∀ᶠ i in l, ∫ x, φ i x ∂μ = 1)
    (hφs : Tendsto (fun i ↦ support (φ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i ↦ ∫ x, (∫ t, φ i (x - t) ∂ν) • g x ∂μ) l (𝓝 (∫ t, g t ∂ν)) := by
  have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  -- A compact neighbourhood `K` of the support of `g` in `Ω`, and its preimage `s` in `Ω`.
  obtain ⟨δ, hδ, hδΩ⟩ := hgc.isCompact.exists_cthickening_subset_open Ω.isOpen hgΩ
  set s : Set Ω := (↑) ⁻¹' cthickening δ (tsupport g)
  have hs : IsCompact s := isCompact_preimage_val_cthickening hgc.isCompact hδΩ
  have hgs (t : Ω) (ht : t ∉ s) : g t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (self_subset_cthickening _ h)
  -- Pairing with the mollified measure is integrating the convolution of `g` with the reflected
  -- kernels `ψ i`, which form an approximate identity too.
  set ψ : ι → G → ℝ := fun i y ↦ φ i (-y)
  have hψ (i : ι) (t : G) : (ψ i ⋆[lsmul ℝ ℝ, μ] g) t = ∫ x, φ i (x - t) • g x ∂μ := by
    simp only [ψ, convolution_eq_swap, lsmul_apply, neg_sub]
  have hψs : Tendsto (fun i ↦ support (ψ i)) l (𝓝 0).smallSets := by
    refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
    filter_upwards [tendsto_smallSets_iff.1 hφs _
      (continuous_neg.tendsto' (0 : G) 0 neg_zero ht)] with i hi y hy
    simpa using hi hy
  have hlim := (((tendstoUniformly_convolution_lsmul (μ := μ) (φ := ψ)
    (hφ0.mono fun i hi y ↦ hi (-y)) (hφ1.mono fun i hi ↦ (integral_neg_eq_self (φ i) μ).trans hi)
    hψs (hgc.uniformContinuous_of_continuous hg)).comp Subtype.val).tendstoUniformlyOn
      (s := s)).tendsto_setIntegral_of_continuousOn (μ := ν) hs hs.isClosed.measurableSet
    (hφc.mono fun i hi ↦ ((hgc.continuous_convolution_right (lsmul ℝ ℝ)
      (hi.comp continuous_neg).locallyIntegrable hg).comp continuous_subtypeVal).continuousOn)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgs]
  refine hlim.congr' ?_
  filter_upwards [hφc, tendsto_smallSets_iff.1 hφs _ (ball_mem_nhds 0 hδ)] with i hc hi
  rw [integral_integral_sub_smul_swap hg hgc hc (hi.trans ball_subset_closedBall) hδΩ]
  -- The paired function vanishes off `s`.
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) fun t ht ↦
    (hψ i t).trans (integral_sub_smul_eq_zero_of_notMem_cthickening
      (hi.trans ball_subset_closedBall) ht)).trans
    (integral_congr_ae (.of_forall fun t : Ω ↦ hψ i t))

end MeasureTheory
