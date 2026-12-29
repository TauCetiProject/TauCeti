/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Topology.PartitionOfUnity.Approximation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of compactly supported functions: cutoffs and finite-rank approximation

A compactly supported continuous function with values in a real normed space can be
approximated in integral norm by finite sums of real compactly supported scalar functions
times vectors from any prescribed dense subset. Only finiteness of the measure on compact
sets is needed. In particular, no global finiteness or countability assumption is imposed.

This is the partition-of-unity approximation used to lift convolution coefficients through
dense coefficient maps. We use Mathlib's compactly supported partitions of unity.

The integral of the extension by zero of `f` along an open embedding `e` against a measure `μ` is
the integral of `f` against the pullback `μ.comap e`
(`CompactlySupportedContinuousMap.integral_extendZero`). This compares integrals of test
functions on an open subspace with integrals on the ambient space. In particular the uniqueness
part of the Riesz–Markov–Kakutani theorem localizes to an open set `s` of a second countable
locally compact Hausdorff space: two measures that vanish off `s` and are finite on its compact
subsets are equal as soon as they give the same integral to the compactly supported continuous
functions supported in `s`
(`MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported_of_isOpen`). Such measures need
not be finite on compact subsets of the whole space, as a density blowing up at the boundary of `s`
shows, so Mathlib's `MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported` does not apply
to them directly.

On a locally compact `R1Space` with measurable open sets, a compact set `K` inside an open set
`U` has a compactly supported Urysohn cutoff whose integral against every measure is at most the
mass of `U`, and at least the mass of `K` for measures finite on compact sets. Conversely, on a
locally compact `R1Space`, a measure against which every nonnegative compactly supported
continuous function has finite lower integral is finite on compact sets.

For a measure that is also positive on nonempty open sets, a continuous scalar function is zero as
soon as its integrals against all compactly supported continuous functions vanish.

## Main declarations

* `CompactlySupportedContinuousMap.exists_integral_norm_sub_sum_smul_lt`: finite-rank
  approximation in integral norm.
* `IsCompact.exists_compactlySupported_measure_le_integral_le`: a compactly supported cutoff
  whose integral lies between the masses of a compact set and of an open neighbourhood of it.
* `IsCompact.exists_compactlySupported_nnreal_measure_le_lintegral`: a cutoff with values in `ℝ≥0`
  and support in an open set `U`, whose lower integral against every measure is at least the mass
  of a compact subset of `U`.
* `TauCeti.isFiniteMeasureOnCompacts_of_lintegral_lt_top`: a measure against which every
  nonnegative compactly supported continuous function has finite lower integral is finite on
  compact sets.
* `TauCeti.integrable_of_forall_lintegral_lt_top`: against such a measure, every continuous function
  of compact support is integrable.
* `IsOpen.measure_eq_zero_of_forall_lintegral_eq_zero`: for a regular measure, an open set is null
  if the functions supported in it have integral zero.
* `Continuous.exists_compactlySupported_integral_mul_ne_zero`: a continuous scalar function that is
  not zero has a nonzero integral against some compactly supported continuous function.
* `CompactlySupportedContinuousMap.integral_extendZero`: integrals of extensions by zero along
  open embeddings are integrals against pullback measures.
* `MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported_of_isOpen`: measures carried by
  an open set and finite on its compact subsets are determined by the integrals of the compactly
  supported continuous functions supported in it.
* `TauCeti.exists_seq_compactlySupported_forall_integral_eq_imp_eq`: on a locally compact, second
  countable Hausdorff space, a single sequence of compactly supported continuous functions
  determines the measures that are finite on compact sets.
* `MeasureTheory.LocallyIntegrable.integrable_continuous_smul_of_hasCompactSupport`: `g • f` is
  integrable when `f` is locally integrable with compact support and `g` is continuous.
* `TauCeti.integrable_smul_of_eqOn_compact`: `p • a` is integrable when `a` is continuous and
  vanishes off a compact set `K` on which `p` agrees with a continuous function; `p` itself need
  not be measurable.
* `TauCeti.tsupport_slice_subset`, `TauCeti.integrable_slice`: the slices `y ↦ a (x, y)` of a
  continuous map on a product with support in a closed ball about zero have support in the ball of
  the same radius, and so are integrable.
-/

public section

open MeasureTheory Set Metric
open scoped CompactlySupported ComplexConjugate ENNReal NNReal

namespace CompactlySupportedContinuousMap

section ExtendZero

open Topology

variable {X Y E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating the extension by zero of `f` along an open embedding `e` against `μ` is
integrating `f` against the pullback of `μ` along `e`. -/
theorem integral_extendZero {e : X → Y} (he : IsOpenEmbedding e) (f : C_c(X, E))
    (μ : Measure Y) : ∫ y, f.extendZero he y ∂μ = ∫ x, f x ∂μ.comap e := by
  have hme := he.measurableEmbedding
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
    f.extendZero_apply_of_notMem_range he hy, ← hme.map_comap, hme.integral_map]
  simp

/-- **Riesz uniqueness on an open set.** On a second countable locally compact Hausdorff space,
two measures that vanish off an open set `s`, are finite on the compact subsets of `s` and give
the same integral to every compactly supported continuous function supported in `s` are equal. -/
theorem _root_.MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported_of_isOpen
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {s : Set X} (hs : IsOpen s)
    {μ ν : Measure X} (hμ : μ sᶜ = 0) (hν : ν sᶜ = 0)
    (hμK : ∀ K, IsCompact K → K ⊆ s → μ K < ∞) (hνK : ∀ K, IsCompact K → K ⊆ s → ν K < ∞)
    (h : ∀ g : C_c(X, ℝ), tsupport g ⊆ s → ∫ x, g x ∂μ = ∫ x, g x ∂ν) : μ = ν := by
  -- Both measures are pushed forward from their pullbacks to `s`, which are finite on compact sets
  -- and hence regular, so that `Measure.ext_of_integral_eq_on_compactlySupported` applies on `s`.
  have hsm := hs.measurableSet
  have hemb : IsOpenEmbedding ((↑) : s → X) := hs.isOpenEmbedding_subtypeVal
  have hmap : ∀ ρ : Measure X, ρ sᶜ = 0 → (ρ.comap ((↑) : s → X)).map (↑) = ρ := fun ρ hρ ↦ by
    rw [map_comap_subtypeVal hsm, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hρ)]
  have hfin : ∀ ρ : Measure X, (∀ K, IsCompact K → K ⊆ s → ρ K < ∞) →
      IsFiniteMeasureOnCompacts (ρ.comap ((↑) : s → X)) := fun ρ hρ ↦ ⟨fun K hK ↦ by
    rw [comap_subtypeVal_apply hsm]
    exact hρ _ (hK.image continuous_subtypeVal) (Subtype.coe_image_subset _ _)⟩
  have : LocallyCompactSpace s := hs.locallyCompactSpace
  have := hfin μ hμK
  have := hfin ν hνK
  have := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μ.comap ((↑) : s → X))
  have := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (ν.comap ((↑) : s → X))
  rw [← hmap μ hμ, ← hmap ν hν]
  congr 1
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  rw [← integral_extendZero hemb, ← integral_extendZero hemb]
  exact h _ ((tsupport_extendZero hemb f).trans_subset (Subtype.coe_image_subset _ _))

end ExtendZero

variable {X E : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite sums of scalar compactly supported functions times vectors from a dense set
approximate every compactly supported continuous function in integral norm. -/
theorem exists_integral_norm_sub_sum_smul_lt (f : C_c(X, E)) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : Dense S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset S) (φ : s → C_c(X, ℝ)),
      (∫ x, ‖f x - ∑ i : s, φ i x • (i.val.val : E)‖ ∂μ) < ε := by
  classical
  -- A fixed compact neighbourhood bounds the measures of all the approximation supports.
  obtain ⟨K, hK, hfK⟩ := exists_compact_superset f.hasCompactSupport
  let δ := ε / (μ.real K + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨s, ρ, hρc, hρ⟩ := exists_partitionOfUnity_dist_lt f hS hfK hδ
  let φ (i : s) : C_c(X, ℝ) := ⟨ρ i, hρc i⟩
  refine ⟨s, φ, ?_⟩
  have hbound (x : X) : ‖f x - ∑ i : s, φ i x • (i.val.val : E)‖ ≤ δ :=
    ρ.norm_sub_sum_smul_le f (fun i => (i.val.val : E)) hδ.le (fun i x hx => by
      simpa only [dist_eq_norm] using (hρ i x hx).2.le) x
  have hout (x : X) (hx : x ∉ K) : f x - ∑ i : s, φ i x • (i.val.val : E) = 0 := by
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (interior_subset (hfK h))
    have hφ (i : s) : φ i x = 0 := by
      by_contra hi
      exact hx (interior_subset (hρ i x hi).1)
    simp [hfx, hφ]
  -- Integrate the uniform error only on that fixed compact neighbourhood.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (fun x hx => by rw [hout x hx, norm_zero])]
  calc
    (∫ x in K, ‖f x - ∑ i : s, φ i x • (i.val.val : E)‖ ∂μ)
        ≤ δ * μ.real K := by
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs, abs_norm] using
          norm_setIntegral_le_of_norm_le_const (μ := μ)
            (f := fun x => ‖f x - ∑ i : s, φ i x • (i.val.val : E)‖)
            hK.measure_lt_top (fun x _ => by simpa only [norm_norm] using hbound x))
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [measureReal_nonneg (μ := μ) (s := K)]

end CompactlySupportedContinuousMap

section Cutoff

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [R1Space X] [LocallyCompactSpace X]
  [OpensMeasurableSpace X]

/-- A compactly supported continuous function whose integral against every measure lies between
the mass of a compact set `K` and the mass of an open neighbourhood `U` of `K`; the lower bound
needs the measure to be finite on compact sets. -/
theorem IsCompact.exists_compactlySupported_measure_le_integral_le {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : C_c(X, ℝ), (∀ (ρ : Measure X) [IsFiniteMeasureOnCompacts ρ],
      ρ K ≤ ENNReal.ofReal (∫ x, f x ∂ρ)) ∧
      ∀ ρ : Measure X, ENNReal.ofReal (∫ x, f x ∂ρ) ≤ ρ U := by
  obtain ⟨f, hf1, hfc, hfU, hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  refine ⟨⟨f, hfc⟩, fun ρ _ ↦ ?_, fun ρ ↦ ?_⟩
  · exact (CompactlySupportedContinuousMap.integrable ⟨f, hfc⟩).measure_le_integral
      (ae_of_all _ fun x ↦ (hfr x).1) fun _ hx ↦ (hf1 hx).ge
  · exact integral_le_measure (fun x _ ↦ (hfr x).2) fun x hx ↦
      (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hfU h)).le

/-- For a compact set `K` in an open set `U`, there is a nonnegative compactly supported continuous
function with support in `U` whose lower integral against every measure is at least the mass of
`K`. -/
theorem IsCompact.exists_compactlySupported_nnreal_measure_le_lintegral {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : C_c(X, ℝ≥0), tsupport g ⊆ U ∧ ∀ μ : Measure X, μ K ≤ ∫⁻ x, g x ∂μ := by
  obtain ⟨φ, hφ_one, hφ_comp, hφ_supp, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let g : C_c(X, ℝ≥0) := (⟨φ, hφ_comp⟩ : C_c(X, ℝ)).nnrealPart
  have hg (x : X) : g x = (φ x).toNNReal := CompactlySupportedContinuousMap.nnrealPart_apply _ x
  have hg_supp : Function.support g ⊆ Function.support φ := fun x hx h ↦
    Function.mem_support.1 hx (by rw [hg, h, Real.toNNReal_zero])
  refine ⟨g, (closure_mono hg_supp).trans hφ_supp, fun μ ↦ ?_⟩
  calc μ K = ∫⁻ _ in K, 1 ∂μ := (setLIntegral_one K).symm
    _ ≤ ∫⁻ x in K, g x ∂μ :=
        setLIntegral_mono g.continuous.measurable.coe_nnreal_ennreal
          fun x hx ↦ by simp [hg, hφ_one hx]
    _ ≤ ∫⁻ x, g x ∂μ := setLIntegral_le_lintegral K _

/-- For a regular measure `μ` on a locally compact `R1Space`, an open set `U` has measure zero if
every nonnegative compactly supported continuous function with support in `U` has integral zero. -/
theorem IsOpen.measure_eq_zero_of_forall_lintegral_eq_zero {μ : Measure X} [μ.Regular] {U : Set X}
    (hU : IsOpen U) (h : ∀ f : C_c(X, ℝ≥0), tsupport f ⊆ U → ∫⁻ x, f x ∂μ = 0) : μ U = 0 := by
  rw [hU.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hKU hK
  obtain ⟨g, hgU, hg⟩ := hK.exists_compactlySupported_nnreal_measure_le_lintegral hU hKU
  exact nonpos_iff_eq_zero.1 ((hg μ).trans_eq (h g hgU))

end Cutoff

/-- **Compactly supported functions detect nonzero continuous functions.** Let `X` be a regular
locally compact space in which open sets are measurable, and `μ` a measure that is finite on compact
sets and positive on nonempty open sets. If `c` is a continuous function with values in `ℝ` or `ℂ`
and `c x₀ ≠ 0` for some `x₀`, then there is a compactly supported continuous function `φ` with
`∫ φ c dμ ≠ 0`. -/
theorem Continuous.exists_compactlySupported_integral_mul_ne_zero {X 𝕜 : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {c : X → 𝕜} (hc : Continuous c) {x₀ : X} (hx₀ : c x₀ ≠ 0) :
    ∃ φ : C_c(X, 𝕜), ∫ x, φ x * c x ∂μ ≠ 0 := by
  obtain ⟨f, hf, hf_nonneg, hf_pos⟩ := exists_continuous_nonneg_pos x₀
  -- `φ = f conj c`, for a cutoff `f ≥ 0` with `f x₀ ≠ 0`, has `∫ φ c = ∫ f ‖c‖ ^ 2 > 0`
  have h_supp : HasCompactSupport fun x ↦ (f x : 𝕜) * conj (c x) :=
    (hf.comp_left (g := fun r : ℝ ↦ (r : 𝕜)) RCLike.ofReal_zero).mul_right
  refine ⟨⟨⟨fun x ↦ f x * conj (c x), (RCLike.continuous_ofReal.comp f.continuous).mul
    (RCLike.continuous_conj.comp hc)⟩, h_supp⟩, ?_⟩
  have h (x : X) : (f x : 𝕜) * conj (c x) * c x = ((f x * ‖c x‖ ^ 2 : ℝ) : 𝕜) := by
    rw [mul_assoc, RCLike.conj_mul, RCLike.ofReal_mul, RCLike.ofReal_pow]
  have h_pos : 0 < ∫ x, f x * ‖c x‖ ^ 2 ∂μ :=
    (f.continuous.mul (hc.norm.pow 2)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hf.mul_right (fun x ↦ mul_nonneg (hf_nonneg x) (sq_nonneg _))
      (mul_ne_zero hf_pos (pow_ne_zero 2 (norm_ne_zero_iff.2 hx₀)) : f x₀ * ‖c x₀‖ ^ 2 ≠ 0)
  simp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, h]
  rw [integral_ofReal]
  exact_mod_cast h_pos.ne'

namespace TauCeti

/-- A measure on a locally compact `R1Space` whose lower integrals of nonnegative compactly
supported continuous functions are all finite is finite on compact sets: by Urysohn's lemma, the
indicator of a compact set lies below such a function. -/
theorem isFiniteMeasureOnCompacts_of_lintegral_lt_top {X : Type*} [TopologicalSpace X]
    [R1Space X] [LocallyCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (h : ∀ f : C_c(X, ℝ≥0), ∫⁻ x, f x ∂μ < ∞) : IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨g, -, hg⟩ := hK.exists_compactlySupported_nnreal_measure_le_lintegral isOpen_univ
    (Set.subset_univ K)
  exact (hg μ).trans_lt (h g)

/-- **Countably many test functions determine a measure finite on compact sets.** On a locally
compact, second countable Hausdorff space there is a sequence of compactly supported continuous
functions such that two measures finite on compact sets are equal as soon as they give these
functions the same integrals. -/
theorem exists_seq_compactlySupported_forall_integral_eq_imp_eq (X : Type*) [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] : ∃ g : ℕ → C_c(X, ℝ), ∀ ⦃μ ν : Measure X⦄ [IsFiniteMeasureOnCompacts μ]
      [IsFiniteMeasureOnCompacts ν], (∀ n, ∫ y, g n y ∂μ = ∫ y, g n y ∂ν) → μ = ν := by
  -- Multiply a dense sequence of `C(X, ℝ)` by cut-offs equal to one on a compact exhaustion.
  let K : CompactExhaustion X := default
  choose χ hχ₁ hχc _ _ using fun m ↦ exists_continuousMap_one_of_isCompact_subset_isOpen
    (K.isCompact m) isOpen_univ (subset_univ _)
  let g (m j : ℕ) : C_c(X, ℝ) :=
    ⟨χ m * TopologicalSpace.denseSeq C(X, ℝ) j, HasCompactSupport.mul_right (hχc m)⟩
  refine ⟨fun n ↦ g n.unpair.1 n.unpair.2, fun μ ν _ _ hg ↦
    Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_⟩
  obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact f.hasCompactSupport.isCompact
  have hcont (ρ : Measure X) [IsFiniteMeasureOnCompacts ρ] :
      Continuous fun h : C(X, ℝ) ↦ ∫ y, χ m y * h y ∂ρ :=
    continuous_integral_of_compact_support ρ (hχc m)
      (((χ m).continuous.comp continuous_snd).mul continuous_eval)
      fun _ _ hy ↦ subset_tsupport _ (left_ne_zero_of_mul hy)
  have hχf (y : X) : χ m y * f y = f y := by
    by_cases hy : y ∈ tsupport f
    · simp [hχ₁ m (hm hy)]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have heq := congrFun ((TopologicalSpace.denseRange_denseSeq C(X, ℝ)).equalizer (hcont μ) (hcont ν)
    (funext fun j ↦ by simpa [g] using hg (Nat.pair m j))) f.toContinuousMap
  simpa [hχf] using heq

/-- If every nonnegative compactly supported continuous function has finite lower integral against
`μ`, then every continuous function of compact support is integrable against `μ`. -/
theorem integrable_of_forall_lintegral_lt_top {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    (h : ∀ f : C_c(X, ℝ≥0), ∫⁻ x, f x ∂μ < ∞) {f : X → E} (hf : Continuous f)
    (hs : HasCompactSupport f) : Integrable f μ := by
  let g : C_c(X, ℝ≥0) := ⟨⟨fun x ↦ ‖f x‖₊, by fun_prop⟩, hs.comp_left nnNorm_zero⟩
  have hg (x : X) : (g x : ℝ≥0∞) = ‖f x‖ₑ := by
    simp only [g, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, eNorm_eq_nnNorm]
  refine ⟨(hf.stronglyMeasurable_of_hasCompactSupport hs).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, hg] using h g

/-- If `f` is locally integrable with compact support and `g` is continuous, then `g • f` is
integrable. In Mathlib's `LocallyIntegrable.integrable_smul_left_of_hasCompactSupport` it is instead
the continuous factor that has compact support. -/
theorem _root_.MeasureTheory.LocallyIntegrable.integrable_continuous_smul_of_hasCompactSupport
    {X E 𝕜 : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SecondCountableTopologyEither X 𝕜] {μ : Measure X} {f : X → E} {g : X → 𝕜}
    (hf : LocallyIntegrable f μ) (hcf : HasCompactSupport f) (hg : Continuous g) :
    Integrable (fun x ↦ g x • f x) μ :=
  ((hf.integrableOn_isCompact hcf).continuousOn_smul_of_subset hg.continuousOn hcf
    (isClosed_tsupport f).measurableSet subset_rfl).integrable_of_forall_notMem_eq_zero
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Integrability against a function that is continuous on the support.** If `a` is continuous
and vanishes off a compact set `K`, and `p` agrees on `K` with a continuous function `p'`, then
`x ↦ p x • a x` is integrable for every measure finite on compact sets. -/
theorem integrable_smul_of_eqOn_compact {E V : Type*}
    [TopologicalSpace E] [R1Space E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {K : Set E} (hK : IsCompact K)
    {p p' : E → ℂ} (hp' : Continuous p') (hp : EqOn p p' K) {a : E → V} (ha : Continuous a)
    (has : ∀ x ∉ K, a x = 0) : Integrable (fun x ↦ p x • a x) μ := by
  have h : (fun x ↦ p x • a x) = fun x ↦ p' x • a x := by
    funext x
    by_cases hx : x ∈ K
    · rw [hp hx]
    · simp [has x hx]
  rw [h]
  refine (hp'.smul ha).integrable_of_hasCompactSupport ?_
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  exact by_contra fun h ↦ hx (by simp [has x h])

/-- A slice `y ↦ a (x, y)` of a map on a product whose topological support lies in
`closedBall 0 R` has topological support in `closedBall 0 R`, since the product norm is the
maximum of the coordinate norms. -/
theorem tsupport_slice_subset {E F V : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Zero V] {a : E × F → V} {R : ℝ}
    (ha : tsupport a ⊆ closedBall 0 R) (x : E) :
    tsupport (fun y ↦ a (x, y)) ⊆ closedBall 0 R := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  have h := ha (subset_tsupport a (show (x, y) ∈ Function.support a from hy))
  rw [mem_closedBall, dist_zero_right, Prod.norm_def] at h
  exact mem_closedBall.mpr (by simpa using (le_max_right ‖x‖ ‖y‖).trans h)

/-- The slices `y ↦ a (x, y)` of a continuous map on a product whose topological support lies in a
closed ball about zero are integrable, for every measure finite on compact sets of a proper
second factor. -/
theorem integrable_slice {E F V : Type*} [SeminormedAddCommGroup E] [NormedAddCommGroup F]
    [ProperSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] {μ : Measure F}
    [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup V] {a : E × F → V} {R : ℝ}
    (ha : Continuous a) (hc : tsupport a ⊆ closedBall 0 R) (x : E) :
    Integrable (fun y ↦ a (x, y)) μ :=
  (ha.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      ((subset_tsupport _).trans (tsupport_slice_subset hc x)))

end TauCeti
