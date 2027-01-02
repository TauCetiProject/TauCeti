/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.OuterMeasure.Basic

/-!
# Riesz capacity

For a real exponent `s`, the `s`-energy `TauCeti.energy s μ` of a measure `μ` on an extended
metric space is the double integral `∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ`, with `ENNReal.rpow`: for
`s > 0` the kernel is `∞` on the diagonal, for `s = 0` it is `1`. The `s`-capacity
`TauCeti.capacity s A` of a set `A` is the supremum of the inverse energies of the probability
measures `μ` with `μ Aᶜ = 0`, where `∞⁻¹ = 0`. A set carried by no probability measure, the empty
set for instance, has capacity `0`, and a set has nonzero capacity exactly when it carries a
probability measure of finite energy (`TauCeti.capacity_ne_zero_iff`).

Capacity measures how far a set can spread mass. For a compact subset of a finite-dimensional
real normed space, Frostman's lemma makes the critical exponent of capacity equal to the Hausdorff
dimension (Bishop and Peres, Theorem 3.4.2), so that dimension estimates, for projections in
particular, can be proved by pushing measures of finite energy forward. This file develops the
basic theory of capacity, including its inner regularity, which reduces such arguments to compact
sets.

## Main results

* `TauCeti.capacity_ne_zero_iff`: `capacity s A ≠ 0` exactly when some probability measure
  carried by `A` has finite `s`-energy.
* `TauCeti.energy_dirac` evaluates the energy of a unit mass at a measurable singleton.
* `TauCeti.energy_le_measure_univ_sq_add_energy`: for `0 ≤ s ≤ t`, the `s`-energy of `μ` is at most
  its `t`-energy plus the square of its mass.
* `TauCeti.energy_map`: the energy of a pushforward measure, as an integral against the measure.
  An isometric measurable embedding preserves energy (`Isometry.energy_map`) and capacity
  (`Isometry.capacity_image`).
* `TauCeti.energy_restrict_eq_lintegral_indicator`: the energy of the restriction of `μ` to `K`, as
  an integral of the kernel over `K ×ˢ K` against `μ.prod μ`.
* `TauCeti.measure_sq_le_energy_restrict`: for `s ≥ 0`, on a set whose points are at distance at
  most `1` from each other, the squared mass is at most the energy.
* `TauCeti.isLocallyFiniteMeasure_of_energy_ne_top`: for `s ≥ 0`, a measure of finite `s`-energy is
  locally finite.
* `TauCeti.capacity_mono`: capacity is monotone in the set.
* `TauCeti.capacity_zero_left`: a nonempty set has `0`-capacity `1`, when singletons are
  measurable; for `s ≤ 0` its `s`-capacity is nonzero (`TauCeti.capacity_ne_zero_of_nonpos`).
* `TauCeti.capacity_eq_zero_of_countable`: for `s > 0`, a countable set has capacity `0`, since a
  measure with an atom has infinite `s`-energy
  (`TauCeti.energy_eq_top_of_measure_singleton_ne_zero`).
* `TauCeti.energy_cond_le`: the energy of the conditional measure `μ[|K]` is at most the energy
  of `μ` divided by `μ K ^ 2`.
* `TauCeti.le_capacity_of_mul_energy_restrict_le`: a lower bound for the capacity of `K` from the
  mass that a measure gives to `K` and the energy of its restriction to `K`.
* `TauCeti.capacity_eq_iSup_isCompact`: in a second-countable space with a completely
  metrizable topology and its Borel σ-algebra (the metric itself need not be complete), the
  capacity of any set is the supremum of the capacities of its compact subsets;
  in particular a set of nonzero capacity contains a compact set of nonzero capacity
  (`TauCeti.exists_isCompact_subset_capacity_ne_zero`).

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Definition 3.4.1 and Theorem 3.4.2.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The **`s`-energy** of a measure `μ`: the double integral of the Riesz kernel
`edist x y ^ (-s)`, computed with `ENNReal.rpow`, so that for `s > 0` the kernel is `∞` on the
diagonal. -/
noncomputable def energy (s : ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ

/-- Unfold `energy` into its double integral. -/
theorem energy_def (s : ℝ) (μ : Measure X) :
    energy s μ = ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ := by
  rw [energy]

/-- The zero measure has `s`-energy `0`. -/
@[simp]
theorem energy_zero_measure (s : ℝ) : energy s (0 : Measure X) = 0 := by
  simp [energy]

/-- The `s`-energy of a unit mass at a measurable singleton is the diagonal value of the
Riesz kernel. -/
@[simp]
theorem energy_dirac (s : ℝ) {x : X} (hx : MeasurableSet {x}) :
    energy s (Measure.dirac x) = (0 : ℝ≥0∞) ^ (-s) := by
  simp only [energy_def, lintegral_dirac₀ _ (aemeasurable_dirac' hx), edist_self]

/-- Scaling a measure by a finite constant `c` scales its `s`-energy by `c ^ 2`. -/
theorem energy_smul_measure (s : ℝ) (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    energy s (c • μ) = c ^ 2 * energy s μ := by
  simp only [energy, lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ hc]
  ring

/-- The `s`-energy is monotone in the measure. -/
@[gcongr]
theorem energy_mono {μ ν : Measure X} (h : μ ≤ ν) (s : ℝ) : energy s μ ≤ energy s ν :=
  lintegral_mono' h fun _ ↦ lintegral_mono' h le_rfl

/-- The `0`-energy of a measure is the square of its total mass: the kernel is `1`. -/
@[simp]
theorem energy_zero_left (μ : Measure X) : energy 0 μ = μ univ ^ 2 := by
  simp [energy, pow_two]

/-- For `0 ≤ s ≤ t`, the `s`-energy of a measure `μ` is at most its `t`-energy plus the square of
its total mass. In particular, a finite measure of finite `t`-energy has finite `s`-energy. -/
theorem energy_le_measure_univ_sq_add_energy {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (μ : Measure X) : energy s μ ≤ μ univ ^ 2 + energy t μ := by
  -- the kernel of exponent `s` is at most `1` at distances at least `1`, and at most the kernel of
  -- exponent `t` at smaller distances
  have h (d : ℝ≥0∞) : d ^ (-s) ≤ 1 + d ^ (-t) := by
    rcases le_total 1 d with hd | hd
    · have := ENNReal.rpow_le_rpow_of_exponent_le hd (neg_nonpos.2 hs)
      exact (this.trans_eq ENNReal.rpow_zero).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_ge hd (neg_le_neg hst)).trans le_add_self
  calc energy s μ ≤ ∫⁻ x, ∫⁻ y, 1 + edist x y ^ (-t) ∂μ ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ h _
    _ = μ univ ^ 2 + energy t μ := by
        simp [lintegral_add_left measurable_const, energy_def, pow_two]

/-- The `s`-energy of the pushforward of an s-finite measure `μ` along a measurable map `f`, as
an integral against `μ`. -/
theorem energy_map [OpensMeasurableSpace X] [SecondCountableTopology X] {Z : Type*}
    [MeasurableSpace Z] {f : Z → X} (hf : Measurable f) (μ : Measure Z) [SFinite μ] (s : ℝ) :
    energy s (μ.map f) = ∫⁻ x, ∫⁻ y, edist (f x) (f y) ^ (-s) ∂μ ∂μ := by
  have hk : Measurable fun p : X × X ↦ edist p.1 p.2 ^ (-s) := measurable_edist.pow_const _
  rw [energy_def, lintegral_map hk.lintegral_prod_right' hf]
  congr 1 with x
  exact lintegral_map (hk.comp measurable_prodMk_left) hf

/-- An isometric measurable embedding preserves the `s`-energy of every measure. -/
theorem _root_.Isometry.energy_map {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    {f : X → Y} (hf : Isometry f) (hm : MeasurableEmbedding f) (s : ℝ) (μ : Measure X) :
    energy s (μ.map f) = energy s μ := by
  simp only [energy_def, hm.lintegral_map, hf.edist_eq]

/-- The `s`-energy of the restriction of an s-finite measure `μ` to a null measurable set `K`, with
the restriction moved to the kernel: it is the integral over `μ.prod μ` of the Riesz kernel cut off
outside `K ×ˢ K`. -/
theorem energy_restrict_eq_lintegral_indicator [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [SFinite μ] {K : Set X}
    (hK : NullMeasurableSet K μ) (s : ℝ) :
    energy s (μ.restrict K) =
      ∫⁻ p, (K ×ˢ K).indicator (fun p ↦ edist p.1 p.2 ^ (-s)) p ∂μ.prod μ := by
  have hk : Measurable fun p : X × X ↦ edist p.1 p.2 ^ (-s) := measurable_edist.pow_const _
  rw [lintegral_indicator₀ (hK.prod hK), ← Measure.prod_restrict,
    lintegral_prod _ hk.aemeasurable, energy_def]

/-- For `s ≥ 0`, if any two points of a null measurable set `K` are at distance at most `1`, then
the square of the mass `μ K` is at most the `s`-energy of the restriction of `μ` to `K`: the Riesz
kernel is at least `1` on `K ×ˢ K`. -/
theorem measure_sq_le_energy_restrict {μ : Measure X} {K : Set X} (hK : NullMeasurableSet K μ)
    (hK1 : ∀ x ∈ K, ∀ y ∈ K, edist x y ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    μ K ^ 2 ≤ energy s (μ.restrict K) := by
  have h : energy 0 (μ.restrict K) = μ K ^ 2 := by simp
  rw [← h, energy_def, energy_def]
  refine lintegral_mono_ae ((ae_restrict_mem₀ hK).mono fun x hx ↦
    lintegral_mono_ae ((ae_restrict_mem₀ hK).mono fun y hy ↦ ?_))
  rw [neg_zero, ENNReal.rpow_zero, ENNReal.rpow_neg, ENNReal.one_le_inv]
  exact ENNReal.rpow_le_one (hK1 x hx y hy) hs

/-- For `s ≥ 0`, a measure of finite `s`-energy is locally finite: on a ball of radius `1/2` its
squared mass is at most its energy. -/
theorem isLocallyFiniteMeasure_of_energy_ne_top [OpensMeasurableSpace X] {μ : Measure X} {s : ℝ}
    (hs : 0 ≤ s) (h : energy s μ ≠ ∞) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x ↦ ⟨Metric.eball x 2⁻¹, Metric.eball_mem_nhds x (by simp), ?_⟩⟩
  have hsq : μ (Metric.eball x 2⁻¹) ^ 2 ≤ energy s μ :=
    (measure_sq_le_energy_restrict Metric.isOpen_eball.measurableSet.nullMeasurableSet
      (fun y hy z hz ↦ (edist_triangle_right y z x).trans <|
        (add_le_add hy.le hz.le).trans_eq ENNReal.inv_two_add_inv_two) hs).trans
      (energy_mono Measure.restrict_le_self s)
  have := ne_top_of_le_ne_top h hsq
  exact lt_top_iff_ne_top.2 (by simpa using this)

/-- The **Riesz `s`-capacity** of a set `A`: the supremum, over the probability measures `μ` with
`μ Aᶜ = 0`, of the inverse `s`-energy `(energy s μ)⁻¹`. Measures of infinite energy contribute
`∞⁻¹ = 0`, and a set carried by no probability measure has capacity `0`. -/
noncomputable def capacity (s : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Aᶜ = 0), (energy s μ)⁻¹

variable {s : ℝ} {A B : Set X}

/-- The inverse energy of a probability measure carried by `A` is at most the capacity of `A`. -/
theorem inv_energy_le_capacity (μ : Measure X) [IsProbabilityMeasure μ] (hμ : μ Aᶜ = 0) :
    (energy s μ)⁻¹ ≤ capacity s A :=
  le_iSup₂_of_le μ ‹_› <| le_iSup_of_le hμ le_rfl

/-- The capacity of `A` is at most `c` exactly when every probability measure carried by `A` has
inverse energy at most `c`. -/
theorem capacity_le_iff {c : ℝ≥0∞} :
    capacity s A ≤ c ↔ ∀ (μ : Measure X) [IsProbabilityMeasure μ], μ Aᶜ = 0 →
      (energy s μ)⁻¹ ≤ c := by
  simp only [capacity, iSup_le_iff]

/-- A set has nonzero `s`-capacity exactly when it carries a probability measure of finite
`s`-energy. -/
theorem capacity_ne_zero_iff :
    capacity s A ≠ 0 ↔ ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Aᶜ = 0 ∧ energy s μ < ∞ := by
  simp [capacity, ENNReal.iSup_eq_zero, lt_top_iff_ne_top]

/-- A set has zero `s`-capacity exactly when every probability measure it carries has infinite
`s`-energy. -/
theorem capacity_eq_zero_iff :
    capacity s A = 0 ↔ ∀ (μ : Measure X) [IsProbabilityMeasure μ], μ Aᶜ = 0 → energy s μ = ∞ := by
  simp [capacity, ENNReal.iSup_eq_zero]

/-- Capacity is monotone in the set: a measure carried by `A` is carried by every superset. -/
@[gcongr]
theorem capacity_mono (h : A ⊆ B) : capacity s A ≤ capacity s B :=
  capacity_le_iff.2 fun μ _ hμ ↦
    inv_energy_le_capacity μ (measure_mono_null (compl_subset_compl.2 h) hμ)

/-- **Isometry invariance of capacity.** An isometric measurable embedding `f` preserves the
`s`-capacity of every set: a probability measure carried by `A` is pushed forward to one carried by
`f '' A`, and a probability measure carried by `f '' A` is pulled back to one carried by `A`, with
the same energy. -/
theorem _root_.Isometry.capacity_image {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    {f : X → Y} (hf : Isometry f) (hm : MeasurableEmbedding f) (s : ℝ) (A : Set X) :
    capacity s (f '' A) = capacity s A := by
  refine le_antisymm (capacity_le_iff.2 fun ν _ hν ↦ ?_) (capacity_le_iff.2 fun μ _ hμ ↦ ?_)
  · -- pull `ν` back along `f`: it is carried by the range of `f`
    have hr : ∀ᵐ y ∂ν, y ∈ range f :=
      measure_mono_null (compl_subset_compl.2 (image_subset_range f A)) hν
    have : IsProbabilityMeasure (ν.comap f) := ⟨by
      rw [hm.comap_apply, image_univ, ← Measure.restrict_apply_univ,
        Measure.restrict_eq_self_of_ae_mem hr, measure_univ]⟩
    have hA : ν.comap f Aᶜ = 0 :=
      (hm.comap_apply _ _).trans (measure_mono_null (image_compl_subset hm.injective) hν)
    have h := inv_energy_le_capacity (s := s) (ν.comap f) hA
    rwa [← hf.energy_map hm, hm.map_comap, Measure.restrict_eq_self_of_ae_mem hr] at h
  · -- push `μ` forward along `f`
    have hA : μ.map f (f '' A)ᶜ = 0 := by
      rw [hm.map_apply, preimage_compl]
      exact measure_mono_null (compl_subset_compl.2 (subset_preimage_image f A)) hμ
    simpa [hf.energy_map hm] using inv_energy_le_capacity (s := s) (μ.map f) hA

/-- The empty set carries no probability measure, so its capacity is `0`. -/
@[simp]
theorem capacity_empty : capacity s (∅ : Set X) = 0 :=
  capacity_eq_zero_iff.2 fun μ _ hμ ↦ by simp at hμ

/-- With measurable singletons, a nonempty set has `0`-capacity `1`: every probability measure has
`0`-energy `1`, and the unit mass at a point of the set is carried by it. -/
theorem capacity_zero_left [MeasurableSingletonClass X] (hA : A.Nonempty) : capacity 0 A = 1 := by
  obtain ⟨a, ha⟩ := hA
  refine le_antisymm (capacity_le_iff.2 fun μ _ _ ↦ by simp) ?_
  have hδ : Measure.dirac a Aᶜ = 0 := by simp [Measure.dirac_apply, ha]
  simpa using inv_energy_le_capacity (s := 0) (Measure.dirac a) hδ

/-- For `s ≤ 0`, with measurable singletons, a nonempty set has nonzero `s`-capacity: the unit
mass at one of its points has `s`-energy `0 ^ (-s)`, which is finite. -/
theorem capacity_ne_zero_of_nonpos [MeasurableSingletonClass X] (hs : s ≤ 0) (hA : A.Nonempty) :
    capacity s A ≠ 0 := by
  obtain ⟨a, ha⟩ := hA
  refine capacity_ne_zero_iff.2 ⟨Measure.dirac a, inferInstance,
    by simp [Measure.dirac_apply, ha], ?_⟩
  simpa [energy_def] using ENNReal.rpow_lt_top_of_nonneg (neg_nonneg.2 hs) ENNReal.zero_ne_top

/-- For `s > 0`, a measure with an atom has infinite `s`-energy: the kernel is `∞` on the
diagonal. -/
theorem energy_eq_top_of_measure_singleton_ne_zero [MeasurableSingletonClass X] (hs : 0 < s)
    {μ : Measure X} {a : X} (ha : μ {a} ≠ 0) : energy s μ = ∞ := by
  refine top_le_iff.1 ?_
  calc ∞ = (∫⁻ y in {a}, edist a y ^ (-s) ∂μ) * μ {a} := by
        simp [ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs), ENNReal.mul_top ha,
          ENNReal.top_mul ha]
    _ ≤ (∫⁻ y, edist a y ^ (-s) ∂μ) * μ {a} := mul_le_mul_left (setLIntegral_le_lintegral _ _) _
    _ = ∫⁻ x in {a}, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ := by simp [mul_comm]
    _ ≤ energy s μ := setLIntegral_le_lintegral _ _

/-- For `s > 0`, a countable set has `s`-capacity `0`: a probability measure carried by it has an
atom, hence infinite `s`-energy. -/
theorem capacity_eq_zero_of_countable [MeasurableSingletonClass X] (hs : 0 < s)
    (hA : A.Countable) : capacity s A = 0 := by
  refine capacity_eq_zero_iff.2 fun μ _ hμ ↦ ?_
  obtain ⟨a, -, ha⟩ := exists_mem_measure_singleton_ne_zero (μ := μ) hA fun hA0 ↦ by
    simpa [hA0, hμ] using measure_univ_le_add_compl (μ := μ) A
  exact energy_eq_top_of_measure_singleton_ne_zero hs ha

/-- The `s`-energy of the conditional measure `μ[|K]` is at most the `s`-energy of `μ` divided by
`μ K ^ 2`. No hypothesis on `K` or on `μ` is needed. -/
theorem energy_cond_le (μ : Measure X) (K : Set X) (s : ℝ) :
    energy s μ[|K] ≤ energy s μ / μ K ^ 2 := by
  rcases eq_or_ne (μ K) 0 with hK | hK
  · simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 hK]
  calc energy s μ[|K] = (μ K)⁻¹ ^ 2 * energy s (μ.restrict K) :=
        energy_smul_measure s _ (ENNReal.inv_ne_top.2 hK)
    _ ≤ (μ K)⁻¹ ^ 2 * energy s μ := by gcongr; exact Measure.restrict_le_self
    _ = energy s μ / μ K ^ 2 := by rw [← ENNReal.inv_pow, div_eq_mul_inv, mul_comm]

/-- A lower bound for capacity by conditioning: if a measure `μ` gives the null measurable set `K` a
finite nonzero mass, and the `s`-energy of its restriction to `K` is at most `c⁻¹ * μ K ^ 2`, then
`K` has `s`-capacity at least `c`. -/
theorem le_capacity_of_mul_energy_restrict_le {K : Set X} {μ : Measure X} {c : ℝ≥0∞}
    (hK : NullMeasurableSet K μ) (h0 : μ K ≠ 0) (htop : μ K ≠ ∞)
    (h : c * energy s (μ.restrict K) ≤ μ K ^ 2) : c ≤ capacity s K := by
  have := cond_isProbabilityMeasure_of_finite h0 htop
  have hcond : (μ.restrict K)[|K] = μ[|K] := by
    simp [ProbabilityTheory.cond, Measure.restrict_restrict₀' hK]
  have henergy : energy s μ[|K] ≤ energy s (μ.restrict K) / μ K ^ 2 := by
    simpa [hcond] using energy_cond_le (μ.restrict K) K s
  refine le_trans ?_ (inv_energy_le_capacity μ[|K] (mem_ae_iff.1 (ae_cond_mem₀ hK)))
  refine (ENNReal.le_inv_iff_mul_le).2 ((mul_le_mul_right henergy c).trans ?_)
  rw [← mul_div_assoc]
  exact ENNReal.div_le_of_le_mul (by simpa using h)

section Regularity

variable [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X]

/-- **Inner regularity of capacity.** In a second-countable space with a completely metrizable
topology and its Borel σ-algebra, the capacity of any set `A` is the supremum of the capacities
of the compact sets it contains. Neither completeness of the metric nor measurability of `A` is
assumed. -/
theorem capacity_eq_iSup_isCompact (s : ℝ) (A : Set X) :
    capacity s A = ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), capacity s K := by
  refine le_antisymm (capacity_le_iff.2 fun μ _ hμ ↦ ?_)
    (iSup₂_le fun K hK ↦ iSup_le fun _ ↦ capacity_mono hK)
  -- a measurable subset `Tᶜ` of `A` of full measure; conditioning `μ` on compact subsets of
  -- `Tᶜ` of measure close to `1` gives measures carried by them with energy close to `energy s μ`
  obtain ⟨T, hAT, hT, hμT⟩ := exists_measurable_superset_of_null hμ
  have hBA : Tᶜ ⊆ A := compl_subset_comm.1 hAT
  have hμB : μ Tᶜ = 1 := by rw [measure_compl hT (measure_ne_top μ T), hμT]; simp
  -- two approximation parameters `a, b < 1`, so that `b * a ≤ μ K ^ 2` follows from
  -- `max a b < μ K` without taking a square root
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ENNReal.le_of_forall_lt_one_mul_le
    fun b hb ↦ ?_
  -- a closed compact `K ⊆ Tᶜ` with `max a b < μ K`
  obtain ⟨K₀, hK₀B, hK₀, hK₀μ⟩ :=
    hT.compl.exists_lt_isCompact (μ := μ) (r := max a b) (by rw [hμB]; exact max_lt ha hb)
  set K := closure K₀
  have hKμ : max a b < μ K := by rwa [hK₀.measure_closure]
  have hK0 : μ K ≠ 0 := (zero_le.trans_lt hKμ).ne'
  have hcond : μ[|K] Kᶜ = 0 := by
    rw [cond_apply isClosed_closure.measurableSet, inter_compl_self, measure_empty, mul_zero]
  have : IsProbabilityMeasure μ[|K] := cond_isProbabilityMeasure hK0
  calc b * (a * (energy s μ)⁻¹) ≤ μ K ^ 2 * (energy s μ)⁻¹ := by
        rw [← mul_assoc, pow_two]
        gcongr
        · exact (le_max_right a b).trans hKμ.le
        · exact (le_max_left a b).trans hKμ.le
    _ = (energy s μ / μ K ^ 2)⁻¹ := by
        rw [ENNReal.inv_div (.inl (ENNReal.pow_ne_top (measure_ne_top μ K)))
          (.inl (pow_ne_zero 2 hK0)), div_eq_mul_inv]
    _ ≤ (energy s μ[|K])⁻¹ := ENNReal.inv_le_inv.2 (energy_cond_le ..)
    _ ≤ capacity s K := inv_energy_le_capacity _ hcond
    _ ≤ ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), capacity s K :=
        le_iSup₂_of_le K ((hK₀.closure_subset_measurableSet hT.compl hK₀B).trans hBA) <|
          le_iSup_of_le hK₀.closure le_rfl

/-- In a second-countable space with a completely metrizable topology and its Borel σ-algebra, a
set of nonzero capacity contains a compact set of nonzero capacity. -/
theorem exists_isCompact_subset_capacity_ne_zero (h : capacity s A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ capacity s K ≠ 0 := by
  simpa [capacity_eq_iSup_isCompact s A, ENNReal.iSup_eq_zero] using h

end Regularity

end TauCeti
