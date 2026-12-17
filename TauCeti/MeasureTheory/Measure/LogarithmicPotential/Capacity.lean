/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.MetricSpace.DilationEquiv
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Algebra.Order.Interval.Set.Monoid
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.ERealTruncation
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.MeasureTheory.OuterMeasure.Basic

/-!
# Logarithmic energy and logarithmic capacity

The logarithmic energy of a probability measure `μ` on a pseudo-extended metric space is
`∫∫ log (1 / d(x, y)) dμ(x) dμ(y)`, with the kernel equal to `+∞` at pairs at distance zero.
The kernel is not bounded below, so the energy is the infimum over real levels `a` of the
energies of the lower truncations `max (log (1 / d), a)`. When the kernel is almost surely
bounded below, for instance for a measure carried by a bounded set, or integrable, this is the
ordinary integral of the kernel. A measure with an atom has infinite energy.

The logarithmic capacity of a set `E` is the supremum of `exp (-I(μ))` over the probability
measures `μ` carried by a compact subset of `E`, where `I(μ)` is the logarithmic energy. For a
compact set this is `exp (-inf I(μ))` over the probability measures on it. Capacity is monotone,
inner regular by construction, bounded by the diameter, zero on countable sets, and multiplied
by the ratio of a dilation equivalence. In particular it is invariant under isometries and
isometric translations, and scales by `‖c‖` under the dilation `x ↦ c • x` of a normed space.
On the real line a nondegenerate interval has positive capacity, and the capacity of `[a, b]` is
`b - a` times that of `[0, 1]`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy μ`: the logarithmic energy of `μ`.
* `TauCeti.logarithmicCapacity E`: the logarithmic capacity of a set `E`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_lintegral_sub_add`: the energy as a
  shifted lower integral when the kernel is almost surely bounded below.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_integral`: the energy as the integral of
  the kernel when it is integrable.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_top_of_atom` and
  `MeasureTheory.ProbabilityMeasure.nullSingletonClass_of_logarithmicEnergy_ne_top`: an atom
  forces infinite energy.
* `MeasureTheory.ProbabilityMeasure.integrable_log_dist_of_logarithmicEnergy_ne_top`: for a
  measure carried by a bounded set, finite energy makes `log d` integrable.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_neg_integral_log_abs_sub`: on the real
  line, the energy of an atomless measure with integrable kernel is `-∫∫ log |x - y|`.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_map_of_edist_eq`: a measurable embedding
  that multiplies distances by `r` lowers the energy by `log r`.
* `TauCeti.logarithmicCapacity_eq_zero_iff` and `TauCeti.logarithmicCapacity_ne_zero_iff`: a set
  has positive capacity exactly when some probability measure carried by a compact subset of it
  has finite energy.
* `TauCeti.logarithmicCapacity_le_ediam`: capacity is at most the diameter.
* `Set.Countable.logarithmicCapacity_eq_zero`: countable sets have capacity zero.
* `Homeomorph.logarithmicCapacity_image_of_edist_eq`, `DilationEquiv.logarithmicCapacity_image`,
  `IsometryEquiv.logarithmicCapacity_image`, `TauCeti.logarithmicCapacity_smul` and
  `TauCeti.logarithmicCapacity_vadd`: behaviour under homeomorphisms scaling all distances by the
  same factor, dilations, isometries, scalings and translations.
* `TauCeti.logarithmicCapacity_Icc_eq_mul` and `TauCeti.logarithmicCapacity_Icc_pos`: intervals.
  The closed form `(b - a) / 4` is `TauCeti.logarithmicCapacity_Icc`, in
  `TauCeti.Probability.Distributions.Arcsine.Capacity`.

## Implementation notes

The truncated integrals are those of `TauCeti.MeasureTheory.Integral.ERealTruncation`, which
also serve the weighted energy `TauCeti.Probability.logarithmicEnergy` of a confining potential on
the real line. That weighted energy shifts by the infimum of a kernel bounded below. The
unweighted kernel here has no global lower bound, which is why the energy takes the infimum over
all truncation levels.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, §2.6,
  the definition of capacity before Lemma 2.6.2.
* T. Ransford, *Potential Theory in the Complex Plane*, Definition 5.1.1.
-/

public section

noncomputable section

open Set
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory.ProbabilityMeasure

variable {α β : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
  [PseudoEMetricSpace β] [MeasurableSpace β]

/-- The logarithmic energy `∫∫ log (1 / d(x, y)) dμ(x) dμ(y)` of a probability measure, as an
extended real, with the kernel equal to `+∞` at pairs at distance zero. As the kernel need not
be bounded below, the energy is the infimum over real levels `a` of the energies
`∫∫ max (log (1 / d), a)` of its lower truncations; each is written as the lower integral of the
part of the kernel above `a`, plus `a`. -/
def logarithmicEnergy (μ : ProbabilityMeasure α) : EReal :=
  ⨅ a : ℝ, ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal ∂(μ.prod μ).toMeasure :
    ℝ≥0∞) : EReal) + a

theorem logarithmicEnergy_def (μ : ProbabilityMeasure α) :
    μ.logarithmicEnergy = ⨅ a : ℝ,
      ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal ∂(μ.prod μ).toMeasure :
        ℝ≥0∞) : EReal) + a := by
  rw [logarithmicEnergy]

/-- When the kernel is almost surely at least `a`, the energy is the lower integral of the part
of the kernel above `a`, plus `a`. -/
theorem logarithmicEnergy_eq_lintegral_sub_add (μ : ProbabilityMeasure α) {a : ℝ}
    (ha : ∀ᵐ z ∂(μ.prod μ).toMeasure, (a : EReal) ≤ -ENNReal.log (edist z.1 z.2)) :
    μ.logarithmicEnergy =
      ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal ∂(μ.prod μ).toMeasure :
        ℝ≥0∞) : EReal) + a := by
  rw [logarithmicEnergy_def]
  refine le_antisymm (iInf_le _ a) (le_iInf fun b ↦ ?_)
  rcases le_total b a with hba | hab
  · exact (coe_lintegral_toENNReal_sub_add_eq_of_ae_le hba ha).ge
  · exact monotone_coe_lintegral_toENNReal_sub_add _ _ hab

/-- An almost sure lower bound of the kernel bounds the energy from below. -/
theorem le_logarithmicEnergy_of_ae_le (μ : ProbabilityMeasure α) {c : EReal}
    (hc : ∀ᵐ z ∂(μ.prod μ).toMeasure, c ≤ -ENNReal.log (edist z.1 z.2)) :
    c ≤ μ.logarithmicEnergy := by
  rw [logarithmicEnergy_def]
  refine le_iInf fun a ↦ ?_
  rcases le_or_gt c a with hca | hac
  · exact hca.trans (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _))
  · have hca : 0 ≤ c - a :=
      (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr hac.le
    have hint : (c - a).toENNReal ≤
        ∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal ∂(μ.prod μ).toMeasure := by
      calc
        (c - a).toENNReal = ∫⁻ _, (c - a).toENNReal ∂(μ.prod μ).toMeasure := by simp
        _ ≤ _ := lintegral_mono_ae <| hc.mono fun z hz ↦
          EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hz le_rfl)
    calc
      c = ((c - a).toENNReal : EReal) + a := by rw [EReal.coe_toENNReal hca, EReal.sub_add_cancel]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hint

/-- A probability measure with an atom has infinite logarithmic energy. -/
theorem logarithmicEnergy_eq_top_of_atom [MeasurableSingletonClass α]
    (μ : ProbabilityMeasure α) {x : α} (hx : μ.toMeasure {x} ≠ 0) :
    μ.logarithmicEnergy = ⊤ := by
  rw [logarithmicEnergy_def]
  refine iInf_eq_top.mpr fun a ↦ ?_
  have hint : ∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal ∂(μ.prod μ).toMeasure = ∞ := by
    refine top_unique ?_
    calc
      ∞ = ∫⁻ z in {(x, x)}, (-ENNReal.log (edist z.1 z.2) - a).toENNReal
          ∂(μ.prod μ).toMeasure := by
        rw [lintegral_singleton, toMeasure_prod, ← singleton_prod_singleton,
          Measure.prod_prod]
        simp [hx]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [hint, EReal.coe_ennreal_top, EReal.top_add_coe]

/-- A probability measure with finite logarithmic energy has no atoms. -/
theorem nullSingletonClass_of_logarithmicEnergy_ne_top [MeasurableSingletonClass α]
    (μ : ProbabilityMeasure α) (h : μ.logarithmicEnergy ≠ ⊤) : NullSingletonClass μ.toMeasure :=
  ⟨fun _ ↦ by_contra fun hx ↦ h (μ.logarithmicEnergy_eq_top_of_atom hx)⟩

/-- A measurable embedding that multiplies all distances by `r ≠ 0` lowers the logarithmic energy
of a probability measure by `log r`. -/
theorem logarithmicEnergy_map_of_edist_eq (μ : ProbabilityMeasure α) {f : α → β}
    (hfm : MeasurableEmbedding f) {r : ℝ≥0} (hr : r ≠ 0)
    (hf : ∀ x y, edist (f x) (f y) = r * edist x y) :
    (μ.map f).logarithmicEnergy = μ.logarithmicEnergy - (Real.log r : EReal) := by
  set c : ℝ := Real.log r
  have hlog : ENNReal.log (r : ℝ≥0∞) = (c : EReal) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.log_ofReal_of_pos (by positivity)]
  have hkernel (a : ℝ) (x y : α) :
      -ENNReal.log (edist (f x) (f y)) - a = -ENNReal.log (edist x y) - (c + a : ℝ) := by
    rw [hf, ENNReal.log_mul_add, hlog]
    induction ENNReal.log (edist x y) with
    | bot => simp
    | coe t => norm_cast; ring
    | top => simp
  have hprod : ((μ.map f).prod (μ.map f)).toMeasure = (μ.prod μ).toMeasure.map (Prod.map f f) := by
    rw [toMeasure_prod, toMeasure_map, toMeasure_prod,
      Measure.map_prod_map _ _ hfm.measurable hfm.measurable]
  have htrunc (a : ℝ) :
      ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal
          ∂((μ.map f).prod (μ.map f)).toMeasure : ℝ≥0∞) : EReal) + a =
        ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - (c + a : ℝ)).toENNReal
          ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + (c + a : ℝ) - c := by
    have hshift (X : EReal) : X + (a : EReal) = X + ((c + a : ℝ) : EReal) - c := by
      rw [EReal.coe_add, add_comm (c : EReal), ← add_assoc, EReal.add_sub_cancel_right]
    rw [hprod, (hfm.prodMap hfm).lintegral_map]
    simp only [Prod.map_fst, Prod.map_snd, hkernel]
    exact hshift _
  rw [logarithmicEnergy_def, logarithmicEnergy_def]
  simp_rw [htrunc]
  rw [EReal.iInf_sub_coe]
  congr 1
  exact (Equiv.addLeft c).iInf_comp
    (g := fun b : ℝ ↦ ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - b).toENNReal
      ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + b)

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- When `log d` is integrable for `μ ⊗ μ` and almost no pair is at distance zero, the logarithmic
energy is the integral `∫∫ -log d(x, y) dμ(x) dμ(y)`. -/
theorem logarithmicEnergy_eq_integral (μ : ProbabilityMeasure X)
    (hint : Integrable (fun z ↦ Real.log (dist z.1 z.2)) (μ.prod μ).toMeasure)
    (hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, dist z.1 z.2 ≠ 0) :
    μ.logarithmicEnergy =
      ((∫ z, -Real.log (dist z.1 z.2) ∂(μ.prod μ).toMeasure : ℝ) : EReal) := by
  rw [logarithmicEnergy_def]
  have hk : ∀ᵐ z ∂(μ.prod μ).toMeasure,
      -ENNReal.log (edist z.1 z.2) = ((-Real.log (dist z.1 z.2) : ℝ) : EReal) := by
    filter_upwards [hne] with z hz
    rw [edist_dist, ENNReal.log_ofReal_of_pos (dist_nonneg.lt_of_ne' hz), EReal.coe_neg]
  simpa only [probReal_univ, mul_one, Pi.neg_apply] using
    iInf_coe_lintegral_toENNReal_sub_add_eq_integral hint.neg hk

/-- A probability measure carried by a bounded set has finite logarithmic energy only if `log d`
is integrable for `μ ⊗ μ`: on the set the kernel `log (1 / d)` is bounded below, so a
non-integrable kernel has infinite energy. -/
theorem integrable_log_dist_of_logarithmicEnergy_ne_top [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) {s : Set X}
    (hs : Bornology.IsBounded s) (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ s) (h : μ.logarithmicEnergy ≠ ⊤) :
    Integrable (fun z ↦ Real.log (dist z.1 z.2)) (μ.prod μ).toMeasure := by
  set c := Metric.diam s
  have hc : ∀ᵐ z ∂(μ.prod μ).toMeasure, Real.log (dist z.1 z.2) ≤ c := by
    rw [toMeasure_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
      Measure.quasiMeasurePreserving_snd.ae hμ] with z h1 h2
    exact (Real.log_le_self dist_nonneg).trans (Metric.dist_le_diam_of_mem hs h1 h2)
  have h0 : ∀ᵐ z ∂(μ.prod μ).toMeasure, ((-c : ℝ) : EReal) ≤ -ENNReal.log (edist z.1 z.2) := by
    filter_upwards [hc] with z hz
    rcases eq_or_ne (dist z.1 z.2) 0 with hz0 | hz0
    · simp [edist_dist, hz0]
    rw [edist_dist, ENNReal.log_ofReal_of_pos (dist_nonneg.lt_of_ne' hz0), EReal.coe_neg,
      EReal.neg_le_neg_iff, EReal.coe_le_coe_iff]
    exact hz
  -- The kernel truncated at `-c` dominates `c - log d`, with equality off the diagonal.
  have hker (z : X × X) : ENNReal.ofReal (c - Real.log (dist z.1 z.2)) ≤
      (-ENNReal.log (edist z.1 z.2) - ((-c : ℝ) : EReal)).toENNReal := by
    rcases eq_or_ne (dist z.1 z.2) 0 with hz0 | hz0
    · simp [edist_dist, hz0]
    rw [edist_dist, ENNReal.log_ofReal_of_pos (dist_nonneg.lt_of_ne' hz0), ← EReal.coe_neg,
      ← EReal.coe_sub, EReal.real_coe_toENNReal, neg_sub_neg]
  have hfin : ∫⁻ z, ENNReal.ofReal (c - Real.log (dist z.1 z.2)) ∂(μ.prod μ).toMeasure ≠ ∞ :=
    fun htop ↦ h <| by
      rw [μ.logarithmicEnergy_eq_lintegral_sub_add h0,
        top_unique (htop.symm.le.trans (lintegral_mono hker)), EReal.coe_ennreal_top,
        EReal.top_add_coe]
  have hint := (lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop : Measurable fun z : X × X ↦ c - Real.log (dist z.1 z.2)).aestronglyMeasurable
    (hc.mono fun _ hz ↦ sub_nonneg.mpr hz)).mp hfin
  exact ((integrable_const c).sub hint).congr (ae_of_all _ fun _ ↦ sub_sub_cancel c _)

end PseudoMetric

section Real

/-- On the real line, the logarithmic energy of an atomless probability measure whose logarithmic
kernel is integrable is `-∫∫ log |x - y|`. -/
theorem logarithmicEnergy_eq_neg_integral_log_abs_sub (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass μ.toMeasure]
    (hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure)) :
    μ.logarithmicEnergy =
      ((-∫ z, Real.log |z.1 - z.2| ∂μ.toMeasure.prod μ.toMeasure : ℝ) : EReal) := by
  have hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, dist z.1 z.2 ≠ 0 := by
    rw [toMeasure_prod]
    filter_upwards [Measure.ae_fst_ne_snd_prod μ.toMeasure μ.toMeasure] with z hz
    exact dist_ne_zero.mpr hz
  rw [μ.logarithmicEnergy_eq_integral (by simpa only [toMeasure_prod, Real.dist_eq] using hint) hne,
    toMeasure_prod, integral_neg]
  simp only [Real.dist_eq]

end Real

end MeasureTheory.ProbabilityMeasure

namespace TauCeti

open MeasureTheory

variable {α β : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
  [PseudoEMetricSpace β] [MeasurableSpace β]

/-- The logarithmic capacity of a set `E`: the supremum of `exp (-I(μ))` over the probability
measures `μ` carried by a compact subset of `E`, where `I(μ)` is the logarithmic energy
`∫∫ log (1 / d(x, y)) dμ(x) dμ(y)`. For compact `E` this is `exp (-inf I(μ))` over the
probability measures on `E`; the empty set has capacity zero. -/
def logarithmicCapacity (E : Set α) : ℝ≥0∞ :=
  ⨆ (μ : ProbabilityMeasure α) (_ : ∃ K ⊆ E, IsCompact K ∧ μ.toMeasure Kᶜ = 0),
    EReal.exp (-μ.logarithmicEnergy)

theorem logarithmicCapacity_def (E : Set α) :
    logarithmicCapacity E =
      ⨆ (μ : ProbabilityMeasure α) (_ : ∃ K ⊆ E, IsCompact K ∧ μ.toMeasure Kᶜ = 0),
        EReal.exp (-μ.logarithmicEnergy) := by
  rw [logarithmicCapacity]

/-- Every probability measure carried by a compact subset of `E` bounds the capacity of `E` from
below. -/
theorem exp_neg_logarithmicEnergy_le_logarithmicCapacity {E K : Set α} (hKE : K ⊆ E)
    (hK : IsCompact K) {μ : ProbabilityMeasure α} (hμ : μ.toMeasure Kᶜ = 0) :
    EReal.exp (-μ.logarithmicEnergy) ≤ logarithmicCapacity E := by
  rw [logarithmicCapacity_def]
  exact le_iSup₂_of_le μ ⟨K, hKE, hK, hμ⟩ le_rfl

/-- The capacity of `E` is at most `c` when every probability measure carried by a compact subset
of `E` has `exp (-I) ≤ c`. -/
theorem logarithmicCapacity_le_iff {E : Set α} {c : ℝ≥0∞} :
    logarithmicCapacity E ≤ c ↔ ∀ (μ : ProbabilityMeasure α) (K : Set α), K ⊆ E → IsCompact K →
      μ.toMeasure Kᶜ = 0 → EReal.exp (-μ.logarithmicEnergy) ≤ c := by
  rw [logarithmicCapacity_def]
  simp only [iSup_le_iff, forall_exists_index, and_imp]

/-- A set has capacity zero exactly when every probability measure carried by a compact subset of
it has infinite logarithmic energy. -/
theorem logarithmicCapacity_eq_zero_iff {E : Set α} :
    logarithmicCapacity E = 0 ↔ ∀ (μ : ProbabilityMeasure α) (K : Set α), K ⊆ E → IsCompact K →
      μ.toMeasure Kᶜ = 0 → μ.logarithmicEnergy = ⊤ := by
  simp [logarithmicCapacity_def, ENNReal.iSup_eq_zero]

/-- A set has nonzero capacity exactly when some probability measure carried by a compact subset
of it has finite logarithmic energy. -/
theorem logarithmicCapacity_ne_zero_iff {E : Set α} :
    logarithmicCapacity E ≠ 0 ↔ ∃ (μ : ProbabilityMeasure α) (K : Set α), K ⊆ E ∧ IsCompact K ∧
      μ.toMeasure Kᶜ = 0 ∧ μ.logarithmicEnergy < ⊤ := by
  simp [logarithmicCapacity_eq_zero_iff, lt_top_iff_ne_top]

/-- Capacity is monotone. -/
@[gcongr]
theorem logarithmicCapacity_mono {E F : Set α} (h : E ⊆ F) :
    logarithmicCapacity E ≤ logarithmicCapacity F :=
  logarithmicCapacity_le_iff.mpr fun _ _ hKE hK hμ ↦
    exp_neg_logarithmicEnergy_le_logarithmicCapacity (hKE.trans h) hK hμ

/-- Capacity is inner regular: it is the supremum of the capacities of compact subsets. -/
theorem logarithmicCapacity_eq_iSup_isCompact (E : Set α) :
    logarithmicCapacity E = ⨆ (K : Set α) (_ : K ⊆ E) (_ : IsCompact K), logarithmicCapacity K :=
  le_antisymm
    (logarithmicCapacity_le_iff.mpr fun _ K hKE hK hμ ↦ le_iSup₂_of_le K hKE <|
      le_iSup_of_le hK <| exp_neg_logarithmicEnergy_le_logarithmicCapacity subset_rfl hK hμ)
    (iSup₂_le fun _ hKE ↦ iSup_le fun _ ↦ logarithmicCapacity_mono hKE)

@[simp]
theorem logarithmicCapacity_empty : logarithmicCapacity (∅ : Set α) = 0 := by
  refine nonpos_iff_eq_zero.mp (logarithmicCapacity_le_iff.mpr fun μ K hKE _ hμ ↦ ?_)
  rw [subset_empty_iff.mp hKE, compl_empty, measure_univ] at hμ
  exact absurd hμ one_ne_zero

/-- The capacity of a set is at most its diameter. -/
theorem logarithmicCapacity_le_ediam (E : Set α) :
    logarithmicCapacity E ≤ Metric.ediam E := by
  refine logarithmicCapacity_le_iff.mpr fun μ K hKE _ hμ ↦ ?_
  have hK : ∀ᵐ x ∂μ.toMeasure, x ∈ K := measure_eq_zero_iff_ae_notMem.mp hμ |>.mono
    fun _ hx ↦ not_not.mp hx
  have hpair : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ∈ K ∧ z.2 ∈ K := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae hK).and
      (Measure.quasiMeasurePreserving_snd.ae hK)
  have hle : -ENNReal.log (Metric.ediam E) ≤ μ.logarithmicEnergy :=
    μ.le_logarithmicEnergy_of_ae_le <| hpair.mono fun z hz ↦
      EReal.neg_le_neg_iff.mpr <| ENNReal.log_monotone <|
        Metric.edist_le_ediam_of_mem (hKE hz.1) (hKE hz.2)
  calc
    EReal.exp (-μ.logarithmicEnergy) ≤ EReal.exp (ENNReal.log (Metric.ediam E)) :=
      EReal.exp_monotone (EReal.neg_le.mp hle)
    _ = Metric.ediam E := ENNReal.exp_log _

/-- A set of at most one point has capacity zero. -/
theorem _root_.Set.Subsingleton.logarithmicCapacity_eq_zero {E : Set α} (hE : E.Subsingleton) :
    logarithmicCapacity E = 0 :=
  nonpos_iff_eq_zero.mp <| (logarithmicCapacity_le_ediam E).trans_eq (Metric.ediam_subsingleton hE)

@[simp]
theorem logarithmicCapacity_singleton (x : α) : logarithmicCapacity ({x} : Set α) = 0 :=
  subsingleton_singleton.logarithmicCapacity_eq_zero

/-- A countable set has capacity zero: every probability measure carried by it has an atom. -/
theorem _root_.Set.Countable.logarithmicCapacity_eq_zero [MeasurableSingletonClass α]
    {E : Set α} (hE : E.Countable) : logarithmicCapacity E = 0 := by
  refine logarithmicCapacity_eq_zero_iff.mpr fun μ K hKE _ hμ ↦ ?_
  have hK : μ.toMeasure K ≠ 0 := fun hK ↦ by
    have h := measure_univ_le_add_compl (μ := μ.toMeasure) K
    rw [hK, hμ, add_zero, measure_univ] at h
    exact one_ne_zero (nonpos_iff_eq_zero.mp h)
  obtain ⟨x, -, hx⟩ := exists_mem_measure_singleton_ne_zero (hE.mono hKE) hK
  exact μ.logarithmicEnergy_eq_top_of_atom hx

/-- A homeomorphism that multiplies all distances by `r` satisfies `r * cap E ≤ cap (f '' E)`. -/
private theorem mul_logarithmicCapacity_le_image [BorelSpace α] [BorelSpace β] (f : α ≃ₜ β)
    {r : ℝ≥0} (hf : ∀ x y, edist (f x) (f y) = r * edist x y) (E : Set α) :
    (r : ℝ≥0∞) * logarithmicCapacity E ≤ logarithmicCapacity (f '' E) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rw [logarithmicCapacity_def, ENNReal.mul_iSup]
  refine iSup_le fun μ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ⟨K, hKE, hK, hμ⟩ ↦ ?_
  have hμ' : (μ.map f).toMeasure (f '' K)ᶜ = 0 := by
    rw [ProbabilityMeasure.toMeasure_map, f.measurableEmbedding.map_apply, preimage_compl,
      f.preimage_image, hμ]
  have hexp : EReal.exp (Real.log r) = r := by
    rw [EReal.exp_coe, Real.exp_log (by positivity), ENNReal.ofReal_coe_nnreal]
  refine le_trans (le_of_eq ?_) (exp_neg_logarithmicEnergy_le_logarithmicCapacity
    (image_mono hKE) (hK.image f.continuous) hμ')
  rw [μ.logarithmicEnergy_map_of_edist_eq f.measurableEmbedding hr hf,
    EReal.neg_sub (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)), EReal.exp_add,
    hexp, mul_comm]

/-- A homeomorphism that multiplies all distances by `r` multiplies capacity by `r`. Any such `r`
may be used. When `f` is a dilation equivalence, `r` need not be `Dilation.ratio f`, which is `1`
when every distance is `0` or `∞`, for instance for `x ↦ c • x` on a space whose seminorm
vanishes identically. For `r = 0` all distances in `β` vanish, and both sides are `0`. -/
theorem _root_.Homeomorph.logarithmicCapacity_image_of_edist_eq [BorelSpace α] [BorelSpace β]
    (f : α ≃ₜ β) {r : ℝ≥0} (hf : ∀ x y, edist (f x) (f y) = r * edist x y) (E : Set α) :
    logarithmicCapacity (f '' E) = r * logarithmicCapacity E := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [ENNReal.coe_zero, zero_mul, logarithmicCapacity_eq_zero_iff]
    refine fun μ _ _ _ _ ↦ top_unique (μ.le_logarithmicEnergy_of_ae_le (.of_forall fun z ↦ ?_))
    obtain ⟨x, hx⟩ := f.surjective z.1
    obtain ⟨y, hy⟩ := f.surjective z.2
    simp [← hx, ← hy, hf]
  refine le_antisymm ?_ (mul_logarithmicCapacity_le_image f hf E)
  have hf' (x y : β) : edist (f.symm x) (f.symm y) = r⁻¹ * edist x y := by
    have h := hf (f.symm x) (f.symm y)
    rw [f.apply_symm_apply, f.apply_symm_apply] at h
    rw [h, ENNReal.coe_inv hr,
      ENNReal.inv_mul_cancel_left (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top]
  have h := mul_logarithmicCapacity_le_image f.symm hf' (f '' E)
  rw [Homeomorph.image_symm, f.preimage_image, ENNReal.coe_inv hr] at h
  calc
    logarithmicCapacity (f '' E) =
        (r : ℝ≥0∞) * ((r : ℝ≥0∞)⁻¹ * logarithmicCapacity (f '' E)) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top,
        one_mul]
    _ ≤ r * logarithmicCapacity E := by gcongr

/-- A dilation equivalence multiplies capacity by its ratio. -/
theorem _root_.DilationEquiv.logarithmicCapacity_image [BorelSpace α] [BorelSpace β]
    (e : α ≃ᵈ β) (E : Set α) :
    logarithmicCapacity (e '' E) = Dilation.ratio e * logarithmicCapacity E :=
  e.toHomeomorph.logarithmicCapacity_image_of_edist_eq (Dilation.edist_eq e) E

/-- An isometry equivalence preserves capacity. -/
@[simp]
theorem _root_.IsometryEquiv.logarithmicCapacity_image [BorelSpace α] [BorelSpace β]
    (e : α ≃ᵢ β) (E : Set α) : logarithmicCapacity (e '' E) = logarithmicCapacity E :=
  (e.toDilationEquiv.logarithmicCapacity_image E).trans <| by
    rw [IsometryEquiv.toDilationEquiv_ratio, ENNReal.coe_one, one_mul]

/-- The dilation `x ↦ c • x` of a normed space multiplies capacity by `‖c‖`. For `c = 0` both
sides vanish, since `0 • s` has at most one point. -/
@[simp]
theorem logarithmicCapacity_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E] (c : 𝕜) (s : Set E) :
    logarithmicCapacity (c • s) = ‖c‖₊ * logarithmicCapacity s := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [(subsingleton_zero_smul_set s).logarithmicCapacity_eq_zero]
  rw [← image_smul]
  exact (Homeomorph.smulOfNeZero c hc).logarithmicCapacity_image_of_edist_eq
    (fun x y ↦ edist_smul₀ c x y) s

/-- Translations by an additive group acting isometrically preserve capacity. -/
@[simp]
theorem logarithmicCapacity_vadd {G P : Type*} [AddGroup G] [PseudoEMetricSpace P]
    [MeasurableSpace P] [BorelSpace P] [AddAction G P] [IsIsometricVAdd G P] (a : G)
    (s : Set P) : logarithmicCapacity (a +ᵥ s) = logarithmicCapacity s := by
  rw [← image_vadd]
  exact (IsometryEquiv.constVAdd a : P ≃ᵢ P).logarithmicCapacity_image s

section Real

/-- The unit interval has positive capacity. -/
theorem logarithmicCapacity_Icc_zero_one_pos : 0 < logarithmicCapacity (Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ProbabilityMeasure ℝ, μ.toMeasure = volume.restrict (Icc 0 1) :=
    ⟨⟨_, this⟩, ProbabilityMeasure.coe_mk _ _⟩
  have hcompl : μ.toMeasure (Icc 0 1)ᶜ = 0 := by
    rw [hμ, Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]
  -- Lebesgue measure on the unit interval has finite energy: it is atomless, and `log |x - y|`
  -- is integrable on the square.
  have : NullSingletonClass μ.toMeasure := hμ ▸ inferInstance
  have hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure) :=
    hμ ▸ integrable_log_abs_sub_restrict_Icc_prod 0 1 0 1
  refine lt_of_lt_of_le ?_
    (exp_neg_logarithmicEnergy_le_logarithmicCapacity subset_rfl isCompact_Icc hcompl)
  rw [μ.logarithmicEnergy_eq_neg_integral_log_abs_sub hint, ← EReal.coe_neg, EReal.exp_coe]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- The capacity of an interval is its length times the capacity of the unit interval. For
`b ≤ a` both sides vanish. -/
theorem logarithmicCapacity_Icc_eq_mul (a b : ℝ) :
    logarithmicCapacity (Icc a b) =
      ENNReal.ofReal (b - a) * logarithmicCapacity (Icc (0 : ℝ) 1) := by
  rcases le_or_gt b a with hba | hab
  · rw [(subsingleton_Icc_of_ge hba).logarithmicCapacity_eq_zero,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hba), zero_mul]
  have h : Icc a b = a +ᵥ (b - a) • Icc (0 : ℝ) 1 := by
    rw [LinearOrderedField.smul_Icc (sub_pos.mpr hab), ← Set.image_vadd]
    simp only [vadd_eq_add, mul_zero, mul_one, image_const_add_Icc, add_zero, add_sub_cancel]
  rw [h, logarithmicCapacity_vadd, logarithmicCapacity_smul, ENNReal.ofReal,
    Real.toNNReal_of_nonneg (sub_nonneg.mpr hab.le), Real.nnNorm_of_nonneg (sub_nonneg.mpr hab.le)]

/-- A nondegenerate interval has positive capacity. -/
theorem logarithmicCapacity_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < logarithmicCapacity (Icc a b) := by
  rw [logarithmicCapacity_Icc_eq_mul a b]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    logarithmicCapacity_Icc_zero_one_pos.ne'

end Real

end TauCeti
