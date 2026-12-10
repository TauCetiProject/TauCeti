/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Algebra.Order.Interval.Set.Monoid
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Data.EReal.Operations

/-!
# Logarithmic energy and logarithmic capacity

The logarithmic energy of a probability measure `μ` on a pseudo-extended metric space is
`∫∫ log (1 / d(x, y)) dμ(x) dμ(y)`, with the kernel equal to `+∞` at pairs at distance zero.
The kernel is not bounded below, so the energy is the infimum over real levels `a` of the
energies of the lower truncations `max (log (1 / d), a)`. When the kernel is almost surely
bounded below, for instance for a measure carried by a bounded set, this is the ordinary
integral of the kernel. A measure with an atom has infinite energy.

The logarithmic capacity of a set `E` is the supremum of `exp (-I(μ))` over the probability
measures `μ` carried by a compact subset of `E`, where `I(μ)` is the logarithmic energy. For a
compact set this is `exp (-inf I(μ))` over the probability measures on it. Capacity is monotone,
inner regular by construction, bounded by the diameter, zero on countable sets, and multiplied
by `r` under a homeomorphism that multiplies all distances by `r`. In particular it is invariant
under translations of a normed group and scales by `‖c‖` under the dilation `x ↦ c • x` of a
normed space. On the real line a nondegenerate interval has positive capacity, and the capacity
of `[a, b]` is `b - a` times that of `[0, 1]`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy μ`: the logarithmic energy of `μ`.
* `TauCeti.logarithmicCapacity E`: the logarithmic capacity of a set `E`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_lintegral_sub_add`: the energy as a
  shifted lower integral when the kernel is almost surely bounded below.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_top_of_atom`: an atom forces infinite
  energy.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_map_of_edist_eq`: a dilation by `r`
  lowers the energy by `log r`.
* `TauCeti.logarithmicCapacity_le_ediam`: capacity is at most the diameter.
* `Set.Countable.logarithmicCapacity_eq_zero`: countable sets have capacity zero.
* `TauCeti.logarithmicCapacity_image_of_edist_eq`, `TauCeti.logarithmicCapacity_smul` and
  `TauCeti.logarithmicCapacity_vadd`: behaviour under dilations, scalings and translations.
* `TauCeti.logarithmicCapacity_Icc` and `TauCeti.logarithmicCapacity_Icc_pos`: intervals.

## Implementation notes

The identity between the truncations at two levels below an almost sure lower bound of the
kernel adapts the proof of `TauCeti.Probability.logarithmicEnergy_eq_lintegral_sub_add`, which
treats the weighted kernel of a confining potential on the real line. That weighted energy shifts
by the infimum of a kernel bounded below. The unweighted kernel here has no global lower bound,
which is why the energy takes the infimum over all truncation levels.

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

/-- Raising the truncation level can only raise the truncated energy. -/
private theorem truncation_mono (μ : ProbabilityMeasure α) {a b : ℝ} (hab : a ≤ b) :
    ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal ∂(μ.prod μ).toMeasure :
      ℝ≥0∞) : EReal) + a ≤
      ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - b).toENNReal ∂(μ.prod μ).toMeasure :
        ℝ≥0∞) : EReal) + b := by
  have hpt (k : EReal) :
      (k - a).toENNReal ≤ (k - b).toENNReal + ENNReal.ofReal (b - a) := by
    have hk : k - a = (k - b) + ((b - a : ℝ) : EReal) := by
      induction k with
      | bot => simp
      | coe k => norm_cast; ring
      | top => rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_add_coe]
    rw [hk, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_add_le
  have hint := lintegral_mono (μ := (μ.prod μ).toMeasure)
    fun z ↦ hpt (-ENNReal.log (edist z.1 z.2))
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hint
  calc
    _ ≤ (((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - b).toENNReal ∂(μ.prod μ).toMeasure) +
          ENNReal.ofReal (b - a) : ℝ≥0∞) : EReal) + a := by
      gcongr
      exact_mod_cast hint
    _ = _ := by
      rw [EReal.coe_ennreal_add, ← EReal.real_coe_toENNReal,
        EReal.coe_toENNReal (EReal.coe_nonneg.mpr (sub_nonneg.mpr hab)), add_assoc,
        EReal.coe_sub, EReal.sub_add_cancel]

/-- Below an almost sure lower bound of the kernel, the truncated energy does not depend on the
truncation level. -/
private theorem truncation_eq (μ : ProbabilityMeasure α) {a b : ℝ} (hba : b ≤ a)
    (ha : ∀ᵐ z ∂(μ.prod μ).toMeasure, (a : EReal) ≤ -ENNReal.log (edist z.1 z.2)) :
    ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - b).toENNReal ∂(μ.prod μ).toMeasure :
      ℝ≥0∞) : EReal) + b =
      ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal ∂(μ.prod μ).toMeasure :
        ℝ≥0∞) : EReal) + a := by
  have hsub : ∀ᵐ z ∂(μ.prod μ).toMeasure,
      (-ENNReal.log (edist z.1 z.2) - b).toENNReal =
        (-ENNReal.log (edist z.1 z.2) - a).toENNReal + ENNReal.ofReal (a - b) := by
    filter_upwards [ha] with z hz
    rw [← EReal.real_coe_toENNReal, ← EReal.toENNReal_add,
      EReal.coe_sub, add_comm (-ENNReal.log (edist z.1 z.2) - (a : EReal)),
      EReal.sub_coe_add_eq_add_sub, add_comm (a : EReal), EReal.sub_add_cancel]
    · exact EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)) |>.mpr hz
    · exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hba)
  rw [lintegral_congr_ae hsub, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one, EReal.coe_ennreal_add, ← EReal.real_coe_toENNReal,
    EReal.coe_toENNReal (EReal.coe_nonneg.mpr (sub_nonneg.mpr hba)), add_assoc, EReal.coe_sub,
    EReal.sub_add_cancel]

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
  · exact (truncation_eq μ hba ha).ge
  · exact truncation_mono μ hab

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

/-- A homeomorphism that multiplies all distances by `r ≠ 0` lowers the logarithmic energy of a
probability measure by `log r`. -/
theorem logarithmicEnergy_map_of_edist_eq [BorelSpace α] [BorelSpace β]
    (μ : ProbabilityMeasure α) (f : α ≃ₜ β) {r : ℝ≥0} (hr : r ≠ 0)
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
  let e : α × α ≃ᵐ β × β := f.toMeasurableEquiv.prodCongr f.toMeasurableEquiv
  have hprod : ((μ.map f).prod (μ.map f)).toMeasure = (μ.prod μ).toMeasure.map e := by
    rw [toMeasure_prod, toMeasure_map, toMeasure_prod,
      Measure.map_prod_map _ _ f.continuous.measurable f.continuous.measurable]
    rfl
  have htrunc (a : ℝ) :
      ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - a).toENNReal
          ∂((μ.map f).prod (μ.map f)).toMeasure : ℝ≥0∞) : EReal) + a =
        ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - (c + a : ℝ)).toENNReal
          ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + (c + a : ℝ) - c := by
    have he (z : α × α) : e z = (f z.1, f z.2) := rfl
    have hshift (X : EReal) : X + (a : EReal) = X + ((c + a : ℝ) : EReal) - c := by
      rw [EReal.coe_add, add_comm (c : EReal), ← add_assoc, EReal.add_sub_cancel_right]
    rw [hprod, lintegral_map_equiv _ e]
    simp only [he, hkernel]
    exact hshift _
  rw [logarithmicEnergy_def, logarithmicEnergy_def]
  simp_rw [htrunc]
  rw [EReal.iInf_sub_coe]
  congr 1
  exact (Equiv.addLeft c).iInf_comp
    (g := fun b : ℝ ↦ ((∫⁻ z, (-ENNReal.log (edist z.1 z.2) - b).toENNReal
      ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + b)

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

/-- Capacity is monotone. -/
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
  refine nonpos_iff_eq_zero.mp (logarithmicCapacity_le_iff.mpr fun μ K hKE _ hμ ↦ ?_)
  obtain ⟨x, -, hx⟩ : ∃ x ∈ K, μ.toMeasure {x} ≠ 0 := by
    by_contra! h
    have hK : μ.toMeasure K = 0 := by
      rw [← biUnion_of_singleton K]
      exact (measure_biUnion_null_iff (hE.mono hKE)).mpr h
    have := measure_univ_le_add_compl (μ := μ.toMeasure) K
    simp_all
  rw [μ.logarithmicEnergy_eq_top_of_atom hx]
  simp

/-- If every probability measure carried by a compact subset of `E` is mapped to one carried by
a compact subset of `F` with `exp (-I)` multiplied by `r`, then `r` times the capacity of `E` is
at most the capacity of `F`. -/
private theorem mul_logarithmicCapacity_le_image [BorelSpace α] [BorelSpace β] (f : α ≃ₜ β)
    {r : ℝ≥0} (hr : r ≠ 0) (hf : ∀ x y, edist (f x) (f y) = r * edist x y) (E : Set α) :
    (r : ℝ≥0∞) * logarithmicCapacity E ≤ logarithmicCapacity (f '' E) := by
  rw [logarithmicCapacity_def, ENNReal.mul_iSup]
  refine iSup_le fun μ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ⟨K, hKE, hK, hμ⟩ ↦ ?_
  have hμ' : (μ.map f).toMeasure (f '' K)ᶜ = 0 := by
    rw [ProbabilityMeasure.toMeasure_map, ← Homeomorph.toMeasurableEquiv_coe,
      MeasurableEquiv.map_apply, Homeomorph.toMeasurableEquiv_coe, preimage_compl,
      f.preimage_image, hμ]
  refine le_trans (le_of_eq ?_) (exp_neg_logarithmicEnergy_le_logarithmicCapacity
    (image_mono hKE) (hK.image f.continuous) hμ')
  rw [μ.logarithmicEnergy_map_of_edist_eq f hr hf,
    EReal.neg_sub (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)), EReal.exp_add,
    EReal.exp_coe, Real.exp_log (by positivity), ENNReal.ofReal_coe_nnreal, mul_comm]

/-- A homeomorphism that multiplies all distances by `r ≠ 0` multiplies capacity by `r`. -/
theorem logarithmicCapacity_image_of_edist_eq [BorelSpace α] [BorelSpace β] (f : α ≃ₜ β)
    {r : ℝ≥0} (hr : r ≠ 0) (hf : ∀ x y, edist (f x) (f y) = r * edist x y) (E : Set α) :
    logarithmicCapacity (f '' E) = r * logarithmicCapacity E := by
  refine le_antisymm ?_ (mul_logarithmicCapacity_le_image f hr hf E)
  have hf' (x y : β) : edist (f.symm x) (f.symm y) = r⁻¹ * edist x y := by
    rw [ENNReal.coe_inv hr, ← f.apply_symm_apply x, ← f.apply_symm_apply y, hf,
      f.symm_apply_apply, f.symm_apply_apply, ENNReal.inv_mul_cancel_left
        (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top]
  have h := mul_logarithmicCapacity_le_image f.symm (inv_ne_zero hr) hf' (f '' E)
  rw [Homeomorph.image_symm, f.preimage_image, ENNReal.coe_inv hr] at h
  calc
    logarithmicCapacity (f '' E) =
        (r : ℝ≥0∞) * ((r : ℝ≥0∞)⁻¹ * logarithmicCapacity (f '' E)) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top,
        one_mul]
    _ ≤ r * logarithmicCapacity E := by gcongr

/-- The dilation `x ↦ c • x` of a normed space multiplies capacity by `‖c‖`. For `c = 0` both
sides vanish, since `0 • s` has at most one point. -/
theorem logarithmicCapacity_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E] (c : 𝕜) (s : Set E) :
    logarithmicCapacity (c • s) = ‖c‖₊ * logarithmicCapacity s := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [(subsingleton_zero_smul_set s).logarithmicCapacity_eq_zero]
  rw [← image_smul]
  exact logarithmicCapacity_image_of_edist_eq (Homeomorph.smulOfNeZero c hc)
    (nnNorm_ne_zero_iff.mpr hc) (fun x y ↦ edist_smul₀ c x y) s

/-- Translations of a normed group preserve capacity. -/
@[simp]
theorem logarithmicCapacity_vadd {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (a : E) (s : Set E) :
    logarithmicCapacity (a +ᵥ s) = logarithmicCapacity s := by
  rw [← image_vadd]
  simpa using logarithmicCapacity_image_of_edist_eq (Homeomorph.addLeft a) one_ne_zero
    (fun x y ↦ by simp) s

section Real

/-- The unit interval has positive capacity: Lebesgue measure on it has finite logarithmic energy,
because `log |x - y|` is integrable on the square. -/
theorem logarithmicCapacity_Icc_zero_one_pos : 0 < logarithmicCapacity (Icc (0 : ℝ) 1) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let μ : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hμ : μ.toMeasure (Icc 0 1)ᶜ = 0 := by
    change ν (Icc 0 1)ᶜ = 0
    rw [Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]
  have hprod : (μ.prod μ).toMeasure = ν.prod ν := ProbabilityMeasure.toMeasure_prod _ _
  have hmem : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 := by
    rw [hprod]
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2 := by
    rw [hprod]
    have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
    refine (Measure.ae_prod_iff_ae_ae hm).mpr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hzero : ν {x} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
    have hset : {y : ℝ | x = y} = {x} := by ext y; simp [eq_comm]
    simpa only [ae_iff, not_not, hset] using hzero
  have hlow : ∀ᵐ z ∂(μ.prod μ).toMeasure, ((0 : ℝ) : EReal) ≤ -ENNReal.log (edist z.1 z.2) := by
    filter_upwards [hmem] with z hz
    rw [EReal.coe_zero, EReal.neg_nonneg, ENNReal.log_le_zero_iff, edist_dist]
    exact ENNReal.ofReal_le_one.mpr (Real.dist_le_of_mem_Icc_01 hz.1 hz.2)
  have hfin : ∫⁻ z, (-ENNReal.log (edist z.1 z.2) - ((0 : ℝ) : EReal)).toENNReal
      ∂(μ.prod μ).toMeasure < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_)
      (hprod ▸ (TauCeti.integrable_log_abs_sub_restrict_Icc_prod 0 1 0 1).2)
    filter_upwards [hne] with z hz
    rw [edist_dist, Real.dist_eq, ENNReal.log_ofReal_of_pos (abs_pos.mpr (sub_ne_zero.mpr hz)),
      EReal.coe_zero, sub_zero, ← EReal.coe_neg, EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  refine lt_of_lt_of_le ?_
    (exp_neg_logarithmicEnergy_le_logarithmicCapacity subset_rfl isCompact_Icc hμ)
  rw [μ.logarithmicEnergy_eq_lintegral_sub_add hlow, EReal.zero_lt_exp_iff, EReal.coe_zero,
    add_zero, bot_lt_iff_ne_bot, Ne, EReal.neg_eq_bot_iff]
  exact EReal.coe_ennreal_eq_top_iff.not.mpr hfin.ne

/-- The capacity of an interval is its length times the capacity of the unit interval. For
`b ≤ a` both sides vanish. -/
theorem logarithmicCapacity_Icc (a b : ℝ) :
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

/-- A nondegenerate interval has positive capacity, while countable sets have capacity zero. -/
theorem logarithmicCapacity_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < logarithmicCapacity (Icc a b) := by
  rw [logarithmicCapacity_Icc a b]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    logarithmicCapacity_Icc_zero_one_pos.ne'

end Real

end TauCeti
