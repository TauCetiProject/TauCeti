/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Atom
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Data.Set.Image
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Topology.Order.IsLUB

/-!
# Atomic/diffuse decomposition of an s-finite measure

For an s-finite measure with measurable singletons, the points of positive singleton mass form a
countable, hence measurable, set. Restricting the measure to this set preserves every point mass;
restricting it to the complement gives a measure with zero mass on every singleton.

Without measurable singletons, atoms are measurable sets of positive mass whose measurable subsets
have zero or full mass (`MeasureTheory.Measure.IsAtom`). Every s-finite measure is carried, up to
an atomless part, by countably many pairwise disjoint atoms: there is a countable family of such
atoms off whose union the measure has no atoms
(`MeasureTheory.Measure.exists_countable_isAtom_noAtoms_restrict_compl`). Such a family of atoms
has maximal mass for an equivalent finite measure, so an atom of the remaining part could be added
to it. For a σ-finite measure every atom has finite mass, so the measure splits into countably many
finite atoms and an atomless remainder.

## Main definitions

* `MeasureTheory.Measure.positiveSingletons`: the set of points with nonzero singleton measure.
* `MeasureTheory.Measure.atomicPart`: the restriction of a measure to `positiveSingletons`.
* `MeasureTheory.Measure.diffusePart`: the restriction of a measure to `(positiveSingletons μ)ᶜ`.
* `MeasureTheory.Measure.localConfig`: the finite set of points of positive mass of a measure in
  a set, empty when there are infinitely many.

## Main results

* `MeasureTheory.Measure.countable_positiveSingletons`: an s-finite measure has at most countably
  many positive-mass singletons.
* `MeasureTheory.Measure.atomicPart_apply_singleton`,
  `MeasureTheory.Measure.diffusePart_apply_singleton`: singleton evaluations of the two parts.
* `MeasureTheory.Measure.atomicPart_eq_sum_dirac`: the atomic part as a sum of weighted Dirac
  measures.
* `MeasureTheory.Measure.lintegral_measure_singleton`: `∫⁻ x, ν {x} ∂μ = ∑' x, ν {x} * μ {x}`.
* `MeasureTheory.Measure.tsum_measure_singleton_sq_le`: singleton masses at most `c` have squares
  summing to at most `c * μ univ`.
* `MeasureTheory.Measure.atomicPart_add_diffusePart`: `atomicPart μ + diffusePart μ = μ`.
* `MeasureTheory.Measure.eq_atomicPart_and_eq_diffusePart_of_eq_add`: the split is unique among
  sums of a countably carried measure and a measure with zero singleton masses; in particular a
  measure carried by a countable set is its own atomic part
  (`MeasureTheory.Measure.atomicPart_eq_self_of_countable`).
* `MeasureTheory.Measure.le_of_forall_singleton`: a measure carried by a countable set is dominated
  by every measure that dominates its singleton masses.
* `Measure.exists_le_isFiniteMeasure_forall_measure_singleton_le_one_le_measure_univ`: an
  infinite σ-finite measure dominates finite measures of arbitrarily large mass with singleton
  masses at most `1`.
* `MeasureTheory.Measure.mutuallySingular_atomicPart`: the atomic part is mutually singular to
  every measure with zero singleton masses.
* `MeasureTheory.Measure.AbsolutelyContinuous.atomicPart`: a countably carried measure absolutely
  continuous with respect to `ρ` is absolutely continuous with respect to the atomic part of `ρ`.
* `MeasureTheory.Measure.not_isAtom_diffusePart`: on a countably separated space, the diffuse part
  of a σ-finite measure has no atoms.
* `MeasureTheory.Measure.exists_countable_isAtom_noAtoms_restrict_compl`: an s-finite measure has a
  countable family of pairwise disjoint atoms off whose union it has no atoms.
* `MeasureTheory.Measure.localConfig_map`: local configurations are transported by measurable
  embeddings.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, proof of Theorem 1.3.26 (the splitting into an atomic and an atomless part).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The set of points carrying positive singleton mass. -/
def positiveSingletons (μ : Measure X) : Set X := {x | μ {x} ≠ 0}

/-- Membership in `positiveSingletons` means that the singleton has nonzero mass. -/
@[simp]
theorem mem_positiveSingletons_iff (μ : Measure X) (x : X) :
    x ∈ positiveSingletons μ ↔ μ {x} ≠ 0 := Iff.rfl

/-- The restriction of a measure to all of its positive-mass singleton points. -/
def atomicPart (μ : Measure X) : Measure X := μ.restrict (positiveSingletons μ)

/-- The atomic part is the restriction to the positive-mass singleton points. -/
theorem atomicPart_def (μ : Measure X) :
    atomicPart μ = μ.restrict (positiveSingletons μ) := (rfl)

/-- Evaluate the atomic part on a measurable set. -/
@[simp]
theorem atomicPart_apply (μ : Measure X) (s : Set X) (hs : MeasurableSet s) :
    atomicPart μ s = μ (s ∩ positiveSingletons μ) := by
  rw [atomicPart, restrict_apply hs]

/-- The complementary restriction to the points with zero singleton mass. -/
def diffusePart (μ : Measure X) : Measure X := μ.restrict (positiveSingletons μ)ᶜ

/-- The diffuse part is the restriction to the zero-mass singleton points. -/
theorem diffusePart_def (μ : Measure X) :
    diffusePart μ = μ.restrict (positiveSingletons μ)ᶜ := (rfl)

/-- Evaluate the diffuse part on a measurable set. -/
@[simp]
theorem diffusePart_apply (μ : Measure X) (s : Set X) (hs : MeasurableSet s) :
    diffusePart μ s = μ (s ∩ (positiveSingletons μ)ᶜ) := by
  rw [diffusePart, restrict_apply hs]

/-- Restricting to the positive-mass points does not increase a measure. -/
theorem atomicPart_le (μ : Measure X) : atomicPart μ ≤ μ := by
  rw [atomicPart]
  exact Measure.restrict_le_self

/-- Restricting to the zero-mass points does not increase a measure. -/
theorem diffusePart_le (μ : Measure X) : diffusePart μ ≤ μ := by
  rw [diffusePart]
  exact Measure.restrict_le_self

/-- The atomic part is absolutely continuous with respect to the original measure. -/
theorem atomicPart_absolutelyContinuous (μ : Measure X) : atomicPart μ ≪ μ :=
  atomicPart_le μ |>.absolutelyContinuous

/-- The diffuse part is absolutely continuous with respect to the original measure. -/
theorem diffusePart_absolutelyContinuous (μ : Measure X) : diffusePart μ ≪ μ :=
  diffusePart_le μ |>.absolutelyContinuous

/-- The atomic part of a finite measure is finite. -/
instance atomicPart_isFiniteMeasure (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (atomicPart μ) := by
  unfold atomicPart
  infer_instance

/-- The diffuse part of a finite measure is finite. -/
instance diffusePart_isFiniteMeasure (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (diffusePart μ) := by
  unfold diffusePart
  infer_instance

/-- The atomic part of a σ-finite measure is σ-finite. -/
instance atomicPart_sigmaFinite (μ : Measure X) [SigmaFinite μ] :
    SigmaFinite (atomicPart μ) := by
  unfold atomicPart
  infer_instance

/-- The diffuse part of a σ-finite measure is σ-finite. -/
instance diffusePart_sigmaFinite (μ : Measure X) [SigmaFinite μ] :
    SigmaFinite (diffusePart μ) := by
  unfold diffusePart
  infer_instance

/-- The atomic part of an s-finite measure is s-finite. -/
instance atomicPart_sFinite (μ : Measure X) [SFinite μ] : SFinite (atomicPart μ) := by
  unfold atomicPart
  infer_instance

/-- The diffuse part of an s-finite measure is s-finite. -/
instance diffusePart_sFinite (μ : Measure X) [SFinite μ] : SFinite (diffusePart μ) := by
  unfold diffusePart
  infer_instance

variable [MeasurableSingletonClass X]

/-- An s-finite measure has at most countably many positive-mass singleton sets. -/
theorem countable_positiveSingletons (μ : Measure X) [SFinite μ] :
    (positiveSingletons μ).Countable := by
  simpa [positiveSingletons, pos_iff_ne_zero] using
    (Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id)

/-- An s-finite measure with measurable singletons gives every point mass zero if it is
preserved by an uncountable family of maps whose values at each point are pairwise distinct. -/
theorem nullSingletonClass_of_injective_eval {ι : Type*} [Uncountable ι]
    (μ : Measure X) [SFinite μ]
    (f : ι → X → X) (hf : ∀ i, μ.map (f i) = μ)
    (hinj : ∀ x, Function.Injective fun i ↦ f i x) : NullSingletonClass μ := by
  refine ⟨fun x ↦ ?_⟩
  by_contra hx
  apply Set.not_countable_univ (α := ι)
  refine (μ.countable_positiveSingletons.preimage (hinj x)).mono fun i _ ↦ ?_
  have h := le_map_apply_image (aemeasurable_of_map_eq_self (hf i)) {x}
  rw [hf i, Set.image_singleton] at h
  exact (mem_positiveSingletons_iff μ _).2 (lt_of_lt_of_le (pos_of_ne_zero hx) h).ne'

/-- The atoms of an s-finite measure `ν` form a null set for any measure `μ` without point
masses: `μ`-almost every point has `ν`-mass zero. -/
theorem ae_measure_singleton_eq_zero {μ : Measure X} [NullSingletonClass μ] (ν : Measure X)
    [SFinite ν] : ∀ᵐ x ∂μ, ν {x} = 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    ((countable_positiveSingletons ν).measure_zero μ)] with x hx
  simpa using hx

/-- A finite measure has only finitely many singletons of mass at least a nonzero threshold. -/
theorem finite_setOf_le_measure_singleton (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : {x | ε ≤ μ {x}}.Finite := by
  by_contra hinf
  exact measure_ne_top μ _ (Set.Infinite.meas_eq_top hinf ⟨ε, hε, fun _ hx ↦ hx⟩)

/-- The number of singletons of mass at least `ε`, multiplied by `ε`, is bounded by the
mass of the whole space. For an infinite set of such points, `Set.ncard` is zero. -/
theorem ncard_setOf_le_measure_singleton_mul_le (μ : Measure X) (ε : ℝ≥0∞) :
    ({x | ε ≤ μ {x}}.ncard : ℝ≥0∞) * ε ≤ μ univ := by
  classical
  by_cases hB : {x | ε ≤ μ {x}}.Finite
  · rw [Set.ncard_eq_toFinset_card _ hB]
    calc
      (hB.toFinset.card : ℝ≥0∞) * ε = ∑ _x ∈ hB.toFinset, ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ hB.toFinset, μ {x} :=
        Finset.sum_le_sum fun x hx ↦ hB.mem_toFinset.mp hx
      _ = μ hB.toFinset := sum_measure_singleton
      _ ≤ μ univ := measure_mono (subset_univ _)
  · simp [Set.Infinite.ncard hB]

/-- If every singleton has mass at most `c`, then the squared singleton masses sum to at most
`c * μ univ`. -/
theorem tsum_measure_singleton_sq_le (μ : Measure X) {c : ℝ≥0∞} (h : ∀ x, μ {x} ≤ c) :
    ∑' x, μ {x} ^ 2 ≤ c * μ univ := by
  calc ∑' x, μ {x} ^ 2 ≤ ∑' x, c * μ {x} := tsum_le_tsum fun x ↦ by
        rw [sq]
        gcongr
        exact h x
    _ = c * ∑' x, μ {x} := ENNReal.tsum_mul_left
    _ ≤ c * μ univ := by
        gcongr
        simpa only [iUnion_of_singleton] using tsum_meas_le_meas_iUnion_of_disjoint μ
          measurableSet_singleton fun x y hxy ↦ disjoint_singleton.2 hxy

/-- The positive-mass singleton points form a measurable set for an s-finite measure. -/
theorem measurableSet_positiveSingletons (μ : Measure X) [SFinite μ] :
    MeasurableSet (positiveSingletons μ) :=
  (countable_positiveSingletons μ).measurableSet

omit [MeasurableSingletonClass X] in
/-- The atomic part preserves the mass of every singleton. -/
theorem atomicPart_apply_singleton (μ : Measure X) (x : X) :
    atomicPart μ {x} = μ {x} := by
  by_cases hx : μ {x} = 0
  · exact le_antisymm (restrict_apply_le _ _) (by simp [hx])
  · exact restrict_eq_self μ (singleton_subset_iff.2 hx)

open Function in
/-- The atomic part is the sum of the point masses at its supporting points. -/
theorem atomicPart_eq_sum_dirac (μ : Measure X) :
    atomicPart μ = Measure.sum fun x : positiveSingletons μ ↦
      μ {(x : X)} • Measure.dirac (x : X) := by
  ext s hs
  set A := s ∩ positiveSingletons μ
  -- both sides are the sum of the singleton masses over `A`
  have hsum : (Measure.sum fun x : positiveSingletons μ ↦ μ {(x : X)} • dirac (x : X)) s =
      ∑' x : A, μ {(x : X)} := by
    rw [Measure.sum_apply _ hs, tsum_subtype (positiveSingletons μ) fun x ↦ (μ {x} • dirac x) s,
      tsum_subtype A fun x ↦ μ {x}]
    congr 1
    ext x
    by_cases hxs : x ∈ s <;> by_cases hxP : x ∈ positiveSingletons μ <;>
      simp [A, indicator, hs, hxs, hxP]
  have hdisj : Pairwise (Disjoint on fun x : A ↦ ({(x : X)} : Set X)) :=
    fun x y hxy ↦ disjoint_singleton.2 fun h ↦ hxy (Subtype.ext h)
  have hU : μ A = μ (⋃ x : A, ({(x : X)} : Set X)) := by rw [iUnion_of_singleton_coe]
  rw [atomicPart_apply μ s hs, hsum, hU]
  refine le_antisymm ?_
    (tsum_meas_le_meas_iUnion_of_disjoint μ (fun x ↦ measurableSet_singleton _) hdisj)
  rcases eq_or_ne (∑' x : A, μ {(x : X)}) ⊤ with htop | htop
  · exact htop ▸ le_top
  · -- a finite sum of positive masses has only countably many terms
    have : Countable A := countable_univ_iff.1 <|
      (Summable.countable_support_ennreal htop).mono fun x _ ↦
        (mem_positiveSingletons_iff μ x).1 x.property.2
    rw [measure_iUnion hdisj fun x ↦ measurableSet_singleton _]

/-- Integrating the singleton masses of an s-finite measure `ν` against a measure `μ` sums the
products of their singleton masses: `∫⁻ x, ν {x} ∂μ = ∑' x, ν {x} * μ {x}`. Only the countably
many positive-mass singletons of `ν` contribute. When the diagonal of `X × X` is measurable and
`μ = ν` is s-finite, this is the mass `∑' x, μ {x} ^ 2` of the diagonal under `μ.prod μ`. -/
theorem lintegral_measure_singleton (μ ν : Measure X) [SFinite ν] :
    ∫⁻ x, ν {x} ∂μ = ∑' x, ν {x} * μ {x} := by
  rw [← setLIntegral_eq_of_support_subset (s := positiveSingletons ν) fun _ hx ↦ hx,
    lintegral_countable _ (countable_positiveSingletons ν),
    tsum_subtype_eq_of_support_subset (f := fun x ↦ ν {x} * μ {x})
      fun _ hx ↦ left_ne_zero_of_mul hx]

/-- The diffuse part gives zero mass to every singleton. -/
theorem diffusePart_apply_singleton (μ : Measure X) (x : X) :
    diffusePart μ {x} = 0 := by
  rw [diffusePart, restrict_apply (measurableSet_singleton x)]
  by_cases hx : μ {x} = 0 <;> simp [hx]

/-- The atomic part vanishes on the complement of its supporting points. -/
@[simp]
theorem atomicPart_apply_compl (μ : Measure X) [SFinite μ] :
    atomicPart μ (positiveSingletons μ)ᶜ = 0 := by
  rw [atomicPart_apply μ _ (measurableSet_positiveSingletons μ).compl]
  simp

/-- On a space with measurable singletons, the atomic part of an s-finite measure is mutually
singular to every measure with zero singleton masses. -/
theorem mutuallySingular_atomicPart (μ ν : Measure X) [SFinite μ] [NullSingletonClass ν] :
    atomicPart μ ⟂ₘ ν :=
  .of_countable (countable_positiveSingletons μ) (atomicPart_apply_compl μ)

/-- The point-mass part and the diffuse remainder sum to the original s-finite measure. -/
theorem atomicPart_add_diffusePart (μ : Measure X) [SFinite μ] :
    atomicPart μ + diffusePart μ = μ := by
  rw [atomicPart, diffusePart, restrict_add_restrict_compl (measurableSet_positiveSingletons μ)]

/-- The diffuse remainder has zero mass on every singleton. -/
instance diffusePart_nullSingletonClass (μ : Measure X) :
    NullSingletonClass (diffusePart μ) :=
  ⟨diffusePart_apply_singleton μ⟩

omit [MeasurableSingletonClass X] in
/-- **Uniqueness of the atomic/diffuse split.** If `μ = ν₁ + ν₂`, where `ν₁` is carried by a
countable set and `ν₂` gives zero mass to every singleton, then `ν₁` is the atomic part and `ν₂`
the diffuse part of `μ`. -/
theorem eq_atomicPart_and_eq_diffusePart_of_eq_add {μ ν₁ ν₂ : Measure X} {S : Set X}
    (hS : S.Countable) (hν₁ : ν₁ Sᶜ = 0) [NullSingletonClass ν₂] (h : μ = ν₁ + ν₂) :
    ν₁ = atomicPart μ ∧ ν₂ = diffusePart μ := by
  have hsing (x : X) : μ {x} = ν₁ {x} := by simp [h]
  have hsub : positiveSingletons μ ⊆ S := fun x hx ↦ by
    by_contra hxS
    exact hx ((hsing x).trans (measure_mono_null (singleton_subset_iff.2 hxS) hν₁))
  have h₁ : ν₁ (positiveSingletons μ)ᶜ = 0 := by
    -- inside `S`, the complement consists of countably many `ν₁`-null points
    rw [← inter_union_sdiff (positiveSingletons μ)ᶜ S]
    refine measure_union_null ((measure_null_iff_singleton (hS.mono inter_subset_right)).2
      fun x hx ↦ ?_) (measure_mono_null (sdiff_subset_compl _ _) hν₁)
    simpa [hsing] using hx.1
  have h₂ : ν₂ (positiveSingletons μ) = 0 := (hS.mono hsub).measure_zero ν₂
  have hres (A : Set X) : μ.restrict A = ν₁.restrict A + ν₂.restrict A := by
    rw [h, restrict_add]
  constructor
  · rw [atomicPart, hres, restrict_eq_zero.2 h₂, add_zero,
      restrict_eq_self_of_ae_mem (mem_ae_iff.2 h₁)]
  · rw [diffusePart, hres, restrict_eq_zero.2 h₁, zero_add,
      restrict_eq_self_of_ae_mem (s := (positiveSingletons μ)ᶜ) (compl_mem_ae_iff.2 h₂)]

omit [MeasurableSingletonClass X] in
/-- A measure carried by a countable set is its own atomic part. -/
theorem atomicPart_eq_self_of_countable {μ : Measure X} {S : Set X} (hS : S.Countable)
    (hμ : μ Sᶜ = 0) : atomicPart μ = μ :=
  (eq_atomicPart_and_eq_diffusePart_of_eq_add hS hμ (add_zero μ).symm).1.symm

/-- A measure `ν` carried by a countable set `F` is at most `ρ` as soon as `ν {x} ≤ ρ {x}` for every
`x ∈ F`. -/
theorem le_of_forall_singleton {ν ρ : Measure X} {F : Set X} (hF : F.Countable)
    (hν : ν Fᶜ = 0) (h : ∀ x ∈ F, ν {x} ≤ ρ {x}) : ν ≤ ρ := by
  refine le_iff.2 fun s _ ↦ ?_
  have hc := hF.mono (inter_subset_right (s := s))
  have key (τ : Measure X) : τ (s ∩ F) = ∑' x : ↑(s ∩ F), τ {(x : X)} := by
    simpa using (tsum_measure_preimage_singleton (μ := τ) hc (f := id)
      fun x _ ↦ measurableSet_singleton x).symm
  calc ν s = ν (s ∩ F) := (measure_inter_conull hν).symm
    _ ≤ ρ (s ∩ F) := by
      rw [key, key]
      exact tsum_le_tsum fun x ↦ h x x.property.2
    _ ≤ ρ s := measure_mono inter_subset_left

omit [MeasurableSingletonClass X] in
/-- **Finite minorants with small atoms.** A σ-finite measure `ν` of infinite total mass dominates
finite measures of arbitrarily large total mass whose singletons all have mass at most `1`. -/
theorem exists_le_isFiniteMeasure_forall_measure_singleton_le_one_le_measure_univ (ν : Measure X)
    [SigmaFinite ν] (hν : ν univ = ∞) (N : NNReal) :
    ∃ ρ ≤ ν, IsFiniteMeasure ρ ∧ (∀ x, ρ {x} ≤ 1) ∧ (N : ℝ≥0∞) ≤ ρ univ := by
  -- Induct on `⌈N⌉₊`: split off a measurable set `s` of finite mass above `1`, normalize the
  -- restriction of `ν` to `s` to mass `1`, and add a minorant of the restriction to `sᶜ`.
  suffices h : ∀ n : ℕ, ∀ ν : Measure X, SigmaFinite ν → ν univ = ∞ →
      ∃ ρ ≤ ν, IsFiniteMeasure ρ ∧ (∀ x, ρ {x} ≤ 1) ∧ (n : ℝ≥0∞) ≤ ρ univ by
    obtain ⟨ρ, hρν, hρ, h1, hn⟩ := h ⌈N⌉₊ ν ‹_› hν
    exact ⟨ρ, hρν, hρ, h1, le_trans (by exact_mod_cast Nat.le_ceil N) hn⟩
  intro n
  induction n with
  | zero => exact fun ν _ _ ↦ ⟨0, Measure.zero_le ν, inferInstance, fun _ ↦ zero_le, by simp⟩
  | succ n ih =>
    intro ν _ hν
    obtain ⟨s, hs, -, h1s, hsfin⟩ :=
      ν.exists_subset_measure_lt_top MeasurableSet.univ (hν ▸ ENNReal.one_lt_top)
    have hsc : ν.restrict sᶜ univ = ∞ := by
      have h := measure_add_measure_compl (μ := ν) hs
      rw [hν] at h
      rw [restrict_apply_univ]
      exact (ENNReal.add_eq_top.1 h).resolve_left hsfin.ne
    obtain ⟨ρ, hρν, hρ, h1, hn⟩ := ih (ν.restrict sᶜ) inferInstance hsc
    have hs0 : ν s ≠ 0 := (zero_le.trans_lt h1s).ne'
    have hss : (ν s)⁻¹ * ν s = 1 := ENNReal.inv_mul_cancel hs0 hsfin.ne
    have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hsfin.ne
    refine ⟨(ν s)⁻¹ • ν.restrict s + ρ, ?_, ?_, fun x ↦ ?_, ?_⟩
    · calc (ν s)⁻¹ • ν.restrict s + ρ ≤ ν.restrict s + ν.restrict sᶜ := by
            refine add_le_add (le_iff'.2 fun t ↦ ?_) hρν
            rw [smul_apply, smul_eq_mul]
            exact mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 h1s.le)
        _ = ν := restrict_add_restrict_compl hs
    · have := (ν.restrict s).smul_finite (ENNReal.inv_ne_top.2 hs0)
      infer_instance
    · rw [add_apply, smul_apply, smul_eq_mul, restrict_apply' hs]
      by_cases hx : x ∈ s
      · have hρx : ρ {x} = 0 := nonpos_iff_eq_zero.1 <| (hρν {x}).trans_eq <| by
          rw [restrict_apply' hs.compl, singleton_inter_eq_empty.2 (notMem_compl_iff.2 hx),
            measure_empty]
        rw [hρx, add_zero, ← hss]
        exact mul_le_mul_right (measure_mono inter_subset_right) _
      · rw [singleton_inter_eq_empty.2 hx, measure_empty, mul_zero, zero_add]
        exact h1 x
    · rw [add_apply, smul_apply, smul_eq_mul, restrict_apply_univ, hss, Nat.cast_succ, add_comm]
      gcongr

omit [MeasurableSingletonClass X] in
/-- A measure carried by a countable set and absolutely continuous with respect to `ρ` is
absolutely continuous with respect to the atomic part of `ρ`. -/
theorem AbsolutelyContinuous.atomicPart {μ ρ : Measure X} (h : μ ≪ ρ) {S : Set X}
    (hS : S.Countable) (hμ : μ Sᶜ = 0) : μ ≪ ρ.atomicPart := by
  refine .mk fun A _ hA ↦ ?_
  -- Inside `S`, every point of `A` is `μ`-null, since `ρ.atomicPart` keeps singleton masses.
  have hAS : μ (A ∩ S) = 0 := (measure_null_iff_singleton (hS.mono inter_subset_right)).2
    fun x hx ↦ h <| atomicPart_apply_singleton ρ x ▸ measure_mono_null (by simpa using hx.1) hA
  exact measure_mono_null (fun x hx ↦ (em (x ∈ S)).imp (⟨hx, ·⟩) id) (measure_union_null hAS hμ)

omit [MeasurableSingletonClass X] in
/-- The diffuse part of a σ-finite measure on a countably separated space has no atoms. -/
theorem not_isAtom_diffusePart [MeasurableSpace.CountablySeparated X] (μ : Measure X)
    [SigmaFinite μ] (s : Set X) : ¬ (diffusePart μ).IsAtom s :=
  have := MeasurableSpace.measurableSingletonClass_of_countablySeparated (α := X)
  not_isAtom_of_nullSingletonClass s

end MeasureTheory.Measure

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- An s-finite measure has a countable family of atoms off whose union it has no atoms. The atoms
are not yet disjoint; see `exists_countable_isAtom_noAtoms_restrict_compl`. -/
private theorem exists_countable_isAtom_noAtoms_restrict_compl_aux (μ : Measure X) [SFinite μ] :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ (∀ A ∈ 𝒜, μ.IsAtom A) ∧
      NoAtoms (μ.restrict (⋃₀ 𝒜)ᶜ) := by
  -- Measure countable unions of atoms by the equivalent finite measure `ν` and take a family of
  -- maximal `ν`-mass, as the union of a maximizing sequence of families.
  set ν := μ.toFinite
  set F := {𝒜 : Set (Set X) | 𝒜.Countable ∧ ∀ A ∈ 𝒜, μ.IsAtom A}
  set V := (fun 𝒜 ↦ ν.real (⋃₀ 𝒜)) '' F
  have hF : ∀ 𝒜 ∈ F, MeasurableSet (⋃₀ 𝒜) := fun 𝒜 h𝒜 ↦
    MeasurableSet.sUnion h𝒜.1 fun A hA ↦ (h𝒜.2 A hA).measurableSet
  have hVne : V.Nonempty := ⟨_, ∅, ⟨countable_empty, by simp⟩, rfl⟩
  have hVbdd : BddAbove V := ⟨ν.real univ, by
    rintro _ ⟨𝒜, -, rfl⟩
    exact measureReal_mono (subset_univ _)⟩
  obtain ⟨u, -, hu, huV⟩ := exists_seq_tendsto_sSup hVne hVbdd
  choose 𝒜 h𝒜F h𝒜u using huV
  have hmemF : (⋃ n, 𝒜 n) ∈ F := ⟨countable_iUnion fun n ↦ (h𝒜F n).1, fun A hA ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hA
    exact (h𝒜F n).2 A hn⟩
  refine ⟨⋃ n, 𝒜 n, hmemF.1, hmemF.2, ?_⟩
  set U := ⋃₀ ⋃ n, 𝒜 n with hUdef
  have hU : MeasurableSet U := hF _ hmemF
  have hmax : ∀ 𝒜' ∈ F, ν.real (⋃₀ 𝒜') ≤ ν.real U := by
    intro 𝒜' h𝒜'
    refine (le_csSup hVbdd ⟨𝒜', h𝒜', rfl⟩).trans (le_of_tendsto' hu fun n ↦ ?_)
    rw [← h𝒜u n]
    exact measureReal_mono (sUnion_mono (subset_iUnion 𝒜 n))
  -- An atom `s` of the remaining part gives an atom `s ∩ Uᶜ` of `μ` that would increase the mass.
  refine ⟨fun s hs ↦ ?_⟩
  have hB : μ.IsAtom (s ∩ Uᶜ) := hs.inter_of_restrict hU.compl
  have hins : insert (s ∩ Uᶜ) (⋃ n, 𝒜 n) ∈ F :=
    ⟨hmemF.1.insert _, fun A hA ↦ hA.elim (fun h ↦ h ▸ hB) (hmemF.2 A)⟩
  have hνB : ν.real (s ∩ Uᶜ) ≠ 0 := by
    rw [measureReal_ne_zero_iff]
    exact fun h ↦ hB.measure_ne_zero (absolutelyContinuous_toFinite μ h)
  have := hmax _ hins
  rw [sUnion_insert, ← hUdef,
    measureReal_union (s₂ := U) (disjoint_compl_left.mono_left inter_subset_right) hU] at this
  exact hνB (le_antisymm (by linarith) measureReal_nonneg)

/-- **Atomic decomposition.** An s-finite measure has a countable family of pairwise disjoint atoms
off whose union it has no atoms. -/
theorem exists_countable_isAtom_noAtoms_restrict_compl (μ : Measure X) [SFinite μ] :
    ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ 𝒜.PairwiseDisjoint id ∧ (∀ A ∈ 𝒜, μ.IsAtom A) ∧
      NoAtoms (μ.restrict (⋃₀ 𝒜)ᶜ) := by
  obtain ⟨ℬ, hℬc, hℬa, hℬ⟩ := exists_countable_isAtom_noAtoms_restrict_compl_aux μ
  rcases ℬ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, countable_empty, pairwiseDisjoint_empty, by simp, hℬ⟩
  obtain ⟨B, rfl⟩ := hℬc.exists_eq_range hne
  have hBa (n : ℕ) : μ.IsAtom (B n) := hℬa _ (mem_range_self n)
  -- Make the atoms disjoint: each piece is null or an atom, and the null pieces are discarded.
  set D := disjointed B
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ (hBa k).measurableSet) n
  have hae : ⋃₀ (D '' {n | μ (D n) ≠ 0}) =ᵐ[μ] ⋃₀ range B := by
    rw [sUnion_range, ← iUnion_disjointed, sUnion_image]
    -- Piecewise, only the null pieces are dropped.
    refine Filter.EventuallyEqSet.countable_iUnion fun n ↦ ?_
    by_cases hn : μ (D n) = 0
    · simpa [hn] using (ae_eq_empty.2 hn).symm
    · simp [hn, D]
  refine ⟨D '' {n | μ (D n) ≠ 0}, (to_countable _).image D, ?_, ?_, ?_⟩
  · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hij
    exact disjoint_disjointed B fun h ↦ hij (h ▸ rfl)
  · rintro _ ⟨n, hn, rfl⟩
    exact (hBa n).of_subset (disjointed_subset B n) (hDm n) hn
  · rwa [restrict_congr_set hae.compl]

end MeasureTheory.Measure

namespace MeasureTheory.Measure

/-! ### Local configurations -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Δ : Set X} {a : X}

open Classical in
/-- The finite configuration of the atoms of a measure `μ` in a set `Δ`: the points of `Δ` of
positive mass, with their masses forgotten. It is `∅` when there are infinitely many. -/
def localConfig (μ : Measure X) (Δ : Set X) : Finset X :=
  if h : (Δ ∩ μ.positiveSingletons).Finite then h.toFinset else ∅

/-- With finitely many atoms in `Δ`, `localConfig μ Δ` consists of the points of `Δ` of positive
mass. -/
theorem mem_localConfig (h : (Δ ∩ μ.positiveSingletons).Finite) :
    a ∈ μ.localConfig Δ ↔ a ∈ Δ ∧ μ {a} ≠ 0 := by
  simp [localConfig, h]

/-- With finitely many atoms in `Δ`, `localConfig μ Δ` is the set of atoms in `Δ`. -/
theorem coe_localConfig (h : (Δ ∩ μ.positiveSingletons).Finite) :
    (μ.localConfig Δ : Set X) = Δ ∩ μ.positiveSingletons := by
  ext a
  simp [mem_localConfig h]

/-- With infinitely many atoms in `Δ`, `localConfig μ Δ` is empty. -/
theorem localConfig_eq_empty_of_infinite (h : (Δ ∩ μ.positiveSingletons).Infinite) :
    μ.localConfig Δ = ∅ := by
  simp only [Set.Infinite] at h
  simp [localConfig, h]

/-- The local configuration in `Δ` depends only on which points of `Δ` have positive mass. -/
theorem localConfig_congr {ν : Measure X} (h : ∀ a ∈ Δ, μ {a} = 0 ↔ ν {a} = 0) :
    μ.localConfig Δ = ν.localConfig Δ := by
  have hΔ : Δ ∩ μ.positiveSingletons = Δ ∩ ν.positiveSingletons := by
    ext a
    simp only [mem_inter_iff, mem_positiveSingletons_iff]
    exact and_congr_right fun ha ↦ not_congr (h a ha)
  rw [localConfig, localConfig, hΔ]

/-- A measure whose singletons are null, such as Lebesgue measure, has empty local configuration
in every set, whatever its mass there. -/
@[simp]
theorem localConfig_eq_empty_of_nullSingletonClass [NullSingletonClass μ] (Δ : Set X) :
    μ.localConfig Δ = ∅ := by
  have h : Δ ∩ μ.positiveSingletons = ∅ := by
    ext a
    simp only [mem_inter_iff, mem_positiveSingletons_iff, mem_empty_iff_false, iff_false,
      not_and, not_not]
    exact fun _ ↦ measure_singleton a
  simp [localConfig, h]

/-- Rescaling a measure by a nonzero factor does not change its local configurations: they
forget the masses of the atoms. -/
@[simp]
theorem localConfig_smul {c : ℝ≥0∞} (hc : c ≠ 0) (μ : Measure X) (Δ : Set X) :
    (c • μ).localConfig Δ = μ.localConfig Δ := by
  have h : (c • μ).positiveSingletons = μ.positiveSingletons := by
    ext a
    simp [hc]
  rw [localConfig, localConfig, h]

/-- The local configuration in `Δ` of the image of `μ` under a measurable embedding `f` is the
image of the local configuration of `μ` in `f ⁻¹' Δ`. -/
theorem localConfig_map {Y : Type*} [MeasurableSpace Y] {f : X → Y} (hf : MeasurableEmbedding f)
    (μ : Measure X) (Δ : Set Y) :
    (μ.map f).localConfig Δ = (μ.localConfig (f ⁻¹' Δ)).map ⟨f, hf.injective⟩ := by
  have himg : Δ ∩ (μ.map f).positiveSingletons = f '' ((f ⁻¹' Δ) ∩ μ.positiveSingletons) := by
    ext b
    simp only [mem_inter_iff, mem_positiveSingletons_iff, hf.map_apply, mem_image, mem_preimage]
    constructor
    · rintro ⟨hb, hμ⟩
      obtain ⟨a, rfl⟩ : b ∈ range f := by
        by_contra h
        exact hμ (by rw [preimage_singleton_eq_empty.2 h, measure_empty])
      rw [hf.injective.preimage_singleton] at hμ
      exact ⟨a, ⟨hb, hμ⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hμ⟩, rfl⟩
      exact ⟨ha, by rwa [hf.injective.preimage_singleton]⟩
  by_cases hfin : ((f ⁻¹' Δ) ∩ μ.positiveSingletons).Finite
  · refine Finset.coe_injective ?_
    rw [coe_localConfig (himg ▸ hfin.image f), Finset.coe_map, coe_localConfig hfin, himg,
      Function.Embedding.coeFn_mk]
  · rw [localConfig_eq_empty_of_infinite hfin, Finset.map_empty,
      localConfig_eq_empty_of_infinite (himg ▸ Set.Infinite.image hf.injective.injOn hfin)]

/-- For measurable singletons, the local configuration of a Dirac mass is its point, if it lies
in the window. -/
@[simp]
theorem localConfig_dirac [MeasurableSingletonClass X] (a : X) (Δ : Set X)
    [Decidable (a ∈ Δ)] : (dirac a).localConfig Δ = if a ∈ Δ then {a} else ∅ := by
  have hd (b : X) : dirac a {b} ≠ 0 ↔ b = a := by
    rw [ne_eq, dirac_eq_zero_iff_notMem (measurableSet_singleton b), not_not, mem_singleton_iff,
      eq_comm]
  have hfin : (Δ ∩ (dirac a).positiveSingletons).Finite :=
    (Set.finite_singleton a).subset fun b hb ↦
      (hd b).1 ((mem_positiveSingletons_iff _ _).1 hb.2)
  ext b
  rw [mem_localConfig hfin, hd]
  split_ifs with ha
  · simp only [Finset.mem_singleton, and_iff_right_iff_imp]
    rintro rfl
    exact ha
  · simp only [Finset.notMem_empty, iff_false, not_and]
    rintro hb rfl
    exact ha hb

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
/-- A measurable map sends the atomic part to the sum of the images of its point masses. -/
theorem map_atomicPart_eq_sum_dirac {T : X → Y} (hT : Measurable T) :
    (atomicPart μ).map T = Measure.sum fun x : positiveSingletons μ ↦
      μ {(x : X)} • Measure.dirac (T x) := by
  rw [atomicPart_eq_sum_dirac, Measure.map_sum hT.aemeasurable]
  simp only [Measure.map_smul _ hT.aemeasurable, Measure.map_dirac' hT]

/-- The diffuse part vanishes on the positive-mass singleton points. -/
@[simp]
theorem diffusePart_apply_positiveSingletons : diffusePart μ (positiveSingletons μ) = 0 := by
  rw [diffusePart_apply μ _ (measurableSet_positiveSingletons μ)]
  simp

end TauCeti

end
