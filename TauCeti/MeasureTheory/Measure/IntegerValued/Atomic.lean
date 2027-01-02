/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import Mathlib.Topology.DiscreteSubset
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Atomic decomposition of integer-valued measures

A σ-finite integer-valued measure on a standard Borel space is a countable sum of
Dirac occurrences. The indexing counts occurrences, not distinct locations: a point of
mass three contributes three Dirac measures. This is the measure-theoretic reconstruction
underlying enumeration and independent marking of point configurations.

The argument first identifies the support of an outer regular integer-valued measure
with its positive-mass singletons. Finite restrictions then show that a σ-finite
integer-valued measure has no diffuse remainder. We use the existing atomic/diffuse
measure decomposition and expand each finite natural singleton mass into occurrences.
No topology or local finiteness is required in the standard Borel reconstruction theorem.
On a nonempty space the occurrences can be numbered by an initial segment `{n | n < κ}` of `ℕ`,
for some `κ : ℕ∞` (`MeasureTheory.Measure.IsIntegerValued.exists_eq_sum_ite_dirac`).
They can also be indexed by the naturals below the total mass
(`MeasureTheory.Measure.IsIntegerValued.exists_eq_sum_dirac_lt_floor`), so that a finite one is
the sum `∑ᵢ δ_{xᵢ}` over a finite tuple `x : Fin k → X`
(`MeasureTheory.Measure.IsIntegerValued.exists_eq_sum_fin_dirac`).
An integer-valued measure has finitely many atoms in a set of finite mass
(`MeasureTheory.Measure.IsIntegerValued.finite_inter_positiveSingletons`). On a standard Borel
space a σ-finite one has finite mass in every set with finitely many atoms
(`MeasureTheory.Measure.IsIntegerValued.finite_inter_positiveSingletons_iff`), and it vanishes
on a set exactly when the set contains none of its atoms
(`MeasureTheory.Measure.IsIntegerValued.measure_eq_zero_iff_disjoint_positiveSingletons`), so
that almost every point is an atom
(`MeasureTheory.Measure.IsIntegerValued.ae_apply_singleton_ne_zero`).
A locally finite integer-valued measure on a T1 space therefore has a closed and discrete set of
atoms (`MeasureTheory.Measure.IsIntegerValued.isClosed_positiveSingletons`,
`MeasureTheory.Measure.IsIntegerValued.isDiscrete_positiveSingletons`): every point has a
neighbourhood of finite mass, which holds finitely many atoms.
Integrating an almost everywhere natural-number-valued function against an integer-valued measure
gives a natural number if the function has support of finite mass
(`MeasureTheory.Measure.IsIntegerValued.exists_lintegral_eq_natCast`).
Removing one occurrence at almost every point `x` lowers the mass of a measurable set `B` by
`1_B(x)`, even without σ-finiteness
(`MeasureTheory.Measure.IsIntegerValued.ae_sub_dirac_apply`).

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Chapter 6 (point measures and their atomic representations).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory.Measure

universe u

variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

/-- For an outer regular integer-valued measure, the support consists exactly of
its positive-mass singleton points. Unlike the support of a general atomic measure,
it contains no additional accumulation points with zero mass. -/
theorem IsIntegerValued.support_eq_positiveSingletons [TopologicalSpace X]
    [μ.OuterRegular] (hμ : μ.IsIntegerValued) :
    μ.support = μ.positiveSingletons := by
  ext x
  constructor
  · intro hx
    by_contra hx0
    have hz : μ {x} = 0 := not_ne_iff.1 (by simpa only [mem_positiveSingletons_iff] using hx0)
    obtain ⟨U, hxU, hU, hmass⟩ :=
      ({x} : Set X).exists_isOpen_lt_of_lt (μ := μ) 1 (by simp [hz])
    have hpos := (mem_support_iff_forall x).1 hx U (hU.mem_nhds (hxU (mem_singleton x)))
    exact hmass.not_ge (hμ.one_le_apply hpos.ne')
  · intro hx
    refine (mem_support_iff_forall x).2 fun U hU ↦ ?_
    exact (pos_iff_ne_zero.2 ((mem_positiveSingletons_iff μ x).1 hx)).trans_le
      (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU)))

/-- A σ-finite integer-valued measure on a standard Borel space cannot have a nonzero
diffuse component: if all singletons have zero mass, the measure is zero. -/
theorem IsIntegerValued.eq_zero_of_nullSingletonClass [StandardBorelSpace X]
    [SigmaFinite μ] [NullSingletonClass μ] (hμ : μ.IsIntegerValued) : μ = 0 := by
  let := upgradeStandardBorel X
  have hz (n : ℕ) : μ.restrict (spanningSets μ n) = 0 := by
    have : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
      ⟨by simpa using measure_spanningSets_lt_top μ n⟩
    rw [← support_eq_empty_iff, hμ.restrict.support_eq_positiveSingletons]
    ext x
    simp only [mem_positiveSingletons_iff, measure_singleton, ne_self_iff_false,
      mem_empty_iff_false]
  apply measure_univ_eq_zero.1
  rw [← iSup_restrict_spanningSets (μ := μ) univ]
  simp [hz]

/-- The diffuse remainder of a σ-finite integer-valued measure on a standard Borel
space vanishes.

The hypothesis `hμ` precedes the instance arguments so that `simp` checks it before searching for a
`StandardBorelSpace X` instance. -/
@[simp]
theorem IsIntegerValued.diffusePart_eq_zero (hμ : μ.IsIntegerValued) [StandardBorelSpace X]
    [SigmaFinite μ] : μ.diffusePart = 0 := by
  have : SigmaFinite μ.diffusePart := sigmaFinite_of_le μ μ.diffusePart_le
  have hint : μ.diffusePart.IsIntegerValued := by
    rw [diffusePart_def]
    exact hμ.restrict
  exact hint.eq_zero_of_nullSingletonClass

/-- A σ-finite integer-valued measure on a standard Borel space equals its atomic part.

The hypothesis `hμ` precedes the instance arguments so that `simp` checks it before searching for a
`StandardBorelSpace X` instance. -/
@[simp]
theorem IsIntegerValued.atomicPart_eq_self (hμ : μ.IsIntegerValued) [StandardBorelSpace X]
    [SigmaFinite μ] : μ.atomicPart = μ := by
  simpa [hμ.diffusePart_eq_zero] using μ.atomicPart_add_diffusePart

/-- Reconstruct a σ-finite integer-valued measure from its singleton masses.
The index set of positive-mass points is countable. -/
theorem IsIntegerValued.eq_sum_smul_dirac [StandardBorelSpace X] [SigmaFinite μ]
    (hμ : μ.IsIntegerValued) :
    μ = Measure.sum fun x : μ.positiveSingletons ↦ μ {(x : X)} • dirac (x : X) := by
  rw [← μ.atomicPart_eq_sum_dirac, hμ.atomicPart_eq_self]

/-- Reconstruct an integer-valued measure by individual occurrences. Each positive-mass
point is repeated a number of times equal to its singleton mass; σ-finiteness makes
that mass a finite natural number. -/
theorem IsIntegerValued.eq_sum_dirac [StandardBorelSpace X] [SigmaFinite μ]
    (hμ : μ.IsIntegerValued) :
    μ = Measure.sum fun p : (Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊) ↦
      dirac (p.1 : X) := by
  calc
    μ = Measure.sum (fun x : μ.positiveSingletons ↦ μ {(x : X)} • dirac (x : X)) :=
      hμ.eq_sum_smul_dirac
    _ = _ := by
      ext A hA
      rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA, tsum_sigma']
      apply tsum_congr
      intro x
      obtain ⟨n, hn⟩ := hμ.exists_eq_natCast (measurableSet_singleton (x : X))
        measure_singleton_lt_top
      simp [hn, smul_apply, smul_eq_mul]

/-- Number the individual occurrences of a σ-finite integer-valued measure injectively by
natural numbers: the measure is the sum over `ℕ` of the Dirac occurrences, extended by zero at
indices that number no occurrence. -/
private theorem IsIntegerValued.eq_sum_extend_dirac [StandardBorelSpace X] [SigmaFinite μ]
    (hμ : μ.IsIntegerValued)
    {j : (Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊) → ℕ}
    (hj : Function.Injective j) :
    μ = Measure.sum (Function.extend j (fun p ↦ dirac (p.1 : X)) 0) :=
  hμ.eq_sum_dirac.trans (Measure.sum_extend_zero hj _).symm

/-- Reconstruct a σ-finite integer-valued measure by Dirac occurrences indexed by the
naturals strictly below its total mass. Zero mass gives an empty index type, and infinite
mass gives an occurrence for every natural number. -/
theorem IsIntegerValued.exists_eq_sum_dirac_lt_floor [StandardBorelSpace X] [SigmaFinite μ]
    (hμ : μ.IsIntegerValued) :
    ∃ x : {n : ℕ // (n : ℕ∞) < ENat.floor (μ univ)} → X,
      μ = Measure.sum fun i ↦ dirac (x i) := by
  have := μ.countable_positiveSingletons.to_subtype
  let ι := Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊
  let f : ι → X := fun p ↦ (p.1 : X)
  have hsum : μ = Measure.sum (fun i ↦ dirac (f i)) := hμ.eq_sum_dirac
  have hmass : μ univ = ENat.card ι := calc
    μ univ = ∑' _ : ι, (1 : ℝ≥0∞) := by
      conv_lhs => rw [hsum]
      simp [Measure.sum_apply _ MeasurableSet.univ]
    _ = ENat.card ι := ENNReal.tsum_one
  have hcard : ENat.floor (μ univ) = ENat.card ι := by
    rw [hmass, ENat.floor_natCast]
  obtain ⟨e⟩ := TauCeti.nonempty_equiv_of_enatCard_eq
    ((ENat.card_subtype_natCast_lt _).trans hcard)
  exact ⟨f ∘ e, hsum.trans (Measure.sum_comp_equiv e _).symm⟩

/-- A finite integer-valued measure on a standard Borel space is the sum of the Dirac measures at
the entries of a finite tuple, one entry for each unit of mass. -/
theorem IsIntegerValued.exists_eq_sum_fin_dirac [StandardBorelSpace X] [IsFiniteMeasure μ]
    (hμ : μ.IsIntegerValued) : ∃ (k : ℕ) (x : Fin k → X), μ = ∑ i, dirac (x i) := by
  obtain ⟨x, hx⟩ := hμ.exists_eq_sum_dirac_lt_floor
  obtain ⟨k, hk⟩ := hμ.exists_eq_natCast MeasurableSet.univ (measure_lt_top μ univ)
  let e : Fin k ≃ {n : ℕ // (n : ℕ∞) < ENat.floor (μ univ)} :=
    Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun n ↦ by
      rw [hk, ← ENat.toENNReal_coe, ENat.floor_natCast, Nat.cast_lt])
  refine ⟨k, x ∘ e, ?_⟩
  rw [← sum_fintype]
  exact hx.trans (Measure.sum_comp_equiv e _).symm

/-- The integral of an almost everywhere natural-number-valued function against an integer-valued
measure is a natural number if its support has finite mass. No measurability is required of the
function or its support. -/
theorem IsIntegerValued.exists_lintegral_eq_natCast (hμ : μ.IsIntegerValued)
    {g : X → ℝ≥0∞} (hg : ∀ᵐ x ∂μ, ∃ n : ℕ, g x = n) (hfin : μ {x | g x ≠ 0} ≠ ∞) :
    ∃ n : ℕ, ∫⁻ x, g x ∂μ = n := by
  let ν := μ.restrict (Function.support g)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hfin
  have hν : ν.IsIntegerValued := hμ.restrict
  rw [← setLIntegral_eq_of_support_subset (Set.Subset.refl (Function.support g))]
  -- `g` has the integral of a measurable function `k ≤ g` with values in `ℕ`.
  obtain ⟨g', hg', hle, heq⟩ := exists_measurable_le_lintegral_eq ν g
  let k : X → ℕ := fun x ↦ ⌈(g' x).toNNReal⌉₊
  have hk : Measurable k := hg'.ennreal_toNNReal.nat_ceil
  have hgk : ∫⁻ x, g x ∂ν = ∫⁻ x, (k x : ℝ≥0∞) ∂ν := by
    refine le_antisymm (heq.trans_le ?_) ?_ <;> refine lintegral_mono_ae ?_ <;>
      filter_upwards [ae_restrict_of_ae hg] with x ⟨n, hn⟩
    all_goals have hx : g' x ≤ n := (hle x).trans_eq hn
    · rw [← ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hx)]
      exact_mod_cast Nat.le_ceil _
    · rw [hn]
      exact_mod_cast Nat.ceil_le.2 ((ENNReal.toNNReal_mono (ENNReal.natCast_ne_top n) hx).trans_eq
        (ENNReal.toNNReal_natCast n))
  -- The image of `ν` under `k` is a finite sum of Dirac measures on `ℕ`.
  obtain ⟨m, x, hx⟩ := (hν.map (f := k)).exists_eq_sum_fin_dirac
  refine ⟨∑ i, x i, ?_⟩
  rw [hgk, ← lintegral_map (f := fun n : ℕ ↦ (n : ℝ≥0∞)) (by fun_prop) hk, hx,
    lintegral_finsetSum_measure]
  simp

/-- A σ-finite integer-valued measure on a standard Borel space is a sum of a sequence
of Dirac occurrences. Missing indices contribute zero and repeated locations retain
multiplicities. This is an existence result, not a measurable choice of the sequence. -/
theorem IsIntegerValued.exists_eq_sum_dirac [StandardBorelSpace X] [SigmaFinite μ]
    (hμ : μ.IsIntegerValued) :
    ∃ x : ℕ → Option X, μ = Measure.sum fun n ↦ (x n).elim 0 dirac := by
  classical
  have := μ.countable_positiveSingletons.to_subtype
  let ι := Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊
  let f : ι → X := fun p ↦ (p.1 : X)
  let := Encodable.ofCountable ι
  refine ⟨fun n ↦ (Encodable.decode₂ ι n).map f,
    (hμ.eq_sum_extend_dirac Encodable.encode_injective).trans ?_⟩
  congr 1
  funext n
  by_cases hn : n ∈ range (Encodable.encode : ι → ℕ)
  · obtain ⟨i, rfl⟩ := hn
    simp [Encodable.encode_injective.extend_apply, f]
  · have hnone : Encodable.decode₂ ι n = none := by
      simpa using not_congr Encodable.decode₂_ne_none_iff |>.mpr hn
    simp [Function.extend_apply' _ _ _ hn, hnone]

/-- A σ-finite integer-valued measure on a nonempty standard Borel space is the sum of the
Dirac measures at the first `κ` terms of a sequence, for some `κ : ℕ∞`; terms with index at least
`κ` are ignored. Repeated locations retain multiplicities. This is an existence result, not a
measurable choice of the sequence. -/
theorem IsIntegerValued.exists_eq_sum_ite_dirac [StandardBorelSpace X] [SigmaFinite μ]
    [Nonempty X] (hμ : μ.IsIntegerValued) :
    ∃ (κ : ℕ∞) (x : ℕ → X),
      μ = Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ then dirac (x n) else 0 := by
  classical
  have := μ.countable_positiveSingletons.to_subtype
  let ι := Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊
  let f : ι → X := fun p ↦ (p.1 : X)
  -- Number the occurrences by an initial segment `{n | n < κ}` of `ℕ`.
  obtain ⟨κ, j, hj, hrange⟩ : ∃ (κ : ℕ∞) (j : ι → ℕ), Function.Injective j ∧
      ∀ n : ℕ, n ∈ range j ↔ (n : ℕ∞) < κ := by
    rcases finite_or_infinite ι with hι | hι
    · obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
      refine ⟨k, fun i ↦ e i, Fin.val_injective.comp e.injective, fun n ↦ ?_⟩
      rw [Nat.cast_lt]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).isLt, fun hn ↦ ⟨e.symm ⟨n, hn⟩, by simp⟩⟩
    · let := Encodable.ofCountable ι
      let := Denumerable.ofEncodableOfInfinite ι
      exact ⟨⊤, Denumerable.eqv ι, (Denumerable.eqv ι).injective, fun n ↦
        ⟨fun _ ↦ ENat.natCast_lt_top n, fun _ ↦ (Denumerable.eqv ι).surjective n⟩⟩
  refine ⟨κ, Function.extend j f fun _ ↦ Classical.arbitrary X,
    (hμ.eq_sum_extend_dirac hj).trans ?_⟩
  congr 1
  funext n
  by_cases hn : n ∈ range j
  · obtain ⟨i, rfl⟩ := hn
    simp [hj.extend_apply, (hrange _).1 ⟨i, rfl⟩, f]
  · simp [Function.extend_apply' _ _ _ hn, (not_congr (hrange n)).1 hn]

/-- On standard Borel spaces, a σ-finite measure is integer-valued exactly when it is
a countable sum of Dirac occurrences, with optional missing indices. -/
theorem isIntegerValued_iff_exists_eq_sum_dirac [StandardBorelSpace X] [SigmaFinite μ] :
    μ.IsIntegerValued ↔ ∃ x : ℕ → Option X, μ = Measure.sum fun n ↦ (x n).elim 0 dirac := by
  refine ⟨IsIntegerValued.exists_eq_sum_dirac, ?_⟩
  rintro ⟨x, rfl⟩
  apply IsIntegerValued.sum
  intro n
  cases x n <;> simp

/-- For measurable singletons, an integer-valued measure has finitely many atoms in a set of
finite mass. -/
theorem IsIntegerValued.finite_inter_positiveSingletons [MeasurableSingletonClass X]
    (hμ : μ.IsIntegerValued) {Δ : Set X} (hΔ : μ Δ ≠ ∞) : (Δ ∩ μ.positiveSingletons).Finite := by
  refine Set.not_infinite.1 fun h ↦ hΔ (top_unique ?_)
  -- Each atom carries mass at least one.
  calc ∞ = μ (Δ ∩ μ.positiveSingletons) :=
        (h.meas_eq_top ⟨1, one_ne_zero, fun a ha ↦
          hμ.one_le_apply ((mem_positiveSingletons_iff _ _).1 ha.2)⟩).symm
    _ ≤ μ Δ := measure_mono inter_subset_left

/-- On a standard Borel space, a σ-finite integer-valued measure has finitely many atoms in a set
exactly when it has finite mass there. -/
theorem IsIntegerValued.finite_inter_positiveSingletons_iff [StandardBorelSpace X] [SigmaFinite μ]
    (hμ : μ.IsIntegerValued) {Δ : Set X} :
    (Δ ∩ μ.positiveSingletons).Finite ↔ μ Δ ≠ ∞ := by
  refine ⟨fun h ↦ ?_, hμ.finite_inter_positiveSingletons⟩
  -- The mass of `μ` is carried by its atoms, which are finitely many in `Δ`.
  have hdiff : μ (Δ ∩ μ.positiveSingletonsᶜ) = 0 := by
    refine measure_mono_null (inter_subset_inter_left _ (subset_univ Δ)) ?_
    rw [← diffusePart_apply _ _ MeasurableSet.univ, hμ.diffusePart_eq_zero]
    simp
  rw [← measure_inter_add_sdiff₀ Δ (measurableSet_positiveSingletons μ).nullMeasurableSet,
    Set.sdiff_eq, hdiff, add_zero]
  exact h.measure_lt_top_of_sigmaFinite.ne

/-- For measurable singletons, the local configuration of an integer-valued measure in a set of
finite mass consists of the points of the set of positive mass. -/
theorem IsIntegerValued.mem_localConfig [MeasurableSingletonClass X] (hμ : μ.IsIntegerValued)
    {Δ : Set X} (hΔ : μ Δ ≠ ∞) {a : X} : a ∈ μ.localConfig Δ ↔ a ∈ Δ ∧ μ {a} ≠ 0 :=
  Measure.mem_localConfig (hμ.finite_inter_positiveSingletons hΔ)

/-- On a standard Borel space, a σ-finite integer-valued measure vanishes on a set exactly when
the set contains none of its atoms. -/
theorem IsIntegerValued.measure_eq_zero_iff_disjoint_positiveSingletons [StandardBorelSpace X]
    [SigmaFinite μ] (hμ : μ.IsIntegerValued) {s : Set X} :
    μ s = 0 ↔ Disjoint s μ.positiveSingletons := by
  refine ⟨fun h ↦ disjoint_left.2 fun x hxs hx ↦ (μ.mem_positiveSingletons_iff x).1 hx
    (measure_mono_null (singleton_subset_iff.2 hxs) h), fun h ↦ ?_⟩
  rw [← hμ.atomicPart_eq_self, atomicPart_def,
    restrict_apply' (measurableSet_positiveSingletons μ), h.inter_eq, measure_empty]

/-- On a standard Borel space, almost every point of a σ-finite integer-valued measure is one of
its atoms. -/
theorem IsIntegerValued.ae_apply_singleton_ne_zero [StandardBorelSpace X] [SigmaFinite μ]
    (hμ : μ.IsIntegerValued) : ∀ᵐ x ∂μ, μ {x} ≠ 0 :=
  ae_iff.2 <| hμ.measure_eq_zero_iff_disjoint_positiveSingletons.2 <|
    disjoint_left.2 fun x hx hx' ↦ hx ((mem_positiveSingletons_iff μ x).1 hx')

/-- On a standard Borel space, removing one occurrence at almost every point `x` of an
integer-valued measure lowers the mass of a measurable set containing `x` by one:
`(μ - δ_x)(B) = μ(B) - 1_B(x)`. No σ-finiteness is needed. A set of infinite mass keeps infinite
mass, and in a set of finite mass almost every point is an atom. -/
theorem IsIntegerValued.ae_sub_dirac_apply [StandardBorelSpace X] (hμ : μ.IsIntegerValued)
    {B : Set X} (hB : MeasurableSet B) :
    ∀ᵐ x ∂μ, (μ - dirac x) B = μ B - B.indicator 1 x := by
  have key (x : X) (hx : μ {x} ≠ 0) : (μ - dirac x) B = μ B - B.indicator 1 x := by
    rw [sub_apply hB ((dirac_le_iff_one_le_apply_singleton μ x).2 (hμ.one_le_apply hx)),
      dirac_apply' _ hB]
  by_cases hBt : μ B = ∞
  · refine ae_of_all _ fun x ↦ ?_
    by_cases hx : μ {x} = 0
    · rw [sub_dirac_eq_self_of_apply_singleton_eq_zero μ hx, hBt, ENNReal.top_sub]
      exact (indicator_le (fun _ _ ↦ le_rfl) x).trans_lt (by simp) |>.ne
    · exact key x hx
  · have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa [lt_top_iff_ne_top] using hBt⟩
    have h := (hμ.restrict (A := B)).ae_apply_singleton_ne_zero
    rw [ae_restrict_iff' hB] at h
    filter_upwards [h] with x hx
    by_cases hxB : x ∈ B
    · exact key x fun h0 ↦
        hx hxB (nonpos_iff_eq_zero.1 ((restrict_le_self (s := B) {x}).trans_eq h0))
    · rw [sub_dirac_apply_of_notMem μ hB hxB, indicator_of_notMem hxB, tsub_zero]

/-! ### Atoms of locally finite integer-valued measures -/

section LocallyFinite

variable [TopologicalSpace X] [T1Space X] [MeasurableSingletonClass X] [IsLocallyFiniteMeasure μ]

/-- The atoms of a locally finite integer-valued measure on a T1 space form a codiscrete
complement: every point has a neighbourhood containing only finitely many atoms. -/
theorem IsIntegerValued.compl_positiveSingletons_mem_codiscrete (hμ : μ.IsIntegerValued) :
    μ.positiveSingletonsᶜ ∈ Filter.codiscrete X := by
  rw [Filter.codiscrete, codiscreteWithin_iff_locallyFiniteComplementWithin]
  intro z _
  obtain ⟨τ, hτ, hfin⟩ := μ.finiteAt_nhds z
  exact ⟨τ, hτ, by simpa using hμ.finite_inter_positiveSingletons hfin.ne⟩

/-- The atoms of a locally finite integer-valued measure on a T1 space form a closed set. -/
theorem IsIntegerValued.isClosed_positiveSingletons (hμ : μ.IsIntegerValued) :
    IsClosed μ.positiveSingletons :=
  (compl_mem_codiscrete_iff.1 hμ.compl_positiveSingletons_mem_codiscrete).1

/-- The atoms of a locally finite integer-valued measure on a T1 space form a discrete set. -/
theorem IsIntegerValued.isDiscrete_positiveSingletons (hμ : μ.IsIntegerValued) :
    IsDiscrete μ.positiveSingletons :=
  (compl_mem_codiscrete_iff.1 hμ.compl_positiveSingletons_mem_codiscrete).2

end LocallyFinite

end MeasureTheory.Measure
