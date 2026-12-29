/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel
public import TauCeti.Data.Nat.RevPrefix
public import TauCeti.Topology.Instances.CantorSpace
-- Non-public: independence of disjoint coordinate blocks, absolute continuity of finite products,
-- dependent extension along an injection and Markov's inequality are used only inside the proofs.
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Logic.Function.Extend
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Infinite product measures: coordinate splitting and cylinders

For a family of probability measures `μ i` on measurable spaces `X i`, the infinite product measure
`Measure.infinitePi μ` on `∀ i, X i` satisfies:

* **Splitting off a distinguished coordinate**
  (`TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_comp_of_injective`):
  the coordinate at `a` and the coordinates `fun j => x (f j)` along an injective `f` missing `a`
  push `Measure.infinitePi μ` to `(μ a).prod (Measure.infinitePi fun j => μ (f j))`. In
  particular (`TauCeti.MeasureTheory.Measure.infinitePi_map_none_some`), for an index type
  `Option ι`, reading `x` as `(x none, fun i => x (some i))` pushes
  `Measure.infinitePi μ` to `(μ none).prod (Measure.infinitePi fun i => μ (some i))`, the
  infinite-product analogue of Mathlib's `MeasureTheory.Measure.pi_map_piOptionEquivProd`; for
  the index type `ℕ`, reading `x` as `(x 0, fun n => x (n + 1))` pushes `Measure.infinitePi μ` to
  `(μ 0).prod (Measure.infinitePi fun n => μ (n + 1))`
  (`TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ`). When `f` is indexed by pairs `⟨i, j⟩`,
  the blocks `fun j => x (f ⟨i, j⟩)` are moreover independent of each other
  (`TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_sigma_of_injective`).
* **Splitting along a predicate** (`TauCeti.measurePreserving_piEquivPiSubtypeProd_infinitePi`):
  `MeasurableEquiv.piEquivPiSubtypeProd X p` carries `Measure.infinitePi μ` to the binary product
  of the two complementary sub-products, extending
  `MeasureTheory.measurePreserving_piEquivPiSubtypeProd` from finite to arbitrary index types.
* **Unconditional finite-cylinder evaluation** (`TauCeti.infinitePi_pi'`):
  `Measure.infinitePi μ ((s : Set ι).pi t) = ∏ i ∈ s, μ i (t i)` holds for every `s : Finset ι`
  and arbitrary (not necessarily measurable) coordinate sets `t i`, matching
  `MeasureTheory.Measure.pi_pi` and `MeasureTheory.Measure.prod_prod`.

The finite-cylinder formula gives positivity on nonempty open sets and the Haar property of
`Measure.infinitePi` without measurability hypotheses on open sets
(`MeasureTheory.Measure.infinitePi.isOpenPosMeasure`,
`MeasureTheory.Measure.infinitePi.isHaarMeasure`).

## Main results

* `TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_comp_of_injective`: splitting off a
  coordinate `a` from the coordinates read along an injective map that misses `a`.
* `TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_sigma_of_injective`: splitting off a
  coordinate `a` and a family of disjoint blocks of coordinates that miss `a`.
* `TauCeti.MeasureTheory.Measure.infinitePi_map_none_some`: splitting off `none` in `Option ι`.
* `TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ`: splitting off `0` in `ℕ`.
* `MeasureTheory.Measure.infinitePi_setOf_forall_lt_add_sum_succ`: the first-step
  decomposition of the survival of a walk with i.i.d. `ℕ`-valued steps.
* `MeasureTheory.Measure.monotone_infinitePi_setOf_forall_lt_add_sum`: the survival probability of
  such a walk is monotone in its starting point.
* `TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure`: the product is `0`
  unless every factor is a probability measure. So it is always zero or a probability measure
  (`TauCeti.MeasureTheory.Measure.instIsZeroOrProbabilityMeasureInfinitePi`).
* `TauCeti.MeasureTheory.Measure.infinitePi_map_pi'`: mapping each coordinate gives the product of
  the image measures, for arbitrary factors.
* `TauCeti.lintegral_infinitePi_comp_equiv`: reindexing a product by an equivalence preserves
  lower integrals even when the factor measures vary by coordinate.
* `TauCeti.measurePreserving_piEquivPiSubtypeProd_infinitePi`: splitting along a predicate `p`.
* `TauCeti.infinitePi_absolutelyContinuous_infinitePi`: infinite products whose factors agree
  outside a finite set and are absolutely continuous on it are absolutely continuous.
* `TauCeti.infinitePi_pi'`: unconditional finite-cylinder formula for `Measure.infinitePi`.
* `TauCeti.infinitePi_wordCylinder`: under the product of copies of `P` on `ℕ → α`, the sequences
  beginning with a word `w` have mass `(w.map fun a ↦ P {a}).prod`, the product of `P {a}` over
  the letters `a` of `w` counted with multiplicity.
* `TauCeti.measurePreserving_infinitePi_comp_of_injective`: reindexing along an injective map
  sends `Measure.infinitePi P` to the product of the reindexed family.
* `TauCeti.infinitePi_preimage_comp_of_injective`: the probability that finitely many coordinates,
  read along an injective map, form a family in a countable set, as a sum over this set.
* `MeasureTheory.Measure.infinitePi_setOf_sum_range_add_eq`: the law of the partial sums of
  independent letters in a countable additive commutative monoid, as a sum over words.
* `MeasureTheory.Measure.infinitePi_wordCylinder_inter_preimage_shift`: the probability that a
  sequence starts with a given word and that its remaining letters form a sequence in a given set.
* `MeasureTheory.Measure.infinitePi_wordCylinder_inter_setOf_sum_range_add_eq`: the probability that
  a sequence in an additive commutative monoid starts with a given word and has a given partial sum.
* `TauCeti.infinitePi_setOf_forall_eq`: the coordinates at finitely many distinct places take
  prescribed values with probability the product of the masses of these values.
* `TauCeti.measurable_reversePrefix`, `TauCeti.measurePreserving_reversePrefix`: reversing the
  first `n` coordinates is measurable and preserves the product of copies of a measure.
* `TauCeti.measurePreserving_piecewise_infinitePi`: keeping the coordinates of one sample on a set
  `s` and taking those of an independent sample off `s` preserves `Measure.infinitePi P`.
* `TauCeti.measurePreserving_finset_piecewise_infinitePi`: the same for a finite set of indices,
  with `Finset.piecewise`.
* `TauCeti.infinitePi_iInter_preimage_reindex_eq_prod_cylinder`: the product formula for the
  measure of an intersection of cylinders reindexed along injective maps onto pairwise disjoint
  blocks of coordinates.
* `TauCeti.infinitePi_setOf_forall_exists_mem_le`: the probability that each of finitely many
  pairwise disjoint finite blocks has a coordinate in a prescribed set is at most the product over
  the blocks of the sums of the probabilities of these sets.
* `TauCeti.infinitePi_inter_preimage_shift_eq_mul`: for `ℕ`-indexed coordinates, an event of the
  first `s` coordinates and the shift by `s` places of an event are independent.
* `TauCeti.infinitePi_real_setOf_mem_and_mem`: two distinct coordinates are independent.
* `TauCeti.infinitePi_setOf_apply_ne_apply_ne_zero`: under the product of copies of `μ`, two
  distinct coordinates have different values under `f` with positive probability, unless `f` is
  `μ`-almost everywhere constant.
* `TauCeti.infinitePi_setOf_sum_le_le_exp_mul_laplaceTransformENN_pow`: Chernoff's bound from
  below for a finite sum of independent coordinates of law `ν` on `ℝ≥0`.
* `TauCeti.infinitePi_uniformOn_univ_pi_singleton`: independent uniform coordinates on a finite
  type `α` take prescribed values on a finite set `s` with probability `(card α)⁻¹ ^ #s`.
* `TauCeti.infinitePi_uniformOn_univ_setOf_forall_eq_le`: independent uniform coordinates are
  constant on a finite set `s` with probability at most `card α · (card α)⁻¹ ^ #s`.
  For a finite index type, `MeasureTheory.Measure.infinitePi_eq_pi` turns these two statements
  into statements about the finite product `MeasureTheory.Measure.pi`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

namespace Measure

/-- The product `Measure.infinitePi μ` is `0` unless every `μ i` is a probability measure. -/
theorem infinitePi_of_not_isProbabilityMeasure {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    (h : ¬ ∀ i, IsProbabilityMeasure (μ i)) : Measure.infinitePi μ = 0 := by
  rw [Measure.infinitePi, dite_eq_right h]

/-- An infinite product `Measure.infinitePi μ` is always either the zero measure or a probability
measure, whatever the factors `μ i` are. -/
instance instIsZeroOrProbabilityMeasureInfinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) :
    IsZeroOrProbabilityMeasure (Measure.infinitePi μ) := by
  by_cases h : ∀ i, IsProbabilityMeasure (μ i)
  · infer_instance
  · rw [infinitePi_of_not_isProbabilityMeasure h]
    infer_instance

/-- Mapping each coordinate of an infinite product by a measurable `f i` gives the product of the
image measures. Unlike in `MeasureTheory.Measure.infinitePi_map_pi`, the factors `μ i` need not be
probability measures: if one of them is not, then both sides are zero. -/
theorem infinitePi_map_pi' {ι : Type*} {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (X i)) {f : ∀ i, X i → Y i}
    (hf : ∀ i, Measurable (f i)) :
    (Measure.infinitePi μ).map (fun x i ↦ f i (x i)) =
      Measure.infinitePi fun i ↦ (μ i).map (f i) := by
  by_cases h : ∀ i, IsProbabilityMeasure (μ i)
  · exact Measure.infinitePi_map_pi μ hf
  · rw [infinitePi_of_not_isProbabilityMeasure h, Measure.map_zero,
      infinitePi_of_not_isProbabilityMeasure]
    simpa only [Measure.isProbabilityMeasure_map_iff (hf _).aemeasurable] using h

/-- **Splitting off one coordinate of an infinite product measure.** Under the product of
probability measures, the coordinate at `a` and the family of coordinates `fun j => x (f j)`
read along an injective `f` that misses `a` are independent, with laws `μ a` and the product of
the `μ (f j)`. -/
theorem infinitePi_map_eval_prod_comp_of_injective {ι κ : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {a : ι} {f : κ → ι} (hf : Function.Injective f) (ha : a ∉ Set.range f) :
    (Measure.infinitePi μ).map (fun x => (x a, fun j => x (f j)))
      = (μ a).prod (Measure.infinitePi fun j => μ (f j)) := by
  -- The two pieces read the disjoint coordinate blocks `{a}` and `range f`.
  have hf' : Measurable[TauCeti.Probability.blockSigma (fun i (x : ∀ i, X i) => x i)
      (Set.range f)] fun x : ∀ i, X i => fun j => x (f j) :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma _ _) _ _ fun j =>
      TauCeti.Probability.measurable_blockSigma_of_mem ⟨j, rfl⟩
  have hind : IndepFun (fun x : ∀ i, X i => x a) (fun x j => x (f j))
      (Measure.infinitePi μ) :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      ((iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id).precomp
        Subtype.val_injective)
      (fun i _ => measurable_pi_apply i) (Set.disjoint_singleton_left.mpr ha)
      (TauCeti.Probability.measurable_blockSigma_of_mem rfl) hf'
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (Measurable.of_eval fun j => measurable_pi_apply (f j)).aemeasurable,
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj hf]

/-- **Splitting an infinite product measure into one coordinate and a family of blocks.** Under the
product of probability measures, the coordinate at `a` and the blocks of coordinates
`fun j => x (f ⟨i, j⟩)`, read along an injective `f` that misses `a`, are independent, with laws
`μ a` and the products over `j` of the `μ (f ⟨i, j⟩)`. -/
theorem infinitePi_map_eval_prod_sigma_of_injective {ι κ : Type*} {β : κ → Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {a : ι} {f : (Σ i, β i) → ι} (hf : Function.Injective f) (ha : a ∉ Set.range f) :
    (Measure.infinitePi μ).map (fun x => (x a, fun i j => x (f ⟨i, j⟩)))
      = (μ a).prod (Measure.infinitePi fun i => Measure.infinitePi fun j => μ (f ⟨i, j⟩)) := by
  have hcurry : Measurable (MeasurableEquiv.piCurry fun i j => X (f ⟨i, j⟩)) :=
    MeasurableEquiv.measurable _
  -- Currying `x ∘ f` gives the blocks `fun j => x (f ⟨i, j⟩)`.
  have hcomp : Prod.map id (MeasurableEquiv.piCurry fun i j => X (f ⟨i, j⟩)) ∘
      (fun x : ∀ i, X i => (x a, fun j => x (f j))) = fun x => (x a, fun i j => x (f ⟨i, j⟩)) := by
    ext x : 1
    ext <;> simp [MeasurableEquiv.coe_piCurry, Sigma.curry]
  rw [← Measure.infinitePi_map_piCurry fun i j => μ (f ⟨i, j⟩), ← Measure.map_id (μ := μ a),
    Measure.map_prod_map _ _ measurable_id hcurry,
    ← infinitePi_map_eval_prod_comp_of_injective μ hf ha,
    Measure.map_map (measurable_id.prodMap hcurry) (by fun_prop), hcomp]

/-- **Splitting off the coordinate `none` of an infinite product measure.** Under the product of
probability measures indexed by `Option ι`, the coordinate at `none` and the family of coordinates
at `some i` are independent, with laws `μ none` and the product of the `μ (some i)`. -/
@[simp]
theorem infinitePi_map_none_some {ι : Type*} {X : Option ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map (fun x => (x none, fun i => x (some i)))
      = (μ none).prod (Measure.infinitePi fun i => μ (some i)) :=
  infinitePi_map_eval_prod_comp_of_injective μ (Option.some_injective ι) (by simp)

/-- **Splitting off the first coordinate of an infinite product measure over `ℕ`.** Under the
product of probability measures indexed by `ℕ`, the coordinate `0` and the shifted sequence
`fun n => x (n + 1)` are independent, with laws `μ 0` and the product of the `μ (n + 1)`. -/
@[simp]
theorem infinitePi_map_zero_succ {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)] :
    (Measure.infinitePi μ).map (fun x => (x 0, fun n => x (n + 1)))
      = (μ 0).prod (Measure.infinitePi fun n => μ (n + 1)) :=
  infinitePi_map_eval_prod_comp_of_injective μ (add_left_injective 1) (by simp)

end Measure

end MeasureTheory

section SplitAndCylinder

open _root_.MeasureTheory.Measure Set
open scoped Topology

universe u v

variable {ι : Type u} {X : ι → Type v} [∀ i, MeasurableSpace (X i)]

/-- Splitting coordinates along a predicate `p` via `MeasurableEquiv.piEquivPiSubtypeProd` carries
an infinite product of probability measures to the product of the two complementary infinite
product measures. -/
theorem measurePreserving_piEquivPiSubtypeProd_infinitePi
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd X p) (infinitePi μ)
      ((infinitePi fun i : {i // p i} ↦ μ i.val).prod
        (infinitePi fun i : {i // ¬ p i} ↦ μ i.val)) :=
  ⟨(MeasurableEquiv.piEquivPiSubtypeProd X p).measurable, by
    have hfun : (MeasurableEquiv.piEquivPiSubtypeProd X p :
        (∀ i, X i) → (∀ i : {i // p i}, X i.val) × (∀ i : {i // ¬ p i}, X i.val)) =
        fun x ↦ ({i | p i}.domRestrict x, {i | ¬ p i}.domRestrict x) := by
      funext x
      exact Prod.ext
        (funext fun i ↦ by simp [MeasurableEquiv.piEquivPiSubtypeProd_apply])
        (funext fun i ↦ by simp [MeasurableEquiv.piEquivPiSubtypeProd_apply])
    rw [hfun]
    exact TauCeti.Probability.infinitePi_map_pair_domRestrict μ (S := {i | p i})
      (T := {i | ¬ p i}) disjoint_compl_right⟩

/-- The infinite product measure of a finite cylinder `(s : Set ι).pi t` is `∏ i ∈ s, μ i (t i)`
without any measurability assumption on the coordinate sets `t i`, matching `Measure.pi_pi` and
`Measure.prod_prod`. -/
@[simp]
theorem infinitePi_pi' (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) (t : ∀ i, Set (X i)) :
    infinitePi μ ((s : Set ι).pi t) = ∏ i ∈ s, μ i (t i) := by
  classical
  let e₀ := MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ s)
  have hmp := (measurePreserving_piEquivPiSubtypeProd_infinitePi μ (· ∈ s)).symm e₀
  have hpre : e₀.symm ⁻¹' (s : Set ι).pi t = (Set.univ.pi fun i : s ↦ t i.val) ×ˢ Set.univ := by
    rw [← MeasurableEquiv.coe_toEquiv_symm, ← Set.univ_pi_ite]
    dsimp only [e₀, MeasurableEquiv.piEquivPiSubtypeProd]
    rw [Equiv.preimage_piEquivPiSubtypeProd_symm_pi]
    congr 1
    · congr 1
      funext i
      exact ite_eq_left i.property
    · trans Set.univ.pi fun _ : {i // i ∉ s} ↦ (Set.univ : Set (X _))
      · congr 1
        funext j
        exact ite_eq_right j.property
      · exact Set.pi_univ _
  rw [← hmp.map_eq, MeasurableEquiv.map_apply, hpre, prod_prod, measure_univ, mul_one,
    infinitePi_eq_pi, pi_pi, Finset.univ_eq_attach,
    Finset.prod_attach s fun i ↦ μ i (t i)]

/-- Infinite products whose factors agree outside a finite set `S` of coordinates, and are
absolutely continuous on `S`, are absolutely continuous. -/
theorem infinitePi_absolutelyContinuous_infinitePi (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] (S : Finset ι) (hS : ∀ i ∉ S, μ i = ν i)
    (hac : ∀ i ∈ S, μ i ≪ ν i) : infinitePi μ ≪ infinitePi ν := by
  classical
  by_cases hμ : ∀ i, IsProbabilityMeasure (μ i)
  swap
  · rw [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hμ]
    exact AbsolutelyContinuous.zero _
  let e := MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)
  have hmap (R : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (R i)] :=
    (measurePreserving_piEquivPiSubtypeProd_infinitePi R (· ∈ S)).map_eq
  have hcompl : (fun i : {i // i ∉ S} ↦ μ i) = fun i : {i // i ∉ S} ↦ ν i :=
    funext fun i ↦ hS i i.property
  -- Split both products into the block over `S` and the block over its complement.
  have h : (infinitePi μ).map e ≪ (infinitePi ν).map e := by
    rw [hmap μ, hmap ν, hcompl]
    refine AbsolutelyContinuous.prod ?_ AbsolutelyContinuous.rfl
    rw [infinitePi_eq_pi, infinitePi_eq_pi]
    exact AbsolutelyContinuous.pi fun i ↦ hac i i.property
  simpa only [MeasurableEquiv.map_symm_map] using h.map e.symm.measurable

end SplitAndCylinder

/-- Under the product of copies of a probability measure `P` on `ℕ → α`, the word cylinder of `w`,
the set of sequences beginning with `w`, has mass the product of the masses `P {a}` of the letters
of `w`, counted with multiplicity. -/
theorem infinitePi_wordCylinder {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (w : List α) :
    Measure.infinitePi (fun _ : ℕ ↦ P) (PiNat.wordCylinder w) = (w.map fun a ↦ P {a}).prod := by
  have hw : PiNat.wordCylinder w = ((Finset.range w.length : Finset ℕ) : Set ℕ).pi
      fun k ↦ if h : k < w.length then {w[k]} else Set.univ := by
    ext y
    simp +contextual [PiNat.mem_wordCylinder_iff]
  rw [hw, infinitePi_pi', Finset.prod_range]
  simp only [Fin.is_lt, dite_true]
  exact Fin.prod_univ_fun_getElem w fun a ↦ P {a}

/-- **Reindexing along an injective map preserves product measures.** For probability measures
`P i` and an injective `f : α → ι`, the map `ω ↦ (a ↦ ω (f a))` sends `∏ i, P i` to
`∏ a, P (f a)`. -/
theorem measurePreserving_infinitePi_comp_of_injective {α ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    {f : α → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun (ω : ∀ i, X i) a => ω (f a)) (Measure.infinitePi P)
      (Measure.infinitePi fun a => P (f a)) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj hf⟩

/-- **Reading finitely many coordinates of a product measure.** For probability measures `P i` and
an injective `f : α → ι` from a finite type, the map `ω ↦ (a ↦ ω (f a))` sends `∏ i, P i` to the
finite product measure `Measure.pi fun a ↦ P (f a)`. -/
theorem measurePreserving_infinitePi_pi_comp_of_injective {α ι : Type*} [Fintype α]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] {f : α → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun (ω : ∀ i, X i) a => ω (f a)) (Measure.infinitePi P)
      (Measure.pi fun a => P (f a)) :=
  Measure.infinitePi_eq_pi (μ := fun a ↦ P (f a)) ▸
    measurePreserving_infinitePi_comp_of_injective P hf

/-- Let `f` be an injective map from a finite type to the index set. For a countable set `S` of
families, the probability that the coordinates read along `f` form a family in `S` is the total mass
of `S`, where a family `x` has mass `∏ a, P (f a) {x a}`. -/
theorem infinitePi_preimage_comp_of_injective {ι κ : Type*} [Fintype κ] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    {f : κ → ι} [∀ a, MeasurableSingletonClass (X (f a))] (hf : Function.Injective f)
    {S : Set (∀ a, X (f a))} (hS : S.Countable) :
    Measure.infinitePi P ((fun x a ↦ x (f a)) ⁻¹' S) = ∑' x : S, ∏ a, P (f a) {x.val a} := by
  rw [(measurePreserving_infinitePi_comp_of_injective P hf).measure_preimage
    hS.measurableSet.nullMeasurableSet, Measure.infinitePi_eq_pi]
  simpa only [Set.preimage_id, Measure.pi_singleton] using (tsum_measure_preimage_singleton
    (μ := Measure.pi fun a ↦ P (f a)) hS (f := id) fun x _ ↦ measurableSet_singleton x).symm

/-- **Prescribing the coordinates at distinct places.** Under a product of probability measures, the
coordinates at the distinct places `e a`, for `a` in a finite type, take the prescribed values `y a`
with probability `∏ a, P (e a) {y a}`. The points need not be measurable. -/
theorem infinitePi_setOf_forall_eq {ι κ : Type*} [Fintype κ] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    {e : κ → ι} (he : Function.Injective e) (y : ∀ a, X (e a)) :
    Measure.infinitePi P {x | ∀ a, x (e a) = y a} = ∏ a, P (e a) {y a} := by
  classical
  let t : ∀ i, Set (X i) := he.piExtend (G := fun i ↦ Set (X i)) (fun a ↦ {y a}) fun _ ↦ Set.univ
  have ht (a : κ) : t (e a) = {y a} := he.piExtend_apply _ _ a
  have hset : {x : ∀ i, X i | ∀ a, x (e a) = y a} =
      ((Finset.univ.map ⟨e, he⟩ : Finset ι) : Set ι).pi t := by
    ext x
    simp [Set.mem_pi, ht]
  rw [hset, infinitePi_pi', Finset.prod_map]
  exact Finset.prod_congr rfl fun a _ ↦ congrArg (P (e a)) (ht a)

/-- Reindexing a product by an equivalence preserves lower integrals, even for
nonprobability measures and functions without a measurability assumption. -/
theorem lintegral_infinitePi_comp_equiv {α β X : Type*} [MeasurableSpace X]
    (μ : β → Measure X) (e : α ≃ β) (f : (α → X) → ℝ≥0∞) :
    ∫⁻ ω, f (ω ∘ e) ∂(Measure.infinitePi μ) =
      ∫⁻ ω, f ω ∂(Measure.infinitePi fun a ↦ μ (e a)) := by
  by_cases h : ∀ b, IsProbabilityMeasure (μ b)
  · have he : MeasurableEmbedding (fun ω : β → X ↦ ω ∘ e) :=
      MeasurableEquiv.coe_arrowCongr'_symm_refl (β := X) e ▸
        (MeasurableEquiv.arrowCongr' e.symm (.refl X)).measurableEmbedding
    have hp := @measurePreserving_infinitePi_comp_of_injective α β (fun _ ↦ X) _
      μ h e e.injective
    exact hp.lintegral_comp_emb he f
  · have h' : ¬∀ a, IsProbabilityMeasure (μ (e a)) := by
      intro hp
      exact h (e.surjective.forall.mpr hp)
    rw [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure h,
      MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure h']
    simp

/-- Reversing the first `n` entries of a sequence is measurable. -/
@[fun_prop]
theorem measurable_reversePrefix {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (n.reversePrefix : (ℕ → α) → ℕ → α) :=
  .of_eval fun i ↦ by
    simp only [Nat.reversePrefix_apply]
    exact measurable_pi_apply (n.revPrefix i)

/-- Reversing the first `n` entries preserves the product law of a sequence of i.i.d. entries. -/
theorem measurePreserving_reversePrefix {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ) :
    MeasurePreserving n.reversePrefix (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  by_cases hμ : IsProbabilityMeasure μ
  · have hrev : n.reversePrefix = fun (w : ℕ → α) i ↦ w (n.revPrefix i) :=
      funext fun w ↦ funext (Nat.reversePrefix_apply n w)
    rw [hrev]
    exact measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ μ)
      (Nat.revPrefix_injective n)
  · rw [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) (fun h ↦ hμ (h 0))]
    exact ⟨measurable_reversePrefix n, Measure.map_zero _⟩

/-- **Resampling the coordinates off a set preserves product measures.** For probability measures
`P i` and a set `s` of indices, if `x` and `y` are independent with law `∏ i, P i`, then the
point `s.piecewise x y`, which agrees with `x` on `s` and with `y` off `s`, again has law
`∏ i, P i`. -/
theorem measurePreserving_piecewise_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (s : Set ι) [DecidablePred (· ∈ s)] :
    MeasurePreserving (fun z : (∀ i, X i) × (∀ i, X i) ↦ s.piecewise z.1 z.2)
      ((Measure.infinitePi P).prod (Measure.infinitePi P)) (Measure.infinitePi P) := by
  let f : ∀ i, X i × X i → X i := fun i ↦ if i ∈ s then Prod.fst else Prod.snd
  have hf : ∀ i, Measurable (f i) := fun i ↦ by
    by_cases hi : i ∈ s <;> simp only [f, hi, ite_true, ite_false] <;> fun_prop
  have hcomp : (fun z : (∀ i, X i) × (∀ i, X i) ↦ s.piecewise z.1 z.2) =
      (fun w : ∀ i, X i × X i ↦ fun i ↦ f i (w i)) ∘ fun z i ↦ (z.1 i, z.2 i) := by
    funext z i
    by_cases hi : i ∈ s <;> simp [f, Set.piecewise, hi]
  have hpair : Measurable fun z : (∀ i, X i) × (∀ i, X i) ↦ fun i ↦ (z.1 i, z.2 i) := by
    fun_prop
  have hmix : Measurable fun w : ∀ i, X i × X i ↦ fun i ↦ f i (w i) :=
    Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i)
  refine ⟨hcomp ▸ hmix.comp hpair, ?_⟩
  rw [hcomp, ← Measure.map_map hmix hpair, Measure.infinitePi_prod_infinitePi,
    Measure.infinitePi_map_pi _ hf]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [f, hi]

/-- **Resampling the coordinates off a finite set preserves product measures.** The form of
`TauCeti.measurePreserving_piecewise_infinitePi` for `Finset.piecewise`. -/
theorem measurePreserving_finset_piecewise_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (F : Finset ι) [∀ i, Decidable (i ∈ F)] :
    MeasurePreserving (fun z : (∀ i, X i) × (∀ i, X i) ↦ F.piecewise z.1 z.2)
      ((Measure.infinitePi P).prod (Measure.infinitePi P)) (Measure.infinitePi P) := by
  simpa only [Finset.piecewise_coe] using measurePreserving_piecewise_infinitePi P (F : Set ι)

/-- **Product formula for reindexed cylinders over disjoint blocks.** Let `e i : ι → ι` be
injective and let the blocks `e i '' I i` of finite sets of indices `I i` be pairwise disjoint.
Then under the product `ν^{⊗ι}` of a probability measure `ν`, the measure of the intersection over
`i` of the events that `j ↦ x (e i j)` on `I i` lies in a measurable `s i` is the product of the
measures of the cylinders over `s i`. -/
theorem infinitePi_iInter_preimage_reindex_eq_prod_cylinder {ι κ S : Type*} [Fintype κ]
    [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] {e : κ → ι → ι}
    (he : ∀ i, Function.Injective (e i)) {I : κ → Finset ι}
    (hdisj : Pairwise (Function.onFun Disjoint fun i ↦ e i '' (I i : Set ι)))
    {s : ∀ i, Set (I i → S)} (hs : ∀ i, MeasurableSet (s i)) :
    Measure.infinitePi (fun _ ↦ ν) (⋂ i, (fun (x : ι → S) (j : I i) ↦ x (e i j)) ⁻¹' s i) =
      ∏ i, Measure.infinitePi (fun _ ↦ ν) (cylinder (I i) (s i)) := by
  have hind := (Probability.iIndepFun_eval_infinitePi (fun _ : ι ↦ ν)).iIndep_blockSigma
    (B := fun i ↦ e i '' (I i : Set ι)) (fun _ _ _ ↦ measurable_pi_apply _) hdisj
  -- The event for `i` reads only the coordinates in the block `e i '' I i`.
  have hmeas (i : κ) :
      MeasurableSet[Probability.blockSigma (fun j (x : ι → S) ↦ x j) (e i '' (I i : Set ι))]
        ((fun (x : ι → S) (j : I i) ↦ x (e i j)) ⁻¹' s i) :=
    @Measurable.of_eval _ _ _ (Probability.blockSigma (fun j (x : ι → S) ↦ x j)
      (e i '' (I i : Set ι))) _ _ (fun j : I i ↦
        Probability.measurable_blockSigma_of_mem (Z := fun j (x : ι → S) ↦ x j)
          (Set.mem_image_of_mem _ (Finset.mem_coe.2 j.property))) _ (hs i)
  rw [hind.meas_iInter hmeas]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_infinitePi_comp_of_injective (fun _ ↦ ν) (he i)).measure_preimage
      (MeasurableSet.cylinder _ (hs i)).nullMeasurableSet

/-- **A union bound over disjoint blocks of coordinates.** Under a product of probability measures
`P i`, for pairwise disjoint finite sets of indices `E k`, the probability that every block `E k`
has an index `i` with `x i ∈ s i` is at most `∏ k, ∑ i ∈ E k, P i (s i)`: the blocks are
independent, and a union bound applies within each. The sets `s i` need not be measurable, and the
`P i` need not be probability measures: if one of them is not, the product measure is `0`. -/
theorem infinitePi_setOf_forall_exists_mem_le {ι κ : Type*} [Fintype κ] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i))
    {E : κ → Finset ι} (hE : Pairwise (Function.onFun Disjoint E)) (s : ∀ i, Set (X i)) :
    Measure.infinitePi P {x | ∀ k, ∃ i ∈ E k, x i ∈ s i} ≤ ∏ k, ∑ i ∈ E k, P i (s i) := by
  by_cases hP : ∀ i, IsProbabilityMeasure (P i)
  swap
  · simp [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hP]
  -- Enlarge the sets `s i` to measurable sets of the same measure.
  let t (i : ι) : Set (X i) := toMeasurable (P i) (s i)
  have ht (i : ι) : MeasurableSet (t i) := measurableSet_toMeasurable _ _
  have hsub : {x : ∀ i, X i | ∀ k, ∃ i ∈ E k, x i ∈ s i} ⊆
      ⋂ k, ⋃ i ∈ E k, (fun x ↦ x i) ⁻¹' t i := fun x hx ↦ by
    simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
    exact fun k ↦ (hx k).imp fun i hi ↦ ⟨hi.1, subset_toMeasurable _ _ hi.2⟩
  have hind := (Probability.iIndepFun_eval_infinitePi P).iIndep_blockSigma
    (B := fun k ↦ (E k : Set ι)) (fun _ _ _ ↦ measurable_pi_apply _)
    fun k l hkl ↦ Finset.disjoint_coe.2 (hE hkl)
  refine (measure_mono hsub).trans ((hind.meas_iInter fun k ↦ ?_).trans_le ?_)
  · exact Finset.measurableSet_biUnion _ fun i hi ↦
      Probability.measurable_blockSigma_of_mem (Z := fun i (x : ∀ i, X i) ↦ x i)
        (Finset.mem_coe.2 hi) (ht i)
  · refine Finset.prod_le_prod fun k _ ↦ (measure_biUnion_finset_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(measurePreserving_eval_infinitePi P i).measure_preimage (ht i).nullMeasurableSet,
      measure_toMeasurable]

/-- **Prefix events and shifted events are independent.** Under the product of copies of a
measure `ρ` indexed by `ℕ`, an event `A` that depends only on the first `s`
coordinates and the preimage of an event `B` under the shift by `s` places are independent. The
events need not be measurable. -/
theorem infinitePi_inter_preimage_shift_eq_mul {ξ : Type*} [MeasurableSpace ξ] {ρ : Measure ξ}
    {s : ℕ} {A : Set (ℕ → ξ)} (hA : ∀ u v, (∀ k < s, u k = v k) → (u ∈ A ↔ v ∈ A))
    (B : Set (ℕ → ξ)) :
    Measure.infinitePi (fun _ : ℕ => ρ) (A ∩ (fun u k => u (s + k)) ⁻¹' B) =
      Measure.infinitePi (fun _ : ℕ => ρ) A * Measure.infinitePi (fun _ : ℕ => ρ) B := by
  by_cases hρ : IsProbabilityMeasure ρ
  swap
  · simp [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure (μ := fun _ : ℕ => ρ)
      fun h => hρ (h 0)]
  have : Nonempty ξ := nonempty_of_isProbabilityMeasure ρ
  obtain ⟨w₀⟩ : Nonempty ({k // ¬ k < s} → ξ) := inferInstance
  have he := (measurePreserving_piEquivPiSubtypeProd_infinitePi (fun _ : ℕ => ρ) (· < s)).symm
  -- Reindexing the second block by `ℕ` is a measurable equivalence.
  let e : ℕ ≃ {k // ¬ k < s} :=
    ⟨fun k => ⟨s + k, by omega⟩, fun k => k - s, fun k => by simp, fun k => by
      ext
      dsimp only
      omega⟩
  let E := (MeasurableEquiv.piCongrLeft (fun _ : {k // ¬ k < s} => ξ) e).symm
  have hE : ⇑E = fun w k => w ⟨s + k, by omega⟩ := by
    funext w k
    have hk := congrFun
      ((MeasurableEquiv.piCongrLeft (fun _ : {k // ¬ k < s} => ξ) e).apply_symm_apply w) (e k)
    rwa [MeasurableEquiv.piCongrLeft_apply_apply] at hk
  have hsh : MeasurePreserving E
      (Measure.infinitePi fun _ => ρ) (Measure.infinitePi fun _ : ℕ => ρ) := by
    rw [hE]
    exact measurePreserving_infinitePi_comp_of_injective (fun _ => ρ) e.injective
  -- The event `A` sees only the first block, and the shift sees only the second block.
  have hfst : ∀ a w, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm (a, w) ∈
      A ↔ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm (a, w₀) ∈ A :=
    fun a w => hA _ _ fun k hk => by
      simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hk]
  have hsnd : ∀ a w, (fun k => (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ)
      (· < s)).symm (a, w) (s + k)) = fun k => w ⟨s + k, by omega⟩ := fun a w => by
    funext k
    simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  have hrect : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm ⁻¹'
      (A ∩ (fun u k => u (s + k)) ⁻¹' B) =
      {a | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm (a, w₀) ∈ A} ×ˢ
        (E ⁻¹' B) := by
    ext ⟨a, w⟩
    simp only [hE, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, hfst a w,
      hsnd a w]
  have hrectA : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm ⁻¹' A =
      {a | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm (a, w₀) ∈ A} ×ˢ
        Set.univ := by
    ext ⟨a, w⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, hfst a w]
  rw [← he.measure_preimage_equiv (A ∩ _), ← he.measure_preimage_equiv A, hrect, hrectA,
    Measure.prod_prod, Measure.prod_prod, hsh.measure_preimage_equiv B, measure_univ, mul_one]

/-- **Two distinct coordinates of an infinite product measure are independent**: the event
`{ε | ε i ∈ a ∧ ε j ∈ b}` has mass `μ i a * μ j b`. -/
theorem infinitePi_real_setOf_mem_and_mem {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) {a : Set (X i)} {b : Set (X j)} (ha : MeasurableSet a)
    (hb : MeasurableSet b) :
    (Measure.infinitePi μ).real {ε | ε i ∈ a ∧ ε j ∈ b} = (μ i).real a * (μ j).real b := by
  have hmp : MeasurePreserving (fun ε : ∀ i, X i => (ε i, ε j)) (Measure.infinitePi μ)
      ((μ i).prod (μ j)) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod hij⟩
  have hset : {ε : ∀ i, X i | ε i ∈ a ∧ ε j ∈ b} = (fun ε => (ε i, ε j)) ⁻¹' (a ×ˢ b) := by
    ext
    simp
  rw [hset, hmp.measureReal_preimage (ha.prod hb).nullMeasurableSet, measureReal_prod_prod]

/-- If a measurable `f` is not `μ`-almost everywhere constant, then under the product of copies of
the probability measure `μ`, two distinct coordinates, being independent of law `μ`, have different
values under `f` with positive probability. -/
theorem infinitePi_setOf_apply_ne_apply_ne_zero {ι α δ : Type*} [MeasurableSpace α]
    [MeasurableSpace δ] [MeasurableEq δ] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → δ}
    (hf : Measurable f) (hc : ∀ c, ¬ f =ᵐ[μ] fun _ ↦ c) {i j : ι} (hij : i ≠ j) :
    Measure.infinitePi (fun _ : ι ↦ μ) {ω | f (ω i) ≠ f (ω j)} ≠ 0 := by
  intro h0
  -- Almost surely the two values agree, so `f` is almost everywhere constant.
  have hprod : ∀ᵐ z ∂μ.prod μ, f z.1 = f z.2 := by
    rw [← Measure.infinitePi_map_eval_prod (P := fun _ : ι ↦ μ) hij, ae_map_iff (by fun_prop)
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun ω hω ↦ not_not.1 hω
  obtain ⟨c, hfc, -⟩ := exists_ae_eq_const_of_ae_prod_eq (IsProbabilityMeasure.ne_zero μ)
    (IsProbabilityMeasure.ne_zero μ) hprod
  exact hc c hfc

open scoped NNReal in
/-- **Chernoff's bound from below.** Under the product of copies of a measure `ν` on `ℝ≥0`, for
`λ ≥ 0` the sum of the coordinates in a finite set `s` is at most `a` with mass at most
`exp(λ a) L(λ) ^ #s`, where `L = TauCeti.laplaceTransformENN ν` is the Laplace transform of `ν`.
Unless `ν` is a probability measure or `ι` is empty, the product is `0` and the bound is
trivial. -/
theorem infinitePi_setOf_sum_le_le_exp_mul_laplaceTransformENN_pow {ι : Type*} (ν : Measure ℝ≥0)
    (lam : ℝ≥0) (s : Finset ι) (a : ℝ≥0) :
    Measure.infinitePi (fun _ : ι ↦ ν) {τ | ∑ e ∈ s, τ e ≤ a} ≤
      ENNReal.ofReal (Real.exp (lam * a)) * laplaceTransformENN ν lam ^ s.card := by
  by_cases hν : ∀ _ : ι, IsProbabilityMeasure ν
  swap
  · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hν]
    exact zero_le
  set μ := Measure.infinitePi fun _ : ι ↦ ν
  set g : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-(lam : ℝ) * t))
  have hg : Measurable g := by fun_prop
  set F : (ι → ℝ≥0) → ℝ≥0∞ := fun τ ↦ ∏ e ∈ s, g (τ e)
  have hF (τ) : F τ = ENNReal.ofReal (Real.exp (-(lam * ∑ e ∈ s, τ e))) := by
    simp only [F, g]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  -- The coordinates are independent with law `ν`, so `E F = L(λ) ^ #s`.
  have hint : ∫⁻ τ, F τ ∂μ = laplaceTransformENN ν lam ^ s.card := by
    have hind : iIndepFun (fun e (τ : ι → ℝ≥0) ↦ g (τ e)) μ :=
      -- Instance search cannot use `hν : ι → IsProbabilityMeasure ν`, so abstract the factors
      -- and pass `hν` as the instance hypothesis.
      (fun P (_ : ∀ e, IsProbabilityMeasure (P e)) ↦
        iIndepFun_infinitePi (P := P) (X := fun _ ↦ g) fun _ ↦ hg) (fun _ ↦ ν) hν
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hind
      fun e ↦ hg.comp (measurable_pi_apply e)]
    rw [Finset.prod_congr rfl fun e _ ↦
      (measurePreserving_eval_infinitePi (hμ := hν) (fun _ ↦ ν) e).lintegral_comp hg,
      Finset.prod_const, laplaceTransformENN_apply]
  have hFm : Measurable F := Finset.measurable_prod _ fun e _ ↦ hg.comp (measurable_pi_apply e)
  have hsub : {τ | ∑ e ∈ s, τ e ≤ a} ⊆ {τ | ENNReal.ofReal (Real.exp (-(lam * a))) ≤ F τ} := by
    intro τ hτ
    rw [Set.mem_ofPred_eq, hF]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hτ) lam.coe_nonneg
  have hε : ENNReal.ofReal (Real.exp (lam * a)) * ENNReal.ofReal (Real.exp (-(lam * a))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  -- Markov's inequality for `F`.
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hFm.aemeasurable
    (ENNReal.ofReal (Real.exp (-(lam * a))))
  rw [hint] at hmarkov
  calc μ {τ | ∑ e ∈ s, τ e ≤ a} ≤ μ {τ | ENNReal.ofReal (Real.exp (-(lam * a))) ≤ F τ} :=
        measure_mono hsub
    _ = ENNReal.ofReal (Real.exp (lam * a)) * (ENNReal.ofReal (Real.exp (-(lam * a))) *
          μ {τ | ENNReal.ofReal (Real.exp (-(lam * a))) ≤ F τ}) := by
        rw [← mul_assoc, hε, one_mul]
    _ ≤ _ := by gcongr

section UniformCoordinates

variable {ι α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Uniform coordinates on a finite cylinder.** Under independent uniform coordinates on a finite
type `α`, the coordinates in a finite set `s` take prescribed values `b i` with probability
`(card α)⁻¹ ^ #s`. -/
theorem infinitePi_uniformOn_univ_pi_singleton (s : Finset ι) (b : ι → α) :
    Measure.infinitePi (fun _ : ι => uniformOn (Set.univ : Set α))
        ((s : Set ι).pi fun i => {b i}) = (Fintype.card α : ℝ≥0∞)⁻¹ ^ s.card := by
  rw [infinitePi_pi', ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [uniformOn_univ, Measure.count_singleton, one_div]

/-- **Uniform coordinates are rarely constant.** Under independent uniform coordinates on a finite
type `α`, the event that the coordinates are constant on a finite set `s` has probability at most
`card α · (card α)⁻¹ ^ #s`. -/
theorem infinitePi_uniformOn_univ_setOf_forall_eq_le (s : Finset ι) :
    Measure.infinitePi (fun _ : ι => uniformOn (Set.univ : Set α))
        {ω | ∃ a, ∀ i ∈ s, ω i = a} ≤ Fintype.card α * (Fintype.card α : ℝ≥0∞)⁻¹ ^ s.card := by
  have hset : {ω : ι → α | ∃ a, ∀ i ∈ s, ω i = a} = ⋃ a : α, (s : Set ι).pi fun _ => {a} := by
    ext ω
    simp [Set.mem_pi]
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  simp_rw [infinitePi_uniformOn_univ_pi_singleton s fun _ => _]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end UniformCoordinates

end TauCeti

namespace MeasureTheory.Measure

/-- For independent variables `x 0, x 1, …` of law `ν` on a countable additive commutative monoid,
the probability that `x 0 + ⋯ + x (m - 1) + r = k` is the total mass of the words `x` of length `m`
with `(∑ i, x i) + r = k`, where a word `x` has mass `∏ i, ν {x i}`. -/
theorem infinitePi_setOf_sum_range_add_eq {α : Type*} [AddCommMonoid α] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] (m : ℕ)
    (r k : α) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∑ i ∈ Finset.range m, x i + r = k} =
      ∑' x : {x : Fin m → α // (∑ i, x i) + r = k}, ∏ i, ν {x.val i} := by
  have hset : {x : ℕ → α | ∑ i ∈ Finset.range m, x i + r = k} =
      (fun x (i : Fin m) ↦ x i) ⁻¹' {x | (∑ i, x i) + r = k} := by
    simp only [Finset.sum_range, Set.preimage_ofPred_eq]
  rw [hset, TauCeti.infinitePi_preimage_comp_of_injective (fun _ : ℕ ↦ ν) Fin.val_injective
    (Set.to_countable _)]
  exact (Equiv.subtypeEquivRight fun _ ↦ Iff.of_eq Set.mem_ofPred_eq).tsum_eq
    fun x : {x : Fin m → α // (∑ i, x i) + r = k} ↦ ∏ i, ν {x.val i}

/-- For a sequence of independent letters of law `P`, the event that it starts with the word `w` and
that the sequence of its remaining letters lies in `B` has probability the product of the masses of
the letters of `w` times the probability of `B`. No measurability is needed. -/
theorem infinitePi_wordCylinder_inter_preimage_shift {α : Type*} [MeasurableSpace α]
    (P : Measure α) (w : List α) (B : Set (ℕ → α)) :
    infinitePi (fun _ : ℕ ↦ P)
        (PiNat.wordCylinder w ∩ (fun x k ↦ x (w.length + k)) ⁻¹' B) =
      (w.map fun a ↦ P {a}).prod * infinitePi (fun _ : ℕ ↦ P) B := by
  by_cases hP : IsProbabilityMeasure P
  · rw [TauCeti.infinitePi_inter_preimage_shift_eq_mul (fun u v huv ↦ ?_) B,
      TauCeti.infinitePi_wordCylinder]
    simp only [PiNat.mem_wordCylinder_iff]
    exact forall₂_congr fun i hi ↦ by rw [huv i hi]
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ P) fun h ↦ hP (h 0)]

/-- For independent variables `x 0, x 1, …` of law `ν` on an additive commutative monoid, the
probability that the sequence starts with the word `w` and that
`x 0 + ⋯ + x (w.length + m - 1) + r = k` is the product of the masses of the letters of `w` times
the probability that `x 0 + ⋯ + x (m - 1) + (w.sum + r) = k`. -/
theorem infinitePi_wordCylinder_inter_setOf_sum_range_add_eq {α : Type*} [AddCommMonoid α]
    [MeasurableSpace α] (ν : Measure α) (w : List α) (m : ℕ) (r k : α) :
    infinitePi (fun _ : ℕ ↦ ν)
        (PiNat.wordCylinder w ∩ {x | ∑ i ∈ Finset.range (w.length + m), x i + r = k}) =
      (w.map fun a ↦ ν {a}).prod *
        infinitePi (fun _ : ℕ ↦ ν) {x | ∑ i ∈ Finset.range m, x i + (w.sum + r) = k} := by
  rw [← infinitePi_wordCylinder_inter_preimage_shift ν w]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  have hsum : ∑ i ∈ Finset.range w.length, x i = w.sum := by
    rw [Finset.sum_range, ← Fin.sum_univ_getElem]
    exact Finset.sum_congr rfl fun i _ ↦ PiNat.mem_wordCylinder_iff.1 hx i i.isLt
  rw [Finset.sum_range_add, hsum, add_comm w.sum, add_assoc]

open Finset in
/-- **First-step analysis of a walk with i.i.d. `ℕ`-valued steps.** For the walk
`a + x₀ + ⋯ + x_{t-1} - t` with independent steps of law `ν`, started at `a ≥ 1`, staying
positive for `j + 1` steps means making a first step `r` and then staying positive for `j` steps
from `a - 1 + r`. -/
theorem infinitePi_setOf_forall_lt_add_sum_succ (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {a : ℕ} (ha : a ≠ 0) (j : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∀ t < j + 1, t < a + ∑ i ∈ range t, x i} =
      ∫⁻ r, infinitePi (fun _ : ℕ ↦ ν) {x | ∀ t < j, t < a - 1 + r + ∑ i ∈ range t, x i} ∂ν := by
  set F : Set (ℕ × (ℕ → ℕ)) := {z | ∀ t < j, t < a - 1 + z.1 + ∑ i ∈ range t, z.2 i}
  have hF : MeasurableSet F := by
    simp only [F, Set.ofPred_forall]
    exact .iInter fun t ↦ .iInter fun _ ↦ measurableSet_lt measurable_const (by fun_prop)
  have hpre : {x : ℕ → ℕ | ∀ t < j + 1, t < a + ∑ i ∈ range t, x i} =
      (fun x ↦ (x 0, fun n ↦ x (n + 1))) ⁻¹' F := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, F]
    constructor
    · intro h t ht
      have := h (t + 1) (by omega)
      rw [sum_range_succ'] at this
      omega
    · intro h t ht
      cases t with
      | zero => simp only [range_zero, sum_empty]; omega
      | succ t =>
        have := h t (by omega)
        rw [sum_range_succ']
        omega
  rw [hpre, ← map_apply (by fun_prop) hF, TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ,
    prod_apply hF]
  simp only [F, Set.preimage_ofPred_eq]

open Finset in
/-- The probability that the walk `a + x₀ + ⋯ + x_{t-1} - t` with independent `ℕ`-valued steps of
law `ν` stays positive for `j` steps is monotone in its starting point `a`. -/
theorem monotone_infinitePi_setOf_forall_lt_add_sum (ν : Measure ℕ) (j : ℕ) :
    Monotone fun a : ℕ ↦
      infinitePi (fun _ : ℕ ↦ ν) {x | ∀ t < j, t < a + ∑ i ∈ range t, x i} :=
  fun _ _ h ↦ measure_mono fun _ hx t ht ↦ (hx t ht).trans_le (by gcongr)

end MeasureTheory.Measure
