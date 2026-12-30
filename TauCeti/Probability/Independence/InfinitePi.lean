/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.IdentDistribIndep
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.ProductMeasure.Prod

/-!
# Independence of disjoint coordinate restrictions of an infinite product

The coordinates of a product sample are independent, and those of a countable power of one
probability law are moreover identically distributed: they realize an i.i.d. sequence with that law.
Mutual independence of a jointly almost everywhere measurable family depends only on its joint law
(`ProbabilityTheory.iIndepFun.of_identDistrib`).

The restrictions of a product sample to disjoint index sets are independent, and so are its
selections along maps with disjoint ranges.  The events of prescribing the coordinates on pairwise
disjoint countable blocks are mutually independent
(`TauCeti.Probability.iIndepSet_setOf_forall_eq_infinitePi`), in particular on regularly spaced
blocks of a sequence (`TauCeti.Probability.iIndepSet_setOf_block_eq_infinitePi`).  The resulting
joint-law identities are useful when a conditionally independent process is split into observed and
unobserved coordinates. In particular,
a coordinate outside a finite set of indices is independent of the restriction to that set, and
together they have the product law
(`TauCeti.Probability.measurePreserving_eval_restrict_infinitePi`). For a field indexed by words,
the subfields below the words of a prefix-free family are independent of each other and of the
field at the words that have no prefix in the family
(`TauCeti.Probability.infinitePi_map_pair_append`).

When one of two factors has no atoms, the two corresponding coordinates of a product sample are
moreover almost surely different, so a sample can be used to order the indices it is attached to.
For a finite product of σ-finite measures with null singletons, almost every sample has pairwise
distinct coordinates (`TauCeti.Probability.ae_injective_pi`).
A product law pushed forward coordinatewise by measurable maps gives the product of the
pushed-forward marginal laws, and independent random variables with a common law keep their joint
law when they are reindexed along an injective map; in particular every shift
`X m, X (m + 1), …` of an i.i.d. sequence has the product law of the common law
(`ProbabilityTheory.iIndepFun.map_shift_eq_infinitePi`). For values in a countable space, an event
about finitely many independent variables keeps its probability under a reindexing that is injective
on their indices and preserves their laws (`ProbabilityTheory.iIndepFun.measure_setOf_comp_eq`).

On the product of a probability space with an infinite product of probability measures, the first
factor and the coordinates of the second factor are independent
(`TauCeti.Probability.iIndep_comap_fst_comap_eval_prod_infinitePi`). The first factor may carry any
σ-algebra, so an arbitrary, possibly non-measurable, random object on the first factor and the
coordinates of the second factor are mutually independent
(`TauCeti.Probability.iIndepFun_option_rec_prod_infinitePi`). This extends a probability space by a
whole family of new independent coordinates at once (Tao, *Topics in random matrix theory*,
§1.1.2); Mathlib's `ProbabilityTheory.indepFun_prod₀` and Tau Ceti's
`ProbabilityTheory.HasLaw.prod_extension` handle one new coordinate.

## References

* T. Tao, *Topics in random matrix theory*, Graduate Studies in Mathematics 132, AMS, 2012,
  §1.1.2 (extension of the sample space).
-/

public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-- **Independence depends only on the joint law.** If the families `X` and `Y` are
jointly almost everywhere measurable and have the same joint law, and `X` is independent, then so
is `Y`. -/
theorem iIndepFun.of_identDistrib {Ω Ω' ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {Q : Measure Ω'}
    {X : ∀ i, Ω → β i} {Y : ∀ i, Ω' → β i} (hX : iIndepFun X P)
    (h : IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P Q) : iIndepFun Y Q := by
  have := hX.isProbabilityMeasure
  have : IsProbabilityMeasure Q := ⟨by simpa using (h.measure_mem_eq .univ).symm⟩
  have hlaw (i : ι) : P.map (X i) = Q.map (Y i) := (h.comp (measurable_pi_apply i)).map_eq
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ h.aemeasurable_snd, ← h.map_eq,
    hX.map_fun_eq_infinitePi_map₀ h.aemeasurable_fst]
  simp_rw [hlaw]

/-- Pushing a product law forward coordinatewise by measurable maps gives the product of the
pushed-forward marginal laws. -/
theorem HasLaw.infinitePi_map_pi
    {Ω ι : Type*} {α β : ι → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : Ω → ∀ i, α i} (hX : HasLaw X (Measure.infinitePi μ) P)
    {f : ∀ i, α i → β i} (hf : ∀ i, Measurable (f i)) :
    HasLaw (fun ω i => f i (X ω i)) (Measure.infinitePi fun i => (μ i).map (f i)) P :=
  HasLaw.fun_comp
    ⟨(measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)).aemeasurable,
      Measure.infinitePi_map_pi μ hf⟩ hX

/-- Reindexing independent random variables with a common law along an injective map of the index
set does not change their joint law: for instance, a shifted or partly reversed i.i.d. sequence has
the law of the sequence itself. -/
theorem iIndepFun.map_fun_comp_eq_map_fun {Ω ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {X : ι → Ω → β} {μ : Measure β}
    (hX : AEMeasurable (fun ω i => X i ω) P) (h : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P)
    {g : ι → ι} (hg : Function.Injective g) :
    P.map (fun ω i => X (g i) ω) = P.map (fun ω i => X i ω) := by
  rw [((h.precomp hg).hasLaw_infinitePi (fun i => hlaw (g i))
      ((measurable_pi_iff.mpr fun i => measurable_pi_apply (g i)).comp_aemeasurable hX)).map_eq,
    (h.hasLaw_infinitePi hlaw hX).map_eq]

/-- The independent, identically distributed variables `X m, X (m + 1), …` of a shifted i.i.d.
sequence have the product law of countably many copies of the common law. -/
theorem iIndepFun.map_shift_eq_infinitePi {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → β} (h : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (m : ℕ) :
    P.map (fun ω k ↦ X (m + k) ω) = Measure.infinitePi (fun _ : ℕ ↦ P.map (X 0)) := by
  have := h.isProbabilityMeasure
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k ↦ (hid (m + k)).aemeasurable_fst).mp
    (h.precomp (add_right_injective m))]
  congr 1
  funext k
  exact (hid (m + k)).map_eq

/-- For independent variables `X i` with values in a countable space, an event about the variables
with index in a finite set `Δ` keeps its probability when the family is reindexed along a map `g`
which is injective on `Δ` and such that `X (g i)` has the law of `X i` for each `i ∈ Δ`: for
instance, when an i.i.d. sequence is shifted. -/
theorem iIndepFun.measure_setOf_comp_eq {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Countable β] {P : Measure Ω} {X : ι → Ω → β}
    (h : iIndepFun X P) {g : ι → ι} {Δ : Set ι} (hΔ : Δ.Finite) (hg : Set.InjOn g Δ)
    (hident : ∀ i ∈ Δ, IdentDistrib (X (g i)) (X i) P P) {q : (ι → β) → Prop}
    (hq : DependsOn q Δ) : P {ω | q fun i ↦ X (g i) ω} = P {ω | q (X · ω)} := by
  have : Finite Δ := hΔ.to_subtype
  obtain ⟨r, rfl⟩ := dependsOn_iff_exists_comp.mp hq
  exact (IdentDistrib.pi (fun i : Δ ↦ hident i i.property) (h.precomp hg.injective)
    (h.precomp Subtype.val_injective)).measure_mem_eq (Set.to_countable {x | r x}).measurableSet

/-- The probability that independent random variables with a common law `μ` lie jointly in a set
`A` is the measure of `A` under the product of copies of `μ`, for a set `A` that is null
measurable for that product. -/
theorem iIndepFun.measure_preimage_eq_infinitePi {Ω ι β : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} {X : ι → Ω → β} {μ : Measure β}
    (h : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {A : Set (ι → β)}
    (hA : NullMeasurableSet A (Measure.infinitePi fun _ : ι => μ)) :
    P ((fun ω i => X i ω) ⁻¹' A) = Measure.infinitePi (fun _ : ι => μ) A := by
  have := h.isProbabilityMeasure
  have hX : AEMeasurable (fun ω i => X i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hlawX := h.hasLaw_infinitePi hlaw hX
  rw [← hlawX.map_eq, Measure.map_apply₀ hX (by rwa [hlawX.map_eq])]

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- The coordinates of a sample from the power `Measure.infinitePi fun _ => μ` of a probability
law `μ` are identically distributed, each with law `μ`. -/
theorem identDistrib_eval_infinitePi {ι β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (i j : ι) :
    IdentDistrib (fun x : ι → β => x i) (fun x => x j) (Measure.infinitePi fun _ => μ)
      (Measure.infinitePi fun _ => μ) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable, by
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- The coordinates of a product sample are independent under the product probability law. -/
theorem iIndepFun_eval_infinitePi (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)] :
    iIndepFun (fun i (x : ∀ j, α j) => x i) (Measure.infinitePi P) :=
  iIndepFun_infinitePi (X := fun i : ι => (id : α i → α i)) fun _ => measurable_id

/-- Under a product probability law, the events of prescribing the coordinates on pairwise disjoint
countable blocks `Set.range (e j)` are independent. -/
theorem iIndepSet_setOf_forall_eq_infinitePi {τ : Type*} {κ : τ → Type*} [∀ j, Countable (κ j)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)] {e : ∀ j, κ j → ι}
    [∀ j a, MeasurableSingletonClass (α (e j a))]
    (he : Pairwise (Function.onFun Disjoint fun j ↦ Set.range (e j)))
    (y : ∀ j a, α (e j a)) :
    iIndepSet (fun j ↦ {x : ∀ i, α i | ∀ a, x (e j a) = y j a}) (Measure.infinitePi P) := by
  have hmeas (j : τ) : MeasurableSet[blockSigma (fun i (x : ∀ i, α i) ↦ x i) (Set.range (e j))]
      {x : ∀ i, α i | ∀ a, x (e j a) = y j a} := by
    rw [Set.ofPred_forall]
    exact .iInter fun a ↦
      measurable_blockSigma_of_mem (Z := fun i (x : ∀ i, α i) ↦ x i) (Set.mem_range_self a)
        (measurableSet_singleton (y j a))
  exact ((iIndepFun_eval_infinitePi P).iIndep_blockSigma (fun _ _ _ ↦ measurable_pi_apply _)
    he).iIndepSets'.iIndepSet_of_mem hmeas
      fun j ↦ blockSigma_le _ (fun _ _ ↦ measurable_pi_apply _) _ (hmeas j)

/-- Under a product probability law on sequences, the events of prescribing the words on the blocks
`[i * m, i * m + ℓ)`, `i : ℕ`, are independent when the stride `m` is at least the length `ℓ` of the
blocks. The words may depend on the block. For `ℓ = 0` all these events are the whole space. -/
theorem iIndepSet_setOf_block_eq_infinitePi {α : ℕ → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)] {ℓ m : ℕ}
    [∀ i (a : Fin ℓ), MeasurableSingletonClass (α (i * m + a))] (hℓ : ℓ ≤ m)
    (y : ∀ i (a : Fin ℓ), α (i * m + a)) :
    iIndepSet (fun i ↦ {x : ∀ i, α i | ∀ a : Fin ℓ, x (i * m + a) = y i a})
      (Measure.infinitePi P) := by
  refine iIndepSet_setOf_forall_eq_infinitePi P (e := fun i (a : Fin ℓ) ↦ i * m + a)
    (fun i j hij ↦ ?_) y
  -- The block of index `i` lies in the fiber over `i` of the division by `m`.
  refine (pairwise_disjoint_fiber (· / m) hij).mono ?_ ?_ <;>
  · rintro _ ⟨a, rfl⟩
    have ha := a.isLt.trans_le hℓ
    simp [mul_comm _ m, Nat.mul_add_div (Nat.zero_lt_of_lt ha), Nat.div_eq_of_lt ha]

/-- Restrictions to disjoint coordinate sets are independent under a product probability law. -/
theorem indepFun_domRestrict_infinitePi (P : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] {S T : Set ι}
    (hST : Disjoint S T) :
    IndepFun (fun x : ∀ i, α i => S.domRestrict x)
      (fun x : ∀ i, α i => T.domRestrict x) (Measure.infinitePi P) := by
  classical
  let ρ : Measure (∀ i, α i) := Measure.infinitePi P
  have hi : iIndepFun (fun i : ι => fun x : ∀ j, α j => x i) ρ := iIndepFun_eval_infinitePi P
  apply TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hZ := hi.precomp (g := (Subtype.val : ↥(S ∪ T) → ι)) Subtype.val_injective)
    (fun _ _ => measurable_pi_apply _) hST
  · rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
    exact Measurable.of_comap_le le_rfl
  · rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
    exact Measurable.of_comap_le le_rfl

/-- Under a product probability law, the restrictions to two disjoint sets of coordinates have
the product of their marginal laws. -/
@[simp]
theorem infinitePi_map_pair_domRestrict (P : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] {S T : Set ι}
    (hST : Disjoint S T) :
    (Measure.infinitePi P).map
        (fun x => (S.domRestrict x, T.domRestrict x)) =
      (Measure.infinitePi fun i : S => P i).prod
        (Measure.infinitePi fun i : T => P i) := by
  have hind := indepFun_domRestrict_infinitePi P hST
  have hprod := hind.map_prod_eq_prod_map_map
    (Set.measurable_restrict S).aemeasurable (Set.measurable_restrict T).aemeasurable
  simpa only [Measure.infinitePi_map_restrict'] using hprod

/-- Under a product probability law, selections of coordinates along maps with disjoint ranges are
independent. Neither selection needs to be injective. -/
theorem indepFun_comp_infinitePi {ι κ₁ κ₂ β : Type*} [MeasurableSpace β] (P : ι → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] {e : κ₁ → ι} {g : κ₂ → ι}
    (heg : Disjoint (Set.range e) (Set.range g)) :
    IndepFun (fun x : ι → β => fun a => x (e a)) (fun x b => x (g b)) (Measure.infinitePi P) := by
  have hS (a : κ₁) : e a ∈ (Set.range g)ᶜ := Set.disjoint_left.mp heg ⟨a, rfl⟩
  have hφ : Measurable fun (y : ↥(Set.range g)ᶜ → β) a => y ⟨e a, hS a⟩ :=
    Measurable.of_eval fun a => measurable_pi_apply _
  have hψ : Measurable fun (y : ↥(Set.range g) → β) b => y ⟨g b, b, rfl⟩ :=
    Measurable.of_eval fun b => measurable_pi_apply _
  exact (indepFun_domRestrict_infinitePi P disjoint_compl_left).comp hφ hψ

/-- Under a product law, selections along maps with disjoint ranges are independent, and an
injective selection has the product of the selected factors as its law. The first selection need
not be injective. -/
theorem infinitePi_map_pair_comp {ι κ₁ κ₂ β : Type*} [MeasurableSpace β] (P : ι → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] {e : κ₁ → ι} {g : κ₂ → ι} (hg : Function.Injective g)
    (heg : Disjoint (Set.range e) (Set.range g)) :
    (Measure.infinitePi P).map (fun x => (fun a => x (e a), fun b => x (g b))) =
      ((Measure.infinitePi P).map fun x a => x (e a)).prod
        (Measure.infinitePi fun b => P (g b)) := by
  rw [(indepFun_comp_infinitePi P heg).map_prod_eq_prod_map_map
    (Measurable.of_eval fun a => measurable_pi_apply _).aemeasurable
    (Measurable.of_eval fun b => measurable_pi_apply _).aemeasurable,
    Measure.map_infinitePi_infinitePi_of_inj hg]

/-- **Splitting a field of independent variables indexed by words.** Let `g` be a prefix-free
family of words, and let `e` be a family of words none of which has a prefix in `g`. Under a product
law, the field at the words `e a` is independent of the subfields `v ↦ x (g b ++ v)` below the words
`g b`, and these subfields are independent, each with the product of its factors as its law. The
family `e` need not be injective. -/
theorem infinitePi_map_pair_append {ι κ₁ κ₂ β : Type*} [MeasurableSpace β]
    (P : List ι → Measure β) [∀ u, IsProbabilityMeasure (P u)] {e : κ₁ → List ι}
    {g : κ₂ → List ι} (hg : ∀ b b', g b <+: g b' → b = b') (heg : ∀ a b, ¬g b <+: e a) :
    (Measure.infinitePi P).map (fun x => (fun a => x (e a), fun b v => x (g b ++ v))) =
      ((Measure.infinitePi P).map fun x a => x (e a)).prod
        (Measure.infinitePi fun b => Measure.infinitePi fun v => P (g b ++ v)) := by
  let f : κ₂ × List ι → List ι := fun p => g p.1 ++ p.2
  have hf : Function.Injective f := by
    rintro ⟨b, v⟩ ⟨b', v'⟩ (h : g b ++ v = g b' ++ v')
    obtain rfl : b = b' := (List.prefix_or_prefix_of_prefix (List.prefix_append (g b) v)
      (h ▸ List.prefix_append (g b') v')).elim (hg b b') fun h' => (hg b' b h').symm
    rw [List.append_cancel_left h]
  have hdisj : Disjoint (Set.range e) (Set.range f) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨⟨b, v⟩, h⟩
    exact heg a b ⟨v, h⟩
  have hcurry : (fun x : List ι → β => (fun a => x (e a), fun b v => x (g b ++ v))) =
      Prod.map id (MeasurableEquiv.curry κ₂ (List ι) β) ∘
        fun x => (fun a => x (e a), fun p => x (f p)) := by
    ext <;> simp [MeasurableEquiv.coe_curry, f]
  rw [hcurry, ← Measure.map_map (by fun_prop) (by fun_prop), infinitePi_map_pair_comp P hf hdisj,
    ← Measure.map_prod_map _ _ measurable_id (MeasurableEquiv.measurable _), Measure.map_id,
    Measure.infinitePi_map_curry fun b v => P (g b ++ v)]

/-- Under a product probability law, a coordinate `i` outside a finite set `s` of indices is
independent of the restriction to `s`. The pair of the coordinate and the restriction therefore
has the product of `P i` and the finite product of the laws on `s` as its law. -/
theorem measurePreserving_eval_restrict_infinitePi (P : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] {s : Finset ι} {i : ι} (hi : i ∉ s) :
    MeasurePreserving (fun x : ∀ k, α k => (x i, s.restrict x))
      (Measure.infinitePi P) ((P i).prod (Measure.pi fun k : s => P k)) := by
  have hind : IndepFun (fun x : ∀ k, α k => x i) s.restrict (Measure.infinitePi P) := by
    have h := (iIndepFun_eval_infinitePi P).indepFun_finset {i} s
      (by simpa using hi) fun k => measurable_pi_apply k
    exact h.comp (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩) measurable_id
  refine ⟨(measurable_pi_apply i).prodMk (Finset.measurable_restrict s), ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (Finset.measurable_restrict s).aemeasurable).1 hind, Measure.infinitePi_map_eval,
    Measure.infinitePi_map_restrict]

/-- **Two coordinates of a product are almost surely distinct when one law is atomless.** Under a
product of probability laws on a space with a measurable diagonal, two distinct coordinates `i` and
`j` of a sample almost surely take different values as soon as the law at `j` has no atoms. -/
theorem ae_eval_ne_eval_infinitePi {ι β : Type*} [MeasurableSpace β] [MeasurableEq β]
    (P : ι → Measure β) [∀ i, IsProbabilityMeasure (P i)] {i j : ι} [NullSingletonClass (P j)]
    (hij : i ≠ j) :
    ∀ᵐ x ∂Measure.infinitePi P, x i ≠ x j := by
  have hmeas : Measurable fun x : ι → β => (x i, x j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hdiag : MeasurableSet {p : β × β | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hset : {x : ι → β | ¬x i ≠ x j} = (fun x => (x i, x j)) ⁻¹' {p | p.1 = p.2} := by
    ext x
    simp
  rw [ae_iff, hset, ← Measure.map_apply hmeas hdiag, Measure.infinitePi_map_eval_prod hij,
    Measure.prod_apply hdiag]
  simp

/-- An atomless countable product sample has pairwise distinct coordinates almost surely. -/
theorem ae_injective_infinitePi {ι β : Type*} [Countable ι] [MeasurableSpace β] [MeasurableEq β]
    (P : ι → Measure β) [∀ i, IsProbabilityMeasure (P i)] [∀ i, NullSingletonClass (P i)] :
    ∀ᵐ x ∂Measure.infinitePi P, Function.Injective x := by
  have (i : ι) : NullSingletonClass ((Measure.infinitePi P).map fun x ↦ x i) := by
    rw [Measure.infinitePi_map_eval]
    infer_instance
  exact ae_injective_of_pairwise_indepFun
    (fun _ _ hij ↦ (iIndepFun_eval_infinitePi P).indepFun hij)
    fun i ↦ (measurable_pi_apply i).aemeasurable

/-- A finite product sample of σ-finite measures with null singletons has pairwise distinct
coordinates almost everywhere. Each factor is equivalent to a probability measure with null
singletons, so this reduces to `TauCeti.Probability.ae_injective_infinitePi`. -/
theorem ae_injective_pi {ι β : Type*} [Fintype ι] [MeasurableSpace β] [MeasurableEq β]
    (P : ι → Measure β) [∀ i, SigmaFinite (P i)] [∀ i, NullSingletonClass (P i)] :
    ∀ᵐ x ∂Measure.pi P, Function.Injective x := by
  by_cases h0 : ∃ i, P i = 0
  · obtain ⟨i, hi⟩ := h0
    have : Measure.pi P = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [this]
  simp only [not_exists] at h0
  have (i : ι) : NeZero (P i) := ⟨h0 i⟩
  have (i : ι) : NullSingletonClass (P i).toFinite :=
    .of_absolutelyContinuous (toFinite_absolutelyContinuous (P i))
  have h : ∀ᵐ x ∂Measure.pi fun i ↦ (P i).toFinite, Function.Injective x := by
    simpa only [Measure.infinitePi_eq_pi] using ae_injective_infinitePi fun i ↦ (P i).toFinite
  exact h.filter_mono
    (Measure.AbsolutelyContinuous.pi fun i ↦ absolutelyContinuous_toFinite (P i)).ae_le

section ProdInfinitePi

open Finset
open scoped ENNReal

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- On the product of a probability space with an infinite product `P` of probability measures,
the first factor and the coordinates of the second factor are independent. The first factor may
carry any σ-algebra `m`, not necessarily contained in the one on which `μ` is defined, because
`MeasureTheory.Measure.prod_prod` holds for arbitrary rectangles. -/
theorem iIndep_comap_fst_comap_eval_prod_infinitePi {ι : Type*} {X : ι → Type*}
    [mX : ∀ i, MeasurableSpace (X i)] [IsProbabilityMeasure μ] (P : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] :
    iIndep (fun o : Option ι => o.elim (m.comap Prod.fst)
      fun i => (mX i).comap fun p : Ω × (∀ i, X i) => p.2 i)
      (μ.prod (Measure.infinitePi P)) := by
  classical
  refine (iIndep_iff _ _).2 fun s {f} hf => ?_
  -- Write each set as a preimage, using the whole space for the indices outside `s`.
  have hA : ∃ A : Set Ω, (none ∈ s → Prod.fst ⁻¹' A = f none) ∧ (none ∉ s → A = Set.univ) := by
    by_cases h : none ∈ s
    · -- The `none` member of the family is `m.comap Prod.fst`.
      have hfA : MeasurableSet[m.comap Prod.fst] (f none) := hf none h
      obtain ⟨A, -, hA'⟩ := MeasurableSpace.measurableSet_comap.mp hfA
      exact ⟨A, fun _ => hA', fun h' => absurd h h'⟩
    · exact ⟨Set.univ, fun h' => absurd h' h, fun _ => rfl⟩
  have hB (i : ι) : ∃ B : Set (X i), MeasurableSet B ∧
      (some i ∈ s → (fun p : Ω × (∀ i, X i) => p.2 i) ⁻¹' B = f (some i)) := by
    by_cases h : some i ∈ s
    · -- The `some i` member of the family is the comap along the `i`-th label.
      have hfB : MeasurableSet[(mX i).comap fun p : Ω × (∀ i, X i) => p.2 i] (f (some i)) :=
        hf (some i) h
      obtain ⟨B, hB, hB'⟩ := MeasurableSpace.measurableSet_comap.mp hfB
      exact ⟨B, hB, fun _ => hB'⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h' => absurd h' h⟩
  obtain ⟨A, hAf, hAu⟩ := hA
  choose B hBm hBf using hB
  -- The intersection is a rectangle with a measurable cylinder as second side.
  have hinter : ⋂ o ∈ s, f o = A ×ˢ Set.pi (eraseNone s : Set ι) B := by
    ext p
    simp only [Set.mem_iInter, Set.mem_prod, Set.mem_pi, mem_coe, mem_eraseNone]
    refine ⟨fun hp => ⟨?_, fun i hi => ?_⟩, fun ⟨hpA, hpB⟩ o ho => ?_⟩
    · by_cases h : none ∈ s
      · simpa [← hAf h] using hp none h
      · simp [hAu h]
    · simpa [← hBf i hi] using hp (some i) hi
    · cases o with
      | none => rw [← hAf ho]; exact hpA
      | some i => rw [← hBf i ho]; exact hpB i ho
  -- The `none` factor is `μ A`, which is `1` when `none ∉ s`; the others are `P i (B i)`.
  let g : Option ι → ℝ≥0∞ := fun o => o.elim (μ A) fun i => P i (B i)
  have hg (o : Option ι) (ho : o ∈ s) :
      μ.prod (Measure.infinitePi P) (f o) = g o := by
    cases o with
    | none => rw [← hAf ho, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]; rfl
    | some i =>
      rw [← hBf i ho]
      exact (measurePreserving_eval_snd_prod_infinitePi P i).measure_preimage
        (hBm i).nullMeasurableSet
  rw [hinter, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => hBm i, prod_congr rfl hg,
    ← prod_insert_of_eq_one_if_notMem (a := none) fun h => by simp [hAu h],
    ← insertNone_eraseNone]
  simp only [prod_insertNone, Option.elim_none, Option.elim_some]

/-- **Extension by a family of new coordinates.** On `Ω × ∀ i, β (some i)` with the measure
`μ.prod (Measure.infinitePi ν)`, the old random object `X ∘ Prod.fst`, indexed by `none`, and the
new coordinates `z.2 i`, indexed by `some i`, are mutually independent. The function `X` need not
be measurable. The index type `ι` is arbitrary, so this adds countably many (or more) independent
coordinates in one step. -/
theorem iIndepFun_option_rec_prod_infinitePi [IsProbabilityMeasure μ] {ι : Type*}
    {β : Option ι → Type*} [mβ : ∀ o, MeasurableSpace (β o)] {X : Ω → β none}
    (ν : ∀ i, Measure (β (some i))) [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun o (z : Ω × ∀ i, β (some i)) => (Option.rec (X z.1) z.2 o : β o))
      (μ.prod (Measure.infinitePi ν)) := by
  rw [iIndepFun_iff_iIndep]
  convert iIndep_comap_fst_comap_eval_prod_infinitePi (μ := μ) (m := (mβ none).comap X) ν
    using 2 with o
  cases o
  · exact MeasurableSpace.comap_comp.symm
  · rfl

end ProdInfinitePi

end TauCeti.Probability
