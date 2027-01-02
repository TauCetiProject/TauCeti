/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.MixedIID.Basic
-- Public: `blockLaw_congr`, which is index-generic, gives the family predicate its congruence.
public import TauCeti.Probability.Exchangeability.Congr
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import TauCeti.Probability.Exchangeability.Contractability
-- Non-public: finite-dimensional laws determine the law of a family; used only inside proofs.
import TauCeti.Probability.Process.FiniteDimensionalLaws

/-!
# Exchangeable families

This file extends the sequence-level symmetry predicates to families indexed by an arbitrary type.
An `ExchangeableFamily` has the same law along any two finite injective selections of indices.
The existing `MixedIIDWith` and `MixedIID` predicates are already index-generic; this file relates
them to exchangeable families.

## Main results

* `exchangeableFamily_iff_exchangeable` identifies the family predicate over `ℕ` with the existing
  sequence predicate.
* `MixedIIDWith.exchangeableFamily` and `MixedIID.exchangeableFamily` give the easy implication
  from the mixture identity to exchangeability: along any two injective selections the block law is
  the same mixture of product measures.
* `ExchangeableFamily.comp_injective` reindexes a family along an injection; the corresponding
  conditional i.i.d. lemmas are in `ConditionallyIID.Basic`.
* `ExchangeableFamily.identDistrib_of_injective`: under a finite measure, an exchangeable family has
  the same law along any two injective reindexings that are a.e. measurable as maps into the product
  space.
* `exchangeableFamily_iff_forall_map_perm_eq`: under a finite measure, a family that is a.e.
  measurable as a map into the product space is exchangeable if and only if its law is invariant
  under the permutations of the index set that move finitely many indices.
* `ExchangeableFamily.congr` transports the predicate across a coordinatewise a.e. change of
  family, matching the sequence-level congruences in `Exchangeability/Congr.lean`.

The de Finetti theorem for countably infinite index types is in
`TauCeti.Probability.DeFinetti.CountableIndex`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

namespace Probability

variable {Ω α ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A family is exchangeable when its law is unchanged after replacing any finite injective
selection of indices by another of the same size. -/
def ExchangeableFamily (μ : Measure Ω) (X : ι → Ω → α) : Prop :=
  ∀ (m : ℕ) (k l : Fin m → ι), Function.Injective k → Function.Injective l →
    blockLaw μ X k = blockLaw μ X l

/-- Constructor for exchangeability of an arbitrary family. -/
theorem ExchangeableFamily.intro {μ : Measure Ω} {X : ι → Ω → α}
    (h : ∀ (m : ℕ) (k l : Fin m → ι), Function.Injective k → Function.Injective l →
      blockLaw μ X k = blockLaw μ X l) :
    ExchangeableFamily μ X :=
  h

/-- Simp normal form for exchangeability of an arbitrary family. -/
@[simp]
theorem exchangeableFamily_iff {μ : Measure Ω} {X : ι → Ω → α} :
    ExchangeableFamily μ X ↔
      ∀ (m : ℕ) (k l : Fin m → ι), Function.Injective k → Function.Injective l →
        blockLaw μ X k = blockLaw μ X l :=
  Iff.rfl

/-- The finite-block law equality defining an exchangeable family. -/
@[grind =>]
theorem ExchangeableFamily.blockLaw_eq {μ : Measure Ω} {X : ι → Ω → α}
    (h : ExchangeableFamily μ X) {m : ℕ} (k l : Fin m → ι)
    (hk : Function.Injective k) (hl : Function.Injective l) :
    blockLaw μ X k = blockLaw μ X l :=
  h m k l hk hl

/-- Exchangeability of a family transports along a coordinatewise a.e. change of family: the
predicate constrains only block laws, and those are unchanged (`blockLaw_congr`). -/
theorem ExchangeableFamily.congr {μ : Measure Ω} {X Y : ι → Ω → α} (hX : ExchangeableFamily μ X)
    (h : ∀ i, X i =ᵐ[μ] Y i) : ExchangeableFamily μ Y := fun m k l hk hl => by
  rw [← blockLaw_congr h, ← blockLaw_congr h]
  exact hX m k l hk hl

/-- **A mixed i.i.d. family is exchangeable.** Along any two injective selections the block law is
the same `ν`-mixture of product measures, so the two block laws agree. -/
theorem MixedIIDWith.exchangeableFamily
    {μ : Measure Ω} {X : ι → Ω → α} {ν : Ω → ProbabilityMeasure α}
    (h : MixedIIDWith μ X ν) : ExchangeableFamily μ X :=
  ExchangeableFamily.intro fun _ k l hk hl =>
    (h.blockLaw_eq_mixture k hk).trans (h.blockLaw_eq_mixture l hl).symm

/-- **A mixed i.i.d. family is exchangeable**, existential form. -/
theorem MixedIID.exchangeableFamily {μ : Measure Ω} {X : ι → Ω → α} (h : MixedIID μ X) :
    ExchangeableFamily μ X :=
  let ⟨_, hν⟩ := h.exists_mixingRepresentative
  hν.exchangeableFamily

/-- Exchangeability is preserved by reindexing a family along an injection. -/
theorem ExchangeableFamily.comp_injective {μ : Measure Ω} {X : ι → Ω → α}
    (h : ExchangeableFamily μ X) {f : κ → ι} (hf : Function.Injective f) :
    ExchangeableFamily μ fun j => X (f j) := by
  refine ExchangeableFamily.intro fun m k l hk hl => ?_
  simpa only [blockLaw_def, Function.comp_apply] using
    h.blockLaw_eq (f ∘ k) (f ∘ l) (hf.comp hk) (hf.comp hl)

/-- **Under a finite measure, an exchangeable family has one and the same law along any two
injective reindexings**, if the two reindexed families are almost everywhere measurable as maps into
`κ → α`. The finite-block equalities that define `ExchangeableFamily` are exactly the
finite-dimensional laws of the reindexed families, and these determine the laws on `κ → α`. For a
countable `κ` see
`ExchangeableFamily.map_eq_of_injective`. -/
theorem ExchangeableFamily.identDistrib_of_injective {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → α} (h : ExchangeableFamily μ X) {e f : κ → ι} (he : Function.Injective e)
    (hf : Function.Injective f) (hXe : AEMeasurable (fun ω i => X (e i) ω) μ)
    (hXf : AEMeasurable (fun ω i => X (f i) ω) μ) :
    IdentDistrib (fun ω i => X (e i) ω) (fun ω i => X (f i) ω) μ μ := by
  -- Every finite restriction is a block law read through the enumeration `I.equivFin`.
  have key {d : κ → ι} (hd : AEMeasurable (fun ω i => X (d i) ω) μ) (I : Finset κ) :
      μ.map (fun ω => I.restrict fun i => X (d i) ω)
        = (blockLaw μ X fun j : Fin I.card => d (I.equivFin.symm j)).map
            fun y (i : I) => y (I.equivFin i) := by
    have hg : Measurable fun (y : Fin I.card → α) (i : I) => y (I.equivFin i) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hd' : AEMeasurable (fun ω (j : Fin I.card) => X (d (I.equivFin.symm j)) ω) μ :=
      (Measurable.of_eval fun j => measurable_pi_apply (I.equivFin.symm j : κ)).comp_aemeasurable hd
    rw [blockLaw_def, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hd']
    exact congrArg μ.map (funext fun ω => funext fun i => by
      simp [Finset.restrict, Function.comp_apply])
  refine (identDistrib_iff_forall_finset_map_restrict_eq hXe hXf).2 fun I => ?_
  rw [key hXe I, key hXf I]
  have hI : Function.Injective fun j : Fin I.card => (I.equivFin.symm j : κ) :=
    Subtype.val_injective.comp I.equivFin.symm.injective
  exact congrArg _ (h.blockLaw_eq _ _ (he.comp hI) (hf.comp hI))

/-- **Under a finite measure, an exchangeable family has one and the same law along any two
injective reindexings by a countable type**, if its coordinates are almost everywhere measurable.
This is the family-level counterpart of `Exchangeable.fullyExchangeable`, which is the case
`κ = ι = ℕ` with `e` a permutation and `f = id`. -/
theorem ExchangeableFamily.map_eq_of_injective {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → α} (h : ExchangeableFamily μ X) (hX : ∀ i, AEMeasurable (X i) μ)
    [Countable κ] {e f : κ → ι} (he : Function.Injective e) (hf : Function.Injective f) :
    μ.map (fun ω i => X (e i) ω) = μ.map (fun ω i => X (f i) ω) :=
  (h.identDistrib_of_injective he hf (AEMeasurable.of_eval fun i => hX (e i))
    (AEMeasurable.of_eval fun i => hX (f i))).map_eq

/-! ## Permutations that move finitely many indices -/

/-- A family that is almost everywhere measurable as a map into `ι → α` is exchangeable if its law
is invariant under the permutations of the index set that move finitely many indices. The measure
need not be finite.

Adapted from LML (<https://github.com/anhhuyalex/LML> at commit
fcfd23b5eee87aeff718481513e4153601193088, Apache 2.0), file
`LeanMachineLearning/ForMathlib/Probability/Exchangeable/FinitePermutation.lean`
(`identDistrib_comp_of_finite_perm`). -/
theorem exchangeableFamily_of_forall_map_perm_eq {μ : Measure Ω} {X : ι → Ω → α}
    (hX : AEMeasurable (fun ω i => X i ω) μ)
    (h : ∀ σ : Equiv.Perm ι, (MulAction.fixedBy ι σ)ᶜ.Finite →
      μ.map (fun ω i => X (σ i) ω) = μ.map fun ω i => X i ω) :
    ExchangeableFamily μ X := by
  refine ExchangeableFamily.intro fun m k l hk hl => ?_
  obtain ⟨σ, hσ, hkl⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq ⟨k, hk⟩ ⟨l, hl⟩
  have hr {d : Fin m → ι} : Measurable fun (x : ι → α) j => x (d j) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hXσ : AEMeasurable (fun ω i => X (σ i) ω) μ :=
    (Measurable.of_eval fun i => measurable_pi_apply (σ i)).comp_aemeasurable hX
  have := congrArg (Measure.map fun x j => x (k j)) (h σ hσ)
  rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hXσ,
    AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hX] at this
  simp only [Function.Embedding.coeFn_mk] at hkl
  simpa only [blockLaw_def, Function.comp_def, hkl] using this.symm

/-- **Exchangeability by permutations.** Under a finite measure, a family that is almost everywhere
measurable as a map into `ι → α` is exchangeable if and only if its law is invariant under the
permutations of the index set that move finitely many indices. By
`ExchangeableFamily.identDistrib_of_injective` it is then invariant under all permutations. -/
theorem exchangeableFamily_iff_forall_map_perm_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → α} (hX : AEMeasurable (fun ω i => X i ω) μ) :
    ExchangeableFamily μ X ↔ ∀ σ : Equiv.Perm ι, (MulAction.fixedBy ι σ)ᶜ.Finite →
      μ.map (fun ω i => X (σ i) ω) = μ.map fun ω i => X i ω :=
  ⟨fun h σ _ => (h.identDistrib_of_injective σ.injective Function.injective_id
    ((Measurable.of_eval fun i => measurable_pi_apply (σ i)).comp_aemeasurable hX) hX).map_eq,
    exchangeableFamily_of_forall_map_perm_eq hX⟩

/-! ## Comparison with the sequence predicates -/

/-- An exchangeable family indexed by `ℕ` is an exchangeable sequence. -/
theorem ExchangeableFamily.exchangeable {μ : Measure Ω} {X : ℕ → Ω → α}
    (h : ExchangeableFamily μ X) : Exchangeable μ X := by
  intro n σ
  simpa only [blockLaw_def, prefixLaw_def] using
    h.blockLaw_eq (fun i : Fin n => (σ i).val) Fin.val
      (fun _ _ hij => σ.injective (Fin.ext hij)) Fin.val_injective

/-- An exchangeable sequence with a.e. measurable coordinates is exchangeable as an
`ℕ`-indexed family. -/
theorem Exchangeable.exchangeableFamily {μ : Measure Ω}
    {X : ℕ → Ω → α} (h : Exchangeable μ X) (hX : ∀ i, AEMeasurable (X i) μ) :
    ExchangeableFamily μ X := by
  refine ExchangeableFamily.intro fun m k l hk hl => ?_
  exact (h.blockLaw_eq_prefixLaw_of_injective hX k hk).trans
    (h.blockLaw_eq_prefixLaw_of_injective hX l hl).symm

/-- For a.e. measurable coordinates, exchangeability as an `ℕ`-indexed family
is equivalent to the existing sequence predicate. -/
theorem exchangeableFamily_iff_exchangeable {μ : Measure Ω}
    {X : ℕ → Ω → α} (hX : ∀ i, AEMeasurable (X i) μ) :
    ExchangeableFamily μ X ↔ Exchangeable μ X :=
  ⟨ExchangeableFamily.exchangeable, fun h => h.exchangeableFamily hX⟩

end Probability

end TauCeti
