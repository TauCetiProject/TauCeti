/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.Unary
public import TauCeti.ModelTheory.RelationalConfiguration.BackAndForth
public import TauCeti.ModelTheory.RelationalConfiguration.EZero
public import TauCeti.ModelTheory.Infinitary.Count
public import TauCeti.ModelTheory.RelationalConfiguration.Topology
public import TauCeti.ModelTheory.Scott.Unary
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Data.Set.Card
import TauCeti.Logic.Equiv.Basic
import TauCeti.ModelTheory.RelationalConfiguration.BorelIsomorphism

/-!
# Unary predicates in the coding space

A unary relation symbol `P` of a relational language reads off from each configuration `c` on a
carrier `V` the subset `codeSet P c` of elements `v` whose atom `P(v)` is true. Relabelling by a
permutation `σ` moves this set along `σ`, so classes of configurations defined by the size of
`codeSet P c` are isomorphism invariant.

The class of configurations in which `P` holds of only finitely many elements is a standard example
of an invariant Borel class that is not Gδ. On a countable carrier it is measurable, and so, by
López–Escobar's theorem, the model class of an `L_{ω₁ω}` sentence. Explicitly, on every carrier it
is the model class of the negation of the sentence `FirstOrder.Language.Formula.cardEq` saying
that infinitely many elements satisfy `P`. On an infinite carrier it is dense and its complement
is a dense Gδ set, so by the Baire category theorem it is not Gδ. Hence the first-order bound on
the complexity of model classes (`∀∃` sentences have Gδ model classes) does not extend to
`L_{ω₁ω}`. More generally, the configurations in which exactly `k : ℕ∞` elements satisfy `P`, or
exactly `k` elements fail it, form the model class of a sentence `cardEq`.

In the language `TauCeti.unaryPredicateLanguage` of a single unary predicate a configuration is
nothing but its subset, so the coding space is homeomorphic to Cantor space `V → Bool` and the
logic action permutes coordinates. Two configurations are then isomorphic exactly when their
subsets and the complements of these have the same cardinalities. On a countable carrier these
cardinalities are read in `ℕ∞`: the isomorphism classes correspond to the pairs `(m, n)` in `ℕ∞`
with `m + n` the cardinality of the carrier, and the class of `(m, n)` is the model class of the
explicit sentence saying that exactly `m` elements satisfy the predicate and exactly `n` fail it.
So there are countably many isomorphism classes. On a countably infinite carrier the configurations
with
a finite subset form a countable class, the union over `k : ℕ` of the isomorphism classes with
exactly `k` elements in the predicate.

Each of these countably many classes is Borel, so isomorphism of configurations of one unary
predicate is smooth, and every configuration has Scott height at most `ω`. This relation sits at
the bottom of the Borel reducibility order of isomorphism relations, and `E₀` lies strictly between
it and the Borel complete classes: it is Borel reducible to `E₀` but `E₀` is not Borel reducible to
it, while `E₀` is Borel reducible to isomorphism on every Borel complete class
(`TauCeti.RelationalConfiguration.borelReducible_eZero_of_borelComplete`) and that isomorphism is
not Borel reducible to `E₀`
(`TauCeti.RelationalConfiguration.not_borelReducible_eZero_of_borelComplete`). In particular no
class of configurations of one unary predicate is Borel complete.

## Main definitions

* `TauCeti.RelationalConfiguration.codeSet`: the subset of the carrier a configuration assigns to a
  unary relation symbol.
* `TauCeti.unaryPredicateLanguage`: the relational language with a single unary relation symbol
  `TauCeti.unaryPredicateSymb`.
* `TauCeti.RelationalConfiguration.unaryPredicateHomeomorph`: the homeomorphism between its coding
  space and Cantor space.
* `TauCeti.RelationalConfiguration.quotientIsoSetoidUnaryPredicateLanguageEquiv`: on a countable
  carrier, the isomorphism classes of its configurations correspond to the pairs in `ℕ∞` adding up
  to the cardinality of the carrier.

## Main results

* `TauCeti.RelationalConfiguration.bfEquivSetoid_natCast_iff_of_unary` compares the counts of
  exact unary profiles up to a finite level. For one predicate,
  `TauCeti.RelationalConfiguration.bfEquivSetoid_unaryPredicateLanguage_natCast_iff` compares the
  sizes of the coded sets and of their complements up to that level.
* `TauCeti.RelationalConfiguration.codeSet_perm_smul`: relabelling moves the coded subset.
* `TauCeti.RelationalConfiguration.isomorphismInvariant_setOf_finite_codeSet` and
  `TauCeti.RelationalConfiguration.measurableSet_setOf_finite_codeSet`: the configurations
  with finitely many elements in `P` form an invariant Borel class.
* `TauCeti.RelationalConfiguration.modelsOf_cardEq_formula₁`,
  `TauCeti.RelationalConfiguration.modelsOf_cardEq_not_formula₁` and
  `TauCeti.RelationalConfiguration.modelsOf_not_cardEq_top_formula₁`: the configurations in which
  exactly `k` elements satisfy `P`, exactly `k` fail it, or finitely many satisfy it, are the models
  of explicit `L_{ω₁ω}` sentences.
* `TauCeti.RelationalConfiguration.dense_setOf_finite_codeSet`,
  `TauCeti.RelationalConfiguration.dense_setOf_infinite_codeSet` and
  `TauCeti.RelationalConfiguration.isGδ_setOf_infinite_codeSet`: this class is dense and its
  complement is a dense Gδ set when the carrier is infinite.
* `TauCeti.RelationalConfiguration.not_isGδ_setOf_finite_codeSet`: on an infinite carrier this
  class is not Gδ.
* `TauCeti.RelationalConfiguration.exists_eq_atom_unaryPredicateSymb`: every atom of the language
  of one unary predicate is `P(v)` for some `v`.
* `TauCeti.RelationalConfiguration.unaryPredicateHomeomorph_perm_smul`: for one unary predicate,
  the logic action permutes the coordinates of Cantor space.
* `TauCeti.RelationalConfiguration.isoSetoid_unaryPredicateLanguage_iff`: configurations of one
  unary predicate are isomorphic exactly when their subsets and complements have equal
  cardinalities.
* `TauCeti.RelationalConfiguration.isoSetoid_unaryPredicateLanguage_iff_encard`: on a countable
  carrier, they are isomorphic exactly when as many elements satisfy the predicate in both, and as
  many fail it, counted in `ℕ∞`.
* `TauCeti.RelationalConfiguration.setOf_isoSetoid_unaryPredicateLanguage_eq_modelsOf`: on a
  countable carrier, each isomorphism class is the model class of the sentence fixing these two
  numbers.
* `TauCeti.RelationalConfiguration.range_encard_codeSet_unaryPredicateSymb`: these numbers can be
  any pair in `ℕ∞` adding up to the cardinality of the carrier.
* `TauCeti.RelationalConfiguration.countable_quotient_isoSetoid_unaryPredicateLanguage`: on a
  countable carrier there are countably many isomorphism classes.
* `TauCeti.RelationalConfiguration.isoSetoid_unaryPredicateLanguage_iff_of_finite` and
  `TauCeti.RelationalConfiguration.countable_setOf_finite_codeSet_unaryPredicateSymb`: the
  isomorphism classes with a finite subset are indexed by its size, and on a countable carrier
  they contain only countably many configurations.
* `TauCeti.RelationalConfiguration.scottHeight_toStructure_unaryPredicateLanguage_le_omega0`:
  every configuration of one unary predicate has Scott height at most `ω`.
* `TauCeti.RelationalConfiguration.isSmooth_isoSetoid_unaryPredicateLanguage`: on a countable
  carrier, isomorphism of configurations of one unary predicate is smooth.
* `TauCeti.RelationalConfiguration.borelReducible_isoSetoid_unaryPredicateLanguage_eZero` and
  `TauCeti.RelationalConfiguration.not_borelReducible_eZero_isoSetoid_unaryPredicateLanguage`:
  this isomorphism relation is Borel reducible to `E₀`, strictly.
* `TauCeti.RelationalConfiguration.not_borelReducible_classIso_isoSetoid_unaryPredicateLanguage`
  and `TauCeti.RelationalConfiguration.not_borelComplete_unaryPredicateLanguage`: isomorphism on
  a Borel complete class is not Borel reducible to it, and no class of configurations of one unary
  predicate is Borel complete.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, §8 (the Baire category theorem) and §16.C (the logic action and López–Escobar's
  theorem).
* S. Gao, *Invariant Descriptive Set Theory*, CRC Press, 2009, §5.2 and §13.1.
* H. Friedman and L. Stanley, *A Borel reducibility theory for classes of countable structures*,
  J. Symbolic Logic 54 (1989).
-/

public section

universe u v w o

open FirstOrder FirstOrder.Language Set Cardinal

open scoped Ordinal Pointwise

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} {V : Type w}

/-! ### The subset coded by a unary relation symbol -/

/-- The subset of the carrier that the configuration `c` assigns to the unary relation symbol `P`:
the elements `v` whose atom `P(v)` is true in `c`. -/
def codeSet (P : L.Relations 1) (c : RelationalConfiguration L V) : Set V :=
  {v | c.eval (atom P ![v]) = true}

@[simp]
theorem mem_codeSet {P : L.Relations 1} {c : RelationalConfiguration L V} {v : V} :
    v ∈ codeSet P c ↔ c.eval (atom P ![v]) = true :=
  Iff.rfl

/-- An element lies in the subset coded by the relabelled configuration `σ • c` exactly when its
preimage under `σ` lies in the subset coded by `c`. -/
theorem mem_codeSet_perm_smul {P : L.Relations 1} {σ : Equiv.Perm V}
    {c : RelationalConfiguration L V} {v : V} : v ∈ codeSet P (σ • c) ↔ σ.symm v ∈ codeSet P c := by
  rw [mem_codeSet, mem_codeSet, eval_perm_smul, Atom.map_atom_unary]

/-- Relabelling by `σ` moves the coded subset along `σ`. -/
@[simp]
theorem codeSet_perm_smul (P : L.Relations 1) (σ : Equiv.Perm V)
    (c : RelationalConfiguration L V) : codeSet P (σ • c) = σ • codeSet P c :=
  Set.ext fun _ => by
    rw [mem_codeSet_perm_smul, mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def,
      Equiv.Perm.inv_def]

/-! ### Finitely many elements in a unary predicate -/

/-- On a countable carrier, the configurations in which `P` holds of only finitely many elements
form a measurable set. -/
theorem measurableSet_setOf_finite_codeSet [Countable V] (P : L.Relations 1) :
    MeasurableSet {c : RelationalConfiguration L V | (codeSet P c).Finite} := by
  classical
  have h : {c : RelationalConfiguration L V | (codeSet P c).Finite} =
      ⋃ s : Finset V, ⋂ v, {c | c.eval (atom P ![v]) = decide (v ∈ s)} := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    refine ⟨fun hc => ⟨hc.toFinset, fun v => ?_⟩,
      fun ⟨s, hs⟩ => s.finite_toSet.subset fun v hv => ?_⟩
    · rw [Bool.eq_iff_iff, decide_eq_true_iff, hc.mem_toFinset, mem_codeSet]
    · rwa [mem_codeSet, hs v, decide_eq_true_iff] at hv
  rw [h]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iInter fun v => measurableSet_setOf_eval _ _

/-- The configurations in which `P` holds of infinitely many elements form a Gδ set: for each `n`,
holding of at least `n` elements is an open condition. -/
theorem isGδ_setOf_infinite_codeSet (P : L.Relations 1) :
    IsGδ {c : RelationalConfiguration L V | (codeSet P c).Infinite} := by
  have h : {c : RelationalConfiguration L V | (codeSet P c).Infinite} =
      ⋂ n : ℕ, ⋃ t : Finset V, ⋃ (_ : t.card = n), ⋂ v ∈ t,
        {c | c.eval (atom P ![v]) = true} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    refine ⟨fun hc n => ?_, fun hc hfin => ?_⟩
    · obtain ⟨t, hts, rfl⟩ := hc.exists_subset_card_eq n
      exact ⟨t, rfl, fun v hv => hts hv⟩
    · obtain ⟨t, htn, hts⟩ := hc (hfin.toFinset.card + 1)
      have := Finset.card_le_card (hfin.subset_toFinset.2 fun v hv => hts v hv)
      omega
  rw [h]
  exact IsGδ.iInter_of_isOpen fun n => isOpen_iUnion fun t => isOpen_iUnion fun _ =>
    isOpen_biInter_finset fun v _ => (isClopen_setOf_eval (atom P ![v]) true).isOpen

/-- Every basic cylinder, prescribing the atoms of `s` by `f`, contains a configuration in which
`v` belongs to the subset coded by `P` exactly when `b` is true, for every `v` whose atom `P(v)` is
outside `s`. -/
private theorem exists_mem_cylinder_codeSet (P : L.Relations 1) (s : Finset (Atom L V))
    (f : Atom L V → Bool) (b : Bool) :
    ∃ c : RelationalConfiguration L V, (∀ a ∈ s, c.eval a = f a) ∧
      ∀ v, atom P ![v] ∉ s → (v ∈ codeSet P c ↔ b = true) := by
  classical
  -- Answer the cylinder's atoms as prescribed and every other atom `b`.
  refine ⟨mk (s.piecewise f fun _ => b), fun a ha => by rw [eval_mk, s.piecewise_eq_of_mem _ _ ha],
    fun v hv => ?_⟩
  rw [mem_codeSet, eval_mk, s.piecewise_eq_of_notMem _ _ hv]

/-- The configurations in which `P` holds of only finitely many elements are dense. -/
theorem dense_setOf_finite_codeSet (P : L.Relations 1) :
    Dense {c : RelationalConfiguration L V | (codeSet P c).Finite} := by
  refine isTopologicalBasis_setOf_forall_eval.dense_iff.2 ?_
  rintro _ ⟨⟨s, f⟩, rfl⟩ -
  obtain ⟨c, hc, hP⟩ := exists_mem_cylinder_codeSet P s f false
  refine ⟨c, hc, (s.finite_toSet.preimage (atom_unary_injective P).injOn).subset fun v hv => ?_⟩
  by_contra hvs
  exact Bool.false_ne_true ((hP v hvs).1 hv)

/-- On an infinite carrier, the configurations in which `P` holds of infinitely many elements are
dense. -/
theorem dense_setOf_infinite_codeSet [Infinite V] (P : L.Relations 1) :
    Dense {c : RelationalConfiguration L V | (codeSet P c).Infinite} := by
  refine isTopologicalBasis_setOf_forall_eval.dense_iff.2 ?_
  rintro _ ⟨⟨s, f⟩, rfl⟩ -
  obtain ⟨c, hc, hP⟩ := exists_mem_cylinder_codeSet P s f true
  exact ⟨c, hc, (s.finite_toSet.preimage (atom_unary_injective P).injOn).infinite_compl.mono
    fun v hv => (hP v hv).2 rfl⟩

/-- **The configurations with finitely many elements in a unary predicate do not form a Gδ set**
on an infinite carrier: they and their complement would be disjoint dense Gδ sets in a compact
Hausdorff space, which the Baire category theorem forbids. -/
theorem not_isGδ_setOf_finite_codeSet [Infinite V] (P : L.Relations 1) :
    ¬ IsGδ {c : RelationalConfiguration L V | (codeSet P c).Finite} := by
  intro hP
  have h := (dense_setOf_finite_codeSet P).inter_of_Gδ hP (isGδ_setOf_infinite_codeSet P)
    (dense_setOf_infinite_codeSet P)
  have hempty : {c : RelationalConfiguration L V | (codeSet P c).Finite} ∩
      {c | (codeSet P c).Infinite} = ∅ :=
    eq_empty_of_forall_notMem fun c hc => hc.2 hc.1
  have : Nonempty (RelationalConfiguration L V) := ⟨mk fun _ => false⟩
  exact Set.not_nonempty_empty (hempty ▸ h).nonempty

variable [L.IsRelational]

/-- The configurations in which `P` holds of only finitely many elements form an isomorphism
invariant class. -/
theorem isomorphismInvariant_setOf_finite_codeSet (P : L.Relations 1) :
    IsomorphismInvariant {c : RelationalConfiguration L V | (codeSet P c).Finite} := by
  rw [isomorphismInvariant_iff_isInvariantBlock]
  rintro σ _ ⟨c, hc, rfl⟩
  simpa only [mem_ofPred_eq, codeSet_perm_smul] using hc.smul_set

/-- In a language of arity at most one, finite back-and-forth equivalence of codes compares
the nullary bits and the number of realizations of each exact unary profile up to the level.
The set of predicates may be uncountable. -/
theorem bfEquivSetoid_natCast_iff_of_unary [∀ n, IsEmpty (L.Relations (n + 2))]
    (k : ℕ) {c d : RelationalConfiguration L V} :
    bfEquivSetoid L V (k : Ordinal.{o}) c d ↔
      (∀ R : L.Relations 0, c.eval (atom R ![]) = d.eval (atom R ![])) ∧
      ∀ p : Set (L.Relations 1),
        min {x | ∀ R, x ∈ codeSet R c ↔ R ∈ p}.encard k =
          min {x | ∀ R, x ∈ codeSet R d ↔ R ∈ p}.encard k := by
  rw [bfEquivSetoid_apply, @bfEquiv_natCast_iff_of_unary L _ V V c.toStructure d.toStructure]
  refine and_congr ?_ ?_
  · rw [@sameAtomicType_iff L 0 V V c.toStructure d.toStructure]
    constructor
    · rintro ⟨-, h⟩ R
      rw [Bool.eq_iff_iff]
      simpa only [toStructure_relMap, Subsingleton.elim (Fin.elim0 ∘ ![] : Fin 0 → V) (![])]
        using h R ![]
    · refine fun h => ⟨fun i => i.elim0, ?_⟩
      intro n R f
      cases n with
      | zero =>
        rw [toStructure_relMap, toStructure_relMap,
          Subsingleton.elim (Fin.elim0 ∘ f : Fin 0 → V) ![], h]
      | succ n => exact (f 0).elim0
  · simp only [range_eq_empty, sdiff_empty, Set.ext_iff, mem_unaryProfile, toStructure_relMap,
      mem_codeSet]

/-! ### Sentences counting the elements of a unary predicate -/

/-- In the decoded structure of `c`, the elements satisfying the atomic formula `P(x)` form the
subset coded for `P`. -/
theorem setOf_realize_formula₁_eq_codeSet (P : L.Relations 1) (c : RelationalConfiguration L V) :
    {x : V | @Formula.Realize L V c.toStructure (Fin 1) (P.formula₁ (Term.var 0)) fun _ => x} =
      codeSet P c := by
  ext x
  simp only [mem_ofPred_eq, Formula.realize_rel₁, Term.realize_var, toStructure_relMap,
    mem_codeSet]

/-- The configurations in which exactly `k : ℕ∞` elements satisfy `P` are the models of the
`L_{ω₁ω}` sentence saying so, on every carrier. -/
@[simp]
theorem modelsOf_cardEq_formula₁ (P : L.Relations 1) (k : ℕ∞) :
    modelsOf (V := V) ((P.formula₁ (Term.var 0)).cardEq k) = {c | (codeSet P c).encard = k} := by
  ext c
  rw [mem_modelsOf, @Formula.realize_cardEq L V c.toStructure, setOf_realize_formula₁_eq_codeSet,
    mem_ofPred_eq]

/-- The configurations in which exactly `k : ℕ∞` elements fail `P` are the models of the
`L_{ω₁ω}` sentence saying so, on every carrier. -/
@[simp]
theorem modelsOf_cardEq_not_formula₁ (P : L.Relations 1) (k : ℕ∞) :
    modelsOf (V := V) ((P.formula₁ (Term.var 0)).not.cardEq k) =
      {c | (codeSet P c)ᶜ.encard = k} := by
  ext c
  rw [mem_modelsOf, @Formula.realize_cardEq L V c.toStructure]
  simp only [Formula.realize_not, ← compl_ofPred]
  rw [setOf_realize_formula₁_eq_codeSet, mem_ofPred_eq]

/-- **An explicit sentence for finitely many elements in a unary predicate.** On every carrier,
the configurations in which `P` holds of only finitely many elements are the models of the
negation of the `L_{ω₁ω}` sentence saying that infinitely many elements satisfy `P`. -/
theorem modelsOf_not_cardEq_top_formula₁ (P : L.Relations 1) :
    modelsOf (V := V) ((P.formula₁ (Term.var 0)).cardEq ⊤).not =
      {c | (codeSet P c).Finite} := by
  rw [modelsOf_not, modelsOf_cardEq_formula₁]
  ext c
  simp only [mem_compl_iff, mem_ofPred_eq, encard_eq_top_iff, not_infinite]

end TauCeti.RelationalConfiguration

/-! ### The language of one unary predicate -/

namespace TauCeti

/-- The relation symbols of the language of one unary predicate: a single unary symbol. -/
inductive UnaryPredicateRel : ℕ → Type
  | pred : UnaryPredicateRel 1

/-- The relational language with a single unary relation symbol. -/
@[expose] def unaryPredicateLanguage : Language := ⟨fun _ => Empty, UnaryPredicateRel⟩
  deriving IsRelational

/-- The unary relation symbol of `unaryPredicateLanguage`. -/
def unaryPredicateSymb : unaryPredicateLanguage.Relations 1 := UnaryPredicateRel.pred

/-- `unaryPredicateLanguage` has at most one relation symbol of each arity. In particular it has
countably many, so its coding space on a countable carrier is Polish. -/
instance (n : ℕ) : Subsingleton (unaryPredicateLanguage.Relations n) :=
  ⟨fun R S => by cases R; cases S; rfl⟩

/-- `unaryPredicateLanguage` has no nullary relation symbols. -/
instance : IsEmpty (unaryPredicateLanguage.Relations 0) :=
  ⟨by rintro ⟨⟩⟩

/-- `unaryPredicateLanguage` has no relation symbols of arity two or more. -/
instance (n : ℕ) : IsEmpty (unaryPredicateLanguage.Relations (n + 2)) :=
  ⟨by rintro ⟨⟩⟩

end TauCeti

namespace TauCeti.RelationalConfiguration

variable {V : Type w}

/-- Every atom of `unaryPredicateLanguage` is `P(v)` for its argument `v`. -/
theorem exists_eq_atom_unaryPredicateSymb (a : Atom unaryPredicateLanguage V) :
    ∃ v, a = atom unaryPredicateSymb ![v] := by
  obtain ⟨R, v, rfl⟩ := Atom.exists_eq_atom_of_unary a
  exact ⟨v, by rw [Subsingleton.elim R unaryPredicateSymb]⟩

/-- Configurations of `unaryPredicateLanguage` are determined by their coded subsets. -/
theorem codeSet_unaryPredicateSymb_injective :
    Function.Injective
      (codeSet unaryPredicateSymb : RelationalConfiguration unaryPredicateLanguage V → Set V) := by
  intro c d h
  ext a
  obtain ⟨v, rfl⟩ := exists_eq_atom_unaryPredicateSymb a
  rw [Bool.eq_iff_iff, ← mem_codeSet, ← mem_codeSet, h]

/-- **The coding space of one unary predicate is Cantor space**: a configuration of
`unaryPredicateLanguage` is the indicator of the elements satisfying the predicate, and every
indicator occurs. -/
noncomputable def unaryPredicateHomeomorph :
    RelationalConfiguration unaryPredicateLanguage V ≃ₜ (V → Bool) where
  toFun c v := c.eval (atom unaryPredicateSymb ![v])
  invFun f := mk (Function.extend (fun v => atom unaryPredicateSymb ![v]) f fun _ => false)
  left_inv c := ext fun a => by
    obtain ⟨v, rfl⟩ := exists_eq_atom_unaryPredicateSymb a
    rw [eval_mk, (atom_unary_injective _).extend_apply]
  right_inv f := funext fun v => by
    dsimp only
    rw [eval_mk, (atom_unary_injective _).extend_apply]
  continuous_toFun := continuous_pi fun v => continuous_eval _
  continuous_invFun := continuous_iff.2 fun a => by
    obtain ⟨v, rfl⟩ := exists_eq_atom_unaryPredicateSymb a
    simpa only [eval_mk, (atom_unary_injective _).extend_apply] using continuous_apply v

/-- The coordinate of a configuration at `v` is the truth value of the atom `P(v)`. -/
@[simp]
theorem unaryPredicateHomeomorph_apply (c : RelationalConfiguration unaryPredicateLanguage V)
    (v : V) : unaryPredicateHomeomorph c v = c.eval (atom unaryPredicateSymb ![v]) :=
  (rfl)

/-- The configuration with indicator `f` gives the atom `P(v)` the truth value `f v`. -/
@[simp]
theorem eval_unaryPredicateHomeomorph_symm (f : V → Bool) (v : V) :
    (unaryPredicateHomeomorph.symm f).eval (atom unaryPredicateSymb ![v]) = f v :=
  congrFun (unaryPredicateHomeomorph.apply_symm_apply f) v

/-- The configuration with indicator `f` codes the subset where `f` is true. -/
@[simp]
theorem codeSet_unaryPredicateHomeomorph_symm (f : V → Bool) :
    codeSet unaryPredicateSymb (unaryPredicateHomeomorph.symm f) = {v | f v = true} := by
  ext v
  simp

/-- Under `unaryPredicateHomeomorph`, the logic action permutes the coordinates of Cantor
space. -/
theorem unaryPredicateHomeomorph_perm_smul (σ : Equiv.Perm V)
    (c : RelationalConfiguration unaryPredicateLanguage V) :
    unaryPredicateHomeomorph (σ • c) = unaryPredicateHomeomorph c ∘ σ.symm := by
  funext v
  rw [unaryPredicateHomeomorph_apply, eval_perm_smul, Atom.map_atom_unary, Function.comp_apply,
    unaryPredicateHomeomorph_apply]

/-- Two codes of one predicate agree at level `k` exactly when both the sizes of their coded
subsets and the sizes of their complements agree after truncation at `k`. -/
theorem bfEquivSetoid_unaryPredicateLanguage_natCast_iff (k : ℕ)
    {c d : RelationalConfiguration unaryPredicateLanguage V} :
    bfEquivSetoid unaryPredicateLanguage V (k : Ordinal.{o}) c d ↔
      min (codeSet unaryPredicateSymb c).encard k = min (codeSet unaryPredicateSymb d).encard k ∧
      min (codeSet unaryPredicateSymb c)ᶜ.encard k =
        min (codeSet unaryPredicateSymb d)ᶜ.encard k := by
  let _ := uniqueOfSubsingleton unaryPredicateSymb
  rw [bfEquivSetoid_natCast_iff_of_unary, and_iff_right (fun R => isEmptyElim R)]
  simp only [Unique.forall_iff, Subsingleton.elim (default : unaryPredicateLanguage.Relations 1)
    unaryPredicateSymb]
  constructor
  · intro h
    exact ⟨by simpa only [mem_univ, iff_true, ofPred_mem_eq] using h univ,
      by simpa only [notMem_empty, iff_false, ← compl_ofPred, ofPred_mem_eq] using h ∅⟩
  · rintro ⟨hp, hn⟩ p
    by_cases h : unaryPredicateSymb ∈ p
    · simpa only [h, iff_true, ofPred_mem_eq] using hp
    · simpa only [h, iff_false, ← compl_ofPred, ofPred_mem_eq] using hn

/-- **Isomorphism of configurations of one unary predicate.** Two configurations are isomorphic
exactly when their coded subsets have the same cardinality and so do the complements of these. -/
theorem isoSetoid_unaryPredicateLanguage_iff
    {c d : RelationalConfiguration unaryPredicateLanguage V} :
    isoSetoid unaryPredicateLanguage V c d ↔
      #(codeSet unaryPredicateSymb c) = #(codeSet unaryPredicateSymb d) ∧
        #↥(codeSet unaryPredicateSymb c)ᶜ = #↥(codeSet unaryPredicateSymb d)ᶜ := by
  rw [isoSetoid_iff_exists_perm_smul_eq]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [codeSet_perm_smul, ← smul_set_compl, mk_smul_set, mk_smul_set]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    classical
    set s := codeSet unaryPredicateSymb c
    set t := codeSet unaryPredicateSymb d
    obtain ⟨e₁⟩ := Cardinal.eq.1 h₁
    obtain ⟨e₂⟩ := Cardinal.eq.1 h₂
    -- Glue the bijection between the subsets with the one between their complements.
    let σ : Equiv.Perm V := Equiv.subtypeCongr e₁ e₂
    have hs : ∀ v ∈ s, σ v ∈ t := fun v hv =>
      Equiv.subtypeCongr_apply_of_pos e₁ e₂ hv ▸ (e₁ ⟨v, hv⟩).property
    have hsc : ∀ v ∉ s, σ v ∉ t := fun v hv =>
      Equiv.subtypeCongr_apply_of_neg e₁ e₂ hv ▸ (e₂ ⟨v, hv⟩).property
    refine ⟨σ, codeSet_unaryPredicateSymb_injective ?_⟩
    ext w
    rw [mem_codeSet_perm_smul]
    refine ⟨fun hu => σ.apply_symm_apply w ▸ hs _ hu, fun hw => ?_⟩
    by_contra hu
    exact hsc _ hu (by rwa [σ.apply_symm_apply])

/-- **Isomorphism of configurations of one unary predicate on a countable carrier.** Two
configurations are isomorphic exactly when as many elements satisfy the predicate in both, and as
many fail it, counted in `ℕ∞`. -/
theorem isoSetoid_unaryPredicateLanguage_iff_encard [Countable V]
    {c d : RelationalConfiguration unaryPredicateLanguage V} :
    isoSetoid unaryPredicateLanguage V c d ↔
      (codeSet unaryPredicateSymb c).encard = (codeSet unaryPredicateSymb d).encard ∧
        (codeSet unaryPredicateSymb c)ᶜ.encard = (codeSet unaryPredicateSymb d)ᶜ.encard := by
  -- Two countable cardinalities agree exactly when their images in `ℕ∞` do.
  simp only [isoSetoid_unaryPredicateLanguage_iff, ← ENat.card_coe_set_eq, ← toENat_mk,
    toENat_eq_iff_of_le_aleph0 mk_le_aleph0 mk_le_aleph0]

/-- **The isomorphism classes of one unary predicate are model classes of explicit sentences.**
On a countable carrier, the configurations isomorphic to `c` are the models of the `L_{ω₁ω}`
sentence saying that as many elements satisfy the predicate as in `c`, and as many fail it. -/
theorem setOf_isoSetoid_unaryPredicateLanguage_eq_modelsOf [Countable V]
    (c : RelationalConfiguration unaryPredicateLanguage V) :
    {d | isoSetoid unaryPredicateLanguage V c d} =
      modelsOf ((unaryPredicateSymb.formula₁ (Term.var 0)).cardEq
          (codeSet unaryPredicateSymb c).encard ⊓
        (unaryPredicateSymb.formula₁ (Term.var 0)).not.cardEq
          (codeSet unaryPredicateSymb c)ᶜ.encard) := by
  ext d
  rw [modelsOf_inf, modelsOf_cardEq_formula₁, modelsOf_cardEq_not_formula₁, mem_ofPred_eq,
    isoSetoid_unaryPredicateLanguage_iff_encard]
  exact and_congr eq_comm eq_comm

/-- On every carrier, the configurations of one unary predicate realize, as the numbers of
elements satisfying and failing the predicate, exactly the pairs in `ℕ∞` adding up to the
cardinality of the carrier. -/
theorem range_encard_codeSet_unaryPredicateSymb :
    range (fun c : RelationalConfiguration unaryPredicateLanguage V =>
      ((codeSet unaryPredicateSymb c).encard, (codeSet unaryPredicateSymb c)ᶜ.encard)) =
      {p : ℕ∞ × ℕ∞ | p.1 + p.2 = ENat.card V} := by
  classical
  ext ⟨m, n⟩
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    exact encard_add_encard_compl _
  · obtain ⟨s, hs, hsc⟩ := exists_encard_eq_and_encard_compl_eq_iff.2 h
    refine ⟨unaryPredicateHomeomorph.symm fun v => decide (v ∈ s), ?_⟩
    simp only [codeSet_unaryPredicateHomeomorph_symm, decide_eq_true_eq, ofPred_mem_eq, hs, hsc]

/-- **Classification of configurations of one unary predicate up to isomorphism.** On a countable
carrier, the isomorphism class of a configuration is determined by the numbers, in `ℕ∞`, of
elements satisfying and failing the predicate, and every pair adding up to the cardinality of the
carrier occurs. -/
noncomputable def quotientIsoSetoidUnaryPredicateLanguageEquiv [Countable V] :
    Quotient (isoSetoid unaryPredicateLanguage V) ≃ {p : ℕ∞ × ℕ∞ // p.1 + p.2 = ENat.card V} :=
  (Quotient.congrRight fun _ _ =>
      isoSetoid_unaryPredicateLanguage_iff_encard.trans Prod.mk_inj.symm).trans
    ((Setoid.quotientKerEquivRange _).trans
      (equivOfEq range_encard_codeSet_unaryPredicateSymb))

/-- The class of a configuration corresponds to the numbers of elements satisfying and failing
the predicate. -/
@[simp]
theorem quotientIsoSetoidUnaryPredicateLanguageEquiv_mk [Countable V]
    (c : RelationalConfiguration unaryPredicateLanguage V) :
    quotientIsoSetoidUnaryPredicateLanguageEquiv ⟦c⟧ =
      ⟨((codeSet unaryPredicateSymb c).encard, (codeSet unaryPredicateSymb c)ᶜ.encard),
        encard_add_encard_compl _⟩ :=
  (rfl)

/-- On a countable carrier there are only countably many isomorphism classes of configurations
of one unary predicate. -/
instance countable_quotient_isoSetoid_unaryPredicateLanguage [Countable V] :
    Countable (Quotient (isoSetoid unaryPredicateLanguage V)) :=
  quotientIsoSetoidUnaryPredicateLanguageEquiv.injective.countable

/-- On a countable carrier, only countably many configurations of one unary predicate have a finite
coded subset. -/
theorem countable_setOf_finite_codeSet_unaryPredicateSymb [Countable V] :
    {c : RelationalConfiguration unaryPredicateLanguage V |
      (codeSet unaryPredicateSymb c).Finite}.Countable :=
  Countable.ofPred_finite.preimage codeSet_unaryPredicateSymb_injective

/-- **The isomorphism classes with finitely many elements in the predicate.** A configuration
whose coded subset is finite is isomorphic to exactly the configurations whose coded subset is
finite of the same size. -/
theorem isoSetoid_unaryPredicateLanguage_iff_of_finite
    {c d : RelationalConfiguration unaryPredicateLanguage V}
    (hc : (codeSet unaryPredicateSymb c).Finite) :
    isoSetoid unaryPredicateLanguage V c d ↔
      (codeSet unaryPredicateSymb d).Finite ∧
        (codeSet unaryPredicateSymb d).ncard = (codeSet unaryPredicateSymb c).ncard := by
  rw [isoSetoid_unaryPredicateLanguage_iff]
  constructor
  · rintro ⟨h₁, -⟩
    have hd := mk_set_lt_aleph0_iff.1 (h₁ ▸ mk_set_lt_aleph0_iff.2 hc)
    refine ⟨hd, Nat.cast_injective (R := Cardinal) ?_⟩
    rw [cast_ncard hd, cast_ncard hc, h₁]
  · rintro ⟨hd, hn⟩
    have h₁ : #(codeSet unaryPredicateSymb c) = #(codeSet unaryPredicateSymb d) := by
      rw [← cast_ncard hc, ← cast_ncard hd, hn]
    refine ⟨h₁, ?_⟩
    -- Finite subsets of the same size have complements of the same size.
    rcases finite_or_infinite V with _ | _
    · exact mk_compl_eq_mk_compl_finite_same h₁
    · exact mk_compl_eq_mk_compl_infinite
        ((mk_set_lt_aleph0_iff.2 hc).trans_le (aleph0_le_mk V))
        ((mk_set_lt_aleph0_iff.2 hd).trans_le (aleph0_le_mk V))

/-- **Bounded Scott height.** Every configuration of one unary predicate has Scott height at most
`ω`. -/
theorem scottHeight_toStructure_unaryPredicateLanguage_le_omega0
    (c : RelationalConfiguration unaryPredicateLanguage V) :
    @scottHeight unaryPredicateLanguage _ V c.toStructure ≤ ω :=
  @scottHeight_le_omega0_of_unary unaryPredicateLanguage _ _ V c.toStructure

/-! ### Position in the Borel reducibility order -/

variable [Countable V]

/-- **Isomorphism of configurations of one unary predicate is smooth** on a countable carrier: it
has countably many classes, each Borel. -/
theorem isSmooth_isoSetoid_unaryPredicateLanguage :
    (isoSetoid unaryPredicateLanguage V).IsSmooth :=
  Setoid.isSmooth_of_countable_quotient measurableSet_setOf_isoSetoid_left

/-- Isomorphism of configurations of one unary predicate on a countable carrier is Borel reducible
to `E₀`, through equality on Cantor space. -/
theorem borelReducible_isoSetoid_unaryPredicateLanguage_eZero :
    (isoSetoid unaryPredicateLanguage V).BorelReducible eZero :=
  (Setoid.isSmooth_def.1 isSmooth_isoSetoid_unaryPredicateLanguage).trans borelReducible_bot_eZero

/-- `E₀` is not Borel reducible to isomorphism of configurations of one unary predicate on a
countable carrier, which is smooth. -/
theorem not_borelReducible_eZero_isoSetoid_unaryPredicateLanguage :
    ¬ eZero.BorelReducible (isoSetoid unaryPredicateLanguage V) :=
  fun h => not_isSmooth_of_borelReducible_eZero h isSmooth_isoSetoid_unaryPredicateLanguage

/-- Isomorphism on a Borel complete class is not Borel reducible to isomorphism of configurations
of one unary predicate on a countable carrier: it would be smooth. -/
theorem not_borelReducible_classIso_isoSetoid_unaryPredicateLanguage {L : Language.{u, v}}
    [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)} (hK : BorelComplete K) :
    ¬ (classIso K).BorelReducible (isoSetoid unaryPredicateLanguage V) :=
  fun h => not_isSmooth_classIso_of_borelComplete hK
    (h.isSmooth isSmooth_isoSetoid_unaryPredicateLanguage)

/-- No class of configurations of one unary predicate on `ℕ` is Borel complete. -/
theorem not_borelComplete_unaryPredicateLanguage
    (K : Set (RelationalConfiguration unaryPredicateLanguage ℕ)) : ¬ BorelComplete K :=
  fun hK => not_borelReducible_classIso_isoSetoid_unaryPredicateLanguage hK
    (Setoid.borelReducible_comap measurable_subtypeVal _)

end TauCeti.RelationalConfiguration
