/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.OrderedGroup.Theory
public import TauCeti.ModelTheory.ModelCompleteness
public import TauCeti.ModelTheory.Scott.NatPredicate
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.QuantifierElimination.Embeddings

/-!
# Presburger quantifier elimination and completeness for `ℤ`-groups

This file expands the language `TauCeti.orderedGroup` of ordered groups to the Presburger language
`TauCeti.zGroupLang` by adding a constant symbol `TauCeti.piConst` for the least element greater
than `1` and, for every `n : ℕ`, a unary divisibility predicate `TauCeti.dvdRel n` interpreted as
`∃ y, y ^ n = x`. In this language, the theory `FirstOrder.Language.Theory.presburgerGroup` of
`ℤ`-groups eliminates quantifiers (Presburger, 1929; Marker, §3.1, Corollary 3.1.21).

## Main definitions

* `TauCeti.zGroupLang`: the Presburger expansion of `TauCeti.orderedGroup` with `TauCeti.piConst`
  and `TauCeti.dvdRel n`.
* `TauCeti.zGroupStructure`: the `zGroupLang`-structure of a type with group operations, an order,
  a power operation, and a chosen element `ϖ`, with `TauCeti.intZGroupStructure` specializing it
  to `Multiplicative ℤ` and `ϖ = Multiplicative.ofAdd 1`.
* `FirstOrder.Language.Theory.presburgerGroup`: the theory of `ℤ`-groups in `TauCeti.zGroupLang`.
* `TauCeti.zGroupIntEmbedding`: the prime embedding of `Multiplicative ℤ` into an ordered abelian
  group with a least element `ϖ > 1`, unique by `TauCeti.eq_zGroupIntEmbedding`.

## Main results

* `FirstOrder.Language.Term.exists_realize_zGroupStructure_eq_lift_mul_zpow` and
  `FirstOrder.Language.Term.exists_realize_zGroupStructure_le_iff`: normalization of
  `zGroupLang`-terms and inequalities in parameters `α` and one distinguished variable `none`.
* `FirstOrder.Language.BoundedFormula.IsQF.exists_finset_realize_zGroupStructure_iff`: the truth of
  a quantifier-free `zGroupLang`-formula in parameters `α` and one further variable is determined,
  uniformly in partially ordered abelian groups with right-monotone multiplication, by finitely many
  inequalities and power conditions.
* `FirstOrder.Language.Theory.hasQuantifierElimination_presburgerGroup`: quantifier elimination for
  `Theory.presburgerGroup` in `zGroupLang`.
* `FirstOrder.Language.Theory.isModelComplete_presburgerGroup`: model completeness of
  `Theory.presburgerGroup`.
* `FirstOrder.Language.Theory.isComplete_presburgerGroup` and
  `FirstOrder.Language.Theory.isComplete_zGroup`: completeness of the theories of `ℤ`-groups in
  `zGroupLang` and in `orderedGroup` (Robinson–Zakon, Theorem 4.4).
* `FirstOrder.Language.Theory.hasQuantifierElimination_completeTheory_multiplicative_int`: the
  complete theory of `Multiplicative ℤ` in `zGroupLang` eliminates quantifiers.
* `FirstOrder.Language.Theory.not_isModelComplete_zGroup`: in `orderedGroup` alone, the theory of
  `ℤ`-groups is not model complete.
* `TauCeti.OrderedGroup.elementarilyEquivalent_multiplicative_int_iff`: an ordered abelian group
  is elementarily equivalent to `Multiplicative ℤ` exactly when it is a `ℤ`-group (Robinson–Zakon,
  Theorem 4.7).
* `TauCeti.OrderedGroup.elementarilyEquivalent_multiplicative_rat_lex_int`:
  `Multiplicative (ℚ ×ₗ ℤ)` is elementarily equivalent to `Multiplicative ℤ` as an ordered group.
* `TauCeti.OrderedGroup.zGroupIntElementaryEmbedding`: the prime embedding of `Multiplicative ℤ`
  into any `ℤ`-group is elementary in `zGroupLang`, unique by
  `TauCeti.OrderedGroup.eq_zGroupIntElementaryEmbedding`.

## The elimination

In a `ℤ`-group with chosen least element `ϖ > 1`, every term of `zGroupLang` in parameters `x`
and one variable `b` evaluates to `g(ϖ, x) * b ^ k` for a word `g` in `Option α` and an integer
`k`. A quantifier-free formula in `(x, b)` therefore reduces to finitely many inequalities
`g(ϖ, x) * b ^ k ≤ 1` and power conditions `∃ y, y ^ m = g(ϖ, x) * b ^ k`. By
`TauCeti.IsPresburgerGroup.exists_forall_mul_zpow_le_one_and_pow_eq_iff`, the witness-transfer
criterion `FirstOrder.Language.Theory.hasQuantifierElimination_of_exists_realize_of_embeddings`
gives quantifier elimination. The elimination and completeness proofs adapt
`FirstOrder.Language.Theory.hasQuantifierElimination_doag` from
`TauCeti.ModelTheory.Algebra.OrderedGroup.Divisible`.

## References

* M. Presburger, *Über die Vollständigkeit eines gewissen Systems der Arithmetik ganzer Zahlen,
  in welchem die Addition als einzige Operation hervortritt*, Comptes Rendus du I Congrès des
  Mathématiciens des Pays Slaves, Warsaw, 1929.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  §3.1, Corollary 3.1.21.
* A. Robinson and E. Zakon, *Elementary properties of ordered abelian groups*, Trans. Amer. Math.
  Soc. 96 (1960), 222–236, Definition 3.3, Theorems 4.4 and 4.7.
-/

public section

universe u w

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- The Presburger expansion of `orderedGroup`: a constant `ϖ` and unary predicates `Dₙ(x)`
interpreted as `∃ y, y ^ n = x`. -/
abbrev zGroupLang : Language := orderedGroup.sum ⟨Language.constantsOnFunc Unit, NatPredicateRel⟩

/-- The constant symbol `ϖ` of `zGroupLang`. -/
abbrev piConst : zGroupLang.Constants := .inr ()

/-- The unary divisibility predicate `Dₙ` of `zGroupLang`. -/
abbrev dvdRel (n : ℕ) : zGroupLang.Relations 1 := .inr (.pred n)

/-- `zGroupLang` has a constant symbol (`piConst`). -/
instance : Nonempty zGroupLang.Constants := ⟨piConst⟩

/-- `zGroupLang` inherits its order symbol `≤` from `orderedGroup`. -/
instance : zGroupLang.IsOrdered := ⟨LHom.sumInl.onRelation leSymb⟩

/-- The `zGroupLang`-structure of a type with group operations, an order, a natural power, and a
chosen element `ϖ`. -/
@[instance_reducible]
def zGroupStructure (Γ : Type*) [One Γ] [Inv Γ] [Mul Γ] [LE Γ] [Pow Γ ℕ] (ϖ : Γ) :
    zGroupLang.Structure Γ :=
  @sumStructure orderedGroup ⟨Language.constantsOnFunc Unit, NatPredicateRel⟩ Γ
    (orderedGroupStructure Γ)
    { funMap := (constantsOn.structure fun _ : Unit => ϖ).funMap
      RelMap := fun {n} r x => match n, r with | _, .pred k => ∃ y : Γ, y ^ k = x 0 }

section StructureAPI

variable {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [LE Γ] [Pow Γ ℕ] (ϖ : Γ)

/-- Along `LHom.sumInl`, `zGroupStructure Γ ϖ` expands `orderedGroupStructure Γ`. -/
theorem zGroupStructure_isExpansionOn :
    @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ
      (orderedGroupStructure Γ) (zGroupStructure Γ ϖ) := by
  infer_instance

/-- The `orderedGroup` function symbols in `zGroupStructure Γ ϖ` are those of
`orderedGroupStructure Γ`. -/
@[simp]
theorem zGroupStructure_funMap_inl {n : ℕ} (f : orderedGroup.Functions n) :
    @Structure.funMap zGroupLang Γ (zGroupStructure Γ ϖ) n (.inl f) =
      @Structure.funMap orderedGroup Γ (orderedGroupStructure Γ) n f := by
  exact Eq.refl _

/-- The constant symbol `piConst` denotes `ϖ` in `zGroupStructure Γ ϖ`. -/
@[simp]
theorem zGroupStructure_funMap_pi (xs : Fin 0 → Γ) :
    @Structure.funMap zGroupLang Γ (zGroupStructure Γ ϖ) 0 piConst xs = ϖ :=
  (rfl)

/-- The constant coercion of `piConst` in `zGroupStructure Γ ϖ` is `ϖ`. -/
@[simp]
theorem zGroupStructure_constantMap_pi :
    @FirstOrder.Language.constantMap zGroupLang Γ (zGroupStructure Γ ϖ) piConst = ϖ :=
  (rfl)

/-- The `orderedGroup` relation symbols in `zGroupStructure Γ ϖ` are those of
`orderedGroupStructure Γ`. -/
@[simp]
theorem zGroupStructure_relMap_inl {n : ℕ} (r : orderedGroup.Relations n) :
    @Structure.RelMap zGroupLang Γ (zGroupStructure Γ ϖ) n (.inl r) =
      @Structure.RelMap orderedGroup Γ (orderedGroupStructure Γ) n r := by
  exact Eq.refl _

/-- The predicate `dvdRel k` holds of `x` in `zGroupStructure Γ ϖ` exactly when `x 0` is a
`k`-th power. -/
@[simp]
theorem zGroupStructure_relMap_dvd (k : ℕ) (x : Fin 1 → Γ) :
    @Structure.RelMap zGroupLang Γ (zGroupStructure Γ ϖ) 1 (dvdRel k) x ↔
      ∃ y : Γ, y ^ k = x 0 :=
  Iff.rfl

/-- The symbol `≤` denotes the order of `Γ` in `zGroupStructure Γ ϖ`. -/
instance orderedStructure_zGroupStructure :
    @OrderedStructure zGroupLang Γ _ _ (zGroupStructure Γ ϖ) :=
  @OrderedStructure.mk zGroupLang Γ _ _ (zGroupStructure Γ ϖ) fun xs => by
    let := orderedGroupStructure Γ
    exact (congrFun (zGroupStructure_relMap_inl ϖ leSymb) xs).to_iff.trans (relMap_leSymb xs)

/-- A `zGroupLang`-structure is `zGroupStructure Γ ϖ` as soon as its symbols denote the operations,
order, chosen constant `ϖ`, and `n`-th power predicates of `Γ`. -/
theorem zGroupStructure_eq [S : zGroupLang.Structure Γ]
    (one : (1 : Γ) = Structure.funMap (L := zGroupLang) (Sum.inl (Sum.inl Group.oneFunc)) ![])
    (inv : ∀ x : Γ,
      x⁻¹ = Structure.funMap (L := zGroupLang) (Sum.inl (Sum.inl Group.invFunc)) ![x])
    (mul : ∀ x y : Γ,
      x * y = Structure.funMap (L := zGroupLang) (Sum.inl (Sum.inl Group.mulFunc)) ![x, y])
    (le : ∀ x y : Γ, x ≤ y ↔ Structure.RelMap (leSymb : zGroupLang.Relations 2) ![x, y])
    (pi : ϖ = Structure.funMap (L := zGroupLang) piConst ![])
    (dvd : ∀ (k : ℕ) (x : Γ),
      (∃ y : Γ, y ^ k = x) ↔ Structure.RelMap (dvdRel k : zGroupLang.Relations 1) ![x]) :
    zGroupStructure Γ ϖ = S := by
  let L' : Language := ⟨Language.constantsOnFunc Unit, NatPredicateRel⟩
  let Sₗ : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  have hsum :
      @sumStructure orderedGroup L' Γ Sₗ ((LHom.sumInr : L' →ᴸ zGroupLang).reduct Γ) = S :=
    @LHom.sumStructure_reduct_sumInr_eq orderedGroup L' Γ Sₗ S
      (LHom.isExpansionOn_reduct (LHom.sumInl : orderedGroup →ᴸ zGroupLang) Γ)
  have hleft : orderedGroupStructure Γ = Sₗ :=
    orderedGroupStructure_eq (S := Sₗ) one inv mul le
  rw [zGroupStructure]
  refine (congrArg₂ (@sumStructure orderedGroup L' Γ) hleft ?_).trans hsum
  apply Language.Structure.ext
  · funext n f xs
    cases n with
    | zero =>
      cases f
      exact pi.trans (congrArg _ (Subsingleton.elim _ _))
    | succ _ => exact PEmpty.elim f
  · funext n r xs
    cases r with
    | pred k =>
      refine propext ((dvd k (xs 0)).trans (iff_of_eq (congrArg _ ?_)))
      exact funext fun i => by fin_cases i; rfl

end StructureAPI

/-- The canonical `zGroupLang`-structure on `Multiplicative ℤ`, with
`ϖ = Multiplicative.ofAdd 1`. -/
@[instance_reducible]
def intZGroupStructure : zGroupLang.Structure (Multiplicative ℤ) :=
  zGroupStructure (Multiplicative ℤ) (Multiplicative.ofAdd 1)

/-- `intZGroupStructure` is `zGroupStructure (Multiplicative ℤ) (Multiplicative.ofAdd 1)`. -/
theorem intZGroupStructure_def :
    intZGroupStructure = zGroupStructure (Multiplicative ℤ) (Multiplicative.ofAdd 1) :=
  (rfl)

/-- A word in `Option α` realized as a term of `zGroupLang` over `α`, sending `none` to
`piConst` and `some a` to the variable `a`. -/
private noncomputable def wordTermOption {α : Type*} (g : FreeGroup (Option α)) :
    zGroupLang.Term (α ⊕ Fin 0) :=
  (LHom.sumInl.onTerm (LHom.sumInl.onTerm (Language.group.wordTerm g))).subst fun
    | none => piConst.term
    | some a => Term.var (.inl a)

/-- `wordTermOption g` evaluates to `FreeGroup.lift (Option.elim' ϖ v) g` in
`zGroupStructure Γ ϖ`. -/
private theorem realize_wordTermOption {α : Type*} {Γ : Type u} [Group Γ] [LE Γ] (ϖ : Γ)
    (v : α → Γ) (g : FreeGroup (Option α)) :
    @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _ (Sum.elim v default)
        (wordTermOption g) = FreeGroup.lift (Option.elim' ϖ v) g := by
  let := Group.structureOfGroup Γ
  let := orderedGroupStructure Γ
  let := zGroupStructure Γ ϖ
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  have := zGroupStructure_isExpansionOn ϖ (Γ := Γ)
  rw [wordTermOption, Term.realize_subst, LHom.realize_onTerm, LHom.realize_onTerm,
    Language.group.realize_wordTerm]
  congr 1
  ext o
  cases o <;> simp

section PrimeEmbeddings

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- The prime `zGroupLang`-embedding `Multiplicative ℤ ↪[zGroupLang] Γ` sending
`ofAdd m ↦ ϖ ^ m`, for any least element `ϖ > 1` of an ordered abelian group `Γ`. -/
def zGroupIntEmbedding (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    @Embedding zGroupLang (Multiplicative ℤ) Γ intZGroupStructure (zGroupStructure Γ ϖ) :=
  letI := intZGroupStructure
  letI := zGroupStructure Γ ϖ
  { toFun := orderedGroupIntEmbedding Γ hϖ.1
    inj' := (orderedGroupIntEmbedding Γ hϖ.1).injective
    map_fun' := fun {n} f xs => by
      rcases f with f | f
      · rw [zGroupStructure_funMap_inl, zGroupStructure_funMap_inl]
        exact (orderedGroupIntEmbedding Γ hϖ.1).map_fun' f xs
      · cases n with
        | zero =>
          cases f
          rw [intZGroupStructure_def, zGroupStructure_funMap_pi, zGroupStructure_funMap_pi,
            orderedGroupIntEmbedding_apply, toAdd_ofAdd, zpow_one]
        | succ _ => exact PEmpty.elim f
    map_rel' := fun {n} r xs => by
      rcases r with r | r
      · rw [zGroupStructure_relMap_inl, zGroupStructure_relMap_inl]
        exact (orderedGroupIntEmbedding Γ hϖ.1).map_rel' r xs
      · cases r with
        | pred k =>
          have hxs : xs 0 = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd (xs 0) := by
            simpa only [MonoidHom.id_apply] using
              (MonoidHom.id (Multiplicative ℤ)).apply_mint _ (xs 0)
          rw [intZGroupStructure_def, zGroupStructure_relMap_dvd, zGroupStructure_relMap_dvd]
          simp only [Function.comp_apply]
          rw [orderedGroupIntEmbedding_apply,
            hϖ.exists_pow_eq_zpow_iff_dvd k (Multiplicative.toAdd (xs 0))]
          conv_rhs => rw [hxs]
          rw [isLeast_one_lt_multiplicative_int.exists_pow_eq_zpow_iff_dvd k
            (Multiplicative.toAdd (xs 0))] }

/-- The prime `zGroupLang`-embedding into `Γ` sends `x` to `ϖ ^ x.toAdd`. -/
@[simp]
theorem zGroupIntEmbedding_apply (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (x : Multiplicative ℤ) :
    letI := intZGroupStructure
    letI := zGroupStructure Γ ϖ
    (zGroupIntEmbedding Γ hϖ) x = ϖ ^ Multiplicative.toAdd x :=
  orderedGroupIntEmbedding_apply Γ hϖ.1 x

/-- Every `zGroupLang`-embedding from `Multiplicative ℤ` into `zGroupStructure Γ ϖ` agrees with
`zGroupIntEmbedding Γ hϖ`. -/
theorem eq_zGroupIntEmbedding (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ)
    (e : @Embedding zGroupLang (Multiplicative ℤ) Γ intZGroupStructure (zGroupStructure Γ ϖ)) :
    e = zGroupIntEmbedding Γ hϖ := by
  let := intZGroupStructure
  let := zGroupStructure Γ ϖ
  let e' : Multiplicative ℤ ↪[orderedGroup] Γ :=
    { toFun := e
      inj' := e.injective
      map_fun' := fun f xs => by
        rw [← zGroupStructure_funMap_inl (Multiplicative.ofAdd 1) f, ← intZGroupStructure_def,
          ← zGroupStructure_funMap_inl ϖ f]
        exact e.map_fun' (.inl f) xs
      map_rel' := fun r xs => by
        rw [← zGroupStructure_relMap_inl (Multiplicative.ofAdd 1) r, ← intZGroupStructure_def,
          ← zGroupStructure_relMap_inl ϖ r]
        exact e.map_rel' (.inl r) xs }
  have he'_apply (x : Multiplicative ℤ) : e' x = e x := rfl
  have hpi : e' (Multiplicative.ofAdd 1) = ϖ := by
    rw [he'_apply]
    simpa only [intZGroupStructure_def, zGroupStructure_constantMap_pi] using
      e.map_constants piConst
  have he' := eq_orderedGroupIntEmbedding Γ hϖ.1 e' hpi
  refine Embedding.ext fun x => ?_
  rw [← he'_apply x, he', orderedGroupIntEmbedding_apply]
  exact (zGroupIntEmbedding_apply Γ hϖ x).symm

end PrimeEmbeddings

namespace OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula

/-- The sentence of `zGroupLang` asserting that the constant `ϖ` is the least element greater
than `1`. -/
def piIsLeastSentence : zGroupLang.Sentence :=
  ∃' ((&0 =' piConst.term) ⊓ LHom.sumInl.onBoundedFormula isLeastOneLtFormula)

/-- Defining formula for `piIsLeastSentence`. -/
theorem piIsLeastSentence_def :
    piIsLeastSentence =
      ∃' ((&0 =' piConst.term) ⊓ LHom.sumInl.onBoundedFormula isLeastOneLtFormula) :=
  (rfl)

/-- The sentence of `zGroupLang` asserting that `Dₙ(x)` holds exactly when `x` is an `n`-th
power. -/
noncomputable def dvdAxiomSentence (n : ℕ) : zGroupLang.Sentence :=
  ∀' ((dvdRel n).boundedFormula₁ &0 ⇔
    ∃' (LHom.sumInl.onTerm (LHom.sumInl.onTerm
      (Language.group.wordTerm (FreeGroup.of (Sum.inr 1) ^ n))) =' &0))

/-- Defining formula for `dvdAxiomSentence`. -/
theorem dvdAxiomSentence_def (n : ℕ) :
    dvdAxiomSentence n =
      ∀' ((dvdRel n).boundedFormula₁ &0 ⇔
        ∃' (LHom.sumInl.onTerm (LHom.sumInl.onTerm
          (Language.group.wordTerm (FreeGroup.of (Sum.inr 1) ^ n))) =' &0)) :=
  (rfl)

end OrderedGroup

end TauCeti

namespace FirstOrder.Language.Theory

open TauCeti TauCeti.OrderedGroup

/-- The theory of `ℤ`-groups in the Presburger language `zGroupLang`: the `orderedGroup` axioms
for `ℤ`-groups, the axiom that `piConst` is the least element greater than `1`, and the defining
axioms for every divisibility predicate `dvdRel n`. -/
noncomputable def presburgerGroup : zGroupLang.Theory :=
  LHom.sumInl.onTheory Theory.zGroup ∪ {piIsLeastSentence} ∪ Set.range dvdAxiomSentence

/-- The axioms of `Theory.presburgerGroup`. -/
theorem presburgerGroup_def :
    presburgerGroup = LHom.sumInl.onTheory Theory.zGroup ∪ {piIsLeastSentence} ∪
      Set.range dvdAxiomSentence :=
  (rfl)

/-- Membership in `Theory.presburgerGroup` decomposes into the three axiom sources. -/
theorem mem_presburgerGroup_iff {φ : zGroupLang.Sentence} :
    φ ∈ presburgerGroup ↔
      φ ∈ LHom.sumInl.onTheory Theory.zGroup ∨ φ = piIsLeastSentence ∨
        ∃ n : ℕ, dvdAxiomSentence n = φ := by
  simp only [presburgerGroup_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_range, or_assoc]

/-- The `orderedGroup` axioms of `ℤ`-groups lie in `Theory.presburgerGroup` along
`LHom.sumInl`. -/
theorem onTheory_zGroup_subset_presburgerGroup :
    LHom.sumInl.onTheory Theory.zGroup ⊆ presburgerGroup := by
  rw [presburgerGroup_def]
  exact Set.subset_union_left.trans Set.subset_union_left

/-- The axiom `piIsLeastSentence` belongs to `Theory.presburgerGroup`. -/
theorem piIsLeastSentence_mem_presburgerGroup : piIsLeastSentence ∈ presburgerGroup := by
  rw [presburgerGroup_def]
  exact Set.subset_union_left (Set.subset_union_right (Set.mem_singleton _))

/-- Every divisibility axiom `dvdAxiomSentence n` belongs to `Theory.presburgerGroup`. -/
theorem dvdAxiomSentence_mem_presburgerGroup (n : ℕ) : dvdAxiomSentence n ∈ presburgerGroup := by
  rw [presburgerGroup_def]
  exact Set.subset_union_right (Set.mem_range_self n)

end FirstOrder.Language.Theory

namespace TauCeti.OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula Structure

section Realize

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- In any `zGroupLang`-structure expanding `orderedGroupStructure Γ`, `piIsLeastSentence` holds
exactly when `(piConst : Γ)` is the least element greater than `1`. -/
theorem realize_piIsLeastSentence_iff {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [Preorder Γ]
    [S : zGroupLang.Structure Γ]
    [hS : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ (orderedGroupStructure Γ) S] :
    Γ ⊨ piIsLeastSentence ↔ IsLeast {γ : Γ | 1 < γ} (piConst : Γ) := by
  let := orderedGroupStructure Γ
  simp [piIsLeastSentence, Sentence.Realize, Formula.Realize, realize_ex, realize_inf,
    realize_bdEqual, Term.realize_constants, LHom.realize_onBoundedFormula,
    realize_isLeastOneLtFormula, Fin.snoc]

/-- In any `zGroupLang`-structure expanding `orderedGroupStructure Γ`, `dvdAxiomSentence n` holds
exactly when `dvdRel n` characterizes `n`-th powers in `Γ`. -/
theorem realize_dvdAxiomSentence_iff {Γ : Type*} [Group Γ] [LE Γ]
    [S : zGroupLang.Structure Γ]
    [hS : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ (orderedGroupStructure Γ) S]
    (n : ℕ) :
    Γ ⊨ dvdAxiomSentence n ↔
      ∀ x : Γ, Structure.RelMap (dvdRel n : zGroupLang.Relations 1) ![x] ↔
        ∃ y : Γ, y ^ n = x := by
  let := orderedGroupStructure Γ
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  simp [dvdAxiomSentence, Sentence.Realize, Formula.Realize, realize_all, realize_iff, realize_ex,
    realize_rel₁, realize_bdEqual, LHom.realize_onTerm, Fin.snoc]

/-- In `zGroupStructure Γ ϖ`, `piIsLeastSentence` holds exactly when `ϖ` is the least element
greater than `1`. -/
@[simp]
theorem realize_piIsLeastSentence {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [Preorder Γ] [Pow Γ ℕ]
    (ϖ : Γ) :
    @Sentence.Realize zGroupLang Γ (zGroupStructure Γ ϖ) piIsLeastSentence ↔
      IsLeast {γ : Γ | 1 < γ} ϖ := by
  let := zGroupStructure Γ ϖ
  have := zGroupStructure_isExpansionOn ϖ (Γ := Γ)
  rw [realize_piIsLeastSentence_iff, zGroupStructure_constantMap_pi]

/-- In `zGroupStructure Γ ϖ`, every divisibility axiom `dvdAxiomSentence n` holds. -/
@[simp]
theorem realize_dvdAxiomSentence {Γ : Type*} [Group Γ] [LE Γ] (ϖ : Γ) (n : ℕ) :
    @Sentence.Realize zGroupLang Γ (zGroupStructure Γ ϖ) (dvdAxiomSentence n) := by
  let := zGroupStructure Γ ϖ
  have := zGroupStructure_isExpansionOn ϖ (Γ := Γ)
  exact (realize_dvdAxiomSentence_iff n).2 fun x => zGroupStructure_relMap_dvd ϖ n ![x]

end Realize

section Models

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- An ordered abelian group with a chosen element `ϖ` models `Theory.presburgerGroup` in
`zGroupStructure Γ ϖ` exactly when it is a `ℤ`-group and `ϖ` is its least element greater than
`1`. -/
theorem model_presburgerGroup_iff {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (ϖ : Γ) :
    @Theory.Model zGroupLang Γ (zGroupStructure Γ ϖ) Theory.presburgerGroup ↔
      IsPresburgerGroup Γ ∧ IsLeast {γ : Γ | 1 < γ} ϖ := by
  let := zGroupStructure Γ ϖ
  have := zGroupStructure_isExpansionOn ϖ (Γ := Γ)
  have hrange : Γ ⊨ Set.range dvdAxiomSentence := by
    simp [Theory.model_iff]
  rw [Theory.presburgerGroup_def, Theory.model_union_iff, Theory.model_union_iff,
    Theory.model_singleton_iff, LHom.onTheory_model, model_zGroup_iff, realize_piIsLeastSentence]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hrange⟩⟩

/-- A `ℤ`-group with its least element `ϖ > 1` models `Theory.presburgerGroup`. -/
theorem model_presburgerGroup {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (hΓ : IsPresburgerGroup Γ) {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    @Theory.Model zGroupLang Γ (zGroupStructure Γ ϖ) Theory.presburgerGroup :=
  (model_presburgerGroup_iff ϖ).2 ⟨hΓ, hϖ⟩

/-- `Multiplicative ℤ` models `Theory.presburgerGroup` in `intZGroupStructure`. -/
theorem model_presburgerGroup_multiplicative_int :
    @Theory.Model zGroupLang (Multiplicative ℤ) intZGroupStructure Theory.presburgerGroup :=
  model_presburgerGroup isPresburgerGroup_multiplicative_int isLeast_one_lt_multiplicative_int

end Models

section OfModel

variable (Γ : Type*) [zGroupLang.Structure Γ] [Γ ⊨ Theory.presburgerGroup]

/-- The `orderedGroup`-reduct of a model of `Theory.presburgerGroup` models `Theory.zGroup`. -/
theorem model_zGroup_reduct :
    @Theory.Model orderedGroup Γ ((LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ)
      Theory.zGroup :=
  (@LHom.onTheory_model orderedGroup zGroupLang Γ
    ((LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ) _ LHom.sumInl _ Theory.zGroup).1
    (Theory.Model.mono ‹_› Theory.onTheory_zGroup_subset_presburgerGroup)

/-- The interpreted constant `(piConst : Γ)` is the least element greater than `1` in the ordered
abelian group carried by the `orderedGroup`-reduct of `Γ`. -/
theorem isLeast_piConst_of_presburgerGroup :
    letI : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
    letI : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    IsLeast {γ : Γ | 1 < γ} (piConst : Γ) := by
  let : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  let : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ
      (orderedGroupStructure Γ) ‹zGroupLang.Structure Γ› := by
    rw [orderedGroupStructure_of_orderedAbelianGroup Γ]
    infer_instance
  exact realize_piIsLeastSentence_iff.1 <|
    Theory.realize_sentence_of_mem Theory.presburgerGroup
      Theory.piIsLeastSentence_mem_presburgerGroup

/-- In a model of `Theory.presburgerGroup`, the predicate `dvdRel n` holds of `x` exactly when
`x` is an `n`-th power in the group carried by the `orderedGroup`-reduct. -/
theorem relMap_dvdRel_of_presburgerGroup (n : ℕ) (x : Γ) :
    letI : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
    letI : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
    letI := commGroupOfModel Γ
    (∃ y : Γ, y ^ n = x) ↔ Structure.RelMap (dvdRel n : zGroupLang.Relations 1) ![x] := by
  let : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  let : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ
      (orderedGroupStructure Γ) ‹zGroupLang.Structure Γ› := by
    rw [orderedGroupStructure_of_orderedAbelianGroup Γ]
    infer_instance
  exact (realize_dvdAxiomSentence_iff n).1
    (Theory.realize_sentence_of_mem Theory.presburgerGroup
      (Theory.dvdAxiomSentence_mem_presburgerGroup n)) x |>.symm

/-- Interpreting the group, order, and constant carried by a model of `Theory.presburgerGroup`
through `zGroupStructure` recovers the original structure. -/
theorem zGroupStructure_of_presburgerGroup :
    letI : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
    letI : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    zGroupStructure Γ (piConst : Γ) = ‹zGroupLang.Structure Γ› := by
  let : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  let : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  exact zGroupStructure_eq (piConst : Γ)
    (commGroupOfModel_one Γ) (commGroupOfModel_inv Γ) (commGroupOfModel_mul Γ)
    (linearOrderOfModel_le Γ) funMap_eq_coe_constants.symm (relMap_dvdRel_of_presburgerGroup Γ)

/-- `Multiplicative ℤ` embeds into every model of `Theory.presburgerGroup` in `zGroupLang`. -/
theorem nonempty_zGroupIntEmbedding :
    letI := intZGroupStructure
    Nonempty (Multiplicative ℤ ↪[zGroupLang] Γ) := by
  let := intZGroupStructure
  let : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  let : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have := isOrderedMonoid_of_orderedAbelianGroup Γ
  have h := Nonempty.intro (zGroupIntEmbedding Γ (isLeast_piConst_of_presburgerGroup Γ))
  rwa [zGroupStructure_of_presburgerGroup Γ] at h

end OfModel

end TauCeti.OrderedGroup

namespace FirstOrder.Language.Term

open TauCeti

section ZGroupTerms

variable {α : Type*}

/-- Translate a term of `zGroupLang` in `Option α` to an `orderedGroup` term with parameter `none`
for `piConst` and `some a` for `a : α`, putting the distinguished variable at the outer
`none : Option (Option α)`. -/
private def zGroupTermToOrderedGroup (t : zGroupLang.Term (Option α)) :
    orderedGroup.Term (Option (Option α)) :=
  (t.substFunc fun {n} f =>
    Functions.term (L := orderedGroup[[Unit]]) (n := n)
      (match f with | .inl f => .inl f | .inr f => .inr f)).constantsToVars.relabel
    (Sum.elim (fun _ => some none) (Option.map some))

/-- `zGroupTermToOrderedGroup` preserves realization when `piConst` is assigned to `some none`. -/
private theorem realize_zGroupTermToOrderedGroup {Γ : Type u} [One Γ] [Inv Γ] [Mul Γ] [LE Γ]
    [Pow Γ ℕ] (ϖ : Γ) (v : α → Γ) (c : Γ) (t : zGroupLang.Term (Option α)) :
    @Term.realize orderedGroup Γ (orderedGroupStructure Γ) _
        (Option.elim' c (Option.elim' ϖ v)) (zGroupTermToOrderedGroup t) =
      @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _ (Option.elim' c v) t := by
  let : orderedGroup.Structure Γ := orderedGroupStructure Γ
  let : (constantsOn Unit).Structure Γ := constantsOn.structure fun _ => ϖ
  let : zGroupLang.Structure Γ := zGroupStructure Γ ϖ
  have hcon : (orderedGroup.con () : Γ) = ϖ := rfl
  have hcomp : Option.elim' c (Option.elim' ϖ v) ∘
      Sum.elim (fun _ : Unit => some none) (Option.map some) =
      Sum.elim (fun a : Unit => (orderedGroup.con a : Γ)) (Option.elim' c v) := by
    ext x
    rcases x with ⟨⟩ | (_ | a)
    · simp only [Function.comp_apply, Sum.elim_inl, Option.elim'_some, Option.elim'_none, hcon]
    · rfl
    · rfl
  rw [zGroupTermToOrderedGroup, Term.realize_relabel, hcomp, Term.realize_constantsToVars]
  refine Term.realize_substFunc (fun {n} g y => ?_) (Option.elim' c v) t
  rw [Term.realize_function_term, Term.realize_function_term]
  rcases g with f | f
  · exact (congrFun (zGroupStructure_funMap_inl ϖ f) y).trans
      (withConstants_funMap_sumInl (L := orderedGroup)).symm
  · cases n with
    | zero =>
      cases f
      rw [withConstants_funMap_sumInr (L := orderedGroup), hcon]
      exact zGroupStructure_funMap_pi ϖ y
    | succ _ => exact PEmpty.elim f

/-- A term of `zGroupLang` in parameters `some a` and one distinguished variable `none` has, in
every commutative group carrying `zGroupStructure Γ ϖ`, the value `g(ϖ, v) * c ^ k` at
`Option.elim' c v`, for a word `g` in `Option α` and an integer `k` depending only on the term. -/
theorem exists_realize_zGroupStructure_eq_lift_mul_zpow (t : zGroupLang.Term (Option α)) :
    ∃ s : FreeGroup (Option α) × ℤ, ∀ (Γ : Type u) [CommGroup Γ] [LE Γ] [Pow Γ ℕ]
      (ϖ : Γ) (v : α → Γ) (c : Γ),
      @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _ (Option.elim' c v) t =
        FreeGroup.lift (Option.elim' ϖ v) s.1 * c ^ s.2 := by
  obtain ⟨s, hs⟩ := (zGroupTermToOrderedGroup t).exists_realize_eq_lift_mul_zpow.{u}
  refine ⟨s, fun Γ _ _ _ ϖ v c => ?_⟩
  rw [← realize_zGroupTermToOrderedGroup ϖ v c t, hs Γ (Option.elim' ϖ v) c]

/-- An inequality between two terms of `zGroupLang` in parameters `some a` and one distinguished
variable `none` is, in every commutative group with a right-monotone order carrying
`zGroupStructure Γ ϖ`, an inequality `g(ϖ, v) * c ^ k ≤ 1` for a word `g` in `Option α` and an
integer `k` depending only on the terms. -/
theorem exists_realize_zGroupStructure_le_iff (t t' : zGroupLang.Term (Option α)) :
    ∃ s : FreeGroup (Option α) × ℤ, ∀ (Γ : Type u) [CommGroup Γ] [LE Γ] [MulRightMono Γ]
      [Pow Γ ℕ] (ϖ : Γ) (v : α → Γ) (c : Γ),
      @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _ (Option.elim' c v) t ≤
          @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _ (Option.elim' c v) t' ↔
        FreeGroup.lift (Option.elim' ϖ v) s.1 * c ^ s.2 ≤ 1 := by
  obtain ⟨s, hs⟩ := (zGroupTermToOrderedGroup t).exists_realize_le_iff.{u}
    (zGroupTermToOrderedGroup t')
  refine ⟨s, fun Γ _ _ _ _ ϖ v c => ?_⟩
  rw [← realize_zGroupTermToOrderedGroup ϖ v c t, ← realize_zGroupTermToOrderedGroup ϖ v c t',
    hs Γ (Option.elim' ϖ v) c]

end ZGroupTerms

end FirstOrder.Language.Term

namespace FirstOrder.Language.BoundedFormula.IsQF

open TauCeti TauCeti.OrderedGroup Structure

section ZGroupFormulas

variable {α : Type*}

/-- Atomic case of `exists_finset_realize_zGroupStructure_iff`: every atomic `zGroupLang`-formula
in `α` and one further variable is determined by finitely many inequalities and power conditions. -/
private theorem exists_finset_realize_zGroupStructure_iff_of_isAtomic
    {φ : zGroupLang.Formula (α ⊕ Fin 1)} (h : φ.IsAtomic) :
    ∃ (S : Finset (FreeGroup (Option α) × ℤ)) (T : Finset (ℕ × FreeGroup (Option α) × ℤ)),
      ∀ {M N : Type u} [CommGroup M] [PartialOrder M] [MulRightMono M]
        [CommGroup N] [PartialOrder N] [MulRightMono N]
        (ϖM : M) (ϖN : N) (x : α → M) (b : M) (y : α → N) (c : N),
        (∀ s ∈ S, FreeGroup.lift (Option.elim' ϖM x) s.1 * b ^ s.2 ≤ 1 ↔
          FreeGroup.lift (Option.elim' ϖN y) s.1 * c ^ s.2 ≤ 1) →
        (∀ t ∈ T,
          (∃ z : M, z ^ t.1 = FreeGroup.lift (Option.elim' ϖM x) t.2.1 * b ^ t.2.2) ↔
            (∃ z : N, z ^ t.1 = FreeGroup.lift (Option.elim' ϖN y) t.2.1 * c ^ t.2.2)) →
        (@Formula.Realize zGroupLang M (zGroupStructure M ϖM) _ φ
            (Sum.elim x (Fin.snoc default b)) ↔
          @Formula.Realize zGroupLang N (zGroupStructure N ϖN) _ φ
            (Sum.elim y (Fin.snoc default c))) := by
  classical
  let relabel : zGroupLang.Term ((α ⊕ Fin 1) ⊕ Fin 0) → zGroupLang.Term (Option α) :=
    Term.relabel (Sum.elim (Sum.elim some fun _ => none) Fin.elim0)
  cases h with
  | equal t t' =>
    obtain ⟨s, hs⟩ := (relabel t).exists_realize_zGroupStructure_le_iff.{u} (relabel t')
    obtain ⟨s', hs'⟩ := (relabel t').exists_realize_zGroupStructure_le_iff.{u} (relabel t)
    simp only [relabel, ← Term.realize_relabel_option (xs := default) (ys := default)] at hs hs'
    refine ⟨{s, s'}, ∅, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c hS _ => ?_⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at hS
    let := zGroupStructure M ϖM; let := zGroupStructure N ϖN
    simp only [Formula.Realize, realize_bdEqual, le_antisymm_iff, hs, hs', hS.1, hS.2]
  | rel R ts =>
    rcases R with (R | R) | R
    · exact isEmptyElim R
    · cases R
      obtain ⟨s, hs⟩ := (relabel (ts 0)).exists_realize_zGroupStructure_le_iff.{u} (relabel (ts 1))
      simp only [relabel, ← Term.realize_relabel_option (xs := default) (ys := default)] at hs
      refine ⟨{s}, ∅, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c hS _ => ?_⟩
      simp only [Finset.mem_singleton, forall_eq] at hS
      have hreal (Γ : Type u) [CommGroup Γ] [PartialOrder Γ] [MulRightMono Γ]
          (ϖ : Γ) (v : α → Γ) (d : Γ) :
          @Formula.Realize zGroupLang Γ (zGroupStructure Γ ϖ) _
              ((leSymb : zGroupLang.Relations 2).boundedFormula ts)
              (Sum.elim v (Fin.snoc default d)) ↔
            FreeGroup.lift (Option.elim' ϖ v) s.1 * d ^ s.2 ≤ 1 :=
        let := zGroupStructure Γ ϖ
        (realize_rel (L := zGroupLang) (R := leSymb)).trans
          ((relMap_leSymb _).trans (hs Γ ϖ v d))
      exact (hreal M ϖM x b).trans (hS.trans (hreal N ϖN y c).symm)
    · cases R with
      | pred k =>
        obtain ⟨s, hs⟩ := (relabel (ts 0)).exists_realize_zGroupStructure_eq_lift_mul_zpow.{u}
        simp only [relabel, ← Term.realize_relabel_option (xs := default) (ys := default)] at hs
        refine ⟨∅, {(k, s)}, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c _ hT => ?_⟩
        simp only [Finset.mem_singleton, forall_eq] at hT
        have hreal (Γ : Type u) [CommGroup Γ] [PartialOrder Γ] [MulRightMono Γ]
            (ϖ : Γ) (v : α → Γ) (d : Γ) :
            @Formula.Realize zGroupLang Γ (zGroupStructure Γ ϖ) _
                ((dvdRel k : zGroupLang.Relations 1).boundedFormula ts)
                (Sum.elim v (Fin.snoc default d)) ↔
              ∃ z : Γ, z ^ k = FreeGroup.lift (Option.elim' ϖ v) s.1 * d ^ s.2 :=
          let := zGroupStructure Γ ϖ
          (realize_rel (L := zGroupLang) (R := dvdRel k)).trans
            ((zGroupStructure_relMap_dvd ϖ k _).trans (by rw [hs Γ ϖ v d]))
        exact (hreal M ϖM x b).trans (hT.trans (hreal N ϖN y c).symm)

/-- The truth of a quantifier-free `zGroupLang`-formula in `α` and one further variable is
determined, uniformly in all `zGroupStructure Γ ϖ` on partially ordered abelian groups with
right-monotone multiplication, by finitely many inequalities `g(ϖ, v) * c ^ k ≤ 1` and power
conditions `∃ y, y ^ m = g(ϖ, v) * c ^ k`. -/
theorem exists_finset_realize_zGroupStructure_iff {φ : zGroupLang.Formula (α ⊕ Fin 1)}
    (hφ : φ.IsQF) :
    ∃ (S : Finset (FreeGroup (Option α) × ℤ)) (T : Finset (ℕ × FreeGroup (Option α) × ℤ)),
      ∀ {M N : Type u} [CommGroup M] [PartialOrder M] [MulRightMono M]
        [CommGroup N] [PartialOrder N] [MulRightMono N]
        (ϖM : M) (ϖN : N) (x : α → M) (b : M) (y : α → N) (c : N),
        (∀ s ∈ S, FreeGroup.lift (Option.elim' ϖM x) s.1 * b ^ s.2 ≤ 1 ↔
          FreeGroup.lift (Option.elim' ϖN y) s.1 * c ^ s.2 ≤ 1) →
        (∀ t ∈ T,
          (∃ z : M, z ^ t.1 = FreeGroup.lift (Option.elim' ϖM x) t.2.1 * b ^ t.2.2) ↔
            (∃ z : N, z ^ t.1 = FreeGroup.lift (Option.elim' ϖN y) t.2.1 * c ^ t.2.2)) →
        (@Formula.Realize zGroupLang M (zGroupStructure M ϖM) _ φ
            (Sum.elim x (Fin.snoc default b)) ↔
          @Formula.Realize zGroupLang N (zGroupStructure N ϖN) _ φ
            (Sum.elim y (Fin.snoc default c))) := by
  classical
  induction hφ with
  | falsum => exact ⟨∅, ∅, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h => exact exists_finset_realize_zGroupStructure_iff_of_isAtomic h
  | imp _ _ ih ih' =>
    obtain ⟨S, T, hST⟩ := ih
    obtain ⟨S', T', hST'⟩ := ih'
    refine ⟨S ∪ S', T ∪ T', fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c hS hT => ?_⟩
    have h₁ := hST ϖM ϖN x b y c
      (fun s hs => hS s (Finset.mem_union_left _ hs))
      (fun t ht => hT t (Finset.mem_union_left _ ht))
    have h₂ := hST' ϖM ϖN x b y c
      (fun s hs => hS s (Finset.mem_union_right _ hs))
      (fun t ht => hT t (Finset.mem_union_right _ ht))
    let := zGroupStructure M ϖM; let := zGroupStructure N ϖN
    rw [Formula.Realize, Formula.Realize] at h₁ h₂ ⊢
    rw [realize_imp, realize_imp, h₁, h₂]

end ZGroupFormulas

end FirstOrder.Language.BoundedFormula.IsQF

namespace TauCeti.OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula Structure

/-- If two tuples `(ϖM, x)` and `(ϖN, y)` in `ℤ`-groups satisfy the same quantifier-free
`zGroupLang`-formulas, then every quantifier-free formula with parameters `x` realized in `M` is
realized in `N`. -/
private theorem exists_realize_of_isQF {α : Type*} {M N : Type u}
    [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
    [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
    {ϖM : M} {ϖN : N} (hM : IsPresburgerGroup M) (hπM : IsLeast {γ : M | 1 < γ} ϖM)
    {x : α → M} {y : α → N}
    (hxy : ∀ ψ : zGroupLang.Formula α, ψ.IsQF →
      (@Formula.Realize zGroupLang M (zGroupStructure M ϖM) _ ψ x ↔
        @Formula.Realize zGroupLang N (zGroupStructure N ϖN) _ ψ y))
    {φ : zGroupLang.Formula (α ⊕ Fin 1)} (hφ : φ.IsQF) {b : M}
    (hb : @Formula.Realize zGroupLang M (zGroupStructure M ϖM) _ φ
      (Sum.elim x (Fin.snoc default b))) :
    ∃ c : N, @Formula.Realize zGroupLang N (zGroupStructure N ϖN) _ φ
      (Sum.elim y (Fin.snoc default c)) := by
  obtain ⟨S, T, hST⟩ := hφ.exists_finset_realize_zGroupStructure_iff.{u}
  let p : FreeGroup (Option α) →* M := FreeGroup.lift (Option.elim' ϖM x)
  let q : FreeGroup (Option α) →* N := FreeGroup.lift (Option.elim' ϖN y)
  have hle (g : FreeGroup (Option α)) : p g ≤ 1 ↔ q g ≤ 1 := by
    let ψ : zGroupLang.Formula α :=
      (wordTermOption g).le (LHom.sumInl.onTerm (LHom.sumInl.onTerm (1 : Language.group.Term _)))
    have hψ := hxy ψ (IsAtomic.rel _ _).isQF
    let := Group.structureOfGroup M; let := orderedGroupStructure M; let := zGroupStructure M ϖM
    let := Group.structureOfGroup N; let := orderedGroupStructure N; let := zGroupStructure N ϖN
    have := orderedGroupStructure_isExpansionOn (Γ := M)
    have := zGroupStructure_isExpansionOn ϖM (Γ := M)
    have := orderedGroupStructure_isExpansionOn (Γ := N)
    have := zGroupStructure_isExpansionOn ϖN (Γ := N)
    simpa [ψ, Formula.Realize, Term.realize_le, realize_wordTermOption, LHom.realize_onTerm, p, q]
      using hψ
  have hpow (n : ℕ) (g : FreeGroup (Option α)) :
      (∃ z : M, z ^ n = p g) ↔ ∃ z : N, z ^ n = q g := by
    let ψ : zGroupLang.Formula α := (dvdRel n).boundedFormula₁ (wordTermOption g)
    have hψ := hxy ψ (IsAtomic.rel _ _).isQF
    let := zGroupStructure M ϖM
    let := zGroupStructure N ϖN
    simpa [ψ, Formula.Realize, realize_rel₁, zGroupStructure_relMap_dvd, realize_wordTermOption,
      p, q] using hψ
  obtain ⟨c, hS, hT⟩ := hM.exists_forall_mul_zpow_le_one_and_pow_eq_iff
    (p := p) (q := q) (π := FreeGroup.of none) (by simpa [p] using hπM) hle hpow S T b
  exact ⟨c, (hST ϖM ϖN x b y c hS hT).1 hb⟩

end TauCeti.OrderedGroup

namespace FirstOrder.Language.Theory

open TauCeti TauCeti.OrderedGroup

/-- **Presburger quantifier elimination** (Presburger, 1929; Marker, *Model Theory: An
Introduction*, Corollary 3.1.21). In the Presburger language `zGroupLang`, the theory of
`ℤ`-groups eliminates quantifiers. -/
theorem hasQuantifierElimination_presburgerGroup :
    HasQuantifierElimination.{w} presburgerGroup := by
  refine hasQuantifierElimination_of_exists_realize_of_embeddings
    fun {α} _ φ hφ M N A _ _ _ _ _ _ _ f g a ⟨b, hb⟩ => ?_
  let : orderedGroup.Structure M := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct M
  let : M ⊨ Theory.zGroup := model_zGroup_reduct M
  let := commGroupOfModel M
  let := linearOrderOfModel M
  have := isOrderedMonoid_of_orderedAbelianGroup M
  let : orderedGroup.Structure N := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct N
  let : N ⊨ Theory.zGroup := model_zGroup_reduct N
  let := commGroupOfModel N
  let := linearOrderOfModel N
  have := isOrderedMonoid_of_orderedAbelianGroup N
  have hM : IsPresburgerGroup M := isPresburgerGroup_of_zGroup M
  have hπM : IsLeast {γ : M | 1 < γ} (piConst : M) := isLeast_piConst_of_presburgerGroup M
  have key := exists_realize_of_isQF hM hπM (ϖN := (piConst : N)) (x := f ∘ a) (y := g ∘ a)
  rw [zGroupStructure_of_presburgerGroup M, zGroupStructure_of_presburgerGroup N] at key
  exact key (fun ψ hψ => (hψ.realize_formula_embedding f).trans
    (hψ.realize_formula_embedding g).symm) hφ hb

/-- The theory of `ℤ`-groups in `zGroupLang` is model complete. -/
theorem isModelComplete_presburgerGroup : presburgerGroup.IsModelComplete :=
  hasQuantifierElimination_presburgerGroup.{0}.isModelComplete

/-- **Completeness of the theory of `ℤ`-groups in `zGroupLang`.** -/
theorem isComplete_presburgerGroup : presburgerGroup.IsComplete := by
  let := intZGroupStructure
  have := model_presburgerGroup_multiplicative_int
  exact hasQuantifierElimination_presburgerGroup.{0}.isComplete_of_embedding
    (Model.isSatisfiable (Multiplicative ℤ)) (Multiplicative ℤ)
    fun M => nonempty_zGroupIntEmbedding M

/-- In the Presburger expansion, the complete theory of `Multiplicative ℤ` eliminates
quantifiers. -/
theorem hasQuantifierElimination_completeTheory_multiplicative_int :
    letI := intZGroupStructure
    HasQuantifierElimination.{w} (zGroupLang.completeTheory (Multiplicative ℤ)) := by
  let := intZGroupStructure
  have := model_presburgerGroup_multiplicative_int
  exact hasQuantifierElimination_presburgerGroup.mono
    (Theory.model_iff_subset_completeTheory.1 inferInstance)

/-- **Completeness of the theory of `ℤ`-groups in `orderedGroup`** (Robinson–Zakon, Theorem 4.4). -/
theorem isComplete_zGroup : Theory.zGroup.IsComplete := by
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2 ⟨?_, fun M N => ?_⟩
  · let := Group.structureOfGroup (Multiplicative ℤ)
    let := orderedGroupStructure (Multiplicative ℤ)
    have := model_zGroup_multiplicative_int
    exact Model.isSatisfiable (Multiplicative ℤ)
  · let := commGroupOfModel M
    let := linearOrderOfModel M
    have := isOrderedMonoid_of_orderedAbelianGroup M
    have hM : IsPresburgerGroup M := isPresburgerGroup_of_zGroup M
    obtain ⟨ϖM, hϖM⟩ := hM.exists_isLeast
    let := commGroupOfModel N
    let := linearOrderOfModel N
    have := isOrderedMonoid_of_orderedAbelianGroup N
    have hN : IsPresburgerGroup N := isPresburgerGroup_of_zGroup N
    obtain ⟨ϖN, hϖN⟩ := hN.exists_isLeast
    have hMN : @ElementarilyEquivalent zGroupLang M N
        (zGroupStructure M ϖM) (zGroupStructure N ϖN) := by
      let := zGroupStructure M ϖM
      let := zGroupStructure N ϖN
      have := model_presburgerGroup hM hϖM
      have := model_presburgerGroup hN hϖN
      exact isComplete_presburgerGroup.models_elementarily_equivalent M N
    refine elementarilyEquivalent_iff.2 fun φ => ?_
    have h := (@elementarilyEquivalent_iff zGroupLang M N
      (zGroupStructure M ϖM) (zGroupStructure N ϖN)).1 hMN (LHom.sumInl.onSentence φ)
    have hMφ : @Sentence.Realize zGroupLang M (zGroupStructure M ϖM) (LHom.sumInl.onSentence φ) ↔
        @Sentence.Realize orderedGroup M (orderedGroupStructure M) φ :=
      @LHom.realize_onSentence orderedGroup zGroupLang M (orderedGroupStructure M)
        (zGroupStructure M ϖM) LHom.sumInl (zGroupStructure_isExpansionOn ϖM) φ
    have hNφ : @Sentence.Realize zGroupLang N (zGroupStructure N ϖN) (LHom.sumInl.onSentence φ) ↔
        @Sentence.Realize orderedGroup N (orderedGroupStructure N) φ :=
      @LHom.realize_onSentence orderedGroup zGroupLang N (orderedGroupStructure N)
        (zGroupStructure N ϖN) LHom.sumInl (zGroupStructure_isExpansionOn ϖN) φ
    rw [hMφ, hNφ, orderedGroupStructure_of_orderedAbelianGroup M,
      orderedGroupStructure_of_orderedAbelianGroup N] at h
    exact h

/-- In the language of ordered groups without the constant `ϖ`, the theory of `ℤ`-groups is not
model complete: doubling `Multiplicative ℤ` is an embedding of models that does not preserve being
the least element greater than `1`. -/
theorem not_isModelComplete_zGroup : ¬ Theory.zGroup.IsModelComplete := by
  intro hmc
  let := Group.structureOfGroup (Multiplicative ℤ)
  let := orderedGroupStructure (Multiplicative ℤ)
  have := model_zGroup_multiplicative_int
  have h2 : (1 : Multiplicative ℤ) < Multiplicative.ofAdd 2 := by
    rw [← ofAdd_zero, Multiplicative.ofAdd_lt]
    norm_num
  let dbl : Multiplicative ℤ ↪[orderedGroup] Multiplicative ℤ :=
    orderedGroupIntEmbedding (Multiplicative ℤ) h2
  have h1 : isLeastOneLtFormula.toFormula.Realize
      (Sum.elim Empty.elim ![Multiplicative.ofAdd (1 : ℤ)]) := by
    rw [BoundedFormula.realize_toFormula, realize_isLeastOneLtFormula]
    exact isLeast_one_lt_multiplicative_int
  have h2 := (hmc.realize_embedding dbl isLeastOneLtFormula.toFormula
    (Sum.elim Empty.elim ![Multiplicative.ofAdd (1 : ℤ)])).2 h1
  rw [BoundedFormula.realize_toFormula, realize_isLeastOneLtFormula] at h2
  have hle := h2.2 isLeast_one_lt_multiplicative_int.1
  have hdbl : dbl (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2 := by
    rw [orderedGroupIntEmbedding_apply, toAdd_ofAdd, zpow_one]
  simp [hdbl] at hle

end FirstOrder.Language.Theory

namespace TauCeti.OrderedGroup

open FirstOrder FirstOrder.Language

/-- Any two models of `Theory.presburgerGroup`, possibly in different universes, are elementarily
equivalent in `zGroupLang`. -/
theorem elementarilyEquivalent_of_presburgerGroup (M N : Type*) [zGroupLang.Structure M]
    [zGroupLang.Structure N] [M ⊨ Theory.presburgerGroup] [N ⊨ Theory.presburgerGroup] :
    M ≅[zGroupLang] N :=
  let : Nonempty M := zGroupLang.nonempty_of_nonempty_constants M
  let : Nonempty N := zGroupLang.nonempty_of_nonempty_constants N
  Theory.isComplete_presburgerGroup.models_elementarily_equivalent M N

/-- Any two models of `Theory.zGroup`, possibly in different universes, are elementarily
equivalent in `orderedGroup`. -/
theorem elementarilyEquivalent_of_zGroup (M N : Type*) [orderedGroup.Structure M]
    [orderedGroup.Structure N] [M ⊨ Theory.zGroup] [N ⊨ Theory.zGroup] :
    M ≅[orderedGroup] N :=
  let : Nonempty M := orderedGroup.nonempty_of_nonempty_constants M
  let : Nonempty N := orderedGroup.nonempty_of_nonempty_constants N
  Theory.isComplete_zGroup.models_elementarily_equivalent M N

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- **Characterization of `ℤ`-groups** (Robinson–Zakon, Theorem 4.7). An ordered abelian group is
elementarily equivalent to `Multiplicative ℤ` in the language of ordered groups exactly when it is
a `ℤ`-group. -/
theorem elementarilyEquivalent_multiplicative_int_iff (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] :
    Γ ≅[orderedGroup] Multiplicative ℤ ↔ IsPresburgerGroup Γ := by
  have := model_zGroup_multiplicative_int
  rw [← model_zGroup_iff]
  exact ⟨fun h => h.theory_model_iff.2 this, fun _ => elementarilyEquivalent_of_zGroup _ _⟩

/-- The non-archimedean `ℤ`-group `Multiplicative (ℚ ×ₗ ℤ)` is elementarily equivalent to
`Multiplicative ℤ` as an ordered group. -/
theorem elementarilyEquivalent_multiplicative_rat_lex_int :
    Multiplicative (ℚ ×ₗ ℤ) ≅[orderedGroup] Multiplicative ℤ :=
  (elementarilyEquivalent_multiplicative_int_iff _).2 isPresburgerGroup_multiplicative_rat_lex_int

/-- In the Presburger language, the prime embedding of `Multiplicative ℤ` into any `ℤ`-group is
elementary. -/
noncomputable def zGroupIntElementaryEmbedding (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] (hΓ : IsPresburgerGroup Γ) {ϖ : Γ}
    (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    @ElementaryEmbedding zGroupLang (Multiplicative ℤ) Γ intZGroupStructure
      (zGroupStructure Γ ϖ) := by
  let := intZGroupStructure
  let := zGroupStructure Γ ϖ
  have := model_presburgerGroup_multiplicative_int
  have := model_presburgerGroup hΓ hϖ
  exact Theory.isModelComplete_presburgerGroup.toElementaryEmbedding (zGroupIntEmbedding Γ hϖ)

/-- `zGroupIntElementaryEmbedding` sends `x` to `ϖ ^ x.toAdd`. -/
@[simp]
theorem zGroupIntElementaryEmbedding_apply (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] (hΓ : IsPresburgerGroup Γ) {ϖ : Γ}
    (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (x : Multiplicative ℤ) :
    letI := intZGroupStructure
    letI := zGroupStructure Γ ϖ
    (zGroupIntElementaryEmbedding Γ hΓ hϖ) x = ϖ ^ Multiplicative.toAdd x := by
  let := intZGroupStructure
  let := zGroupStructure Γ ϖ
  have := model_presburgerGroup_multiplicative_int
  have := model_presburgerGroup hΓ hϖ
  exact (congrFun (Theory.isModelComplete_presburgerGroup.coe_toElementaryEmbedding
    (zGroupIntEmbedding Γ hϖ)) x).trans (zGroupIntEmbedding_apply Γ hϖ x)

/-- Forgetting elementarity of `zGroupIntElementaryEmbedding` recovers `zGroupIntEmbedding`. -/
@[simp]
theorem zGroupIntElementaryEmbedding_toEmbedding (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] (hΓ : IsPresburgerGroup Γ) {ϖ : Γ}
    (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    letI := intZGroupStructure
    letI := zGroupStructure Γ ϖ
    (zGroupIntElementaryEmbedding Γ hΓ hϖ).toEmbedding = zGroupIntEmbedding Γ hϖ := by
  let := intZGroupStructure
  let := zGroupStructure Γ ϖ
  have := model_presburgerGroup_multiplicative_int
  have := model_presburgerGroup hΓ hϖ
  exact Theory.isModelComplete_presburgerGroup.toElementaryEmbedding_toEmbedding _

/-- Every `zGroupLang`-elementary embedding from `Multiplicative ℤ` into `zGroupStructure Γ ϖ`
agrees with `zGroupIntElementaryEmbedding Γ hΓ hϖ`. -/
theorem eq_zGroupIntElementaryEmbedding (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] (hΓ : IsPresburgerGroup Γ) {ϖ : Γ}
    (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ)
    (e : @ElementaryEmbedding zGroupLang (Multiplicative ℤ) Γ intZGroupStructure
      (zGroupStructure Γ ϖ)) :
    e = zGroupIntElementaryEmbedding Γ hΓ hϖ := by
  let := intZGroupStructure
  let := zGroupStructure Γ ϖ
  have he : e.toEmbedding = (zGroupIntElementaryEmbedding Γ hΓ hϖ).toEmbedding :=
    (eq_zGroupIntEmbedding Γ hϖ e.toEmbedding).trans
      (zGroupIntElementaryEmbedding_toEmbedding Γ hΓ hϖ).symm
  refine ElementaryEmbedding.ext fun x => ?_
  simpa only [ElementaryEmbedding.coe_toEmbedding] using
    congrArg (fun f : Multiplicative ℤ ↪[zGroupLang] Γ => f x) he

end TauCeti.OrderedGroup
