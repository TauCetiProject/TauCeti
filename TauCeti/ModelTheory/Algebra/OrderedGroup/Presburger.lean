/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.OrderedGroup.Theory
public import TauCeti.ModelTheory.ModelCompleteness
import Mathlib.Tactic.FinCases
import TauCeti.Data.Int.DivMod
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
* `TauCeti.zGroupIntEmbedding` and `TauCeti.orderedGroupIntEmbedding`: the prime embeddings of
  `Multiplicative ℤ` into an ordered abelian group with a least element `ϖ > 1`.

## Main results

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
  into any `ℤ`-group is elementary in `zGroupLang`.

## The elimination

In a `ℤ`-group with chosen least element `ϖ > 1`, every term of `zGroupLang` in parameters `x`
and one variable `b` evaluates to `g(ϖ, x) * b ^ k` for a word `g` in `Option α` and an integer
`k`. A quantifier-free formula in `(x, b)` therefore reduces to finitely many inequalities
`g(ϖ, x) * b ^ k ≤ 1` and power conditions `∃ y, y ^ m = g(ϖ, x) * b ^ k`. By
`TauCeti.IsPresburgerGroup.exists_forall_mul_zpow_le_one_and_pow_eq_iff`, the witness-transfer
criterion `FirstOrder.Language.Theory.hasQuantifierElimination_of_exists_realize_of_embeddings`
gives quantifier elimination.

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

/-- The function symbols added in the Presburger expansion: one constant symbol `ϖ`. -/
inductive PiConst : ℕ → Type
  | pi : PiConst 0

/-- The relation symbols added in the Presburger expansion: a unary divisibility predicate `Dₙ`
for every `n : ℕ`. -/
inductive DivRel : ℕ → Type
  | dvd (n : ℕ) : DivRel 1

/-- The Presburger expansion of `orderedGroup`: a constant `ϖ` and unary predicates `Dₙ(x)`
interpreted as `∃ y, y ^ n = x`. -/
abbrev zGroupLang : Language := orderedGroup.sum ⟨PiConst, DivRel⟩

/-- The constant symbol `ϖ` of `zGroupLang`. -/
abbrev piConst : zGroupLang.Constants := .inr .pi

/-- The unary divisibility predicate `Dₙ` of `zGroupLang`. -/
abbrev dvdRel (n : ℕ) : zGroupLang.Relations 1 := .inr (.dvd n)

/-- `zGroupLang` inherits its order symbol `≤` from `orderedGroup`. -/
instance : zGroupLang.IsOrdered := ⟨LHom.sumInl.onRelation leSymb⟩

/-- The `zGroupLang`-structure of a type with group operations, an order, a natural power, and a
chosen element `ϖ`. -/
@[instance_reducible]
def zGroupStructure (Γ : Type*) [One Γ] [Inv Γ] [Mul Γ] [LE Γ] [Pow Γ ℕ] (ϖ : Γ) :
    zGroupLang.Structure Γ :=
  @sumStructure orderedGroup ⟨PiConst, DivRel⟩ Γ (orderedGroupStructure Γ)
    { funMap := fun {n} f _ => match n, f with | _, .pi => ϖ
      RelMap := fun {n} r x => match n, r with | _, .dvd k => ∃ y : Γ, y ^ k = x 0 }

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

/-- The term `piConst` evaluates to `ϖ` in `zGroupStructure Γ ϖ`. -/
theorem zGroupStructure_realize_piConst {α : Type*} (v : α → Γ) :
    @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) α v (Term.func piConst ![]) = ϖ :=
  let := zGroupStructure Γ ϖ
  (Term.realize_func v piConst ![]).trans (zGroupStructure_funMap_pi ϖ _)

/-- A term headed by a group symbol `f` is evaluated in `zGroupStructure Γ ϖ` by applying the
group operation `f` to the values of its arguments. -/
@[simp]
theorem zGroupStructure_realize_func_group {α : Type*} {n : ℕ} (f : Language.group.Functions n)
    (ts : Fin n → zGroupLang.Term α) (v : α → Γ) :
    @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) α v (.func (.inl (.inl f)) ts) =
      @Structure.funMap Language.group Γ (Group.structureOfGroup Γ) n f fun i =>
        @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) α v (ts i) :=
  let := zGroupStructure Γ ϖ
  (Term.realize_func v _ ts).trans <|
    (congrFun (zGroupStructure_funMap_inl ϖ (.inl f)) _).trans <|
      congrFun (orderedGroupStructure_funMap f) _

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
  apply Language.Structure.ext
  · funext n f xs
    rcases f with f | f
    · rw [zGroupStructure_funMap_inl]
      exact congrArg (fun T : orderedGroup.Structure Γ => T.funMap f xs)
        (orderedGroupStructure_eq (S := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ)
          one inv mul le)
    · cases f
      rw [zGroupStructure_funMap_pi, pi]
      exact congrArg _ (Subsingleton.elim _ _)
  · funext n r xs
    rcases r with r | r
    · rw [zGroupStructure_relMap_inl]
      exact congrArg (fun T : orderedGroup.Structure Γ => T.RelMap r xs)
        (orderedGroupStructure_eq (S := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ)
          one inv mul le)
    · cases r with
      | dvd k =>
        refine propext ((zGroupStructure_relMap_dvd ϖ k xs).trans
          ((dvd k (xs 0)).trans (iff_of_eq (congrArg _ ?_))))
        exact funext fun i => by fin_cases i; rfl

end StructureAPI

/-- The canonical `zGroupLang`-structure on `Multiplicative ℤ`, with
`ϖ = Multiplicative.ofAdd 1`. -/
@[instance_reducible]
def intZGroupStructure : zGroupLang.Structure (Multiplicative ℤ) :=
  zGroupStructure (Multiplicative ℤ) (Multiplicative.ofAdd 1)

section PrimeEmbeddings

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- The prime `orderedGroup`-embedding `Multiplicative ℤ ↪[orderedGroup] Γ` sending
`ofAdd m ↦ ϖ ^ m`, for any least element `ϖ > 1` of an ordered abelian group `Γ`. -/
def orderedGroupIntEmbedding (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) : Multiplicative ℤ ↪[orderedGroup] Γ where
  toFun x := ϖ ^ Multiplicative.toAdd x
  inj' x y h := by
    have hxy := zpow_right_strictMono hϖ.1 |>.injective h
    exact Multiplicative.toAdd.injective hxy
  map_fun' {n} f xs := by
    rcases f with f | f
    · rw [orderedGroupStructure_funMap, orderedGroupStructure_funMap]
      cases f with
      | one => simp
      | inv => simp [zpow_neg]
      | mul => simp [zpow_add]
    · exact isEmptyElim f
  map_rel' {n} r xs := by
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      exact (relMap_leSymb (L := orderedGroup) (M := Γ) _).trans <|
        (zpow_le_zpow_iff_right hϖ.1).trans
          (relMap_leSymb (L := orderedGroup) (M := Multiplicative ℤ) _).symm

/-- The prime embedding into `Γ` sends `x` to `ϖ ^ x.toAdd`. -/
@[simp]
theorem orderedGroupIntEmbedding_apply (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (x : Multiplicative ℤ) :
    orderedGroupIntEmbedding Γ hϖ x = ϖ ^ Multiplicative.toAdd x :=
  (rfl)

/-- In a `ℤ`-group with least element `ϖ > 1`, `ϖ ^ m` is a `k`-th power exactly when
`Multiplicative.ofAdd m` is a `k`-th power in `Multiplicative ℤ`. -/
private theorem zGroupIntEmbedding_map_dvd {Γ : Type*} [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (k : ℕ)
    (x : Multiplicative ℤ) :
    (∃ δ : Γ, δ ^ k = ϖ ^ Multiplicative.toAdd x) ↔ ∃ y : Multiplicative ℤ, y ^ k = x := by
  set m : ℤ := Multiplicative.toAdd x
  constructor
  · rintro ⟨δ, hδ⟩
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [pow_zero] at hδ
      have hm : m = 0 := (zpow_right_strictMono hϖ.1).injective
        (by simpa [zpow_zero] using hδ.symm)
      exact ⟨1, Multiplicative.toAdd.injective (by simpa [m] using hm.symm)⟩
    · obtain ⟨r, hr, q, hm⟩ := Int.exists_lt_eq_add_mul hk m
      have hpow : ϖ ^ r = (δ * ϖ ^ (-q)) ^ k := by
        rw [mul_pow, ← zpow_natCast ϖ r, ← zpow_natCast (ϖ ^ (-q)) k, ← zpow_mul]
        rw [hm, zpow_add, mul_comm (k : ℤ) q, zpow_mul] at hδ
        rw [hδ, mul_assoc, ← zpow_mul, ← zpow_add]
        simp [neg_mul]
      have hr0 : r = 0 := eq_zero_of_pow_eq_pow_of_isLeast hϖ hr hpow
      exact ⟨Multiplicative.ofAdd q,
        Multiplicative.toAdd.injective (by simp [m, hm, hr0, mul_comm])⟩
  · rintro ⟨y, hy⟩
    refine ⟨ϖ ^ Multiplicative.toAdd y, ?_⟩
    have hm : (k : ℤ) * Multiplicative.toAdd y = m := by
      have := congrArg Multiplicative.toAdd hy
      simpa [toAdd_pow, nsmul_eq_mul, m] using this
    rw [← zpow_natCast, ← zpow_mul, mul_comm, hm]

/-- The prime `zGroupLang`-embedding `Multiplicative ℤ ↪[zGroupLang] Γ` sending
`ofAdd m ↦ ϖ ^ m`, for any least element `ϖ > 1` of an ordered abelian group `Γ`. -/
def zGroupIntEmbedding (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    @Embedding zGroupLang (Multiplicative ℤ) Γ intZGroupStructure (zGroupStructure Γ ϖ) :=
  letI := intZGroupStructure
  letI := zGroupStructure Γ ϖ
  { toFun := fun x => ϖ ^ Multiplicative.toAdd x
    inj' := (orderedGroupIntEmbedding Γ hϖ).injective
    map_fun' := fun {n} f xs => by
      rcases f with f | f
      · rw [zGroupStructure_funMap_inl, zGroupStructure_funMap_inl]
        exact (orderedGroupIntEmbedding Γ hϖ).map_fun' f xs
      · cases f
        dsimp only [intZGroupStructure]
        rw [zGroupStructure_funMap_pi, zGroupStructure_funMap_pi, toAdd_ofAdd, zpow_one]
    map_rel' := fun {n} r xs => by
      rcases r with r | r
      · rw [zGroupStructure_relMap_inl, zGroupStructure_relMap_inl]
        exact (orderedGroupIntEmbedding Γ hϖ).map_rel' r xs
      · cases r with
        | dvd k =>
          dsimp only [intZGroupStructure]
          rw [zGroupStructure_relMap_dvd, zGroupStructure_relMap_dvd]
          exact zGroupIntEmbedding_map_dvd hϖ k (xs 0) }

/-- The prime `zGroupLang`-embedding into `Γ` sends `x` to `ϖ ^ x.toAdd`. -/
@[simp]
theorem zGroupIntEmbedding_apply (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (x : Multiplicative ℤ) :
    letI := intZGroupStructure
    letI := zGroupStructure Γ ϖ
    (zGroupIntEmbedding Γ hϖ) x = ϖ ^ Multiplicative.toAdd x :=
  (rfl)

end PrimeEmbeddings

namespace OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula

/-- The sentence of `zGroupLang` asserting that the constant `ϖ` is the least element greater
than `1`. -/
def piIsLeastSentence : zGroupLang.Sentence :=
  ∃' ((&0 =' Term.func piConst ![]) ⊓ LHom.sumInl.onBoundedFormula isLeastOneLtFormula)

/-- The sentence of `zGroupLang` asserting that `Dₙ(x)` holds exactly when `x` is an `n`-th
power. -/
noncomputable def dvdAxiomSentence (n : ℕ) : zGroupLang.Sentence :=
  ∀' ((dvdRel n).boundedFormula ![&0] ⇔
    ∃' (LHom.sumInl.onTerm (LHom.sumInl.onTerm
      (Language.group.wordTerm (FreeGroup.of (Sum.inr 1) ^ n))) =' &0))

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

/-- In `zGroupStructure Γ ϖ`, `piIsLeastSentence` holds exactly when `ϖ` is the least element
greater than `1`. -/
@[simp]
theorem realize_piIsLeastSentence {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [Preorder Γ] [Pow Γ ℕ]
    (ϖ : Γ) :
    @Sentence.Realize zGroupLang Γ (zGroupStructure Γ ϖ) piIsLeastSentence ↔
      IsLeast {γ : Γ | 1 < γ} ϖ := by
  let := zGroupStructure Γ ϖ
  have := zGroupStructure_isExpansionOn ϖ (Γ := Γ)
  simp [piIsLeastSentence, Sentence.Realize, Formula.Realize, realize_ex, realize_inf,
    realize_bdEqual, LHom.realize_onBoundedFormula, realize_isLeastOneLtFormula, Fin.snoc]

/-- In `zGroupStructure Γ ϖ`, every divisibility axiom `dvdAxiomSentence n` holds. -/
@[simp]
theorem realize_dvdAxiomSentence {Γ : Type*} [Group Γ] [LE Γ] (ϖ : Γ) (n : ℕ) :
    @Sentence.Realize zGroupLang Γ (zGroupStructure Γ ϖ) (dvdAxiomSentence n) := by
  let := zGroupStructure Γ ϖ
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  have := zGroupStructure_isExpansionOn ϖ (Γ := Γ)
  simp [dvdAxiomSentence, Sentence.Realize, Formula.Realize, realize_all, realize_iff, realize_ex,
    realize_rel, realize_bdEqual, LHom.realize_onTerm, Fin.snoc]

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
    @Theory.Model zGroupLang (Multiplicative ℤ) intZGroupStructure Theory.presburgerGroup := by
  refine model_presburgerGroup isPresburgerGroup_multiplicative_int
    ⟨by simp [← ofAdd_zero], fun γ hγ => ?_⟩
  obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
  simp only [Set.mem_ofPred_eq, ← ofAdd_zero, Multiplicative.ofAdd_lt] at hγ
  rw [Multiplicative.ofAdd_le]
  omega

end Models

section OfModel

variable (Γ : Type*) [zGroupLang.Structure Γ] [Γ ⊨ Theory.presburgerGroup]

/-- The interpretation of `piConst` in a model of `Theory.presburgerGroup`. -/
def piOfModel : Γ :=
  Structure.funMap (L := zGroupLang) piConst ![]

/-- The `orderedGroup`-reduct of a model of `Theory.presburgerGroup` models `Theory.zGroup`. -/
theorem model_zGroup_reduct :
    @Theory.Model orderedGroup Γ ((LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ)
      Theory.zGroup :=
  (@LHom.onTheory_model orderedGroup zGroupLang Γ
    ((LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ) _ LHom.sumInl _ Theory.zGroup).1
    (Theory.Model.mono ‹_› Theory.onTheory_zGroup_subset_presburgerGroup)

/-- The element `piOfModel Γ` is the least element greater than `1` in the ordered abelian group
carried by the `orderedGroup`-reduct of `Γ`. -/
theorem isLeast_piOfModel :
    letI : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
    letI : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    IsLeast {γ : Γ | 1 < γ} (piOfModel Γ) := by
  let : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  let : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have hpi : Γ ⊨ piIsLeastSentence :=
    Theory.realize_sentence_of_mem Theory.presburgerGroup
      Theory.piIsLeastSentence_mem_presburgerGroup
  have : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ
      (orderedGroupStructure Γ) ‹zGroupLang.Structure Γ› := by
    rw [orderedGroupStructure_of_orderedAbelianGroup Γ]
    infer_instance
  simp only [piIsLeastSentence, Sentence.Realize, Formula.Realize, realize_ex, realize_inf,
    realize_bdEqual, LHom.realize_onBoundedFormula] at hpi
  obtain ⟨x, hx, hleast⟩ := hpi
  have hx' : x = piOfModel Γ := by
    simpa [piOfModel, Term.realize_func, Subsingleton.elim (fun _ : Fin 0 => _) ![] ] using hx
  have hleast' : @BoundedFormula.Realize orderedGroup Γ (orderedGroupStructure Γ) _ _
      isLeastOneLtFormula default (Fin.snoc default x) := by
    rwa [orderedGroupStructure_of_orderedAbelianGroup Γ]
  rw [realize_isLeastOneLtFormula] at hleast'
  exact hx' ▸ (by simpa [Fin.snoc] using hleast')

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
  have hdvd : Γ ⊨ dvdAxiomSentence n :=
    Theory.realize_sentence_of_mem Theory.presburgerGroup
      (Theory.dvdAxiomSentence_mem_presburgerGroup n)
  have hgrp : @LHom.IsExpansionOn Language.group orderedGroup LHom.sumInl Γ
      (Group.structureOfGroup Γ) (orderedGroupStructure Γ) :=
    orderedGroupStructure_isExpansionOn
  have hzgrp : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ
      (orderedGroupStructure Γ) ‹zGroupLang.Structure Γ› := by
    rw [orderedGroupStructure_of_orderedAbelianGroup Γ]
    infer_instance
  simp only [dvdAxiomSentence, Sentence.Realize, Formula.Realize, realize_all, realize_iff,
    realize_ex, realize_rel, realize_bdEqual, LHom.realize_onTerm] at hdvd
  have hx := hdvd x
  have harg : (fun i : Fin 1 =>
      Term.realize (Sum.elim default (Fin.snoc default x))
        (![(&0 : zGroupLang.Term (Empty ⊕ Fin 1))] i)) = ![x] :=
    funext fun i => by fin_cases i; simp [Fin.snoc]
  rw [harg] at hx
  have := hgrp; have := hzgrp
  have hword (y : Γ) :
      @Term.realize orderedGroup Γ (orderedGroupStructure Γ) _
        (Sum.elim (default : Empty → Γ) (Fin.snoc (Fin.snoc (default : Fin 0 → Γ) x) y))
        ((LHom.sumInl : Language.group →ᴸ orderedGroup).onTerm
          (Language.group.wordTerm (FreeGroup.of (Sum.inr 1) ^ n))) = y ^ n := by
    let := Group.structureOfGroup Γ
    let := orderedGroupStructure Γ
    have := orderedGroupStructure_isExpansionOn (Γ := Γ)
    simp [LHom.realize_onTerm, Language.group.realize_wordTerm, Fin.snoc]
  rw [orderedGroupStructure_of_orderedAbelianGroup Γ] at hword
  exact (exists_congr fun y => by simp [hword y, Fin.snoc]).trans hx.symm

/-- Interpreting the group, order, and constant carried by a model of `Theory.presburgerGroup`
through `zGroupStructure` recovers the original structure. -/
theorem zGroupStructure_of_presburgerGroup :
    letI : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
    letI : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    zGroupStructure Γ (piOfModel Γ) = ‹zGroupLang.Structure Γ› := by
  let : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  let : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  exact zGroupStructure_eq (piOfModel Γ)
    (commGroupOfModel_one Γ) (commGroupOfModel_inv Γ) (commGroupOfModel_mul Γ)
    (linearOrderOfModel_le Γ) rfl (relMap_dvdRel_of_presburgerGroup Γ)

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
  have h := Nonempty.intro (zGroupIntEmbedding Γ (isLeast_piOfModel Γ))
  rwa [zGroupStructure_of_presburgerGroup Γ] at h

end OfModel

section Terms

variable {α : Type*}

/-- A term of `zGroupLang` in the variables `α` and one further variable evaluates, in every
`zGroupStructure Γ ϖ` on a commutative group, to `g(ϖ, v) * c ^ k` for a word `g` in `Option α`
(with `none` standing for `ϖ`) and an integer `k` depending only on the term. -/
private theorem exists_realize_eq_lift_mul_zpow (t : zGroupLang.Term ((α ⊕ Fin 1) ⊕ Fin 0)) :
    ∃ s : FreeGroup (Option α) × ℤ,
      ∀ (Γ : Type u) [CommGroup Γ] [LE Γ] (ϖ : Γ) (v : α → Γ) (c : Γ),
        @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _
            (Sum.elim (Sum.elim v (Fin.snoc default c)) default) t =
          FreeGroup.lift (Option.elim' ϖ v) s.1 * c ^ s.2 := by
  induction t with
  | var x =>
    rcases x with (a | i) | i
    · exact ⟨(FreeGroup.of (some a), 0), fun Γ _ _ ϖ v c => by simp⟩
    · exact ⟨(1, 1), fun Γ _ _ ϖ v c => by simp [Fin.snoc, Subsingleton.elim i 0]⟩
    · exact i.elim0
  | func f ts ih =>
    rcases f with f | f
    · rcases f with f | f
      · cases f with
        | one => exact ⟨(1, 0), fun Γ _ _ ϖ v c =>
            (zGroupStructure_realize_func_group ϖ Group.oneFunc ts _).trans (by simp)⟩
        | inv =>
          obtain ⟨s, hs⟩ := ih 0
          exact ⟨(s.1⁻¹, -s.2), fun Γ _ _ ϖ v c =>
            (zGroupStructure_realize_func_group ϖ Group.invFunc ts _).trans
              (by simp [hs, mul_comm])⟩
        | mul =>
          obtain ⟨s, hs⟩ := ih 0
          obtain ⟨s', hs'⟩ := ih 1
          exact ⟨(s.1 * s'.1, s.2 + s'.2), fun Γ _ _ ϖ v c =>
            (zGroupStructure_realize_func_group ϖ Group.mulFunc ts _).trans
              (by simp [hs, hs', zpow_add, mul_mul_mul_comm])⟩
      · exact isEmptyElim f
    · cases f
      exact ⟨(FreeGroup.of none, 0), fun Γ _ _ ϖ v c => by
        have hts : ts = ![] := Subsingleton.elim _ _
        rw [hts]
        exact (zGroupStructure_realize_piConst ϖ _).trans (by simp)⟩

/-- An inequality between two terms of `zGroupLang` in `α` and one further variable reduces, in
every `zGroupStructure Γ ϖ` on an ordered abelian group, to `g(ϖ, v) * c ^ k ≤ 1`. -/
private theorem exists_realize_le_iff (t t' : zGroupLang.Term ((α ⊕ Fin 1) ⊕ Fin 0)) :
    ∃ s : FreeGroup (Option α) × ℤ,
      ∀ (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ] (ϖ : Γ) (v : α → Γ)
        (c : Γ),
        @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _
            (Sum.elim (Sum.elim v (Fin.snoc default c)) default) t ≤
          @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _
            (Sum.elim (Sum.elim v (Fin.snoc default c)) default) t' ↔
          FreeGroup.lift (Option.elim' ϖ v) s.1 * c ^ s.2 ≤ 1 := by
  obtain ⟨s, hs⟩ := exists_realize_eq_lift_mul_zpow.{u} t
  obtain ⟨s', hs'⟩ := exists_realize_eq_lift_mul_zpow.{u} t'
  refine ⟨(s.1 * s'.1⁻¹, s.2 - s'.2), fun Γ _ _ _ ϖ v c => ?_⟩
  rw [hs, hs', ← div_le_one']
  simp only [map_mul, map_inv, zpow_sub, div_eq_mul_inv, mul_inv, mul_mul_mul_comm]

/-- Atomic case of `exists_finset_realize_iff`: every atomic `zGroupLang`-formula in `α` and one
further variable is determined by finitely many inequalities and power conditions. -/
private theorem exists_finset_realize_iff_of_isAtomic {φ : zGroupLang.Formula (α ⊕ Fin 1)}
    (h : φ.IsAtomic) :
    ∃ (S : Finset (FreeGroup (Option α) × ℤ)) (T : Finset (ℕ × FreeGroup (Option α) × ℤ)),
      ∀ {M N : Type u} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
        [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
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
  cases h with
  | equal t t' =>
    obtain ⟨s, hs⟩ := exists_realize_le_iff.{u} t t'
    obtain ⟨s', hs'⟩ := exists_realize_le_iff.{u} t' t
    refine ⟨{s, s'}, ∅, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c hS _ => ?_⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at hS
    let := zGroupStructure M ϖM; let := zGroupStructure N ϖN
    simp only [Formula.Realize, realize_bdEqual, le_antisymm_iff, hs, hs', hS.1, hS.2]
  | rel R ts =>
    rcases R with (R | R) | R
    · exact isEmptyElim R
    · cases R
      obtain ⟨s, hs⟩ := exists_realize_le_iff.{u} (ts 0) (ts 1)
      have hrel (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
          (ϖ : Γ) (v : α → Γ) (d : Γ) :
          @BoundedFormula.Realize zGroupLang Γ (zGroupStructure Γ ϖ) _ _
            (Relations.boundedFormula (leSymb : zGroupLang.Relations 2) ts)
            (Sum.elim v (Fin.snoc default d)) default ↔
            FreeGroup.lift (Option.elim' ϖ v) s.1 * d ^ s.2 ≤ 1 := by
        let := zGroupStructure Γ ϖ; rw [realize_rel, relMap_leSymb, hs]
      refine ⟨{s}, ∅, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c hS _ => ?_⟩
      simp only [Finset.mem_singleton, forall_eq] at hS
      exact (hrel M ϖM x b).trans (hS.trans (hrel N ϖN y c).symm)
    · cases R with
      | dvd k =>
        obtain ⟨s, hs⟩ := exists_realize_eq_lift_mul_zpow.{u} (ts 0)
        have hrel (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
            (ϖ : Γ) (v : α → Γ) (d : Γ) :
            @Formula.Realize zGroupLang Γ (zGroupStructure Γ ϖ) _
              (Relations.boundedFormula (dvdRel k : zGroupLang.Relations 1) ts)
              (Sum.elim v (Fin.snoc default d)) ↔
              ∃ z : Γ, z ^ k = FreeGroup.lift (Option.elim' ϖ v) s.1 * d ^ s.2 := by
          let := zGroupStructure Γ ϖ
          simp only [Formula.Realize, realize_rel, zGroupStructure_relMap_dvd, hs]
        refine ⟨∅, {(k, s)}, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c _ hT => ?_⟩
        simp only [Finset.mem_singleton, forall_eq] at hT
        exact (hrel M ϖM x b).trans (hT.trans (hrel N ϖN y c).symm)

/-- The truth of a quantifier-free `zGroupLang`-formula in `α` and one further variable is
determined, uniformly in all `zGroupStructure Γ ϖ` on ordered abelian groups, by finitely many
inequalities `g(ϖ, v) * c ^ k ≤ 1` and power conditions `∃ y, y ^ m = g(ϖ, v) * c ^ k`. -/
private theorem exists_finset_realize_iff {φ : zGroupLang.Formula (α ⊕ Fin 1)} (hφ : φ.IsQF) :
    ∃ (S : Finset (FreeGroup (Option α) × ℤ)) (T : Finset (ℕ × FreeGroup (Option α) × ℤ)),
      ∀ {M N : Type u} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
        [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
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
  | of_isAtomic h => exact exists_finset_realize_iff_of_isAtomic h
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

/-- A word in `Option α` realized as a term of `zGroupLang` over `α`, sending `none` to
`piConst` and `some a` to the variable `a`. -/
private noncomputable def wordTermOption (g : FreeGroup (Option α)) : zGroupLang.Term (α ⊕ Fin 0) :=
  (LHom.sumInl.onTerm (LHom.sumInl.onTerm (Language.group.wordTerm g))).subst fun
    | none => Term.func piConst ![]
    | some a => Term.var (.inl a)

/-- `wordTermOption g` evaluates to `FreeGroup.lift (Option.elim' ϖ v) g` in
`zGroupStructure Γ ϖ`. -/
private theorem realize_wordTermOption {Γ : Type u} [Group Γ] [LE Γ] (ϖ : Γ) (v : α → Γ)
    (g : FreeGroup (Option α)) :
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

end Terms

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
  obtain ⟨S, T, hST⟩ := exists_finset_realize_iff.{u} hφ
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
    let ψ : zGroupLang.Formula α := (dvdRel n).boundedFormula ![wordTermOption g]
    have hψ := hxy ψ (IsAtomic.rel _ _).isQF
    let := zGroupStructure M ϖM
    let := zGroupStructure N ϖN
    simpa [ψ, Formula.Realize, realize_rel, zGroupStructure_relMap_dvd, realize_wordTermOption,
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
  have hπM : IsLeast {γ : M | 1 < γ} (piOfModel M) := isLeast_piOfModel M
  have key := exists_realize_of_isQF hM hπM (ϖN := piOfModel N) (x := f ∘ a) (y := g ∘ a)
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
      have : Nonempty M := ⟨ϖM⟩
      have : Nonempty N := ⟨ϖN⟩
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
  let dbl : Multiplicative ℤ ↪[orderedGroup] Multiplicative ℤ :=
    { toFun := fun x => x ^ 2
      inj' := fun x y h => Multiplicative.toAdd.injective (by
        have := congrArg Multiplicative.toAdd h
        simp only [toAdd_pow, nsmul_eq_mul] at this
        omega)
      map_fun' := fun {n} f xs => by
        rcases f with f | f
        · rw [orderedGroupStructure_funMap]
          cases f <;> simp [mul_pow, inv_pow]
        · exact isEmptyElim f
      map_rel' := fun {n} r xs => by
        rcases r with r | r
        · exact isEmptyElim r
        · cases r
          exact (relMap_leSymb (L := orderedGroup) _).trans <|
            (pow_le_pow_iff_left (two_ne_zero (α := ℕ))).trans
              (relMap_leSymb (L := orderedGroup) _).symm }
  have h1 : isLeastOneLtFormula.toFormula.Realize
      (Sum.elim Empty.elim ![Multiplicative.ofAdd (1 : ℤ)]) := by
    rw [BoundedFormula.realize_toFormula, realize_isLeastOneLtFormula]
    refine ⟨by simp [← ofAdd_zero], fun γ hγ => ?_⟩
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
    simp only [Set.mem_ofPred_eq, ← ofAdd_zero, Multiplicative.ofAdd_lt] at hγ
    simp only [Function.comp_def, Sum.elim_inr, Matrix.cons_val_zero, Multiplicative.ofAdd_le]
    omega
  have h2 := (hmc.realize_embedding dbl isLeastOneLtFormula.toFormula
    (Sum.elim Empty.elim ![Multiplicative.ofAdd (1 : ℤ)])).2 h1
  rw [BoundedFormula.realize_toFormula, realize_isLeastOneLtFormula] at h2
  have hle := h2.2 (show (1 : Multiplicative ℤ) < Multiplicative.ofAdd 1 by
    simp [← ofAdd_zero])
  have hdbl : dbl (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2 := by
    have : dbl (Multiplicative.ofAdd 1) = (Multiplicative.ofAdd (1 : ℤ)) ^ 2 := rfl
    rw [this, ← ofAdd_nsmul]
    norm_num
  simp [hdbl] at hle

end FirstOrder.Language.Theory

namespace TauCeti.OrderedGroup

open FirstOrder FirstOrder.Language

/-- Any two models of `Theory.presburgerGroup`, possibly in different universes, are elementarily
equivalent in `zGroupLang`. -/
theorem elementarilyEquivalent_of_presburgerGroup (M N : Type*) [zGroupLang.Structure M]
    [zGroupLang.Structure N] [M ⊨ Theory.presburgerGroup] [N ⊨ Theory.presburgerGroup] :
    M ≅[zGroupLang] N :=
  let : Nonempty M := ⟨piOfModel M⟩
  let : Nonempty N := ⟨piOfModel N⟩
  Theory.isComplete_presburgerGroup.models_elementarily_equivalent M N

/-- Any two models of `Theory.zGroup`, possibly in different universes, are elementarily
equivalent in `orderedGroup`. -/
theorem elementarilyEquivalent_of_zGroup (M N : Type*) [orderedGroup.Structure M]
    [orderedGroup.Structure N] [M ⊨ Theory.zGroup] [N ⊨ Theory.zGroup] :
    M ≅[orderedGroup] N := by
  let := commGroupOfModel M
  let := linearOrderOfModel M
  obtain ⟨ϖM, -⟩ := (isPresburgerGroup_of_zGroup M).exists_isLeast
  let := commGroupOfModel N
  let := linearOrderOfModel N
  obtain ⟨ϖN, -⟩ := (isPresburgerGroup_of_zGroup N).exists_isLeast
  have : Nonempty M := ⟨ϖM⟩
  have : Nonempty N := ⟨ϖN⟩
  exact Theory.isComplete_zGroup.models_elementarily_equivalent M N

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
    @ElementaryEmbedding.toFun zGroupLang (Multiplicative ℤ) Γ intZGroupStructure
      (zGroupStructure Γ ϖ) (zGroupIntElementaryEmbedding Γ hΓ hϖ) x =
      ϖ ^ Multiplicative.toAdd x := by
  let := intZGroupStructure
  let := zGroupStructure Γ ϖ
  have := model_presburgerGroup_multiplicative_int
  have := model_presburgerGroup hΓ hϖ
  exact congrFun (Theory.isModelComplete_presburgerGroup.coe_toElementaryEmbedding _) x

end TauCeti.OrderedGroup
