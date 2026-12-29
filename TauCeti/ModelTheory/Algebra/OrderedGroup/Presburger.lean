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

The theory `FirstOrder.Language.Theory.zGroup` of `ℤ`-groups in the language
`TauCeti.orderedGroup` of ordered groups is complete, and its models are precisely the ordered
abelian groups elementarily equivalent to `Multiplicative ℤ` (Robinson and Zakon). It is neither
model complete nor does it eliminate quantifiers in `TauCeti.orderedGroup`: the doubling
embedding `x ↦ x ^ 2` of `Multiplicative ℤ` into itself fails to preserve the least element
greater than `1`.

Adding a constant `ϖ` for the least element greater than `1` and unary divisibility predicates
`Dₙ(x) :↔ ∃ y, y ^ n = x` gives the Presburger language `TauCeti.zGroupLang` and the expanded
theory `FirstOrder.Language.Theory.zGroupPresburger`. In this expansion, quantifier elimination
holds (Presburger; Marker, Corollary 3.1.21), so the theory is model complete and complete, and
`Multiplicative ℤ` embeds elementarily into every `ℤ`-group.

## Main definitions

* `TauCeti.zGroupLang`: the Presburger expansion of `TauCeti.orderedGroup` by a constant `ϖ` and
  unary predicates `Dₙ` for every `n : ℕ`.
* `TauCeti.zGroupStructure`: the `zGroupLang`-structure on an ordered group with a chosen element
  `ϖ`.
* `TauCeti.intZGroupStructure`: the standard `zGroupLang`-structure on `Multiplicative ℤ`, with
  `ϖ = Multiplicative.ofAdd 1`.
* `TauCeti.intZGroupEmbedding`: the `zGroupLang`-embedding of `Multiplicative ℤ` into any ordered
  abelian group with a least element `ϖ > 1`.
* `FirstOrder.Language.Theory.zGroupPresburger`: the theory of `ℤ`-groups in `zGroupLang`.

## Main results

* `FirstOrder.Language.Theory.hasQuantifierElimination_zGroupPresburger`: quantifier elimination
  for `Theory.zGroupPresburger`.
* `FirstOrder.Language.Theory.hasQuantifierElimination_completeTheory_multiplicative_int`:
  quantifier elimination for the complete theory of `Multiplicative ℤ` in `zGroupLang`.
* `FirstOrder.Language.Theory.isModelComplete_zGroupPresburger`: model completeness of
  `Theory.zGroupPresburger`.
* `FirstOrder.Language.Theory.isComplete_zGroupPresburger` and
  `FirstOrder.Language.Theory.isComplete_zGroup`: completeness in `zGroupLang` and in
  `orderedGroup`.
* `TauCeti.OrderedGroup.intElementaryEmbedding`: `Multiplicative ℤ` embeds
  elementarily into every `ℤ`-group in `zGroupLang`.
* `TauCeti.OrderedGroup.elementarilyEquivalent_multiplicative_int_iff`: an ordered abelian group is
  elementarily equivalent to `Multiplicative ℤ` in `orderedGroup` exactly when it is a `ℤ`-group.
* `TauCeti.OrderedGroup.elementarilyEquivalent_multiplicative_rat_lex_int` and
  `TauCeti.OrderedGroup.not_elementarilyEquivalent_multiplicative_int_lex_int`: the lexicographic
  products `ℚ ×ₗ ℤ` and `ℤ ×ₗ ℤ` as checks.
* `FirstOrder.Language.Theory.not_isModelComplete_zGroup` and
  `FirstOrder.Language.Theory.not_hasQuantifierElimination_zGroup`: failure of model completeness
  and quantifier elimination for `Theory.zGroup` in `orderedGroup`.

## References

* M. Presburger, *Über die Vollständigkeit eines gewissen Systems der Arithmetik ganzer Zahlen,
  in welchem die Addition als einzige Operation hervortritt*, Comptes Rendus du I Congrès des
  Mathématiciens des Pays Slaves, Warsaw, 1929.
* A. Robinson and E. Zakon, *Elementary properties of ordered abelian groups*, Trans. Amer. Math.
  Soc. 96 (1960), 222–236, Definition 3.3 and Theorems 4.4 and 4.7.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  §3.1, Corollary 3.1.21.
-/

public section

universe u w

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- The constant symbol of the Presburger expansion, naming the least element greater than `1`. -/
inductive PiConst : ℕ → Type
  | pi : PiConst 0
  deriving DecidableEq

/-- The relation symbols of the Presburger expansion: a unary predicate `Dₙ` for every `n : ℕ`. -/
inductive DivRel : ℕ → Type
  | dvd (n : ℕ) : DivRel 1
  deriving DecidableEq

/-- The Presburger expansion of `TauCeti.orderedGroup`: a constant `ϖ` and unary divisibility
predicates `Dₙ(x) :↔ ∃ y, y ^ n = x`. -/
abbrev zGroupLang : Language := orderedGroup.sum ⟨PiConst, DivRel⟩

/-- The `zGroupLang`-structure of an ordered group with a chosen element `ϖ`: the symbols of
`orderedGroup` keep their meanings, `ϖ` denotes the chosen element, and `Dₙ(x)` holds exactly when
`x` is an `n`-th power. -/
@[instance_reducible]
def zGroupStructure (Γ : Type*) [Group Γ] [LE Γ] (ϖ : Γ) : zGroupLang.Structure Γ :=
  @sumStructure orderedGroup ⟨PiConst, DivRel⟩ Γ (orderedGroupStructure Γ)
    { funMap := fun {n} f _ => match n, f with | _, .pi => ϖ
      RelMap := fun {n} r x => match n, r with | _, .dvd k => ∃ y : Γ, y ^ k = x 0 }

section ZGroupStructure

variable {Γ : Type*} [Group Γ] [LE Γ] {ϖ : Γ}

/-- Along `LHom.sumInl`, `zGroupStructure Γ ϖ` expands `orderedGroupStructure Γ`. -/
theorem zGroupStructure_isExpansionOn :
    @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ
      (orderedGroupStructure Γ) (zGroupStructure Γ ϖ) := by
  let := orderedGroupStructure Γ
  let : Language.Structure ⟨PiConst, DivRel⟩ Γ :=
    { funMap := fun {n} f _ => match n, f with | _, .pi => ϖ
      RelMap := fun {n} r x => match n, r with | _, .dvd k => ∃ y : Γ, y ^ k = x 0 }
  infer_instance

/-- The symbols of `orderedGroup` are interpreted in `zGroupStructure Γ ϖ` as in
`orderedGroupStructure Γ`. -/
@[simp]
theorem zGroupStructure_funMap_inl {n : ℕ} (f : orderedGroup.Functions n) :
    @Structure.funMap zGroupLang Γ (zGroupStructure Γ ϖ) n (.inl f) =
      @Structure.funMap orderedGroup Γ (orderedGroupStructure Γ) n f :=
  (rfl)

/-- The constant `ϖ` denotes the chosen element in `zGroupStructure Γ ϖ`. -/
@[simp]
theorem zGroupStructure_funMap_pi (xs : Fin 0 → Γ) :
    @Structure.funMap zGroupLang Γ (zGroupStructure Γ ϖ) 0 (.inr .pi) xs = ϖ :=
  (rfl)

/-- The relations of `orderedGroup` are interpreted in `zGroupStructure Γ ϖ` as in
`orderedGroupStructure Γ`. -/
@[simp]
theorem zGroupStructure_relMap_inl {n : ℕ} (r : orderedGroup.Relations n) :
    @Structure.RelMap zGroupLang Γ (zGroupStructure Γ ϖ) n (.inl r) =
      @Structure.RelMap orderedGroup Γ (orderedGroupStructure Γ) n r :=
  (rfl)

/-- The predicate `Dₖ` holds of `x` in `zGroupStructure Γ ϖ` exactly when `x 0` is a `k`-th
power. -/
@[simp]
theorem zGroupStructure_relMap_dvd (k : ℕ) (x : Fin 1 → Γ) :
    @Structure.RelMap zGroupLang Γ (zGroupStructure Γ ϖ) 1 (.inr (.dvd k)) x ↔
      ∃ y : Γ, y ^ k = x 0 :=
  Iff.rfl

/-- A term headed by an `orderedGroup` symbol is evaluated in `zGroupStructure Γ ϖ` by applying
its `orderedGroupStructure` interpretation to the values of its arguments. -/
@[simp]
theorem zGroupStructure_realize_func_inl {α : Type*} {n : ℕ} (f : orderedGroup.Functions n)
    (ts : Fin n → zGroupLang.Term α) (v : α → Γ) :
    @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) α v (.func (.inl f) ts) =
      @Structure.funMap orderedGroup Γ (orderedGroupStructure Γ) n f fun i =>
        @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) α v (ts i) :=
  let := zGroupStructure Γ ϖ
  (Term.realize_func v _ ts).trans (congrFun (zGroupStructure_funMap_inl f) _)

/-- The constant term `ϖ` evaluates to the chosen element in `zGroupStructure Γ ϖ`. -/
@[simp]
theorem zGroupStructure_realize_func_pi {α : Type*}
    (ts : Fin 0 → zGroupLang.Term α) (v : α → Γ) :
    @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) α v (.func (.inr .pi) ts) = ϖ :=
  let := zGroupStructure Γ ϖ
  (Term.realize_func v _ ts).trans (zGroupStructure_funMap_pi _)

/-- An atomic order formula `t₀ ≤ t₁` evaluates to `≤` in `zGroupStructure Γ ϖ`. -/
@[simp]
theorem zGroupStructure_realize_rel_le {α : Type*} {n : ℕ}
    (ts : Fin 2 → zGroupLang.Term (α ⊕ Fin n)) (v : α → Γ) (xs : Fin n → Γ) :
    @BoundedFormula.Realize zGroupLang Γ (zGroupStructure Γ ϖ) α n
      (Relations.boundedFormula (.inl leSymb) ts) v xs ↔
      @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _ (Sum.elim v xs) (ts 0) ≤
        @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _ (Sum.elim v xs) (ts 1) := by
  let := orderedGroupStructure Γ
  let := zGroupStructure Γ ϖ
  exact (BoundedFormula.realize_rel (L := zGroupLang) (R := .inl leSymb)).trans
    ((congrFun (zGroupStructure_relMap_inl leSymb) _).to_iff.trans (relMap_leSymb _))

/-- An atomic divisibility formula `Dₖ(t)` evaluates to `∃ y, y ^ k = t` in
`zGroupStructure Γ ϖ`. -/
@[simp]
theorem zGroupStructure_realize_rel_dvd {α : Type*} {n : ℕ} (k : ℕ)
    (ts : Fin 1 → zGroupLang.Term (α ⊕ Fin n)) (v : α → Γ) (xs : Fin n → Γ) :
    @BoundedFormula.Realize zGroupLang Γ (zGroupStructure Γ ϖ) α n
      (Relations.boundedFormula (.inr (.dvd k)) ts) v xs ↔
      ∃ y : Γ, y ^ k =
        @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _ (Sum.elim v xs) (ts 0) :=
  let := zGroupStructure Γ ϖ
  (BoundedFormula.realize_rel (L := zGroupLang) (R := .inr (.dvd k))).trans
    (zGroupStructure_relMap_dvd k _)

/-- A `zGroupLang`-structure is `zGroupStructure Γ ϖ` as soon as its `orderedGroup`-reduct is
`orderedGroupStructure Γ`, the constant `ϖ` denotes `ϖ`, and each `Dₖ` denotes the `k`-th powers. -/
theorem zGroupStructure_eq [S : zGroupLang.Structure Γ]
    (hred : orderedGroupStructure Γ = (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ)
    (hpi : ϖ = Structure.funMap (L := zGroupLang) (Sum.inr PiConst.pi) ![])
    (hdvd : ∀ (k : ℕ) (x : Γ),
      (∃ y : Γ, y ^ k = x) ↔ Structure.RelMap (L := zGroupLang) (Sum.inr (DivRel.dvd k)) ![x]) :
    zGroupStructure Γ ϖ = S := by
  apply Language.Structure.ext
  · funext n f xs
    rcases f with f | f
    · rw [zGroupStructure_funMap_inl, hred]
      rfl
    · cases f
      rw [zGroupStructure_funMap_pi, hpi]
      exact congrArg _ (funext fun i => i.elim0)
  · funext n r xs
    rcases r with r | r
    · rw [zGroupStructure_relMap_inl, hred]
      rfl
    · cases r with
      | dvd k =>
        refine propext ((zGroupStructure_relMap_dvd k xs).trans
          ((hdvd k (xs 0)).trans (iff_of_eq (congrArg _ ?_))))
        exact funext fun i => by fin_cases i; rfl

end ZGroupStructure

/-- The standard `zGroupLang`-structure on `Multiplicative ℤ`, with `ϖ = Multiplicative.ofAdd 1`. -/
@[instance_reducible]
def intZGroupStructure : zGroupLang.Structure (Multiplicative ℤ) :=
  zGroupStructure (Multiplicative ℤ) (Multiplicative.ofAdd 1)

section IntEmbedding

attribute [local instance] Group.structureOfGroup orderedGroupStructure intZGroupStructure

/-- A power `ϖ ^ m` of a least element `ϖ > 1` is a `k`-th power in `Γ` exactly when
`Multiplicative.ofAdd m` is a `k`-th power in `Multiplicative ℤ`. -/
private theorem exists_pow_eq_zpow_iff_of_isLeast {Γ : Type*} [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (k : ℕ) (m : ℤ) :
    (∃ y : Γ, y ^ k = ϖ ^ m) ↔ ∃ y : Multiplicative ℤ, y ^ k = Multiplicative.ofAdd m := by
  constructor
  · rintro ⟨y, hy⟩
    rcases k.eq_zero_or_pos with rfl | hk
    · have h0 : m = 0 := (zpow_right_strictMono hϖ.1).injective (by simpa using hy.symm)
      exact ⟨1, by simpa using congrArg Multiplicative.ofAdd h0.symm⟩
    · obtain ⟨r, hr, q, hq⟩ := Int.exists_lt_eq_add_mul hk m
      have hpow : ϖ ^ r = (y * (ϖ ^ q)⁻¹) ^ k := by
        rw [mul_pow, inv_pow, hy, hq, zpow_add, zpow_mul', zpow_natCast, zpow_natCast,
          mul_inv_cancel_right]
      have hr0 : r = 0 := eq_zero_of_pow_eq_pow_of_isLeast hϖ hr hpow
      exact ⟨Multiplicative.ofAdd q, Multiplicative.toAdd.injective (by simp [hq, hr0])⟩
  · rintro ⟨y, hy⟩
    refine ⟨ϖ ^ Multiplicative.toAdd y, ?_⟩
    have h := congrArg Multiplicative.toAdd hy
    rw [toAdd_pow, nsmul_eq_mul] at h
    rw [← zpow_natCast, ← zpow_mul, mul_comm, h, toAdd_ofAdd]

/-- The canonical `zGroupLang`-embedding of `Multiplicative ℤ` into an ordered abelian group with a
least element `ϖ > 1`, sending `ofAdd m` to `ϖ ^ m`. -/
def intZGroupEmbedding {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    letI := zGroupStructure Γ ϖ
    Multiplicative ℤ ↪[zGroupLang] Γ := by
  let := zGroupStructure Γ ϖ
  refine
    { toFun := fun m => ϖ ^ Multiplicative.toAdd m
      inj' := fun a b h => Multiplicative.toAdd.injective ((zpow_right_strictMono hϖ.1).injective h)
      map_fun' := fun {n} f xs => ?_
      map_rel' := fun {n} r xs => ?_ }
  · rcases f with f | f
    · rw [zGroupStructure_funMap_inl, zGroupStructure_funMap_inl]
      rcases f with f | f
      · rw [orderedGroupStructure_funMap, orderedGroupStructure_funMap]
        cases f <;> simp [zpow_add]
      · exact isEmptyElim f
    · cases f
      have h1 := zGroupStructure_funMap_pi (Γ := Multiplicative ℤ) (ϖ := Multiplicative.ofAdd 1) xs
      have h2 := zGroupStructure_funMap_pi (Γ := Γ) (ϖ := ϖ)
        ((fun m => ϖ ^ Multiplicative.toAdd m) ∘ xs)
      exact (congrArg (fun m => ϖ ^ Multiplicative.toAdd m) h1).trans (by simp [h2])
  · rcases r with r | r
    · rw [zGroupStructure_relMap_inl, zGroupStructure_relMap_inl]
      rcases r with r | r
      · exact isEmptyElim r
      · cases r
        have hΓ := relMap_leSymb (L := orderedGroup) (M := Γ)
          ((fun m => ϖ ^ Multiplicative.toAdd m) ∘ xs)
        have hZ := relMap_leSymb (L := orderedGroup) (M := Multiplicative ℤ) xs
        have hord : ϖ ^ Multiplicative.toAdd (xs 0) ≤ ϖ ^ Multiplicative.toAdd (xs 1) ↔
            xs 0 ≤ xs 1 := zpow_le_zpow_iff_right hϖ.1
        exact hΓ.trans (hord.trans hZ.symm)
    · cases r with
      | dvd k =>
        exact (zGroupStructure_relMap_dvd k _).trans
          ((exists_pow_eq_zpow_iff_of_isLeast hϖ k (Multiplicative.toAdd (xs 0))).trans
            (zGroupStructure_relMap_dvd k _).symm)

/-- `intZGroupEmbedding` sends `m` to `ϖ ^ Multiplicative.toAdd m`. -/
@[simp]
theorem intZGroupEmbedding_apply {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (m : Multiplicative ℤ) :
    letI := zGroupStructure Γ ϖ
    intZGroupEmbedding hϖ m = ϖ ^ Multiplicative.toAdd m :=
  (rfl)

end IntEmbedding

namespace OrderedGroup

open BoundedFormula Structure

/-- The constant term `ϖ` in `zGroupLang`. -/
def piTerm {α : Type*} : zGroupLang.Term α :=
  Constants.term (Sum.inr PiConst.pi)

/-- The sentence asserting that the constant `ϖ` is the least element greater than `1`. -/
def piLeastSentence : zGroupLang.Sentence :=
  ∀' ((&0 : zGroupLang.Term _) =' piTerm ⟹ LHom.sumInl.onBoundedFormula isLeastOneLtFormula)

/-- The sentence asserting that `Dₙ(x)` holds exactly when `x` is an `n`-th power. -/
noncomputable def divRelSentence (n : ℕ) : zGroupLang.Sentence :=
  ∀' (Relations.boundedFormula (Sum.inr (DivRel.dvd n)) ![&0] ⇔
    ∃' (LHom.sumInl.onTerm (LHom.sumInl.onTerm
      (group.wordTerm (FreeGroup.of (Sum.inr 1) ^ n))) =' &0))

/-- Evaluation of `piTerm` returns the interpretation of the constant `ϖ`. -/
@[simp]
theorem realize_piTerm {Γ α : Type*} [zGroupLang.Structure Γ] (v : α → Γ) :
    piTerm.realize v = funMap (L := zGroupLang) (Sum.inr PiConst.pi) ![] := by
  simp only [piTerm, Constants.term]
  exact congrArg _ (funext fun i => i.elim0)

end OrderedGroup

end TauCeti

namespace FirstOrder.Language.Theory

open TauCeti TauCeti.OrderedGroup

/-- The theory of `ℤ`-groups in the Presburger language `zGroupLang`: the axioms of
`Theory.zGroup`, the axiom that `ϖ` is the least element greater than `1`, and the defining
equivalences for the divisibility predicates `Dₙ`. -/
noncomputable def zGroupPresburger : zGroupLang.Theory :=
  LHom.sumInl.onTheory Theory.zGroup ∪ {piLeastSentence} ∪ Set.range divRelSentence

/-- The axioms of `Theory.zGroupPresburger`. -/
theorem zGroupPresburger_def :
    zGroupPresburger =
      LHom.sumInl.onTheory Theory.zGroup ∪ {piLeastSentence} ∪ Set.range divRelSentence :=
  (rfl)

/-- The axioms of `Theory.zGroup`, along `LHom.sumInl`, belong to `Theory.zGroupPresburger`. -/
theorem onTheory_zGroup_subset_zGroupPresburger :
    LHom.sumInl.onTheory Theory.zGroup ⊆ zGroupPresburger := by
  rw [zGroupPresburger_def]
  exact Set.subset_union_left.trans Set.subset_union_left

/-- `piLeastSentence` is an axiom of `Theory.zGroupPresburger`. -/
theorem piLeastSentence_mem_zGroupPresburger : piLeastSentence ∈ zGroupPresburger := by
  rw [zGroupPresburger_def]
  exact Set.subset_union_left (Set.subset_union_right (Set.mem_singleton _))

/-- Each `divRelSentence n` is an axiom of `Theory.zGroupPresburger`. -/
theorem divRelSentence_mem_zGroupPresburger (n : ℕ) : divRelSentence n ∈ zGroupPresburger := by
  rw [zGroupPresburger_def]
  exact Set.subset_union_right (Set.mem_range_self n)

end FirstOrder.Language.Theory

namespace TauCeti

namespace OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula Structure

section RealizePresburger

/-- `piLeastSentence` holds when `ϖ` is interpreted as the least element greater than `1`. -/
@[simp]
theorem realize_piLeastSentence {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [Preorder Γ]
    [S : zGroupLang.Structure Γ]
    (h : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ (orderedGroupStructure Γ) S) :
    Γ ⊨ piLeastSentence ↔
      IsLeast {γ : Γ | 1 < γ} (funMap (L := zGroupLang) (Sum.inr PiConst.pi) ![]) := by
  let := orderedGroupStructure Γ
  have := h
  simp [piLeastSentence, Sentence.Realize, Formula.Realize, LHom.realize_onBoundedFormula,
    realize_isLeastOneLtFormula, Fin.snoc]

/-- `divRelSentence n` holds when `Dₙ(x)` is interpreted as `∃ y, y ^ n = x`. -/
@[simp]
theorem realize_divRelSentence {Γ : Type*} [Group Γ] [LE Γ] [S : zGroupLang.Structure Γ]
    (h : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ (orderedGroupStructure Γ) S)
    (n : ℕ) :
    Γ ⊨ divRelSentence n ↔
      ∀ x : Γ, RelMap (L := zGroupLang) (Sum.inr (DivRel.dvd n)) ![x] ↔ ∃ y : Γ, y ^ n = x := by
  let := Group.structureOfGroup Γ
  let := orderedGroupStructure Γ
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  have := h
  simp only [divRelSentence, Sentence.Realize, Formula.Realize, realize_all, realize_iff,
    realize_ex, realize_bdEqual, LHom.realize_onTerm, group.realize_wordTerm]
  refine forall_congr' fun x => ?_
  have hrel : (Relations.boundedFormula (Sum.inr (DivRel.dvd n)) ![&0] :
      zGroupLang.BoundedFormula Empty 1).Realize default (Fin.snoc default x) ↔
      RelMap (L := zGroupLang) (Sum.inr (DivRel.dvd n)) ![x] :=
    (BoundedFormula.realize_rel (L := zGroupLang) (R := .inr (.dvd n))).trans
      (iff_of_eq (congrArg _ (funext fun i => by fin_cases i; simp [Fin.snoc])))
  exact iff_congr hrel (by simp [Fin.snoc])

end RealizePresburger

section ModelsPresburger

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- An ordered abelian group with `zGroupStructure Γ ϖ` models `Theory.zGroupPresburger` exactly
when it is a `ℤ`-group and `ϖ` is its least element greater than `1`. -/
theorem model_zGroupPresburger_iff (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (ϖ : Γ) :
    letI := zGroupStructure Γ ϖ
    Γ ⊨ Theory.zGroupPresburger ↔ IsPresburgerGroup Γ ∧ IsLeast {γ : Γ | 1 < γ} ϖ := by
  let := zGroupStructure Γ ϖ
  have hexp := zGroupStructure_isExpansionOn (Γ := Γ) (ϖ := ϖ)
  have hrange : Γ ⊨ Set.range divRelSentence ↔ ∀ n : ℕ, Γ ⊨ divRelSentence n := by
    simp [Theory.model_iff]
  rw [Theory.zGroupPresburger_def, Theory.model_union_iff, Theory.model_union_iff,
    Theory.model_singleton_iff, hrange, LHom.onTheory_model, model_zGroup_iff,
    realize_piLeastSentence hexp]
  have hpi : funMap (L := zGroupLang) (Sum.inr PiConst.pi) ![] = ϖ := zGroupStructure_funMap_pi _
  rw [hpi]
  refine ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, fun n => ?_⟩⟩
  exact (realize_divRelSentence hexp n).2 fun x => zGroupStructure_relMap_dvd n ![x]

/-- A `ℤ`-group equipped with `zGroupStructure Γ ϖ` at its least element `ϖ > 1` models
`Theory.zGroupPresburger`. -/
theorem model_zGroupPresburger {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hΓ : IsPresburgerGroup Γ) (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    letI := zGroupStructure Γ ϖ
    Γ ⊨ Theory.zGroupPresburger :=
  (model_zGroupPresburger_iff Γ ϖ).2 ⟨hΓ, hϖ⟩

/-- `Multiplicative ℤ` with `intZGroupStructure` models `Theory.zGroupPresburger`. -/
theorem model_zGroupPresburger_multiplicative_int :
    letI := intZGroupStructure
    Multiplicative ℤ ⊨ Theory.zGroupPresburger := by
  let := intZGroupStructure
  have hϖ : IsLeast {γ : Multiplicative ℤ | 1 < γ} (Multiplicative.ofAdd 1) := by
    refine ⟨by simp [← ofAdd_zero], fun γ hγ => ?_⟩
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
    have hγ' : Multiplicative.ofAdd 0 < Multiplicative.ofAdd m := by
      simpa only [Set.mem_ofPred_eq, ofAdd_zero] using hγ
    rw [Multiplicative.ofAdd_lt] at hγ'
    rw [Multiplicative.ofAdd_le]
    omega
  exact model_zGroupPresburger isPresburgerGroup_multiplicative_int hϖ

end ModelsPresburger

section OfModelPresburger

variable (Γ : Type*) [zGroupLang.Structure Γ] [hΓ : Γ ⊨ Theory.zGroupPresburger]

/-- The element named by the constant `ϖ` in a model of `Theory.zGroupPresburger`. -/
def piOfModel : Γ :=
  funMap (L := zGroupLang) (Sum.inr PiConst.pi) ![]

/-- The `orderedGroup`-reduct of a model of `Theory.zGroupPresburger` models `Theory.zGroup`. -/
theorem model_zGroup_reduct :
    @Theory.Model _ Γ ((LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ) Theory.zGroup :=
  (@LHom.onTheory_model _ _ Γ ((LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ) _
    LHom.sumInl _ Theory.zGroup).1
      (Theory.Model.mono hΓ Theory.onTheory_zGroup_subset_zGroupPresburger)

/-- The `orderedGroup`-reduct of a model of `Theory.zGroupPresburger` is a `ℤ`-group, and
`piOfModel Γ` is its least element greater than `1`. -/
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
  have hexp : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ
      (orderedGroupStructure Γ) ‹zGroupLang.Structure Γ› := by
    rw [orderedGroupStructure_of_orderedAbelianGroup Γ]
    infer_instance
  exact (realize_piLeastSentence hexp).1
    (Theory.realize_sentence_of_mem Theory.zGroupPresburger
      Theory.piLeastSentence_mem_zGroupPresburger)

/-- Reconstructing `zGroupStructure` from the reduct and `piOfModel Γ` recovers the structure of
a model of `Theory.zGroupPresburger`. -/
theorem zGroupStructure_of_zGroupPresburger :
    letI : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
    letI : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    zGroupStructure Γ (piOfModel Γ) = ‹_› := by
  let : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  let : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have hred := orderedGroupStructure_of_orderedAbelianGroup Γ
  have hexp : @LHom.IsExpansionOn orderedGroup zGroupLang LHom.sumInl Γ
      (orderedGroupStructure Γ) ‹zGroupLang.Structure Γ› := by
    rw [hred]
    infer_instance
  refine zGroupStructure_eq hred rfl fun k x => ?_
  exact ((realize_divRelSentence hexp k).1
    (Theory.realize_sentence_of_mem Theory.zGroupPresburger
      (Theory.divRelSentence_mem_zGroupPresburger k)) x).symm

/-- `Multiplicative ℤ` embeds into every model of `Theory.zGroupPresburger`. -/
theorem nonempty_int_embedding :
    letI := intZGroupStructure
    Nonempty (Multiplicative ℤ ↪[zGroupLang] Γ) := by
  let := intZGroupStructure
  let : orderedGroup.Structure Γ := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct Γ
  let : Γ ⊨ Theory.zGroup := model_zGroup_reduct Γ
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have := isOrderedMonoid_of_orderedAbelianGroup Γ
  have h := Nonempty.intro (intZGroupEmbedding (isLeast_piOfModel Γ))
  rwa [zGroupStructure_of_zGroupPresburger Γ] at h

end OfModelPresburger

section Terms

variable {α : Type*}

/-- The `zGroupLang`-term spelling a free-group word in the variables `α` and the constant `ϖ`. -/
private noncomputable def zGroupWordTerm (g : FreeGroup (α ⊕ Unit)) :
    zGroupLang.Term (α ⊕ Fin 0) :=
  (LHom.sumInl.onTerm (LHom.sumInl.onTerm (group.wordTerm g))).subst
    (Sum.elim (Term.var ∘ Sum.inl) fun _ => piTerm)

private theorem realize_zGroupWordTerm {Γ : Type u} [CommGroup Γ] [LE Γ] (ϖ : Γ)
    (v : α → Γ) (g : FreeGroup (α ⊕ Unit)) :
    @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _
      (Sum.elim v default) (zGroupWordTerm g) =
      FreeGroup.lift (Sum.elim v fun _ => ϖ) g := by
  let := Group.structureOfGroup Γ
  let := orderedGroupStructure Γ
  let := zGroupStructure Γ ϖ
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  have := zGroupStructure_isExpansionOn (Γ := Γ) (ϖ := ϖ)
  simp only [zGroupWordTerm, Term.realize_subst, LHom.realize_onTerm, group.realize_wordTerm]
  congr 1
  ext (a | u)
  · simp
  · simpa using zGroupStructure_funMap_pi (Γ := Γ) (ϖ := ϖ) ![]

/-- Every term of `zGroupLang` in variables `α` and one further variable evaluates, in every
`zGroupStructure Γ ϖ` on a commutative group, to `g(v, ϖ) * c ^ k`. -/
private theorem exists_realize_eq_lift_mul_zpow (t : zGroupLang.Term ((α ⊕ Fin 1) ⊕ Fin 0)) :
    ∃ s : FreeGroup (α ⊕ Unit) × ℤ, ∀ (Γ : Type u) [CommGroup Γ] [LE Γ] (ϖ : Γ)
      (v : α → Γ) (c : Γ),
      @Term.realize zGroupLang Γ (zGroupStructure Γ ϖ) _
        (Sum.elim (Sum.elim v (Fin.snoc default c)) default) t =
        FreeGroup.lift (Sum.elim v fun _ => ϖ) s.1 * c ^ s.2 := by
  induction t with
  | var x =>
    rcases x with (a | i) | i
    · exact ⟨(FreeGroup.of (Sum.inl a), 0), fun Γ _ _ ϖ v c => by simp⟩
    · exact ⟨(1, 1), fun Γ _ _ ϖ v c => by simp [Fin.snoc, Subsingleton.elim i 0]⟩
    · exact i.elim0
  | func f ts ih =>
    rcases f with f | f
    · rcases f with f | f
      · cases f with
        | one => exact ⟨(1, 0), fun Γ _ _ ϖ v c => by
            let := Group.structureOfGroup Γ
            exact (zGroupStructure_realize_func_inl (.inl Group.oneFunc) ts _).trans <| by
              simp [orderedGroupStructure_funMap]⟩
        | inv =>
          obtain ⟨s, hs⟩ := ih 0
          exact ⟨(s.1⁻¹, -s.2), fun Γ _ _ ϖ v c => by
            let := Group.structureOfGroup Γ
            exact (zGroupStructure_realize_func_inl (.inl Group.invFunc) ts _).trans <| by
              simp [orderedGroupStructure_funMap, hs, mul_comm]⟩
        | mul =>
          obtain ⟨s, hs⟩ := ih 0
          obtain ⟨s', hs'⟩ := ih 1
          exact ⟨(s.1 * s'.1, s.2 + s'.2), fun Γ _ _ ϖ v c => by
            let := Group.structureOfGroup Γ
            exact (zGroupStructure_realize_func_inl (.inl Group.mulFunc) ts _).trans <| by
              simp [orderedGroupStructure_funMap, hs, hs', zpow_add, mul_mul_mul_comm]⟩
      · exact isEmptyElim f
    · cases f
      exact ⟨(FreeGroup.of (Sum.inr ()), 0), fun Γ _ _ ϖ v c =>
        (zGroupStructure_realize_func_pi ts _).trans (by simp)⟩

/-- An inequality between two `zGroupLang`-terms reduces uniformly to `g(v, ϖ) * c ^ k ≤ 1`. -/
private theorem exists_realize_le_iff (t t' : zGroupLang.Term ((α ⊕ Fin 1) ⊕ Fin 0)) :
    ∃ s : FreeGroup (α ⊕ Unit) × ℤ, ∀ (Γ : Type u) [CommGroup Γ] [LinearOrder Γ]
      [IsOrderedMonoid Γ] (ϖ : Γ) (v : α → Γ) (c : Γ),
      letI := zGroupStructure Γ ϖ
      t.realize (Sum.elim (Sum.elim v (Fin.snoc default c)) default) ≤
          t'.realize (Sum.elim (Sum.elim v (Fin.snoc default c)) default) ↔
        FreeGroup.lift (Sum.elim v fun _ => ϖ) s.1 * c ^ s.2 ≤ 1 := by
  obtain ⟨s, hs⟩ := exists_realize_eq_lift_mul_zpow.{u} t
  obtain ⟨s', hs'⟩ := exists_realize_eq_lift_mul_zpow.{u} t'
  refine ⟨(s.1 * s'.1⁻¹, s.2 - s'.2), fun Γ _ _ _ ϖ v c => ?_⟩
  let := zGroupStructure Γ ϖ
  rw [hs, hs', ← div_le_one']
  simp only [map_mul, map_inv, zpow_sub, div_eq_mul_inv, mul_inv, mul_mul_mul_comm]

/-- Atomic `zGroupLang`-formulas in `(v, c)` are determined uniformly by finitely many
inequalities `g(v, ϖ) * c ^ k ≤ 1` and divisibility conditions `∃ y, y ^ m = g(v, ϖ) * c ^ k`. -/
private theorem exists_finset_realize_iff_of_isAtomic {φ : zGroupLang.Formula (α ⊕ Fin 1)}
    (hφ : φ.IsAtomic) :
    ∃ (S : Finset (FreeGroup (α ⊕ Unit) × ℤ)) (T : Finset (FreeGroup (α ⊕ Unit) × ℤ × ℕ)),
      ∀ {M N : Type u} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
        [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
        (ϖM : M) (ϖN : N) (x : α → M) (b : M) (y : α → N) (c : N),
        (∀ s ∈ S,
          FreeGroup.lift (Sum.elim x fun _ => ϖM) s.1 * b ^ s.2 ≤ 1 ↔
          FreeGroup.lift (Sum.elim y fun _ => ϖN) s.1 * c ^ s.2 ≤ 1) →
        (∀ t ∈ T,
          (∃ z : M, z ^ t.2.2 = FreeGroup.lift (Sum.elim x fun _ => ϖM) t.1 * b ^ t.2.1) ↔
          (∃ z : N, z ^ t.2.2 = FreeGroup.lift (Sum.elim y fun _ => ϖN) t.1 * c ^ t.2.1)) →
        (@Formula.Realize zGroupLang M (zGroupStructure M ϖM) _ φ
            (Sum.elim x (Fin.snoc default b)) ↔
         @Formula.Realize zGroupLang N (zGroupStructure N ϖN) _ φ
            (Sum.elim y (Fin.snoc default c))) := by
  classical
  cases hφ with
  | equal t t' =>
    obtain ⟨s, hs⟩ := exists_realize_le_iff.{u} t t'
    obtain ⟨s', hs'⟩ := exists_realize_le_iff.{u} t' t
    refine ⟨{s, s'}, ∅, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c hS _ => ?_⟩
    let := zGroupStructure M ϖM
    let := zGroupStructure N ϖN
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at hS
    simp only [Formula.Realize, realize_bdEqual, le_antisymm_iff, hs, hs', hS.1, hS.2]
  | rel R ts =>
    rcases R with R | R
    · rcases R with R | R
      · exact isEmptyElim R
      · cases R
        obtain ⟨s, hs⟩ := exists_realize_le_iff.{u} (ts 0) (ts 1)
        refine ⟨{s}, ∅, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c hS _ => ?_⟩
        simp only [Finset.mem_singleton, forall_eq] at hS
        have hM := zGroupStructure_realize_rel_le (Γ := M) (ϖ := ϖM) ts
          (Sum.elim x (Fin.snoc default b)) default
        have hN := zGroupStructure_realize_rel_le (Γ := N) (ϖ := ϖN) ts
          (Sum.elim y (Fin.snoc default c)) default
        exact hM.trans (((hs M ϖM x b).trans (hS.trans (hs N ϖN y c).symm)).trans hN.symm)
    · cases R with
      | dvd k =>
        obtain ⟨s, hs⟩ := exists_realize_eq_lift_mul_zpow.{u} (ts 0)
        refine ⟨∅, {(s.1, s.2, k)}, fun {M N} _ _ _ _ _ _ ϖM ϖN x b y c _ hT => ?_⟩
        simp only [Finset.mem_singleton, forall_eq] at hT
        have hM := zGroupStructure_realize_rel_dvd (Γ := M) (ϖ := ϖM) k ts
          (Sum.elim x (Fin.snoc default b)) default
        have hN := zGroupStructure_realize_rel_dvd (Γ := N) (ϖ := ϖN) k ts
          (Sum.elim y (Fin.snoc default c)) default
        rw [hs M ϖM x b] at hM
        rw [hs N ϖN y c] at hN
        exact hM.trans (hT.trans hN.symm)

/-- The truth of a quantifier-free `zGroupLang`-formula in `(v, c)` is determined uniformly by
finitely many inequalities `g(v, ϖ) * c ^ k ≤ 1` and divisibility conditions
`∃ y, y ^ m = g(v, ϖ) * c ^ k`. -/
private theorem exists_finset_realize_iff {φ : zGroupLang.Formula (α ⊕ Fin 1)} (hφ : φ.IsQF) :
    ∃ (S : Finset (FreeGroup (α ⊕ Unit) × ℤ)) (T : Finset (FreeGroup (α ⊕ Unit) × ℤ × ℕ)),
      ∀ {M N : Type u} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
        [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
        (ϖM : M) (ϖN : N) (x : α → M) (b : M) (y : α → N) (c : N),
        (∀ s ∈ S,
          FreeGroup.lift (Sum.elim x fun _ => ϖM) s.1 * b ^ s.2 ≤ 1 ↔
          FreeGroup.lift (Sum.elim y fun _ => ϖN) s.1 * c ^ s.2 ≤ 1) →
        (∀ t ∈ T,
          (∃ z : M, z ^ t.2.2 = FreeGroup.lift (Sum.elim x fun _ => ϖM) t.1 * b ^ t.2.1) ↔
          (∃ z : N, z ^ t.2.2 = FreeGroup.lift (Sum.elim y fun _ => ϖN) t.1 * c ^ t.2.1)) →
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
    let := zGroupStructure M ϖM
    let := zGroupStructure N ϖN
    have h₁ := hST ϖM ϖN x b y c
      (fun s hs => hS s (Finset.mem_union_left _ hs))
      (fun t ht => hT t (Finset.mem_union_left _ ht))
    have h₂ := hST' ϖM ϖN x b y c
      (fun s hs => hS s (Finset.mem_union_right _ hs))
      (fun t ht => hT t (Finset.mem_union_right _ ht))
    rw [Formula.Realize, Formula.Realize] at h₁ h₂ ⊢
    rw [realize_imp, realize_imp, h₁, h₂]

/-- If two tuples `x` and `y` in ordered abelian groups with `zGroupStructure` satisfy the same
quantifier-free `zGroupLang`-formulas, and the group of `x` is a `ℤ`-group with least element
`ϖM > 1`, then every quantifier-free formula with parameters `x` that has a solution in `M` has
one with parameters `y` in `N`. -/
private theorem exists_realize_of_isQF {M N : Type u} [CommGroup M] [LinearOrder M]
    [IsOrderedMonoid M] [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
    {ϖM : M} {ϖN : N} (hϖM : IsLeast {γ : M | 1 < γ} ϖM) (hM : IsPresburgerGroup M)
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
  have hle (g : FreeGroup (α ⊕ Unit)) :
      FreeGroup.lift (Sum.elim x fun _ => ϖM) g ≤ 1 ↔
      FreeGroup.lift (Sum.elim y fun _ => ϖN) g ≤ 1 := by
    let ψ : zGroupLang.Formula α :=
      Relations.boundedFormula (.inl leSymb) ![zGroupWordTerm g, zGroupWordTerm 1]
    have hM := (zGroupStructure_realize_rel_le (Γ := M) (ϖ := ϖM)
      ![zGroupWordTerm g, zGroupWordTerm 1] x default).trans (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, realize_zGroupWordTerm, map_one]
        exact Iff.rfl)
    have hN := (zGroupStructure_realize_rel_le (Γ := N) (ϖ := ϖN)
      ![zGroupWordTerm g, zGroupWordTerm 1] y default).trans (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, realize_zGroupWordTerm, map_one]
        exact Iff.rfl)
    exact hM.symm.trans ((hxy ψ (IsAtomic.rel _ _).isQF).trans hN)
  have hpow (n : ℕ) (g : FreeGroup (α ⊕ Unit)) :
      (∃ z : M, z ^ n = FreeGroup.lift (Sum.elim x fun _ => ϖM) g) ↔
      (∃ z : N, z ^ n = FreeGroup.lift (Sum.elim y fun _ => ϖN) g) := by
    let ψ : zGroupLang.Formula α :=
      Relations.boundedFormula (.inr (.dvd n)) ![zGroupWordTerm g]
    have hM := (zGroupStructure_realize_rel_dvd (Γ := M) (ϖ := ϖM) n
      ![zGroupWordTerm g] x default).trans (by
        simp only [Matrix.cons_val_zero, realize_zGroupWordTerm]
        exact Iff.rfl)
    have hN := (zGroupStructure_realize_rel_dvd (Γ := N) (ϖ := ϖN) n
      ![zGroupWordTerm g] y default).trans (by
        simp only [Matrix.cons_val_zero, realize_zGroupWordTerm]
        exact Iff.rfl)
    exact hM.symm.trans ((hxy ψ (IsAtomic.rel _ _).isQF).trans hN)
  obtain ⟨c, hS, hT⟩ := exists_forall_mul_zpow_le_one_and_pow_iff hϖM hM
    (show FreeGroup.lift (Sum.elim x fun _ => ϖM) (FreeGroup.of (Sum.inr ())) = ϖM by simp)
    hle hpow S T b
  exact ⟨c, (hST ϖM ϖN x b y c hS hT).1 hb⟩

end Terms

end OrderedGroup

end TauCeti

namespace FirstOrder.Language.Theory

open TauCeti TauCeti.OrderedGroup

/-- **Presburger quantifier elimination** (Presburger, 1929; Marker, Corollary 3.1.21). In the
Presburger language `zGroupLang`, the theory of `ℤ`-groups eliminates quantifiers. -/
theorem hasQuantifierElimination_zGroupPresburger :
    HasQuantifierElimination.{w} zGroupPresburger := by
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
  -- `key` is about `zGroupStructure`; `zGroupStructure_of_zGroupPresburger` rewrites it to the
  -- given structures of the models `M` and `N`.
  have key := exists_realize_of_isQF.{0} (isLeast_piOfModel M) (isPresburgerGroup_of_zGroup M)
    (ϖN := piOfModel N) (x := f ∘ a) (y := g ∘ a)
  rw [zGroupStructure_of_zGroupPresburger M, zGroupStructure_of_zGroupPresburger N] at key
  exact key (fun ψ hψ => (hψ.realize_formula_embedding f).trans
    (hψ.realize_formula_embedding g).symm) hφ hb

/-- The theory of `ℤ`-groups in the Presburger language is model complete. -/
theorem isModelComplete_zGroupPresburger : zGroupPresburger.IsModelComplete :=
  hasQuantifierElimination_zGroupPresburger.{0}.isModelComplete

/-- The theory of `ℤ`-groups in the Presburger language is complete. -/
theorem isComplete_zGroupPresburger : zGroupPresburger.IsComplete := by
  let := intZGroupStructure
  have := model_zGroupPresburger_multiplicative_int
  exact hasQuantifierElimination_zGroupPresburger.{0}.isComplete_of_embedding
    (Model.isSatisfiable (Multiplicative ℤ)) (Multiplicative ℤ)
    fun M => nonempty_int_embedding M

/-- In the Presburger expansion, the complete theory of `Multiplicative ℤ` eliminates
quantifiers. -/
theorem hasQuantifierElimination_completeTheory_multiplicative_int :
    letI := intZGroupStructure
    HasQuantifierElimination.{w} (zGroupLang.completeTheory (Multiplicative ℤ)) := by
  let := intZGroupStructure
  have := model_zGroupPresburger_multiplicative_int
  exact hasQuantifierElimination_zGroupPresburger.mono (Theory.model_iff_subset_completeTheory.1
    this)

/-- The theory of `ℤ`-groups in the language `orderedGroup` of ordered groups is complete. -/
theorem isComplete_zGroup : zGroup.IsComplete := by
  let := orderedGroupStructure (Multiplicative ℤ)
  have := model_zGroup_multiplicative_int
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2
    ⟨Model.isSatisfiable (Multiplicative ℤ), fun M N => ?_⟩
  let := commGroupOfModel M
  let := linearOrderOfModel M
  have := isOrderedMonoid_of_orderedAbelianGroup M
  let := commGroupOfModel N
  let := linearOrderOfModel N
  have := isOrderedMonoid_of_orderedAbelianGroup N
  have hM := isPresburgerGroup_of_zGroup M
  have hN := isPresburgerGroup_of_zGroup N
  obtain ⟨ϖM, hϖM⟩ := hM.exists_isLeast
  obtain ⟨ϖN, hϖN⟩ := hN.exists_isLeast
  let := zGroupStructure M ϖM
  let := zGroupStructure N ϖN
  have := model_zGroupPresburger hM hϖM
  have := model_zGroupPresburger hN hϖN
  have heq : M ≅[zGroupLang] N := isComplete_zGroupPresburger.models_elementarily_equivalent M N
  refine elementarilyEquivalent_iff.2 fun φ => ?_
  have h := heq.realize_sentence (LHom.sumInl.onSentence φ)
  have hexpM := zGroupStructure_isExpansionOn (Γ := M) (ϖ := ϖM)
  have hexpN := zGroupStructure_isExpansionOn (Γ := N) (ϖ := ϖN)
  rw [@LHom.realize_onSentence _ _ M (orderedGroupStructure M) (zGroupStructure M ϖM)
        LHom.sumInl hexpM φ,
      @LHom.realize_onSentence _ _ N (orderedGroupStructure N) (zGroupStructure N ϖN)
        LHom.sumInl hexpN φ,
      orderedGroupStructure_of_orderedAbelianGroup M,
      orderedGroupStructure_of_orderedAbelianGroup N] at h
  exact h

/-- The theory of `ℤ`-groups in `orderedGroup` is not model complete: the doubling embedding
`x ↦ x ^ 2` of `Multiplicative ℤ` into itself does not preserve the least element greater than
`1`. -/
theorem not_isModelComplete_zGroup : ¬ zGroup.IsModelComplete := by
  intro hmc
  let := Group.structureOfGroup (Multiplicative ℤ)
  let := orderedGroupStructure (Multiplicative ℤ)
  have := model_zGroup_multiplicative_int
  let f : Multiplicative ℤ ↪[orderedGroup] Multiplicative ℤ :=
    { toFun := fun x => x ^ 2
      inj' := fun a b h => by
        have := congrArg Multiplicative.toAdd h
        simp only [toAdd_pow, nsmul_eq_mul] at this
        exact Multiplicative.toAdd.injective (by omega)
      map_fun' := fun {n} fn xs => by
        rcases fn with fn | fn
        · rw [orderedGroupStructure_funMap]
          cases fn <;> simp [mul_pow]
        · exact isEmptyElim fn
      map_rel' := fun {n} r xs => by
        rcases r with r | r
        · exact isEmptyElim r
        · cases r
          have h1 := relMap_leSymb (L := orderedGroup) (M := Multiplicative ℤ)
            ((fun x => x ^ 2) ∘ xs)
          have h2 := relMap_leSymb (L := orderedGroup) (M := Multiplicative ℤ) xs
          have hord : (xs 0) ^ 2 ≤ (xs 1) ^ 2 ↔ xs 0 ≤ xs 1 := by
            rw [← zpow_natCast (xs 0) 2, ← zpow_natCast (xs 1) 2]
            exact zpow_le_zpow_iff_left (by omega : (0 : ℤ) < (2 : ℕ))
          exact h1.trans (hord.trans h2.symm) }
  have h := hmc.realize_embedding f isLeastOneLtFormula.toFormula
    (Sum.elim Empty.elim fun _ => Multiplicative.ofAdd 1)
  rw [BoundedFormula.realize_toFormula, BoundedFormula.realize_toFormula] at h
  have h1 : isLeastOneLtFormula.Realize (f ∘ Empty.elim)
      (f ∘ fun _ : Fin 1 => Multiplicative.ofAdd 1) := h.2 <|
    (realize_isLeastOneLtFormula _ _).2 ⟨by simp [← ofAdd_zero], fun γ hγ => by
      obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
      have hγ' : Multiplicative.ofAdd 0 < Multiplicative.ofAdd m := by
        simpa only [Set.mem_ofPred_eq, ofAdd_zero] using hγ
      rw [Multiplicative.ofAdd_lt] at hγ'
      simp only [Function.comp_apply, Sum.elim_inr, Multiplicative.ofAdd_le]
      omega⟩
  have h2 : (Multiplicative.ofAdd 1 : Multiplicative ℤ) ^ 2 ≤ Multiplicative.ofAdd 1 :=
    ((realize_isLeastOneLtFormula _ _).1 h1).2
      (show (1 : Multiplicative ℤ) < Multiplicative.ofAdd 1 by simp [← ofAdd_zero])
  rw [← ofAdd_nsmul, Multiplicative.ofAdd_le] at h2
  norm_num at h2

/-- The theory of `ℤ`-groups in `orderedGroup` does not eliminate quantifiers. -/
theorem not_hasQuantifierElimination_zGroup : ¬ HasQuantifierElimination.{w} zGroup :=
  fun h => not_isModelComplete_zGroup h.isModelComplete

end FirstOrder.Language.Theory

namespace TauCeti.OrderedGroup

open FirstOrder FirstOrder.Language

/-- Any two models of `Theory.zGroupPresburger`, possibly in different universes, are elementarily
equivalent. -/
theorem elementarilyEquivalent_of_zGroupPresburger (M N : Type*) [zGroupLang.Structure M]
    [zGroupLang.Structure N] [M ⊨ Theory.zGroupPresburger] [N ⊨ Theory.zGroupPresburger] :
    M ≅[zGroupLang] N := by
  let : orderedGroup.Structure M := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct M
  let : M ⊨ Theory.zGroup := model_zGroup_reduct M
  let : orderedGroup.Structure N := (LHom.sumInl : orderedGroup →ᴸ zGroupLang).reduct N
  let : N ⊨ Theory.zGroup := model_zGroup_reduct N
  have : Nonempty M := ⟨(commGroupOfModel M).one⟩
  have : Nonempty N := ⟨(commGroupOfModel N).one⟩
  exact Theory.isComplete_zGroupPresburger.models_elementarily_equivalent M N

/-- In the Presburger language `zGroupLang`, `Multiplicative ℤ` embeds elementarily into every
`ℤ`-group. -/
noncomputable def intElementaryEmbedding {Γ : Type*} [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] {ϖ : Γ} (hΓ : IsPresburgerGroup Γ)
    (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    letI := intZGroupStructure
    letI := zGroupStructure Γ ϖ
    Multiplicative ℤ ↪ₑ[zGroupLang] Γ := by
  let := intZGroupStructure
  let := zGroupStructure Γ ϖ
  have := model_zGroupPresburger_multiplicative_int
  have := model_zGroupPresburger hΓ hϖ
  exact Theory.isModelComplete_zGroupPresburger.toElementaryEmbedding (intZGroupEmbedding hϖ)

/-- `intElementaryEmbedding` sends `m` to `ϖ ^ Multiplicative.toAdd m`. -/
@[simp]
theorem intElementaryEmbedding_apply {Γ : Type*} [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] {ϖ : Γ} (hΓ : IsPresburgerGroup Γ)
    (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (m : Multiplicative ℤ) :
    letI := intZGroupStructure
    letI := zGroupStructure Γ ϖ
    intElementaryEmbedding hΓ hϖ m = ϖ ^ Multiplicative.toAdd m := by
  let := intZGroupStructure
  let := zGroupStructure Γ ϖ
  have := model_zGroupPresburger_multiplicative_int
  have := model_zGroupPresburger hΓ hϖ
  exact congrFun (Theory.IsModelComplete.coe_toElementaryEmbedding
    Theory.isModelComplete_zGroupPresburger (intZGroupEmbedding hϖ)) m

/-- Any two models of `Theory.zGroup`, possibly in different universes, are elementarily
equivalent. -/
theorem elementarilyEquivalent_of_zGroup (M N : Type*) [orderedGroup.Structure M]
    [orderedGroup.Structure N] [M ⊨ Theory.zGroup] [N ⊨ Theory.zGroup] :
    M ≅[orderedGroup] N := by
  have : Nonempty M := ⟨(commGroupOfModel M).one⟩
  have : Nonempty N := ⟨(commGroupOfModel N).one⟩
  exact Theory.isComplete_zGroup.models_elementarily_equivalent M N

attribute [local instance] orderedGroupStructure

/-- **Robinson–Zakon characterization of `ℤ`-groups** (Robinson and Zakon, Theorem 4.7). An ordered
abelian group is elementarily equivalent to `Multiplicative ℤ` in the language of ordered groups
exactly when it is a `ℤ`-group. -/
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

/-- The discretely ordered group `Multiplicative (ℤ ×ₗ ℤ)` is not elementarily equivalent to
`Multiplicative ℤ` as an ordered group. -/
theorem not_elementarilyEquivalent_multiplicative_int_lex_int :
    ¬ (Multiplicative (ℤ ×ₗ ℤ) ≅[orderedGroup] Multiplicative ℤ) := by
  rw [elementarilyEquivalent_multiplicative_int_iff]
  exact not_isPresburgerGroup_multiplicative_int_lex_int

end TauCeti.OrderedGroup
