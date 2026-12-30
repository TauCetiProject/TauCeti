/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.Group.Basic
public import TauCeti.ModelTheory.Order
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Algebra.Group.TermWord
import TauCeti.ModelTheory.Semantics

/-!
# The language of ordered groups

`TauCeti.orderedGroup` is the language of groups, written multiplicatively, together with a binary
relation symbol `≤`, and it has a constant symbol for the identity (`Nonempty
orderedGroup.Constants`). A type with group operations and an order is a structure in this language
through `TauCeti.orderedGroupStructure`: the group symbols denote the operations and `≤` denotes
the order. Conversely, a structure whose symbols are interpreted by the operations and the order is
`TauCeti.orderedGroupStructure` (`TauCeti.orderedGroupStructure_eq`). The trivial group embeds into
every group with a preorder (`TauCeti.orderedGroupPUnitEmbedding`), and `Multiplicative ℤ` embeds
into every ordered abelian group with a specified element `ϖ > 1`
(`TauCeti.orderedGroupIntEmbedding`, unique once the image of `Multiplicative.ofAdd 1` is fixed by
`TauCeti.eq_orderedGroupIntEmbedding`). In commutative groups, terms in parameters `α` and one
distinguished variable `none : Option α` normalize to `g(v) * c ^ k`
(`FirstOrder.Language.Term.exists_realize_eq_lift_mul_zpow`); in commutative groups with a
right-monotone order (in particular, ordered abelian groups), inequalities between such terms
normalize to `g(v) * c ^ k ≤ 1` (`FirstOrder.Language.Term.exists_realize_le_iff`), and the truth
of a quantifier-free `orderedGroup`-formula in parameters `α` and one further variable is
determined by finitely many such inequalities
(`FirstOrder.Language.BoundedFormula.IsQF.exists_finset_realize_orderedGroupStructure_iff`). This
is the language in which ordered abelian groups, and in particular the value groups of valued
fields, are compared up to elementary equivalence.
-/

public section

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- The language of ordered groups, written multiplicatively: the language of groups with a binary
relation symbol `≤`. -/
abbrev orderedGroup : Language := Language.group.sum Language.order

/-- `orderedGroup` has a constant symbol (the group identity). -/
instance : Nonempty orderedGroup.Constants := ⟨.inl Group.oneFunc⟩

/-- The `orderedGroup`-structure of a type with group operations and an order: the group symbols
denote the operations and the symbol `≤` denotes the order. -/
@[instance_reducible]
def orderedGroupStructure (Γ : Type*) [One Γ] [Inv Γ] [Mul Γ] [LE Γ] : orderedGroup.Structure Γ :=
  @sumStructure Language.group Language.order Γ (Group.structureOfGroup Γ) (orderStructure Γ)

variable {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [LE Γ]

/-- Along `LHom.sumInl`, `orderedGroupStructure Γ` expands the usual group structure on `Γ`. -/
theorem orderedGroupStructure_isExpansionOn :
    @LHom.IsExpansionOn Language.group orderedGroup LHom.sumInl Γ
      (Group.structureOfGroup Γ) (orderedGroupStructure Γ) := by
  infer_instance

/-- The group operations in `orderedGroupStructure Γ` are those of `Group.structureOfGroup`. -/
@[simp]
theorem orderedGroupStructure_funMap {n : ℕ} (f : Language.group.Functions n) :
    @Structure.funMap orderedGroup Γ (orderedGroupStructure Γ) n (.inl f) =
      @Structure.funMap Language.group Γ (Group.structureOfGroup Γ) n f := by
  exact Eq.refl _

/-- A term headed by a group symbol `f` is evaluated in `orderedGroupStructure Γ` by applying the
group operation `f` to the values of its arguments. -/
@[simp]
theorem orderedGroupStructure_realize_func {α : Type*} {n : ℕ} (f : Language.group.Functions n)
    (ts : Fin n → orderedGroup.Term α) (v : α → Γ) :
    @Term.realize orderedGroup Γ (orderedGroupStructure Γ) α v (.func (.inl f) ts) =
      @Structure.funMap Language.group Γ (Group.structureOfGroup Γ) n f fun i =>
        @Term.realize orderedGroup Γ (orderedGroupStructure Γ) α v (ts i) :=
  let := orderedGroupStructure Γ
  (Term.realize_func v _ ts).trans (congrFun (orderedGroupStructure_funMap f) _)

/-- The symbol `≤` denotes the order of `Γ` in `orderedGroupStructure Γ`. -/
instance orderedStructure_orderedGroupStructure :
    @OrderedStructure orderedGroup Γ _ _ (orderedGroupStructure Γ) :=
  let := Group.structureOfGroup Γ
  let := orderStructure Γ
  orderedStructure_sum

/-- An `orderedGroup`-structure is `orderedGroupStructure Γ` as soon as the operations and the order
of `Γ` are the interpretations of its symbols. -/
theorem orderedGroupStructure_eq [S : orderedGroup.Structure Γ]
    (one : (1 : Γ) = Structure.funMap (L := orderedGroup) (Sum.inl Group.oneFunc) ![])
    (inv : ∀ x : Γ, x⁻¹ = Structure.funMap (L := orderedGroup) (Sum.inl Group.invFunc) ![x])
    (mul : ∀ x y : Γ,
      x * y = Structure.funMap (L := orderedGroup) (Sum.inl Group.mulFunc) ![x, y])
    (le : ∀ x y : Γ, x ≤ y ↔ Structure.RelMap (leSymb : orderedGroup.Relations 2) ![x, y]) :
    orderedGroupStructure Γ = S := by
  apply Language.Structure.ext
  · funext n f xs
    rcases f with f | f
    · -- `LHom.reduct` interprets each group symbol as its image under `LHom.sumInl`, by definition.
      rw [orderedGroupStructure_funMap]
      exact congrArg (fun T : Language.group.Structure Γ => T.funMap f xs)
        (Group.structureOfGroup_eq (S := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
          one inv mul)
    · exact isEmptyElim f
  · funext n r xs
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      refine propext ((relMap_leSymb xs).trans ((le _ _).trans (iff_of_eq (congrArg _ ?_))))
      exact funext fun i => by fin_cases i <;> rfl

section PUnit

attribute [local instance] Group.structureOfGroup orderedGroupStructure

universe v

/-- The trivial group embeds into every group with a preorder, in the language of ordered groups. -/
def orderedGroupPUnitEmbedding (Γ : Type*) [Group Γ] [Preorder Γ] :
    PUnit.{v + 1} ↪[orderedGroup] Γ where
  toFun _ := 1
  inj' := Function.injective_of_subsingleton _
  map_fun' {n} f xs := by
    rcases f with f | f
    · rw [orderedGroupStructure_funMap]
      cases f <;> simp
    · exact isEmptyElim f
  map_rel' {n} r xs := by
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      exact iff_of_true ((relMap_leSymb _).2 le_rfl) ((relMap_leSymb _).2 le_rfl)

/-- The embedding of the trivial group sends its element to the identity. -/
@[simp]
theorem orderedGroupPUnitEmbedding_apply (Γ : Type*) [Group Γ] [Preorder Γ] (x : PUnit.{v + 1}) :
    orderedGroupPUnitEmbedding Γ x = 1 :=
  (rfl)

end PUnit

section IntEmbedding

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- The `orderedGroup`-embedding `Multiplicative ℤ ↪[orderedGroup] Γ` sending
`ofAdd m ↦ ϖ ^ m`, for any element `ϖ > 1` of a partially ordered abelian group `Γ`. -/
def orderedGroupIntEmbedding (Γ : Type*) [CommGroup Γ] [PartialOrder Γ] [IsOrderedMonoid Γ]
    {ϖ : Γ} (hϖ : 1 < ϖ) : Multiplicative ℤ ↪[orderedGroup] Γ where
  toFun := zpowersHom Γ ϖ
  inj' _ _ h := by
    rw [zpowersHom_apply, zpowersHom_apply] at h
    exact Multiplicative.toAdd.injective ((zpow_right_strictMono hϖ).injective h)
  map_fun' {n} f xs := by
    rcases f with f | f
    · rw [orderedGroupStructure_funMap, orderedGroupStructure_funMap]
      simpa only [MonoidHom.coe_groupLanguageHom] using
        (zpowersHom Γ ϖ).groupLanguageHom.map_fun f xs
    · exact isEmptyElim f
  map_rel' {n} r xs := by
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      exact (relMap_leSymb (L := orderedGroup) (M := Γ) _).trans <| by
        simp only [Function.comp_apply, zpowersHom_apply, zpow_le_zpow_iff_right hϖ,
          Multiplicative.toAdd_le]
        exact (relMap_leSymb (L := orderedGroup) (M := Multiplicative ℤ) _).symm

/-- The embedding `orderedGroupIntEmbedding` sends `x` to `ϖ ^ x.toAdd`. -/
@[simp]
theorem orderedGroupIntEmbedding_apply (Γ : Type*) [CommGroup Γ] [PartialOrder Γ]
    [IsOrderedMonoid Γ] {ϖ : Γ} (hϖ : 1 < ϖ) (x : Multiplicative ℤ) :
    orderedGroupIntEmbedding Γ hϖ x = ϖ ^ Multiplicative.toAdd x :=
  zpowersHom_apply Γ ϖ x

/-- Every `orderedGroup`-embedding `Multiplicative ℤ ↪[orderedGroup] Γ` sending
`Multiplicative.ofAdd 1` to `ϖ` agrees with `orderedGroupIntEmbedding Γ hϖ`. -/
theorem eq_orderedGroupIntEmbedding (Γ : Type*) [CommGroup Γ] [PartialOrder Γ]
    [IsOrderedMonoid Γ] {ϖ : Γ} (hϖ : 1 < ϖ)
    (e : Multiplicative ℤ ↪[orderedGroup] Γ) (he : e (Multiplicative.ofAdd 1) = ϖ) :
    e = orderedGroupIntEmbedding Γ hϖ := by
  have := orderedGroupStructure_isExpansionOn (Γ := Multiplicative ℤ)
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  refine Embedding.ext fun x => ?_
  let t : orderedGroup.Term Unit :=
    LHom.sumInl.onTerm (Language.group.wordTerm (FreeGroup.of () ^ Multiplicative.toAdd x))
  have h := HomClass.realize_term e (t := t) (v := fun _ : Unit => Multiplicative.ofAdd 1)
  have hcomp : (⇑e ∘ fun _ : Unit => Multiplicative.ofAdd 1) = fun _ => ϖ := funext fun _ => he
  rw [hcomp] at h
  simp only [t, LHom.realize_onTerm, Language.group.realize_wordTerm, map_zpow,
    FreeGroup.lift_apply_of] at h
  have hx : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
    rw [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one, ofAdd_toAdd]
  rw [hx] at h
  rw [orderedGroupIntEmbedding_apply, ← h]

end IntEmbedding

end TauCeti

namespace FirstOrder.Language.Term

open TauCeti

universe u

section OrderedGroupTerms

attribute [local instance] Group.structureOfGroup orderedGroupStructure

variable {α : Type*}

/-- A term of `orderedGroup` in parameters `some a` and one distinguished variable `none` has, in
every commutative group, the value `g(v) * c ^ k` at `Option.elim' c v`, for a word `g` in `α` and
an integer `k` depending only on the term. -/
theorem exists_realize_eq_lift_mul_zpow (t : orderedGroup.Term (Option α)) :
    ∃ s : FreeGroup α × ℤ, ∀ (Γ : Type u) [CommGroup Γ] [LE Γ] (v : α → Γ) (c : Γ),
      t.realize (Option.elim' c v) = FreeGroup.lift v s.1 * c ^ s.2 := by
  induction t with
  | var x =>
    cases x with
    | none => exact ⟨(1, 1), fun Γ _ _ v c => by simp⟩
    | some a => exact ⟨(FreeGroup.of a, 0), fun Γ _ _ v c => by simp⟩
  | func f ts ih =>
    rcases f with f | f
    · -- Evaluate `f` before `cases f`, which unfolds the type of `f` and so blocks the rewriting.
      simp only [orderedGroupStructure_realize_func]
      cases f with
      | one => exact ⟨(1, 0), fun Γ _ _ v c => by simp⟩
      | inv =>
        obtain ⟨s, hs⟩ := ih 0
        exact ⟨(s.1⁻¹, -s.2), fun Γ _ _ v c => by simp [hs, mul_comm]⟩
      | mul =>
        obtain ⟨s, hs⟩ := ih 0
        obtain ⟨s', hs'⟩ := ih 1
        exact ⟨(s.1 * s'.1, s.2 + s'.2), fun Γ _ _ v c => by
          simp [hs, hs', zpow_add, mul_mul_mul_comm]⟩
    · exact isEmptyElim f

/-- An inequality between two terms of `orderedGroup` in parameters `some a` and one distinguished
variable `none` is, in every commutative group with a right-monotone order, an inequality
`g(v) * c ^ k ≤ 1` for a word `g` and an integer `k` depending only on the terms. -/
theorem exists_realize_le_iff (t t' : orderedGroup.Term (Option α)) :
    ∃ s : FreeGroup α × ℤ, ∀ (Γ : Type u) [CommGroup Γ] [LE Γ] [MulRightMono Γ]
      (v : α → Γ) (c : Γ),
      t.realize (Option.elim' c v) ≤ t'.realize (Option.elim' c v) ↔
        FreeGroup.lift v s.1 * c ^ s.2 ≤ 1 := by
  obtain ⟨s, hs⟩ := t.exists_realize_eq_lift_mul_zpow.{u}
  obtain ⟨s', hs'⟩ := t'.exists_realize_eq_lift_mul_zpow.{u}
  refine ⟨(s.1 * s'.1⁻¹, s.2 - s'.2), fun Γ _ _ _ v c => ?_⟩
  rw [hs, hs', ← div_le_one']
  simp only [map_mul, map_inv, zpow_sub, div_eq_mul_inv, mul_inv, mul_mul_mul_comm]

end OrderedGroupTerms

end FirstOrder.Language.Term

namespace FirstOrder.Language.BoundedFormula.IsQF

open TauCeti Structure

universe u

section OrderedGroupFormulas

attribute [local instance] Group.structureOfGroup orderedGroupStructure

variable {α : Type*}

/-- The truth of a quantifier-free `orderedGroup`-formula in the variables `α` and one further
variable is determined, uniformly in all `orderedGroupStructure Γ` on partially ordered abelian
groups with right-monotone multiplication, by finitely many inequalities `g(v) * c ^ k ≤ 1`,
for words `g` in the variables `α` and integers `k`. -/
theorem exists_finset_realize_orderedGroupStructure_iff
    {φ : orderedGroup.Formula (α ⊕ Fin 1)} (hφ : φ.IsQF) :
    ∃ S : Finset (FreeGroup α × ℤ), ∀ {M N : Type u} [CommGroup M] [PartialOrder M]
      [MulRightMono M] [CommGroup N] [PartialOrder N] [MulRightMono N]
      (x : α → M) (b : M) (y : α → N) (c : N),
      (∀ s ∈ S, FreeGroup.lift x s.1 * b ^ s.2 ≤ 1 ↔ FreeGroup.lift y s.1 * c ^ s.2 ≤ 1) →
        (φ.Realize (Sum.elim x (Fin.snoc default b)) ↔
          φ.Realize (Sum.elim y (Fin.snoc default c))) := by
  classical
  induction hφ with
  | falsum => exact ⟨∅, fun _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    let relabel : orderedGroup.Term ((α ⊕ Fin 1) ⊕ Fin 0) → orderedGroup.Term (Option α) :=
      Term.relabel (Sum.elim (Sum.elim some fun _ => none) Fin.elim0)
    cases h with
    | equal t t' =>
      obtain ⟨s, hs⟩ := (relabel t).exists_realize_le_iff.{u} (relabel t')
      obtain ⟨s', hs'⟩ := (relabel t').exists_realize_le_iff.{u} (relabel t)
      simp only [relabel, ← Term.realize_relabel_option (xs := default) (ys := default)] at hs hs'
      refine ⟨{s, s'}, fun x b y c h => ?_⟩
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
      simp only [Formula.Realize, realize_bdEqual, le_antisymm_iff, hs, hs', h.1, h.2]
    | rel R ts =>
      rcases R with R | R
      · exact isEmptyElim R
      · cases R
        obtain ⟨s, hs⟩ := (relabel (ts 0)).exists_realize_le_iff.{u} (relabel (ts 1))
        simp only [relabel, ← Term.realize_relabel_option (xs := default) (ys := default)] at hs
        have hs' (Γ : Type u) [CommGroup Γ] [PartialOrder Γ] [MulRightMono Γ] (v : α → Γ)
            (c : Γ) : BoundedFormula.Realize ((leSymb : orderedGroup.Relations 2).boundedFormula ts)
              (Sum.elim v (Fin.snoc default c)) default ↔
                FreeGroup.lift v s.1 * c ^ s.2 ≤ 1 := by
          rw [realize_rel, relMap_leSymb, hs]
        refine ⟨{s}, fun x b y c h => ?_⟩
        simp only [Finset.mem_singleton, forall_eq] at h
        exact (hs' _ x b).trans (h.trans (hs' _ y c).symm)
  | imp _ _ ih ih' =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨S', hS'⟩ := ih'
    refine ⟨S ∪ S', fun x b y c h => ?_⟩
    have h₁ := hS x b y c fun s hs => h s (Finset.mem_union_left _ hs)
    have h₂ := hS' x b y c fun s hs => h s (Finset.mem_union_right _ hs)
    rw [Formula.Realize, Formula.Realize] at h₁ h₂ ⊢
    rw [realize_imp, realize_imp, h₁, h₂]

end OrderedGroupFormulas

end FirstOrder.Language.BoundedFormula.IsQF
