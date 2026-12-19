/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Skolem
public import TauCeti.ModelTheory.MonadicSets.Basic

/-!
# Well-sortedness, Compactness, and Downward Löwenheim–Skolem for monadic structures

This file develops syntactic well-sortedness (`WellSorted`, `WellSortedSentence`) and element-sorted
relativization (`relativizeElem`) for the one-sorted monadic expansion `L.withMonadicSets`, proves
that satisfaction of well-sorted formulas in any model `A ⊨ L.monadicSortTheory` agrees with
`MonadicSum (ElemSort L A) (L.extractedSets A)` (`WellSorted.realize_iff_monadicSum`), and
transports Mathlib's first-order model theory to monadic second-order structures.

## Main results

* `FirstOrder.Language.WellSorted.realize_iff_monadicSum`: satisfaction of well-sorted formulas in
  any model `A ⊨ L.monadicSortTheory` agrees with satisfaction in
  `MonadicSum (ElemSort L A) (L.extractedSets A)`.
* `FirstOrder.Language.realize_relativizeElem_monadicSum`,
  `FirstOrder.Language.realize_relativizeElem_elemSort`: element-relativized `L`-formulas preserve
  their first-order semantics in `MonadicSum` and `ElemSort`.
* `FirstOrder.Language.exists_monadicSum_model_small`: universe lowering for well-sorted theories
  satisfied by some `MonadicSum N S`.
* `FirstOrder.Language.exists_monadicSum_model_iff_finite`: Compactness for well-sorted theories
  over monadic structures `MonadicSum N S`.
* `TauCeti.MonadicSum.IsWellSortedElementary` and
  `TauCeti.MonadicSum.IsWellSortedElementary.comp`: predicate packaging membership preservation
  and agreement on all well-sorted formulas under `MonadicSum.map f g`, closed under
  composition.
* `FirstOrder.Language.exists_monadicSum_elementary_card_eq` and
  `FirstOrder.Language.exists_countable_monadicSum_elementary`: Downward Löwenheim–Skolem for
  monadic structures `MonadicSum N S`, yielding a `MonadicSum.IsWellSortedElementary` pair
  `(f, g)`.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001), §§4.3–4.4.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press
  (2009), §I.2.
-/

public section

universe u v u' w w' w₁ w₂ w₃

namespace FirstOrder

namespace Language

open Structure BoundedFormula Cardinal TauCeti

section WellSorted

attribute [local instance] elemSortStructure

section

variable (L : Language.{u, v})

/-- Syntactic predicate asserting that an `L`-term builds an element-sorted value from variables
whose sorts are assigned by `s : γ → MonadicSort`. -/
inductive WellSortedElemTerm {γ : Type*} (s : γ → MonadicSort) : L.Term γ → Prop
  | var {x : γ} : s x = .elem → WellSortedElemTerm s (.var x)
  | func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term γ) :
      (∀ i, WellSortedElemTerm s (ts i)) → WellSortedElemTerm s (.func f ts)

/-- Valuation `v : γ → A` respects the sort assignment `s : γ → MonadicSort`. -/
def MatchesSort {A : Type w} [L.withMonadicSets.Structure A] {γ : Type*}
    (s : γ → MonadicSort) (v : γ → A) : Prop :=
  ∀ x, L.HasSort (s x) (v x)

end

section

variable {L : Language.{u, v}}

/-- `L.MatchesSort s v` holds iff each `v x` satisfies `L.HasSort (s x)`. -/
theorem matchesSort_iff {A : Type w} [L.withMonadicSets.Structure A] {γ : Type*}
    {s : γ → MonadicSort} {v : γ → A} :
    L.MatchesSort s v ↔ ∀ x, L.HasSort (s x) (v x) := by
  rw [MatchesSort]

/-- If `v` matches sort assignment `s` and `s x = .elem`, then `L.IsElem (v x)`. -/
theorem MatchesSort.isElem {A : Type w} [L.withMonadicSets.Structure A] {γ : Type*}
    {s : γ → MonadicSort} {v : γ → A} (hv : L.MatchesSort s v) {x : γ} (hx : s x = .elem) :
    L.IsElem (v x) := by
  simpa [hx] using (matchesSort_iff.1 hv) x

/-- If `v` matches sort assignment `s` and `s x = .set`, then `L.IsSet (v x)`. -/
theorem MatchesSort.isSet {A : Type w} [L.withMonadicSets.Structure A] {γ : Type*}
    {s : γ → MonadicSort} {v : γ → A} (hv : L.MatchesSort s v) {x : γ} (hx : s x = .set) :
    L.IsSet (v x) := by
  simpa [hx] using (matchesSort_iff.1 hv) x

theorem MatchesSort.elim {A : Type w} [L.withMonadicSets.Structure A] {α : Type u'} {n : ℕ}
    {σ : α → MonadicSort} {τ : Fin n → MonadicSort} {v : α → A} {xs : Fin n → A}
    (hv : L.MatchesSort σ v) (hxs : L.MatchesSort τ xs) :
    L.MatchesSort (Sum.elim σ τ) (Sum.elim v xs) := by
  rw [matchesSort_iff]
  rintro (a | i)
  · exact (matchesSort_iff.1 hv) a
  · exact (matchesSort_iff.1 hxs) i

theorem MatchesSort.snoc {A : Type w} [L.withMonadicSets.Structure A] {n : ℕ}
    {τ : Fin n → MonadicSort} {xs : Fin n → A} {a : A} {s : MonadicSort}
    (hxs : L.MatchesSort τ xs) (ha : L.HasSort s a) :
    L.MatchesSort (Fin.snoc τ s) (Fin.snoc xs a) := by
  rw [matchesSort_iff]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact ha
  · simp only [Fin.snoc_castSucc]; exact (matchesSort_iff.1 hxs) j

theorem MatchesSort.comp_monadicEquivSum {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] {γ : Type*} {s : γ → MonadicSort} {v : γ → A}
    (hv : L.MatchesSort s v) :
    L.MatchesSort s (L.monadicEquivSum ∘ v) :=
  matchesSort_iff.2 fun x => (L.hasSort_monadicEquivSum_iff (s x) (v x)).2
    ((matchesSort_iff.1 hv) x)

theorem MatchesSort.comp_monadicEquivSum_symm {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] {γ : Type*} {s : γ → MonadicSort}
    {v : γ → MonadicSum (ElemSort L A) (L.extractedSets A)}
    (hv : L.MatchesSort s v) :
    L.MatchesSort s (L.monadicEquivSum.symm ∘ v) :=
  matchesSort_iff.2 fun x =>
    (L.hasSort_monadicEquivSum_iff (s x) (L.monadicEquivSum.symm (v x))).1
      (by simpa using (matchesSort_iff.1 hv) x)

theorem MatchesSort.comp_monadicSumMap {N₁ : Type w} {N₂ : Type w'}
    [L.Structure N₁] [L.Structure N₂] {S₁ : Set (Set N₁)} {S₂ : Set (Set N₂)}
    (f : N₁ → N₂) (g : S₁ → S₂) {γ : Type*} {s : γ → MonadicSort} {v : γ → MonadicSum N₁ S₁}
    (hv : L.MatchesSort s v) :
    L.MatchesSort s (MonadicSum.map f g ∘ v) :=
  matchesSort_iff.2 fun x => by
    have hx := (matchesSort_iff.1 hv) x
    cases hs : s x <;> cases hvx : v x <;> simp_all

theorem WellSortedElemTerm.isElem_realize {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] {γ : Type*} {s : γ → MonadicSort} {t : L.Term γ}
    (ht : L.WellSortedElemTerm s t) {v : γ → A} (hv : L.MatchesSort s v) :
    L.IsElem ((L.lhomWithMonadicSets.onTerm t).realize v) := by
  induction ht with
  | @var x hx => exact hv.isElem hx
  | func f ts _ ih =>
    rw [LHom.onTerm, Term.realize_func, L.lhomWithMonadicSets_onFunction]
    exact L.isElem_funMap f ih

theorem WellSortedElemTerm.map_monadicEquivSum {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] {γ : Type*} {s : γ → MonadicSort} {t : L.Term γ}
    (ht : L.WellSortedElemTerm s t) {v : γ → A} (hv : L.MatchesSort s v) :
    L.monadicEquivSum ((L.lhomWithMonadicSets.onTerm t).realize v) =
      (L.lhomWithMonadicSets.onTerm t).realize (L.monadicEquivSum ∘ v) := by
  induction ht with
  | var _ => rfl
  | func f ts hts ih =>
    have hcomp : (fun i => L.monadicEquivSum ((L.lhomWithMonadicSets.onTerm (ts i)).realize v)) =
        fun i => (L.lhomWithMonadicSets.onTerm (ts i)).realize (L.monadicEquivSum ∘ v) :=
      funext ih
    rw [LHom.onTerm, Term.realize_func, Term.realize_func, L.lhomWithMonadicSets_onFunction,
      ← hcomp]
    exact L.monadicEquivSum_funMap f fun i => (hts i).isElem_realize hv

end

/-- Syntactic well-sortedness for `L.withMonadicSets`-formulas under sort contexts `σ` (free
variables) and `τ` (bound variables): equality is sorted (`elem = elem` or `set = set`),
`L`-functions and `L`-relations take element-sorted terms, membership connects an element term
to a set variable, and quantifiers are relativized via `allElem` and `allSet`. -/
inductive WellSorted (L : Language.{u, v}) {α : Type u'} (σ : α → MonadicSort) :
    ∀ {n : ℕ}, (Fin n → MonadicSort) → L.withMonadicSets.BoundedFormula α n → Prop
  | falsum {n : ℕ} {τ : Fin n → MonadicSort} :
      WellSorted L σ τ ⊥
  | equalElem {n : ℕ} {τ : Fin n → MonadicSort} {t₁ t₂ : L.Term (α ⊕ Fin n)} :
      L.WellSortedElemTerm (Sum.elim σ τ) t₁ → L.WellSortedElemTerm (Sum.elim σ τ) t₂ →
      WellSorted L σ τ (L.lhomWithMonadicSets.onTerm t₁ =' L.lhomWithMonadicSets.onTerm t₂)
  | equalSet {n : ℕ} {τ : Fin n → MonadicSort} {x y : α ⊕ Fin n} :
      Sum.elim σ τ x = .set → Sum.elim σ τ y = .set →
      WellSorted L σ τ (Term.var x =' Term.var y)
  | rel {n k : ℕ} {τ : Fin n → MonadicSort} (R : L.Relations k)
      {ts : Fin k → L.Term (α ⊕ Fin n)} :
      (∀ i, L.WellSortedElemTerm (Sum.elim σ τ) (ts i)) →
      WellSorted L σ τ ((L.lhomWithMonadicSets.onRelation R).boundedFormula fun i =>
        L.lhomWithMonadicSets.onTerm (ts i))
  | mem {n : ℕ} {τ : Fin n → MonadicSort} {t : L.Term (α ⊕ Fin n)} {X : α ⊕ Fin n} :
      L.WellSortedElemTerm (Sum.elim σ τ) t → Sum.elim σ τ X = .set →
      WellSorted L σ τ (L.memFormula (L.lhomWithMonadicSets.onTerm t) (.var X))
  | imp {n : ℕ} {τ : Fin n → MonadicSort} {φ ψ : L.withMonadicSets.BoundedFormula α n} :
      WellSorted L σ τ φ → WellSorted L σ τ ψ → WellSorted L σ τ (φ ⟹ ψ)
  | allElem {n : ℕ} {τ : Fin n → MonadicSort}
      {φ : L.withMonadicSets.BoundedFormula α (n + 1)} :
      WellSorted L σ (Fin.snoc τ .elem) φ → WellSorted L σ τ (L.allElem φ)
  | allSet {n : ℕ} {τ : Fin n → MonadicSort}
      {φ : L.withMonadicSets.BoundedFormula α (n + 1)} :
      WellSorted L σ (Fin.snoc τ .set) φ → WellSorted L σ τ (L.allSet φ)

section

variable {L : Language.{u, v}}

theorem WellSorted.not {α : Type u'} {σ : α → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {φ : L.withMonadicSets.BoundedFormula α n} (h : L.WellSorted σ τ φ) :
    L.WellSorted σ τ (∼φ) :=
  h.imp .falsum

theorem WellSorted.inf {α : Type u'} {σ : α → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {φ ψ : L.withMonadicSets.BoundedFormula α n}
    (hφ : L.WellSorted σ τ φ) (hψ : L.WellSorted σ τ ψ) :
    L.WellSorted σ τ (φ ⊓ ψ) :=
  (hφ.imp hψ.not).not

theorem WellSorted.sup {α : Type u'} {σ : α → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {φ ψ : L.withMonadicSets.BoundedFormula α n}
    (hφ : L.WellSorted σ τ φ) (hψ : L.WellSorted σ τ ψ) :
    L.WellSorted σ τ (φ ⊔ ψ) :=
  hφ.not.imp hψ

theorem WellSorted.iff {α : Type u'} {σ : α → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {φ ψ : L.withMonadicSets.BoundedFormula α n}
    (hφ : L.WellSorted σ τ φ) (hψ : L.WellSorted σ τ ψ) :
    L.WellSorted σ τ (φ ⇔ ψ) :=
  (hφ.imp hψ).inf (hψ.imp hφ)

theorem WellSorted.exElem {α : Type u'} {σ : α → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {φ : L.withMonadicSets.BoundedFormula α (n + 1)}
    (h : L.WellSorted σ (Fin.snoc τ .elem) φ) : L.WellSorted σ τ (L.exElem φ) := by
  rw [L.exElem_def]
  exact h.not.allElem.not

theorem WellSorted.exSet {α : Type u'} {σ : α → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {φ : L.withMonadicSets.BoundedFormula α (n + 1)}
    (h : L.WellSorted σ (Fin.snoc τ .set) φ) : L.WellSorted σ τ (L.exSet φ) := by
  rw [L.exSet_def]
  exact h.not.allSet.not

end

/-- Well-sortedness for closed `L.withMonadicSets`-sentences. -/
abbrev WellSortedSentence (L : Language.{u, v}) (φ : L.withMonadicSets.Sentence) : Prop :=
  L.WellSorted Empty.elim Fin.elim0 φ

theorem wellSortedSentence_monadicExtensionalitySentence (L : Language.{u, v}) :
    L.WellSortedSentence L.monadicExtensionalitySentence := by
  rw [L.monadicExtensionalitySentence_def]
  refine .allSet (.allSet (.imp (.allElem (.iff ?_ ?_)) (.equalSet (by decide) (by decide))))
  · exact WellSorted.mem (.var (by decide)) (by decide)
  · exact WellSorted.mem (.var (by decide)) (by decide)

private theorem realize_allSort_iff_monadicSum {L : Language.{u, v}} {A : Type w}
    [L.withMonadicSets.Structure A] [A ⊨ L.monadicSortTheory] {α : Type u'} {n : ℕ}
    {τ : Fin n → MonadicSort} (s : MonadicSort)
    {φ : L.withMonadicSets.BoundedFormula α (n + 1)} {v : α → A} {xs : Fin n → A}
    (ih : ∀ {xs : Fin (n + 1) → A},
      L.MatchesSort (Fin.snoc τ s) xs →
        (φ.Realize v xs ↔ φ.Realize (L.monadicEquivSum ∘ v) (L.monadicEquivSum ∘ xs)))
    (hxs : L.MatchesSort τ xs) :
    (∀ a : A, L.HasSort s a → φ.Realize v (Fin.snoc xs a)) ↔
      (∀ b : MonadicSum (ElemSort L A) (L.extractedSets A),
        L.HasSort s b →
          φ.Realize (L.monadicEquivSum ∘ v) (Fin.snoc (L.monadicEquivSum ∘ xs) b)) := by
  refine ⟨fun h b hb => ?_, fun h a ha => ?_⟩
  · have ha : L.HasSort s (L.monadicEquivSum.symm b) :=
      (L.hasSort_monadicEquivSum_iff s (L.monadicEquivSum.symm b)).1 (by simpa using hb)
    have hcomp : Fin.snoc (L.monadicEquivSum ∘ xs) b =
        L.monadicEquivSum ∘ Fin.snoc xs (L.monadicEquivSum.symm b) := by
      simp [Fin.comp_snoc]
    rw [hcomp]
    exact (ih (hxs.snoc ha)).1 (h _ ha)
  · have hb : L.HasSort s (L.monadicEquivSum a) := (L.hasSort_monadicEquivSum_iff s a).2 ha
    exact (ih (hxs.snoc ha)).2 (by simpa [Fin.comp_snoc] using h _ hb)

/-- **One-sorted agreement theorem:** every well-sorted `L.withMonadicSets`-formula agrees between
any model `A ⊨ L.monadicSortTheory` and its canonical disjoint-sum presentation
`MonadicSum (ElemSort L A) (L.extractedSets A)`. -/
theorem WellSorted.realize_iff_monadicSum {L : Language.{u, v}} {A : Type w}
    [L.withMonadicSets.Structure A] [A ⊨ L.monadicSortTheory] {α : Type u'}
    {σ : α → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {φ : L.withMonadicSets.BoundedFormula α n}
    (hφ : L.WellSorted σ τ φ) {v : α → A} {xs : Fin n → A}
    (hv : L.MatchesSort σ v) (hxs : L.MatchesSort τ xs) :
    φ.Realize v xs ↔ φ.Realize (L.monadicEquivSum ∘ v) (L.monadicEquivSum ∘ xs) := by
  induction hφ with
  | falsum => simp
  | equalElem ht₁ ht₂ =>
    simp only [realize_bdEqual, ← Sum.comp_elim,
      ← ht₁.map_monadicEquivSum (hv.elim hxs), ← ht₂.map_monadicEquivSum (hv.elim hxs)]
    exact L.monadicEquivSum.injective.eq_iff.symm
  | equalSet =>
    simp only [realize_bdEqual, Term.realize_var, ← Sum.comp_elim, Function.comp_apply]
    exact L.monadicEquivSum.injective.eq_iff.symm
  | rel R hts =>
    simp only [realize_rel, ← Sum.comp_elim]
    rw [L.lhomWithMonadicSets_onRelation]
    have hcomp : (fun i => (L.lhomWithMonadicSets.onTerm _).realize
        (L.monadicEquivSum ∘ Sum.elim v xs)) =
        L.monadicEquivSum ∘ fun i => (L.lhomWithMonadicSets.onTerm _).realize (Sum.elim v xs) :=
      funext fun i => ((hts i).map_monadicEquivSum (hv.elim hxs)).symm
    rw [hcomp]
    exact (L.relMap_inl_comp_monadicEquivSum_iff R fun i =>
      (hts i).isElem_realize (hv.elim hxs)).symm
  | @mem _ _ t X ht hX =>
    simp only [realize_memFormula, Term.realize_var, ← Sum.comp_elim, Function.comp_apply,
      ← ht.map_monadicEquivSum (hv.elim hxs)]
    exact (L.monadicMem_monadicEquivSum_iff (ht.isElem_realize (hv.elim hxs))
      ((hv.elim hxs).isSet hX)).symm
  | imp _ _ ih₁ ih₂ => simp [ih₁ hxs, ih₂ hxs]
  | allElem _ ih =>
    simpa [realize_allElem] using realize_allSort_iff_monadicSum .elem ih hxs
  | allSet _ ih =>
    simpa [realize_allSet] using realize_allSort_iff_monadicSum .set ih hxs

/-- Closed well-sorted sentences agree between any `A ⊨ L.monadicSortTheory` and its extracted
disjoint-sum structure `MonadicSum (ElemSort L A) (L.extractedSets A)`. -/
theorem WellSortedSentence.realize_iff_monadicSum {L : Language.{u, v}} {A : Type w}
    [L.withMonadicSets.Structure A] [A ⊨ L.monadicSortTheory]
    {φ : L.withMonadicSets.Sentence} (hφ : L.WellSortedSentence φ) :
    A ⊨ φ ↔ MonadicSum (ElemSort L A) (L.extractedSets A) ⊨ φ := by
  have hv : L.MatchesSort Empty.elim (default : Empty → A) := fun x => Empty.elim x
  have hxs : L.MatchesSort Fin.elim0 (default : Fin 0 → A) := fun i => Fin.elim0 i
  have hcomp : L.monadicEquivSum ∘ (default : Empty → A) = default := funext fun x => Empty.elim x
  have hcomp' : L.monadicEquivSum ∘ (default : Fin 0 → A) = default :=
    funext fun i => Fin.elim0 i
  simpa [Sentence.Realize, Formula.Realize, hcomp, hcomp'] using
    WellSorted.realize_iff_monadicSum hφ hv hxs

variable (L : Language.{u, v})

/-- Relativizes an `L`-formula so that every quantifier ranges over the element sort. -/
def relativizeElem {α : Type u'} :
    {n : ℕ} → L.BoundedFormula α n → L.withMonadicSets.BoundedFormula α n
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ => L.lhomWithMonadicSets.onTerm t₁ =' L.lhomWithMonadicSets.onTerm t₂
  | _, .rel R ts =>
      (L.lhomWithMonadicSets.onRelation R).boundedFormula fun i =>
        L.lhomWithMonadicSets.onTerm (ts i)
  | _, .imp φ ψ => relativizeElem φ ⟹ relativizeElem ψ
  | _, .all φ => L.allElem (relativizeElem φ)

private theorem wellSortedElemTerm_of_const {γ : Type*} (s : γ → MonadicSort)
    (hs : ∀ x, s x = .elem) (t : L.Term γ) : L.WellSortedElemTerm s t := by
  induction t with
  | var x => exact .var (hs x)
  | func f ts ih => exact .func f ts ih

/-- Every element-relativized `L`-formula `L.relativizeElem φ` is well-sorted with all free and
bound variables assigned sort `.elem`. -/
theorem wellSorted_relativizeElem {α : Type u'} {n : ℕ} (φ : L.BoundedFormula α n) :
    L.WellSorted (fun _ => .elem) (fun _ => .elem) (L.relativizeElem φ) := by
  induction φ with
  | falsum => exact .falsum
  | equal t₁ t₂ =>
    refine .equalElem ?_ ?_ <;>
      exact L.wellSortedElemTerm_of_const _ (by rintro (_ | _) <;> rfl) _
  | rel R ts =>
    exact .rel R fun i => L.wellSortedElemTerm_of_const _ (by rintro (_ | _) <;> rfl) (ts i)
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | all _ ih =>
    refine .allElem ?_
    have hsnoc (m : ℕ) : Fin.snoc (fun _ : Fin m => MonadicSort.elem) MonadicSort.elem =
        fun _ => MonadicSort.elem :=
      funext (Fin.lastCases (by simp) fun _ => by simp)
    simpa [hsnoc] using ih

/-- An element-relativized `L`-formula holds in `MonadicSum N S` under `elem`-valued assignments iff
the original `L`-formula holds in `N`. -/
theorem realize_relativizeElem_monadicSum {N : Type w} [L.Structure N] (S : Set (Set N))
    {α : Type u'} {n : ℕ} (φ : L.BoundedFormula α n) (v : α → N) (xs : Fin n → N) :
    (L.relativizeElem φ).Realize (MonadicSum.elem (S := S) ∘ v) (MonadicSum.elem (S := S) ∘ xs) ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => simp [relativizeElem, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp [relativizeElem, ← Sum.comp_elim, BoundedFormula.Realize, MonadicSum.realize_onTerm_elem]
  | rel R ts =>
    simp only [relativizeElem, realize_rel, ← Sum.comp_elim, MonadicSum.realize_onTerm_elem]
    rw [L.lhomWithMonadicSets_onRelation]
    have hcomp : (fun i => MonadicSum.elem (S := S) ((ts i).realize (Sum.elim v xs))) =
        MonadicSum.elem ∘ fun i => (ts i).realize (Sum.elim v xs) := rfl
    rw [hcomp]
    exact MonadicSum.relMap_elem R _
  | imp _ _ ih₁ ih₂ => simp [relativizeElem, ih₁, ih₂]
  | all φ ih =>
    simp only [relativizeElem, realize_allElem, BoundedFormula.realize_all]
    have hsnoc (a : N) : MonadicSum.elem (S := S) ∘ Fin.snoc xs a =
        Fin.snoc (MonadicSum.elem (S := S) ∘ xs) (.elem a) := by
      simp [Fin.comp_snoc]
    refine ⟨fun h a => ?_, fun h b hb => ?_⟩
    · exact (ih (Fin.snoc xs a)).1 (by rw [hsnoc]; exact h (.elem a) (MonadicSum.isElem_elem S a))
    · rw [MonadicSum.isElem_iff] at hb
      rcases hb with ⟨a, rfl⟩
      rw [← hsnoc]
      exact (ih (Fin.snoc xs a)).2 (h a)

/-- An element-relativized `L`-formula holds in any `A ⊨ L.monadicSortTheory` under element-sorted
assignments iff the original `L`-formula holds in `ElemSort L A`. -/
theorem realize_relativizeElem_elemSort {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] {α : Type u'} {n : ℕ} (φ : L.BoundedFormula α n)
    (v : α → ElemSort L A) (xs : Fin n → ElemSort L A) :
    (L.relativizeElem φ).Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs := by
  have hv : L.MatchesSort (fun _ => .elem) (Subtype.val ∘ v) :=
    matchesSort_iff.2 fun a => (L.hasSort_elem _).2 (v a).property
  have hxs : L.MatchesSort (fun _ => .elem) (Subtype.val ∘ xs) :=
    matchesSort_iff.2 fun i => (L.hasSort_elem _).2 (xs i).property
  rw [(L.wellSorted_relativizeElem φ).realize_iff_monadicSum hv hxs,
    L.monadicEquivSum_comp_eq_elem (xs := Subtype.val ∘ v) fun a => (v a).property,
    L.monadicEquivSum_comp_eq_elem (xs := Subtype.val ∘ xs) fun i => (xs i).property]
  simp only [Function.comp_apply, Subtype.coe_eta]
  exact L.realize_relativizeElem_monadicSum _ φ v xs

/-- An element-relativized `L`-sentence holds in `MonadicSum N S` iff the original sentence holds
in `N`. -/
theorem realize_relativizeElem_sentence_monadicSum {N : Type w} [L.Structure N] (S : Set (Set N))
    (φ : L.Sentence) : MonadicSum N S ⊨ L.relativizeElem φ ↔ N ⊨ φ := by
  have hv : MonadicSum.elem (S := S) ∘ (default : Empty → N) = default :=
    funext fun x => Empty.elim x
  have hxs : MonadicSum.elem (S := S) ∘ (default : Fin 0 → N) = default :=
    funext fun i => Fin.elim0 i
  simpa [Sentence.Realize, Formula.Realize, hv, hxs] using
    L.realize_relativizeElem_monadicSum S φ default default

private theorem realize_relabel_sumMap {L₁ : Language} {M α β : Type*} [L₁.Structure M]
    [DecidableEq α] {n : ℕ} (π : α → β) (t : L₁.Term (α ⊕ Fin n))
    {v : α → M} {v' : β → M} {xs : Fin n → M}
    (hv : ∀ a ∈ t.varFinsetLeft, v' (π a) = v a) :
    (t.relabel (Sum.map π id)).realize (Sum.elim v' xs) = t.realize (Sum.elim v xs) := by
  induction t with
  | var x =>
    rcases x with a | i
    · exact hv a (Finset.mem_singleton_self a)
    · rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.realize_func]
    congr 1; funext i
    exact ih i fun a ha => hv a (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩)

private theorem realize_relabelFree {L₁ : Language} {M α β : Type*} [L₁.Structure M]
    [DecidableEq α] {n : ℕ} (π : α → β) (φ : L₁.BoundedFormula α n)
    {v : α → M} {v' : β → M} {xs : Fin n → M}
    (hv : ∀ a ∈ φ.freeVarFinset, v' (π a) = v a) :
    (φ.mapTermRel (fun _ t => t.relabel (Sum.map π id)) (fun _ => id) fun _ => id).Realize v' xs ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize]
    rw [realize_relabel_sumMap π t₁ fun a ha => hv a (Finset.mem_union_left _ ha),
      realize_relabel_sumMap π t₂ fun a ha => hv a (Finset.mem_union_right _ ha)]
  | rel R ts =>
    simp only [BoundedFormula.mapTermRel, id, BoundedFormula.Realize]
    have hts : (fun i => ((ts i).relabel (Sum.map π id)).realize (Sum.elim v' xs)) =
        fun i => (ts i).realize (Sum.elim v xs) :=
      funext fun i => realize_relabel_sumMap π (ts i) fun a ha =>
        hv a (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩)
    rw [hts]
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize]
    rw [ih₁ fun a ha => hv a (Finset.mem_union_left _ ha),
      ih₂ fun a ha => hv a (Finset.mem_union_right _ ha)]
  | all _ ih =>
    simp only [BoundedFormula.mapTermRel, id, BoundedFormula.Realize]
    exact forall_congr' fun _ => ih hv

private theorem wellSortedElemTerm_relabel {L : Language.{u, v}} {α β : Type*}
    {σ : α → MonadicSort} {σ' : β → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {π : α → β} (hπ : ∀ a, σ' (π a) = σ a) {t : L.Term (α ⊕ Fin n)}
    (ht : L.WellSortedElemTerm (Sum.elim σ τ) t) :
    L.WellSortedElemTerm (Sum.elim σ' τ) (t.relabel (Sum.map π id)) := by
  induction ht with
  | @var x hx =>
    rcases x with a | i
    · exact .var (by rw [Sum.map_inl, Sum.elim_inl, hπ]; exact hx)
    · exact .var hx
  | func f ts _ ih => exact .func f _ ih

private theorem mapTermRel_boundedFormula₁_last {L : Language.{u, v}} {α β : Type*}
    {n : ℕ} (R : L.Relations 1) (π : α → β) :
    (R.boundedFormula₁ (&(Fin.last n) : L.Term (α ⊕ Fin (n + 1)))).mapTermRel
      (fun _ t => t.relabel (Sum.map π id)) (fun _ => id) (fun _ => id) =
      R.boundedFormula₁ (&(Fin.last n)) := by
  simp only [Relations.boundedFormula₁, Relations.boundedFormula, BoundedFormula.mapTermRel, id]
  exact congrArg _ (funext (Fin.forall_fin_one.2 (by simp [Term.relabel])))

private theorem WellSorted.relabelFree {L : Language.{u, v}} {α β : Type*}
    {σ : α → MonadicSort} {σ' : β → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {π : α → β} (hπ : ∀ a, σ' (π a) = σ a) {φ : L.withMonadicSets.BoundedFormula α n}
    (hφ : L.WellSorted σ τ φ) :
    L.WellSorted σ' τ
      (φ.mapTermRel (fun _ t => t.relabel (Sum.map π id)) (fun _ => id) fun _ => id) := by
  induction hφ with
  | falsum => exact .falsum
  | equalElem ht₁ ht₂ =>
    simp only [Term.bdEqual, BoundedFormula.mapTermRel, ← LHom.onTerm_relabel]
    exact .equalElem (wellSortedElemTerm_relabel hπ ht₁) (wellSortedElemTerm_relabel hπ ht₂)
  | @equalSet _ τ' x y hx hy =>
    have hsort {z : α ⊕ Fin _} (hz : Sum.elim σ τ' z = .set) :
        Sum.elim σ' τ' (Sum.map π id z) = .set := by
      rcases z with a | i
      · rw [Sum.map_inl, Sum.elim_inl, hπ]; exact hz
      · exact hz
    simp only [Term.bdEqual, BoundedFormula.mapTermRel, Term.relabel]
    exact .equalSet (hsort hx) (hsort hy)
  | rel R hts =>
    simp only [Relations.boundedFormula, BoundedFormula.mapTermRel, id, ← LHom.onTerm_relabel]
    exact .rel R fun i => wellSortedElemTerm_relabel hπ (hts i)
  | @mem _ _ t X ht hX =>
    simp only [memFormula_def, Relations.boundedFormula₂, Relations.boundedFormula,
      BoundedFormula.mapTermRel, id]
    rw [show (fun i : Fin 2 =>
        (![L.lhomWithMonadicSets.onTerm t, Term.var X] i).relabel (Sum.map π id)) =
        ![L.lhomWithMonadicSets.onTerm (t.relabel (Sum.map π id)), Term.var (Sum.map π id X)]
      from funext (Fin.forall_fin_two.2 ⟨(LHom.onTerm_relabel _ _ t).symm, rfl⟩),
      ← Relations.boundedFormula, ← Relations.boundedFormula₂, ← memFormula_def]
    rcases X with a | i
    · exact .mem (wellSortedElemTerm_relabel hπ ht)
        (by rw [Sum.map_inl, Sum.elim_inl, hπ]; exact hX)
    · exact .mem (wellSortedElemTerm_relabel hπ ht) hX
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | allElem _ ih =>
    simp only [allElem_def, BoundedFormula.mapTermRel, id, elemFormula_def,
      mapTermRel_boundedFormula₁_last]
    rw [← elemFormula_def, ← allElem_def]
    exact .allElem ih
  | allSet _ ih =>
    simp only [allSet_def, BoundedFormula.mapTermRel, id, setFormula_def,
      mapTermRel_boundedFormula₁_last]
    rw [← setFormula_def, ← allSet_def]
    exact .allSet ih

end WellSorted

end Language

end FirstOrder

namespace TauCeti

namespace MonadicSum

open FirstOrder FirstOrder.Language

/-- A pair `(f, g)` consisting of an `L`-embedding `f : N₁ ↪[L] N₂` and a set injection
`g : S₁ ↪ S₂` is well-sorted elementary if it preserves membership and every well-sorted
`L.withMonadicSets`-formula under `MonadicSum.map f g`. -/
structure IsWellSortedElementary {L : Language.{u, v}}
    {N₁ : Type w₁} {N₂ : Type w₂} [L.Structure N₁] [L.Structure N₂]
    {S₁ : Set (Set N₁)} {S₂ : Set (Set N₂)}
    (f : N₁ ↪[L] N₂) (g : S₁ ↪ S₂) : Prop where
  /-- Membership is preserved and reflected by `(f, g)`. -/
  map_mem : ∀ (x : N₁) (X : S₁), x ∈ (X : Set N₁) ↔ f x ∈ (g X : Set N₂)
  /-- Every well-sorted formula with `Fin k`-indexed free variables agrees under
  `MonadicSum.map f g`. Use `IsWellSortedElementary.map_wellSorted` for arbitrary free-variable
  types. -/
  map_wellSorted' :
    ∀ {k n : ℕ} {σ : Fin k → MonadicSort} {τ : Fin n → MonadicSort}
      {φ : L.withMonadicSets.BoundedFormula (Fin k) n},
      L.WellSorted σ τ φ →
      ∀ {v : Fin k → MonadicSum N₁ S₁} {xs : Fin n → MonadicSum N₁ S₁},
        L.MatchesSort σ v → L.MatchesSort τ xs →
        (φ.Realize v xs ↔ φ.Realize (map f g ∘ v) (map f g ∘ xs))

/-- Every well-sorted formula over an arbitrary free-variable type `α` agrees under a well-sorted
elementary pair `(f, g)`. -/
theorem IsWellSortedElementary.map_wellSorted {L : Language.{u, v}}
    {N₁ : Type w₁} {N₂ : Type w₂} [L.Structure N₁] [L.Structure N₂]
    {S₁ : Set (Set N₁)} {S₂ : Set (Set N₂)}
    {f : N₁ ↪[L] N₂} {g : S₁ ↪ S₂} (h : IsWellSortedElementary f g)
    {α : Type u'} {σ : α → MonadicSort} {n : ℕ} {τ : Fin n → MonadicSort}
    {φ : L.withMonadicSets.BoundedFormula α n} (hφ : L.WellSorted σ τ φ)
    {v : α → MonadicSum N₁ S₁} {xs : Fin n → MonadicSum N₁ S₁}
    (hv : L.MatchesSort σ v) (hxs : L.MatchesSort τ xs) :
    φ.Realize v xs ↔ φ.Realize (map f g ∘ v) (map f g ∘ xs) := by
  classical
  have : Finite MonadicSort := Finite.of_surjective (fun b : Bool => if b then .elem else .set)
    fun | .elem => ⟨true, rfl⟩ | .set => ⟨false, rfl⟩
  have : Fintype (Set.range σ) := (Set.toFinite _).fintype
  let e : (φ.freeVarFinset ⊕ Set.range σ) ≃ Fin (Fintype.card (φ.freeVarFinset ⊕ Set.range σ)) :=
    Fintype.equivFin _
  let p : α → φ.freeVarFinset ⊕ Set.range σ := fun a =>
    if ha : a ∈ φ.freeVarFinset then .inl ⟨a, ha⟩ else .inr ⟨σ a, a, rfl⟩
  let q : φ.freeVarFinset ⊕ Set.range σ → α := fun
    | .inl x => x.val
    | .inr s => s.property.choose
  let π : α → Fin (Fintype.card (φ.freeVarFinset ⊕ Set.range σ)) := e ∘ p
  let ι : Fin (Fintype.card (φ.freeVarFinset ⊕ Set.range σ)) → α := q ∘ e.symm
  have hσ : ∀ a, σ (ι (π a)) = σ a := fun a => by
    dsimp [π, ι, p, q]
    rw [e.symm_apply_apply]
    split_ifs with ha
    · rfl
    · exact (⟨a, rfl⟩ : ∃ x, σ x = σ a).choose_spec
  have hq : ∀ a ∈ φ.freeVarFinset, ι (π a) = a := fun a ha => by
    dsimp [π, ι, p, q]
    rw [e.symm_apply_apply, dite_eq_left ha]
  have hφ' := hφ.relabelFree (σ' := σ ∘ ι) hσ
  have hv' : L.MatchesSort (σ ∘ ι) (v ∘ ι) :=
    L.matchesSort_iff.2 fun i => (L.matchesSort_iff.1 hv) (ι i)
  have h1 := realize_relabelFree π φ (v := v) (v' := v ∘ ι) (xs := xs)
    fun a ha => congrArg v (hq a ha)
  have h2 := realize_relabelFree π φ (v := map f g ∘ v) (v' := map f g ∘ (v ∘ ι))
    (xs := map f g ∘ xs) fun a ha => congrArg (map f g ∘ v) (hq a ha)
  exact h1.symm.trans ((h.map_wellSorted' hφ' hv' hxs).trans h2)

/-- An elementary embedding between `MonadicSum` structures whose underlying function is
`MonadicSum.map f g` witnesses `IsWellSortedElementary f g`. -/
theorem IsWellSortedElementary.of_elementaryEmbedding {L : Language.{u, v}}
    {N₁ : Type w₁} {N₂ : Type w₂} [L.Structure N₁] [L.Structure N₂]
    {S₁ : Set (Set N₁)} {S₂ : Set (Set N₂)}
    {f : N₁ ↪[L] N₂} {g : S₁ ↪ S₂}
    (e : MonadicSum N₁ S₁ ↪ₑ[L.withMonadicSets] MonadicSum N₂ S₂)
    (he : (e : MonadicSum N₁ S₁ → MonadicSum N₂ S₂) = map f g) :
    IsWellSortedElementary f g where
  map_mem x X := by
    rw [← monadicMem_elem_set (L := L) S₁ x X, ← monadicMem_elem_set (L := L) S₂ (f x) (g X),
      ← map_elem f g x, ← map_set f g X, ← he]
    exact (L.monadicMem_map_iff e (.elem x) (.set X)).symm
  map_wellSorted' := by
    intro k n σ τ φ _ v xs _ _
    rw [← he]
    exact (e.map_boundedFormula φ v xs).symm

/-- Well-sorted elementary embeddings are closed under composition. -/
theorem IsWellSortedElementary.comp {L : Language.{u, v}}
    {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}
    [L.Structure N₁] [L.Structure N₂] [L.Structure N₃]
    {S₁ : Set (Set N₁)} {S₂ : Set (Set N₂)} {S₃ : Set (Set N₃)}
    {f₂ : N₂ ↪[L] N₃} {g₂ : S₂ ↪ S₃} {f₁ : N₁ ↪[L] N₂} {g₁ : S₁ ↪ S₂}
    (h₂ : IsWellSortedElementary f₂ g₂) (h₁ : IsWellSortedElementary f₁ g₁) :
    IsWellSortedElementary (f₂.comp f₁) (g₁.trans g₂) where
  map_mem x X := by
    simp only [FirstOrder.Language.Embedding.comp_apply, Function.Embedding.trans_apply]
    exact (h₁.map_mem x X).trans (h₂.map_mem (f₁ x) (g₁ X))
  map_wellSorted' := by
    intro k n σ τ φ hφ v xs hv hxs
    have hstep := (h₁.map_wellSorted' hφ hv hxs).trans
      (h₂.map_wellSorted' hφ (hv.comp_monadicSumMap f₁ g₁) (hxs.comp_monadicSumMap f₁ g₁))
    have hf : (⇑(f₂.comp f₁) : N₁ → N₃) = ⇑f₂ ∘ ⇑f₁ := funext (f₂.comp_apply f₁)
    simpa only [← Function.comp_assoc, map_comp, ← hf, ← Function.Embedding.coe_trans] using hstep

end MonadicSum

end TauCeti

namespace FirstOrder

namespace Language

open Structure BoundedFormula Cardinal TauCeti

section ModelTheoryTransport

attribute [local instance] elemSortStructure

variable (L : Language.{u, v})

private theorem isSatisfiable_monadicSortTheory_union_of_model {N : Type w} [Nonempty N]
    [L.Structure N] {S : Set (Set N)} (hS : S.Nonempty) {T : L.withMonadicSets.Theory}
    (hT : MonadicSum N S ⊨ T) :
    (L.monadicSortTheory ∪ T).IsSatisfiable := by
  have : MonadicSum N S ⊨ L.monadicSortTheory := MonadicSum.monadicSortTheory_model S hS
  have : MonadicSum N S ⊨ L.monadicSortTheory ∪ T := Theory.model_union_iff.2 ⟨this, hT⟩
  exact Theory.Model.isSatisfiable (MonadicSum N S)

/-- A well-sorted `L.withMonadicSets`-theory `T` is jointly satisfiable with `L.monadicSortTheory`
if and only if it has a canonical monadic model `MonadicSum N S` in `Type (max u v)`, the universe
used by `Theory.IsSatisfiable`. -/
theorem isSatisfiable_monadicSortTheory_union_iff {T : L.withMonadicSets.Theory}
    (hT : ∀ φ ∈ T, L.WellSortedSentence φ) :
    (L.monadicSortTheory ∪ T).IsSatisfiable ↔
      ∃ (N : Type (max u v)) (_ : Nonempty N) (_ : L.Structure N) (S : Set (Set N)),
        S.Nonempty ∧ MonadicSum N S ⊨ T := by
  refine ⟨fun ⟨A⟩ => ?_, fun ⟨N, _, _, S, hS, hNT⟩ =>
    L.isSatisfiable_monadicSortTheory_union_of_model hS hNT⟩
  have : A ⊨ L.monadicSortTheory := A.is_model.mono Set.subset_union_left
  have hAT : A ⊨ T := A.is_model.mono Set.subset_union_right
  refine ⟨ElemSort L A, inferInstance, inferInstance, L.extractedSets A,
    L.extractedSets_nonempty, ⟨fun φ hφ => ?_⟩⟩
  exact ((hT φ hφ).realize_iff_monadicSum).1 (Theory.realize_sentence_of_mem T hφ)

/-- **Universe lowering:** any well-sorted theory satisfied by a monadic structure `MonadicSum N S`
in an arbitrary universe `w` is also satisfied by some `MonadicSum N' S'` in `Type (max u v)`. -/
theorem exists_monadicSum_model_small {N : Type w} [Nonempty N] [L.Structure N]
    {S : Set (Set N)} (hS : S.Nonempty) {T : L.withMonadicSets.Theory}
    (hTw : ∀ φ ∈ T, L.WellSortedSentence φ) (hT : MonadicSum N S ⊨ T) :
    ∃ (N' : Type (max u v)) (_ : Nonempty N') (_ : L.Structure N') (S' : Set (Set N')),
      S'.Nonempty ∧ MonadicSum N' S' ⊨ T :=
  (L.isSatisfiable_monadicSortTheory_union_iff hTw).1
    (L.isSatisfiable_monadicSortTheory_union_of_model hS hT)

/-- **Compactness for monadic structures:** a well-sorted `L.withMonadicSets`-theory `T` has a
monadic model `MonadicSum N S` iff every finite subtheory of `T` has one. -/
theorem exists_monadicSum_model_iff_finite {T : L.withMonadicSets.Theory}
    (hTw : ∀ φ ∈ T, L.WellSortedSentence φ) :
    (∃ (N : Type (max u v)) (_ : Nonempty N) (_ : L.Structure N) (S : Set (Set N)),
        S.Nonempty ∧ MonadicSum N S ⊨ T) ↔
      ∀ T₀ : Finset L.withMonadicSets.Sentence, (T₀ : L.withMonadicSets.Theory) ⊆ T →
        ∃ (N : Type (max u v)) (_ : Nonempty N) (_ : L.Structure N) (S : Set (Set N)),
          S.Nonempty ∧ MonadicSum N S ⊨ (T₀ : L.withMonadicSets.Theory) := by
  classical
  rw [← L.isSatisfiable_monadicSortTheory_union_iff hTw,
    Theory.isSatisfiable_iff_isFinitelySatisfiable]
  refine ⟨fun h T₀ hT₀ => ?_, fun h F hF => ?_⟩
  · refine (L.isSatisfiable_monadicSortTheory_union_iff fun φ hφ => hTw φ (hT₀ hφ)).1 ?_
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    exact fun F hF => h F (hF.trans (Set.union_subset Set.subset_union_left
      (hT₀.trans Set.subset_union_right)))
  · let T₀ : Finset L.withMonadicSets.Sentence := F.filter (· ∈ T)
    obtain ⟨N, _, _, S, hS, hNT₀⟩ := h T₀ fun φ hφ => (Finset.mem_filter.1 hφ).2
    have : MonadicSum N S ⊨ L.monadicSortTheory := MonadicSum.monadicSortTheory_model S hS
    refine (L.isSatisfiable_monadicSortTheory_union_of_model hS
      (T := (F : L.withMonadicSets.Theory)) ⟨fun φ hφ => ?_⟩).mono Set.subset_union_right
    rcases hF hφ with hsort | hφT
    · exact Theory.realize_sentence_of_mem L.monadicSortTheory hsort
    · exact hNT₀.realize_of_mem φ (Finset.mem_filter.2 ⟨hφ, hφT⟩)

section ElementaryExtraction

private theorem monadicSortTheory_model_of_elementaryEmbedding {N : Type w} [Nonempty N]
    [L.Structure N] {S : Set (Set N)} (hS : S.Nonempty) {B : Type w'}
    [L.withMonadicSets.Structure B] (e : B ↪ₑ[L.withMonadicSets] MonadicSum N S) :
    B ⊨ L.monadicSortTheory :=
  (e.theory_model_iff _).2 (MonadicSum.monadicSortTheory_model S hS)

private noncomputable def extractElemEmbedding {N : Type w} [L.Structure N] {S : Set (Set N)}
    {B : Type w'} [L.withMonadicSets.Structure B] [B ⊨ L.monadicSortTheory]
    (e : B ↪ₑ[L.withMonadicSets] MonadicSum N S) :
    { f : ElemSort L B ↪[L] N // ∀ x, e x.val = .elem (f x) } := by
  have helem : ∀ x : ElemSort L B, ∃ y : N, e x.val = .elem y := fun x =>
    (MonadicSum.isElem_iff S (e x.val)).1 ((L.isElem_map_iff e x.val).2 x.property)
  choose f hf using helem
  have hcomp {n : ℕ} (xs : Fin n → ElemSort L B) :
      (⇑e ∘ (Subtype.val ∘ xs)) = MonadicSum.elem ∘ (f ∘ xs) :=
    funext fun i => hf (xs i)
  refine ⟨⟨⟨f, fun x₁ x₂ h => Subtype.ext (e.injective (by rw [hf x₁, hf x₂, h]))⟩, ?_, ?_⟩, hf⟩
  · intro n fn xs
    apply MonadicSum.elem_injective (S := S)
    have hfun := e.map_fun (Sum.inl fn : L.withMonadicSets.Functions n) (Subtype.val ∘ xs)
    rw [← hf, L.funMap_elemSort, hfun, hcomp xs, MonadicSum.funMap_elem]
  · intro n R xs
    rw [L.relMap_elemSort, ← e.map_rel (Sum.inl R), hcomp xs, MonadicSum.relMap_elem]

private noncomputable def extractSetEmbedding {N : Type w} [L.Structure N] {S : Set (Set N)}
    {B : Type w'} [L.withMonadicSets.Structure B] [B ⊨ L.monadicSortTheory]
    (e : B ↪ₑ[L.withMonadicSets] MonadicSum N S) :
    { g : L.extractedSets B ↪ S //
      ∀ X, e ((L.setSortEquivExtractedSets (A := B)).symm X).val = .set (g X) } := by
  have hset : ∀ X : L.extractedSets B, ∃ Y : S,
      e ((L.setSortEquivExtractedSets (A := B)).symm X).val = .set Y := fun X => by
    let X₀ := (L.setSortEquivExtractedSets (A := B)).symm X
    exact (MonadicSum.isSet_iff S _).1 ((L.isSet_map_iff e X₀.val).2 X₀.property)
  choose g hg using hset
  refine ⟨⟨g, fun X₁ X₂ h => ?_⟩, hg⟩
  have hsub : (L.setSortEquivExtractedSets (A := B)).symm X₁ =
      (L.setSortEquivExtractedSets (A := B)).symm X₂ :=
    Subtype.ext (e.injective (by rw [hg X₁, hg X₂, h]))
  exact (L.setSortEquivExtractedSets (A := B)).symm.injective hsub

private theorem extract_isWellSortedElementary {N : Type w} [L.Structure N] {S : Set (Set N)}
    {B : Type w'} [L.withMonadicSets.Structure B] [B ⊨ L.monadicSortTheory]
    (e : B ↪ₑ[L.withMonadicSets] MonadicSum N S) :
    MonadicSum.IsWellSortedElementary (L.extractElemEmbedding e).val
      (L.extractSetEmbedding e).val := by
  obtain ⟨f, hf⟩ := L.extractElemEmbedding e
  obtain ⟨g, hg⟩ := L.extractSetEmbedding e
  refine ⟨fun x X => ?_, fun {k n σ τ φ} hφ v xs hv hxs => ?_⟩
  · rw [← L.extSet_setSortEquivExtractedSets_symm X, mem_extSet_iff,
      ← L.monadicMem_map_iff e, hf x, hg X, MonadicSum.monadicMem_elem_set]
  · have hcomp : ⇑e ∘ L.monadicEquivSum.symm = MonadicSum.map f g := by
      funext a
      cases a with
      | elem x => simp [hf x]
      | set X => simp [hg X]
    have h1 := (hφ.realize_iff_monadicSum hv.comp_monadicEquivSum_symm
      hxs.comp_monadicEquivSum_symm).symm
    have h2 := (e.map_boundedFormula φ
      (L.monadicEquivSum.symm ∘ v) (L.monadicEquivSum.symm ∘ xs)).symm
    simp only [← Function.comp_assoc, _root_.Equiv.self_comp_symm, Function.id_comp] at h1
    simp only [← Function.comp_assoc, hcomp] at h2
    exact h1.trans h2

end ElementaryExtraction

/-- **Downward Löwenheim–Skolem for monadic structures** (prescribed infinite cardinality `κ`):
given any nonempty `L`-structure `N`, nonempty `S : Set (Set N)`, and cardinal `κ : Cardinal.{w'}`
with `ℵ₀ ≤ κ`, `lift L.card ≤ lift κ`, and `lift κ ≤ lift #(MonadicSum N S)`, there exist
`N' : Type w'`, `S' : Set (Set N')` with `#(MonadicSum N' S') = κ`,
an `L`-embedding `f : N' ↪[L] N`, and an injection `g : S' ↪ S` forming a
`MonadicSum.IsWellSortedElementary` pair. -/
theorem exists_monadicSum_elementary_card_eq {N : Type w} [Nonempty N] [L.Structure N]
    {S : Set (Set N)} (hS : S.Nonempty) (κ : Cardinal.{w'}) (h1 : ℵ₀ ≤ κ)
    (h2 : Cardinal.lift.{w'} L.card ≤ Cardinal.lift.{max u v} κ)
    (h3 : Cardinal.lift.{w} κ ≤ Cardinal.lift.{w'} #(MonadicSum N S)) :
    ∃ (N' : Type w') (_ : Nonempty N') (_ : L.Structure N') (S' : Set (Set N'))
      (_ : S'.Nonempty) (f : N' ↪[L] N) (g : S' ↪ S),
      #(MonadicSum N' S') = κ ∧ MonadicSum.IsWellSortedElementary f g := by
  have h2' : Cardinal.lift.{w'} L.withMonadicSets.card ≤ Cardinal.lift.{max u v} κ := by
    rw [L.card_withMonadicSets, lift_add, lift_ofNat]
    have h3le : (3 : Cardinal.{max u v w'}) ≤ Cardinal.lift.{max u v} κ :=
      (natCast_le_aleph0 (n := 3)).trans (by simpa using lift_le.{max u v}.2 h1)
    have hinf : ℵ₀ ≤ Cardinal.lift.{max u v} κ := by simpa using lift_le.{max u v}.2 h1
    exact add_le_of_le hinf h2 h3le
  obtain ⟨B, ⟨e⟩, hcard⟩ :=
    exists_elementaryEmbedding_card_eq_of_le L.withMonadicSets (MonadicSum N S) κ h1 h2' h3
  have : B ⊨ L.monadicSortTheory := L.monadicSortTheory_model_of_elementaryEmbedding hS e
  refine ⟨ElemSort L B, inferInstance, inferInstance, L.extractedSets B,
    L.extractedSets_nonempty, (L.extractElemEmbedding e).val, (L.extractSetEmbedding e).val,
    ?_, L.extract_isWellSortedElementary e⟩
  rw [← hcard]
  exact mk_congr L.monadicEquivSum.symm

private theorem exists_countable_monadicSum_elementary_of_finite {N : Type w} [Nonempty N]
    [L.Structure N] {S : Set (Set N)} (hS : S.Nonempty) (hfin : Finite (MonadicSum N S)) :
    ∃ (N' : Type w') (_ : Nonempty N') (_ : L.Structure N') (S' : Set (Set N'))
      (_ : S'.Nonempty) (_ : Countable N') (_ : S'.Countable) (f : N' ↪[L] N) (g : S' ↪ S),
      MonadicSum.IsWellSortedElementary f g := by
  have : Finite N := Finite.of_injective _ (MonadicSum.elem_injective (S := S))
  have : Finite S := Finite.of_injective _ (MonadicSum.set_injective (N := N))
  have : Small.{w'} N := Countable.toSmall N
  let eN : N ≃ Shrink.{w'} N := equivShrink N
  let : L.Structure (Shrink.{w'} N) := eN.inducedStructure
  have : Finite (eN.setCongr '' S) := Finite.of_equiv S (eN.setCongr.image S)
  refine ⟨Shrink.{w'} N, eN.symm.nonempty, inferInstance, eN.setCongr '' S,
    hS.image _, eN.symm.injective.countable, Set.Finite.countable (Set.toFinite _),
    eN.inducedStructureEquiv.symm.toEmbedding, (eN.setCongr.image S).symm.toEmbedding,
    MonadicSum.IsWellSortedElementary.of_elementaryEmbedding
      (MonadicSum.transport S eN).symm.toElementaryEmbedding ?_⟩
  rw [Equiv.coe_toElementaryEmbedding, MonadicSum.coe_transport_symm,
    Equiv.coe_toEmbedding, _root_.Equiv.coe_toEmbedding,
    _root_.Equiv.toFun_inducedStructureEquiv_Symm]

/-- **Countable Downward Löwenheim–Skolem for monadic structures:** if `L` has countably many
symbols, any nonempty `L`-structure `N` and nonempty `S : Set (Set N)` admit countable
`N' : Type w'` and `S' : Set (Set N')` embedding into `(N, S)` via a
`MonadicSum.IsWellSortedElementary` pair `(f, g)`. -/
theorem exists_countable_monadicSum_elementary [Countable L.Symbols] {N : Type w} [Nonempty N]
    [L.Structure N] {S : Set (Set N)} (hS : S.Nonempty) :
    ∃ (N' : Type w') (_ : Nonempty N') (_ : L.Structure N') (S' : Set (Set N'))
      (_ : S'.Nonempty) (_ : Countable N') (_ : S'.Countable) (f : N' ↪[L] N) (g : S' ↪ S),
      MonadicSum.IsWellSortedElementary f g := by
  by_cases hfin : Finite (MonadicSum N S)
  · exact L.exists_countable_monadicSum_elementary_of_finite hS hfin
  · have : Infinite (MonadicSum N S) := not_finite_iff_infinite.1 hfin
    have hL0 : L.card ≤ ℵ₀ := mk_le_aleph0
    have hL : Cardinal.lift.{w'} L.card ≤ Cardinal.lift.{max u v} (ℵ₀ : Cardinal.{w'}) := by
      simpa using lift_le.{w'}.2 hL0
    have hM : Cardinal.lift.{w} (ℵ₀ : Cardinal.{w'}) ≤ Cardinal.lift.{w'} #(MonadicSum N S) := by
      simp [aleph0_le_mk (MonadicSum N S)]
    obtain ⟨N', hN', _, S', hS', f, g, hcard, helem⟩ :=
      L.exists_monadicSum_elementary_card_eq hS (ℵ₀ : Cardinal.{w'}) le_rfl hL hM
    have hle : #(MonadicSum N' S') ≤ ℵ₀ := hcard.le
    have hN'_count : Countable N' :=
      mk_le_aleph0_iff.1 ((mk_le_of_injective MonadicSum.elem_injective).trans hle)
    have hS'_count : S'.Countable :=
      mk_le_aleph0_iff.1 ((mk_le_of_injective MonadicSum.set_injective).trans hle)
    exact ⟨N', hN', inferInstance, S', hS', hN'_count, hS'_count, f, g, helem⟩

end ModelTheoryTransport

end Language

end FirstOrder

/-! ### Concrete witness -/

section

open scoped FirstOrder

example [FirstOrder.Language.empty.Structure ℕ] :
    ∃ (N' : Type) (_ : Nonempty N') (_ : FirstOrder.Language.Structure FirstOrder.Language.empty N')
      (S' : Set (Set N')), S'.Nonempty ∧ Countable N' ∧ S'.Countable ∧
        Nonempty (N' ↪[FirstOrder.Language.empty] ℕ) ∧
          Nonempty (S' ↪ (Set.univ : Set (Set ℕ))) := by
  obtain ⟨N', hN', _, S', hS', hN'_count, hS'_count, f, g, _⟩ :=
    FirstOrder.Language.exists_countable_monadicSum_elementary
      FirstOrder.Language.empty (N := ℕ) ⟨∅, Set.mem_univ _⟩
  exact ⟨N', hN', inferInstance, S', hS', hN'_count, hS'_count, ⟨f⟩, ⟨g⟩⟩

end
