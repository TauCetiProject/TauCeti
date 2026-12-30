/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Interpretation.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.ModelTheory.Definability.Basic

/-!
# Semantics and composition of interpretations

Given an interpretation `I : TauCeti.ModelTheory.Interpretation L_A L_B A B m`, every `L_B`-term and
`L_B`-formula translates to an `L_A`-definable set (and hence an `L_A[[I.paramSet]]`-formula) on
tuples of representatives in `I.domain` that is invariant under `I.setoid` and has the same truth
value as realization in `B`. No elimination of imaginaries or definable choice of representatives
is assumed.

Using the resulting pullback theorem for definable sets (`definable_pullback`), two composable
interpretations `I₁ : Interpretation L_A L_B A B m₁` and `I₂ : Interpretation L_B L_C B C m₂`
compose to `I₂.comp I₁ : Interpretation L_A L_C A C (m₂ * m₁)` (or
`I₂.compWithReps I₁ reps hreps` with explicit representatives of the parameters of `I₂`). The
identity interpretation `Interpretation.id` acts as a left and right identity up to
`L_B`-isomorphism of definable quotients with definable graphs.

## Main definitions

* `TauCeti.ModelTheory.Interpretation.repTuple`: flattens a family of representatives `α → I.domain`
  into a single coordinate tuple `α × Fin m → A`.
* `TauCeti.ModelTheory.Interpretation.compWithReps` and `comp`: composition of interpretations.
* `TauCeti.ModelTheory.Interpretation.compIdQuotientEquiv` and `idCompQuotientEquiv`: the
  canonical `L_B`-isomorphisms witnessing that `Interpretation.id` is a two-sided identity up to
  definable quotient isomorphism.

## Main results

* `TauCeti.ModelTheory.Interpretation.exists_definable_term` and `exists_formula_term`:
  translation of `L_B`-terms by their graph formulas.
* `TauCeti.ModelTheory.Interpretation.exists_definable_boundedFormula`,
  `exists_formula_boundedFormula`, `exists_formula`, `exists_formula_of_params_nil`,
  `exists_sentence`, `exists_sentence_of_params_nil`: semantic translation of formulas and
  sentences, preserving truth values and invariant modulo `I.setoid`.
* `TauCeti.ModelTheory.Interpretation.definable_pullback`: the pullback of a definable subset of
  `α → B` along `I` is definable in `A`.
* `TauCeti.ModelTheory.Interpretation.definable_compId_graph` and `definable_idComp_graph`: the
  graphs of the identity-law quotient isomorphisms are definable over `I.paramSet`.

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §5.3 (interpretations and
  composition).
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃

open FirstOrder FirstOrder.Language Set

namespace TauCeti.ModelTheory.Interpretation

variable {L_A : Language.{u₁, v₁}} {L_B : Language.{u₂, v₂}} {L_C : Language.{u₃, v₃}}
  {A : Type w₁} {B : Type w₂} {C : Type w₃}
  [L_A.Structure A] [L_B.Structure B] [L_C.Structure C]
  {m m₁ m₂ : ℕ} (I : Interpretation L_A L_B A B m)

/-- Flatten a family `v : α → I.domain` of representative tuples into a single coordinate tuple
`α × Fin m → A`. -/
def repTuple {α : Type*} (v : α → I.domain) : α × Fin m → A :=
  fun p => (v p.1).val p.2

@[simp]
theorem repTuple_apply {α : Type*} (v : α → I.domain) (a : α) (j : Fin m) :
    I.repTuple v (a, j) = (v a).val j := (rfl)

/-! ### Semantic translation of terms, formulas, and sentences -/

/-- Helper for the function-application step of `exists_definable_term`. -/
private theorem exists_definable_term_func {γ : Type*} {n : ℕ} (f : L_B.Functions n)
    (ts : Fin n → L_B.Term γ) (S : Fin n → Set ((γ ⊕ Unit) × Fin m → A))
    (hSdef : ∀ i, I.paramSet.Definable L_A (S i))
    (hSiff : ∀ i (v : γ → I.domain) (y : I.domain),
      I.repTuple (Sum.elim v fun _ => y) ∈ S i ↔ (ts i).realize (I.toFun ∘ v) = I.toFun y) :
    ∃ S' : Set ((γ ⊕ Unit) × Fin m → A), I.paramSet.Definable L_A S' ∧
      ∀ (v : γ → I.domain) (y : I.domain),
        I.repTuple (Sum.elim v fun _ => y) ∈ S' ↔
          (Term.func f ts).realize (I.toFun ∘ v) = I.toFun y := by
  let argMap (i : Fin n) : (γ ⊕ Unit) × Fin m → (γ ⊕ Unit) × Fin m ⊕ Fin n × Fin m :=
    fun p => Sum.elim (fun a => .inl (.inl a, p.2)) (fun _ => .inr (i, p.2)) p.1
  let funMapIdx : (Fin n ⊕ Unit) × Fin m → (γ ⊕ Unit) × Fin m ⊕ Fin n × Fin m :=
    fun p => Sum.elim (fun i => .inr (i, p.2)) (fun _ => .inl (.inr (), p.2)) p.1
  let T := (⋂ i : Fin n, (fun w => w ∘ fun j => .inr (i, j)) ⁻¹' I.domain) ∩
    (⋂ i : Fin n, (fun w => w ∘ argMap i) ⁻¹' S i) ∩ ((fun w => w ∘ funMapIdx) ⁻¹' I.funGraph f)
  have hT : I.paramSet.Definable L_A T :=
    ((definable_iInter_of_finite fun _ => I.definable_domain_paramSet.preimage_comp _).inter
      (definable_iInter_of_finite fun i => (hSdef i).preimage_comp _)).inter
      ((I.definable_funGraph f).preimage_comp _)
  have hargEq (v : γ → I.domain) (y : I.domain) (u : Fin n × Fin m → A)
      (hdom : ∀ i, (fun j => u (i, j)) ∈ I.domain) (i : Fin n) :
      Sum.elim (I.repTuple (Sum.elim v fun _ : Unit => y)) u ∘ argMap i =
        I.repTuple (Sum.elim v fun _ : Unit => ⟨fun j => u (i, j), hdom i⟩) :=
    funext fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  refine ⟨{w | ∃ u : Fin n × Fin m → A, Sum.elim w u ∈ T}, hT.exists_of_finite, fun v y => ?_⟩
  constructor
  · rintro ⟨u, ⟨hdom, hargs⟩, hfun⟩
    let z : Fin n → I.domain := fun i => ⟨fun j => u (i, j), mem_iInter.1 hdom i⟩
    have hz (i : Fin n) : (ts i).realize (I.toFun ∘ v) = I.toFun (z i) :=
      (hSiff i v (z i)).1 (by
        have hmem := mem_iInter.1 hargs i
        simpa only [mem_preimage, hargEq v y u (mem_iInter.1 hdom) i] using hmem)
    rw [mem_preimage, mem_funGraph] at hfun
    rcases hfun with ⟨_, _, hf⟩
    rw [Term.realize_func]
    simpa only [funMapIdx, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, repTuple_apply,
      hz, Subtype.coe_eta] using hf
  · intro heq
    choose z hz using fun i => I.surjective ((ts i).realize (I.toFun ∘ v))
    refine ⟨I.repTuple z, ⟨mem_iInter.2 fun i => (z i).property, mem_iInter.2 fun i => ?_⟩, ?_⟩
    · have := (hSiff i v (z i)).2 (hz i).symm
      simpa only [mem_preimage, hargEq v y (I.repTuple z) (fun k => (z k).property) i,
        repTuple_apply, Subtype.coe_eta] using this
    rw [mem_preimage, mem_funGraph]
    refine ⟨fun i => (z i).property, y.property, ?_⟩
    rw [Term.realize_func] at heq
    simpa only [funMapIdx, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, repTuple_apply,
      hz] using heq

/-- Every `L_B`-term translates to an `I.paramSet`-definable graph relation on representative
tuples. -/
theorem exists_definable_term {γ : Type*} (t : L_B.Term γ) :
    ∃ S : Set ((γ ⊕ Unit) × Fin m → A), I.paramSet.Definable L_A S ∧
      ∀ (v : γ → I.domain) (y : I.domain),
        I.repTuple (Sum.elim v fun _ => y) ∈ S ↔ t.realize (I.toFun ∘ v) = I.toFun y := by
  induction t with
  | var a =>
    refine ⟨(fun w : (γ ⊕ Unit) × Fin m → A =>
        w ∘ Sum.elim (fun j => (.inl a, j)) (fun j => (.inr (), j))) ⁻¹' I.kernelSet,
      I.definable_kernelSet.preimage_comp _, fun v y => ?_⟩
    have h₁ : I.repTuple (Sum.elim v fun _ : Unit => y) ∘ (fun j => (.inl a, j)) = (v a).val := rfl
    have h₂ : I.repTuple (Sum.elim v fun _ : Unit => y) ∘ (fun j => (.inr (), j)) = y.val := rfl
    simp [mem_kernelSet, Function.comp_assoc, h₁, h₂, (v a).property, y.property]
  | func f ts ih =>
    choose S hSdef hSiff using ih
    exact I.exists_definable_term_func f ts S hSdef hSiff

/-- Every `L_B`-term has a defining `L_A[[I.paramSet]]`-formula on representative tuples. -/
theorem exists_formula_term {γ : Type*} (t : L_B.Term γ) :
    ∃ θ : L_A[[I.paramSet]].Formula ((γ ⊕ Unit) × Fin m),
      ∀ (v : γ → I.domain) (y : I.domain),
        θ.Realize (I.repTuple (Sum.elim v fun _ => y)) ↔ t.realize (I.toFun ∘ v) = I.toFun y := by
  obtain ⟨S, ⟨θ, rfl⟩, hiff⟩ := I.exists_definable_term t
  exact ⟨θ, hiff⟩

/-- Helper for translating an atomic relation formula `R(ts)` via the term graphs. -/
private theorem exists_definable_rel {γ : Type*} {n : ℕ} (R : L_B.Relations n)
    (ts : Fin n → L_B.Term γ) :
    ∃ S : Set (γ × Fin m → A), I.paramSet.Definable L_A S ∧
      ∀ v : γ → I.domain,
        I.repTuple v ∈ S ↔ Structure.RelMap R fun i => (ts i).realize (I.toFun ∘ v) := by
  choose St hSdef hSiff using fun i => I.exists_definable_term (ts i)
  let argMap (i : Fin n) : (γ ⊕ Unit) × Fin m → γ × Fin m ⊕ Fin n × Fin m :=
    fun p => Sum.elim (fun a => .inl (a, p.2)) (fun _ => .inr (i, p.2)) p.1
  let T := (⋂ i : Fin n, (fun w => w ∘ fun j => .inr (i, j)) ⁻¹' I.domain) ∩
    (⋂ i : Fin n, (fun w => w ∘ argMap i) ⁻¹' St i) ∩ ((fun w => w ∘ Sum.inr) ⁻¹' I.relGraph R)
  have hT : I.paramSet.Definable L_A T :=
    ((definable_iInter_of_finite fun _ => I.definable_domain_paramSet.preimage_comp _).inter
      (definable_iInter_of_finite fun i => (hSdef i).preimage_comp _)).inter
      ((I.definable_relGraph R).preimage_comp _)
  have hargEq (v : γ → I.domain) (u : Fin n × Fin m → A)
      (hdom : ∀ i, (fun j => u (i, j)) ∈ I.domain) (i : Fin n) :
      Sum.elim (I.repTuple v) u ∘ argMap i =
        I.repTuple (Sum.elim v fun _ : Unit => ⟨fun j => u (i, j), hdom i⟩) :=
    funext fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  refine ⟨{w | ∃ u : Fin n × Fin m → A, Sum.elim w u ∈ T}, hT.exists_of_finite, fun v => ?_⟩
  constructor
  · rintro ⟨u, ⟨hdom, hargs⟩, hrel⟩
    let z : Fin n → I.domain := fun i => ⟨fun j => u (i, j), mem_iInter.1 hdom i⟩
    have hz (i : Fin n) : (ts i).realize (I.toFun ∘ v) = I.toFun (z i) :=
      (hSiff i v (z i)).1
        (by simpa only [mem_preimage, hargEq v u (mem_iInter.1 hdom) i] using mem_iInter.1 hargs i)
    rw [mem_preimage, mem_relGraph] at hrel
    rcases hrel with ⟨_, hr⟩
    simpa only [Function.comp_apply, Sum.elim_inr, hz] using hr
  · intro hr
    choose z hz using fun i => I.surjective ((ts i).realize (I.toFun ∘ v))
    refine ⟨I.repTuple z, ⟨mem_iInter.2 fun i => (z i).property, mem_iInter.2 fun i => ?_⟩, ?_⟩
    · have := (hSiff i v (z i)).2 (hz i).symm
      simpa only [mem_preimage, hargEq v (I.repTuple z) (fun k => (z k).property) i,
        repTuple_apply, Subtype.coe_eta] using this
    rw [mem_preimage, mem_relGraph]
    refine ⟨fun i => (z i).property, ?_⟩
    simpa only [Function.comp_apply, Sum.elim_inr, repTuple_apply, hz] using hr

/-- Helper for translating an equality atom `t₁ = t₂` via the term graphs. -/
private theorem exists_definable_equal {γ : Type*} (t₁ t₂ : L_B.Term γ) :
    ∃ S : Set (γ × Fin m → A), I.paramSet.Definable L_A S ∧
      ∀ v : γ → I.domain,
        I.repTuple v ∈ S ↔ t₁.realize (I.toFun ∘ v) = t₂.realize (I.toFun ∘ v) := by
  obtain ⟨S₁, hS₁def, hS₁iff⟩ := I.exists_definable_term t₁
  obtain ⟨S₂, hS₂def, hS₂iff⟩ := I.exists_definable_term t₂
  let rmap : (γ ⊕ Unit) × Fin m → γ × Fin m ⊕ Fin m :=
    fun p => Sum.elim (fun a => .inl (a, p.2)) (fun _ => .inr p.2) p.1
  let T : Set ((γ × Fin m ⊕ Fin m) → A) :=
    ((fun w => w ∘ Sum.inr) ⁻¹' I.domain) ∩
      (((fun w => w ∘ rmap) ⁻¹' S₁) ∩ ((fun w => w ∘ rmap) ⁻¹' S₂))
  have hT : I.paramSet.Definable L_A T :=
    (I.definable_domain_paramSet.preimage_comp _).inter
      ((hS₁def.preimage_comp _).inter (hS₂def.preimage_comp _))
  refine ⟨{w | ∃ u : Fin m → A, Sum.elim w u ∈ T}, hT.exists_of_finite, fun v => ?_⟩
  constructor
  · rintro ⟨u, hdom, h₁, h₂⟩
    let y : I.domain := ⟨u, hdom⟩
    have hcomp : Sum.elim (I.repTuple v) u ∘ rmap = I.repTuple (Sum.elim v fun _ : Unit => y) :=
      funext fun
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr _, _⟩ => rfl
    exact ((hS₁iff v y).1 (hcomp ▸ h₁)).trans ((hS₂iff v y).1 (hcomp ▸ h₂)).symm
  · intro heq
    obtain ⟨y, hy⟩ := I.surjective (t₁.realize (I.toFun ∘ v))
    have hcomp : Sum.elim (I.repTuple v) y.val ∘ rmap =
        I.repTuple (Sum.elim v fun _ : Unit => y) :=
      funext fun
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr _, _⟩ => rfl
    refine ⟨y.val, y.property, ?_, ?_⟩
    · change Sum.elim (I.repTuple v) y.val ∘ rmap ∈ S₁
      rw [hcomp]
      exact (hS₁iff v y).2 hy.symm
    · change Sum.elim (I.repTuple v) y.val ∘ rmap ∈ S₂
      rw [hcomp]
      exact (hS₂iff v y).2 (heq.symm.trans hy.symm)

/-- Every `L_B`-bounded formula translates to an `I.paramSet`-definable set of representative
tuples with the same realization truth value in `B`. -/
theorem exists_definable_boundedFormula {α : Type*} {k : ℕ} (φ : L_B.BoundedFormula α k) :
    ∃ S : Set ((α ⊕ Fin k) × Fin m → A), I.paramSet.Definable L_A S ∧
      ∀ (v : α → I.domain) (xs : Fin k → I.domain),
        I.repTuple (Sum.elim v xs) ∈ S ↔ φ.Realize (I.toFun ∘ v) (I.toFun ∘ xs) := by
  induction φ with
  | falsum => exact ⟨∅, definable_empty, fun _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨S, hS, hiff⟩ := I.exists_definable_equal t₁ t₂
    refine ⟨S, hS, fun v xs => ?_⟩
    simpa only [BoundedFormula.Realize, Sum.comp_elim] using hiff (Sum.elim v xs)
  | rel R ts =>
    obtain ⟨S, hS, hiff⟩ := I.exists_definable_rel R ts
    refine ⟨S, hS, fun v xs => ?_⟩
    simpa only [BoundedFormula.Realize, Sum.comp_elim] using hiff (Sum.elim v xs)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, hiff₁⟩ := ih₁
    obtain ⟨S₂, hS₂, hiff₂⟩ := ih₂
    exact ⟨{w | w ∈ S₁ → w ∈ S₂}, hS₁.ofPred_imp hS₂,
      fun v xs => imp_congr (hiff₁ v xs) (hiff₂ v xs)⟩
  | @all k φ' ih =>
    obtain ⟨S', hS', hiff'⟩ := ih
    let reidx : (α ⊕ Fin (k + 1)) × Fin m → (α ⊕ Fin k) × Fin m ⊕ Fin m :=
      fun p => match p.1 with
        | .inl a => .inl (.inl a, p.2)
        | .inr i => i.lastCases (.inr p.2) (fun i' => .inl (.inr i', p.2))
    let T : Set (((α ⊕ Fin k) × Fin m ⊕ Fin m) → A) :=
      {w | w ∘ Sum.inr ∈ I.domain → w ∘ reidx ∈ S'}
    have hT : I.paramSet.Definable L_A T :=
      (I.definable_domain_paramSet.preimage_comp _).ofPred_imp (hS'.preimage_comp _)
    refine ⟨{w | ∀ u : Fin m → A, Sum.elim w u ∈ T}, hT.forall_of_finite, fun v xs => ?_⟩
    have hsnoc (z : I.domain) :
        Sum.elim (I.repTuple (Sum.elim v xs)) z.val ∘ reidx =
          I.repTuple (Sum.elim v (Fin.snoc xs z)) := by
      ext ⟨(a | i), j⟩
      · rfl
      · refine Fin.lastCases ?_ ?_ i <;> simp [reidx]
    simp only [mem_ofPred_eq, T, Sum.elim_comp_inr, BoundedFormula.realize_all]
    constructor
    · intro h b
      obtain ⟨z, rfl⟩ := I.surjective b
      have hz := (hiff' v (Fin.snoc xs z)).1 (hsnoc z ▸ h z.val z.property)
      simpa only [Fin.comp_snoc] using hz
    · intro h u hu
      let z : I.domain := ⟨u, hu⟩
      rw [hsnoc z, hiff']
      simpa only [Fin.comp_snoc] using h (I.toFun z)

/-- Every `L_B`-bounded formula translates to an `L_A[[I.paramSet]]`-formula on representative
tuples with the same realization truth value in `B`. -/
theorem exists_formula_boundedFormula {α : Type*} {k : ℕ} (φ : L_B.BoundedFormula α k) :
    ∃ ψ : L_A[[I.paramSet]].Formula ((α ⊕ Fin k) × Fin m),
      ∀ (v : α → I.domain) (xs : Fin k → I.domain),
        ψ.Realize (I.repTuple (Sum.elim v xs)) ↔ φ.Realize (I.toFun ∘ v) (I.toFun ∘ xs) := by
  obtain ⟨S, ⟨ψ, rfl⟩, hiff⟩ := I.exists_definable_boundedFormula φ
  exact ⟨ψ, hiff⟩

/-- Every `L_B`-formula translates to an `L_A[[I.paramSet]]`-formula on representative tuples that
has the same truth value as realization in `B` and is invariant under `I.setoid`. -/
theorem exists_formula {α : Type*} (φ : L_B.Formula α) :
    ∃ ψ : L_A[[I.paramSet]].Formula (α × Fin m),
      (∀ v : α → I.domain, ψ.Realize (I.repTuple v) ↔ φ.Realize (I.toFun ∘ v)) ∧
      (∀ v₁ v₂ : α → I.domain, (∀ a, I.setoid.r (v₁ a) (v₂ a)) →
        (ψ.Realize (I.repTuple v₁) ↔ ψ.Realize (I.repTuple v₂))) := by
  obtain ⟨ψ, hiff⟩ := I.exists_formula_boundedFormula φ
  let rmap : (α ⊕ Fin 0) × Fin m → α × Fin m := Prod.map (Sum.elim id finZeroElim) id
  have hreal (v : α → I.domain) :
      (ψ.relabel rmap).Realize (I.repTuple v) ↔ φ.Realize (I.toFun ∘ v) := by
    have harg : I.repTuple v ∘ rmap =
        I.repTuple (Sum.elim v (finZeroElim : Fin 0 → I.domain)) := by
      ext ⟨a | i, j⟩
      · rfl
      · exact i.elim0
    rw [Formula.realize_relabel, harg]
    have h := hiff v finZeroElim
    rw [Formula.Realize]
    simpa only [Formula.Realize, Subsingleton.elim (I.toFun ∘ finZeroElim) finZeroElim,
      Subsingleton.elim (default : Fin 0 → B) finZeroElim] using h
  refine ⟨ψ.relabel rmap, hreal, fun v₁ v₂ h => ?_⟩
  rw [hreal v₁, hreal v₂,
    show I.toFun ∘ v₁ = I.toFun ∘ v₂ from funext fun a => I.setoid_r_iff.1 (h a)]

/-- A parameter-free interpretation translates every `L_B`-formula to a parameter-free
`L_A`-formula with the same truth value on representative tuples. -/
theorem exists_formula_of_params_nil (hI : I.params = []) {α : Type*} (φ : L_B.Formula α) :
    ∃ ψ : L_A.Formula (α × Fin m),
      ∀ v : α → I.domain, ψ.Realize (I.repTuple v) ↔ φ.Realize (I.toFun ∘ v) := by
  obtain ⟨S, hS, hiff⟩ := I.exists_definable_boundedFormula φ
  have hp : I.paramSet = ∅ := by ext a; simp [hI]
  rw [hp] at hS
  obtain ⟨ψ, rfl⟩ := empty_definable_iff.1 hS
  let rmap : (α ⊕ Fin 0) × Fin m → α × Fin m := Prod.map (Sum.elim id finZeroElim) id
  refine ⟨ψ.relabel rmap, fun v => ?_⟩
  have harg : I.repTuple v ∘ rmap =
      I.repTuple (Sum.elim v (finZeroElim : Fin 0 → I.domain)) := by
    ext ⟨a | i, j⟩
    · rfl
    · exact i.elim0
  rw [Formula.realize_relabel, harg]
  have h := hiff v finZeroElim
  rw [mem_ofPred_eq, Formula.Realize] at h
  rw [Formula.Realize, Formula.Realize]
  simpa only [Subsingleton.elim (I.toFun ∘ finZeroElim) finZeroElim,
    Subsingleton.elim (default : Fin 0 → B) finZeroElim] using h

/-- Every `L_B`-sentence translates to an `L_A[[I.paramSet]]`-sentence with the same truth value
in `A` as in `B`. -/
theorem exists_sentence (φ : L_B.Sentence) :
    ∃ ψ : L_A[[I.paramSet]].Sentence, ψ.Realize A ↔ φ.Realize B := by
  obtain ⟨ψ, hiff, -⟩ := I.exists_formula φ
  refine ⟨ψ.relabel (fun p => p.1.elim), ?_⟩
  have harg : (default : Empty → A) ∘ (fun p : Empty × Fin m => p.1.elim) =
      I.repTuple (fun e : Empty => e.elim) := by
    ext ⟨e, _⟩; exact e.elim
  have h := hiff (fun e : Empty => e.elim)
  change Formula.Realize (ψ.relabel (fun p => p.1.elim)) (default : Empty → A) ↔
    Formula.Realize φ (default : Empty → B)
  rw [Formula.realize_relabel, harg]
  simpa only [Subsingleton.elim (I.toFun ∘ fun e : Empty => e.elim) default] using h

/-- A parameter-free interpretation translates every `L_B`-sentence to a parameter-free
`L_A`-sentence with the same truth value in `A` as in `B`. -/
theorem exists_sentence_of_params_nil (hI : I.params = []) (φ : L_B.Sentence) :
    ∃ ψ : L_A.Sentence, ψ.Realize A ↔ φ.Realize B := by
  obtain ⟨ψ, hiff⟩ := I.exists_formula_of_params_nil hI φ
  refine ⟨ψ.relabel (fun p => p.1.elim), ?_⟩
  have harg : (default : Empty → A) ∘ (fun p : Empty × Fin m => p.1.elim) =
      I.repTuple (fun e : Empty => e.elim) := by
    ext ⟨e, _⟩; exact e.elim
  have h := hiff (fun e : Empty => e.elim)
  change Formula.Realize (ψ.relabel (fun p => p.1.elim)) (default : Empty → A) ↔
    Formula.Realize φ (default : Empty → B)
  rw [Formula.realize_relabel, harg]
  simpa only [Subsingleton.elim (I.toFun ∘ fun e : Empty => e.elim) default] using h

/-! ### Pullback of definable sets -/

/-- The pullback of a definable subset `S ⊆ B^α` along an interpretation `I` is definable in `A`
over any parameter set `P` containing `I.paramSet` and the coordinates of representatives of the
parameters of `S`. -/
theorem definable_pullback {α : Type*} [Finite α] {D : Set B} {P : Set A}
    (hIP : I.paramSet ⊆ P)
    (hD : ∀ d ∈ D, ∃ x : I.domain, I.toFun x = d ∧ ∀ j, x.val j ∈ P)
    {S : Set (α → B)} (hS : D.Definable L_B S) :
    P.Definable L_A
      {w : α × Fin m → A |
        ∃ h : ∀ a, (fun j => w (a, j)) ∈ I.domain,
          (fun a => I.toFun ⟨fun j => w (a, j), h a⟩) ∈ S} := by
  obtain ⟨D₀, hD₀sub, hD₀def⟩ := definable_iff_finitely_definable.1 hS
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hD₀def
  obtain ⟨T, hTdef, hTiff⟩ := I.exists_definable_boundedFormula φ
  choose rep hrep_eq hrep_mem using fun d : D₀ => hD d.val (hD₀sub d.property)
  let F : (α × Fin m → A) → ((↥D₀ ⊕ α) × Fin m → A) := fun w p =>
    match p.1 with
    | .inl d => (rep d).val p.2
    | .inr a => w (a, p.2)
  have hF : P.DefinableMap L_A F := fun ⟨p₁, p₂⟩ => by
    cases p₁ with
    | inl d => exact L_A.definableFun_const (α × Fin m) (hrep_mem d p₂)
    | inr a => exact DefinableFun.proj L_A
  cases nonempty_fintype α
  let rmap : ((↥D₀ ⊕ α) ⊕ Fin 0) × Fin m → (↥D₀ ⊕ α) × Fin m :=
    Prod.map (Sum.elim id finZeroElim) id
  have hT₀ : P.Definable L_A ((fun u : (↥D₀ ⊕ α) × Fin m → A => u ∘ rmap) ⁻¹' T) :=
    (hTdef.mono hIP).preimage_comp rmap
  have hT' : P.Definable L_A (F ⁻¹' ((fun u : (↥D₀ ⊕ α) × Fin m → A => u ∘ rmap) ⁻¹' T)) :=
    hT₀.preimage_map hF
  have hdom : P.Definable L_A (⋂ a : α, (fun w => w ∘ fun j => (a, j)) ⁻¹' I.domain) :=
    definable_iInter_of_finite fun _ => (I.definable_domain_paramSet.mono hIP).preimage_comp _
  convert hdom.inter hT' using 1
  ext w
  have hiff_w (h : ∀ a, (fun j => w (a, j)) ∈ I.domain) :
      F w ∘ rmap ∈ T ↔
        φ.Realize (Sum.elim Subtype.val fun a => I.toFun ⟨fun j => w (a, j), h a⟩) := by
    have hF_eq : F w ∘ rmap =
        I.repTuple (Sum.elim (Sum.elim rep fun a => ⟨fun j => w (a, j), h a⟩)
          (finZeroElim : Fin 0 → I.domain)) :=
      funext fun | ⟨.inl (.inl _), _⟩ => rfl | ⟨.inl (.inr _), _⟩ => rfl | ⟨.inr i, _⟩ => i.elim0
    have hv : I.toFun ∘ Sum.elim rep (fun a => ⟨fun j => w (a, j), h a⟩) =
        Sum.elim Subtype.val (fun a => I.toFun ⟨fun j => w (a, j), h a⟩) :=
      funext fun | .inl d => hrep_eq d | .inr _ => rfl
    rw [hF_eq, hTiff, hv, Subsingleton.elim (I.toFun ∘ finZeroElim) default]
    rfl
  constructor
  · rintro ⟨h, hmem⟩
    exact ⟨mem_iInter.2 h, (hiff_w h).2 (by rwa [hφ] at hmem)⟩
  · rintro ⟨hdom', hmem⟩
    have h (a : α) : (fun j => w (a, j)) ∈ I.domain := mem_iInter.1 hdom' a
    exact ⟨h, by rw [hφ]; exact (hiff_w h).1 hmem⟩

/-! ### Composition of interpretations -/

/-- Flatten a finite family of representative tuples into a single list of parameters in `A`. -/
def flattenReps (I₁ : Interpretation L_A L_B A B m₁) {k : ℕ} (reps : Fin k → I₁.domain) : List A :=
  (List.ofFn reps).flatMap fun x => List.ofFn x.val

@[simp]
theorem mem_flattenReps (I₁ : Interpretation L_A L_B A B m₁) {k : ℕ} (reps : Fin k → I₁.domain)
    {a : A} : a ∈ flattenReps I₁ reps ↔ ∃ i j, (reps i).val j = a := by
  simp only [flattenReps, List.mem_flatMap, List.mem_ofFn]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, j, hj⟩ => ⟨i, j, hj⟩, fun ⟨i, j, hj⟩ => ⟨reps i, ⟨i, rfl⟩, j, hj⟩⟩

/-- Definability of the kernel of a composite interpretation. -/
private theorem definable_comp_kernel (I₂ : Interpretation L_B L_C B C m₂)
    (I₁ : Interpretation L_A L_B A B m₁) {P : Set A} (hIP : I₁.paramSet ⊆ P)
    (hP₂ : ∀ d ∈ I₂.paramSet, ∃ x : I₁.domain, I₁.toFun x = d ∧ ∀ j, x.val j ∈ P) :
    P.Definable L_A
      {w : Fin (m₂ * m₁) ⊕ Fin (m₂ * m₁) → A |
        ∃ (hx : w ∘ Sum.inl ∈
            {u | ∃ h : ∀ i : Fin m₂, (fun j : Fin m₁ => u (finProdFinEquiv (i, j))) ∈ I₁.domain,
              (fun i => I₁.toFun ⟨fun j => u (finProdFinEquiv (i, j)), h i⟩) ∈ I₂.domain})
          (hy : w ∘ Sum.inr ∈
            {u | ∃ h : ∀ i : Fin m₂, (fun j : Fin m₁ => u (finProdFinEquiv (i, j))) ∈ I₁.domain,
              (fun i => I₁.toFun ⟨fun j => u (finProdFinEquiv (i, j)), h i⟩) ∈ I₂.domain}),
          I₂.toFun ⟨fun i => I₁.toFun ⟨fun j => w (.inl (finProdFinEquiv (i, j))), hx.choose i⟩,
              hx.choose_spec⟩ =
            I₂.toFun ⟨fun i => I₁.toFun ⟨fun j => w (.inr (finProdFinEquiv (i, j))), hy.choose i⟩,
              hy.choose_spec⟩} := by
  let e : (Fin m₂ ⊕ Fin m₂) × Fin m₁ → Fin (m₂ * m₁) ⊕ Fin (m₂ * m₁) :=
    fun p => Sum.map (fun i => finProdFinEquiv (i, p.2)) (fun i => finProdFinEquiv (i, p.2)) p.1
  convert (I₁.definable_pullback hIP hP₂ I₂.definable_kernelSet).preimage_comp e using 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage, mem_kernelSet, e, Function.comp_def]
  exact ⟨fun ⟨hx, hy, heq⟩ => ⟨fun | .inl i => hx.choose i | .inr i => hy.choose i,
      hx.choose_spec, hy.choose_spec, heq⟩,
    fun ⟨h, h₁, h₂, heq⟩ => ⟨⟨fun i => h (.inl i), h₁⟩, ⟨fun i => h (.inr i), h₂⟩, heq⟩⟩

/-- Definability of relation graphs of a composite interpretation. -/
private theorem definable_comp_rel (I₂ : Interpretation L_B L_C B C m₂)
    (I₁ : Interpretation L_A L_B A B m₁) {P : Set A} (hIP : I₁.paramSet ⊆ P)
    (hP₂ : ∀ d ∈ I₂.paramSet, ∃ x : I₁.domain, I₁.toFun x = d ∧ ∀ j, x.val j ∈ P)
    {n : ℕ} (R : L_C.Relations n) :
    P.Definable L_A
      {w : Fin n × Fin (m₂ * m₁) → A |
        ∃ h : ∀ k, (fun j => w (k, j)) ∈
            {u | ∃ h' : ∀ i : Fin m₂, (fun j : Fin m₁ => u (finProdFinEquiv (i, j))) ∈ I₁.domain,
              (fun i => I₁.toFun ⟨fun j => u (finProdFinEquiv (i, j)), h' i⟩) ∈ I₂.domain},
          Structure.RelMap R fun k =>
            I₂.toFun ⟨fun i => I₁.toFun ⟨fun j => w (k, finProdFinEquiv (i, j)), (h k).choose i⟩,
              (h k).choose_spec⟩} := by
  let e : (Fin n × Fin m₂) × Fin m₁ → Fin n × Fin (m₂ * m₁) :=
    fun p => (p.1.1, finProdFinEquiv (p.1.2, p.2))
  convert (I₁.definable_pullback hIP hP₂ (I₂.definable_relGraph R)).preimage_comp e using 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage, mem_relGraph, e, Function.comp_def]
  exact ⟨fun ⟨h, hr⟩ => ⟨fun p => (h p.1).choose p.2, fun i => (h i).choose_spec, hr⟩,
    fun ⟨h₁, h₂, hr⟩ => ⟨fun i => ⟨fun j => h₁ (i, j), h₂ i⟩, hr⟩⟩

/-- Definability of function graphs of a composite interpretation. -/
private theorem definable_comp_fun (I₂ : Interpretation L_B L_C B C m₂)
    (I₁ : Interpretation L_A L_B A B m₁) {P : Set A} (hIP : I₁.paramSet ⊆ P)
    (hP₂ : ∀ d ∈ I₂.paramSet, ∃ x : I₁.domain, I₁.toFun x = d ∧ ∀ j, x.val j ∈ P)
    {n : ℕ} (f : L_C.Functions n) :
    P.Definable L_A
      {w : (Fin n ⊕ Unit) × Fin (m₂ * m₁) → A |
        ∃ (hx : ∀ k, (fun j => w (.inl k, j)) ∈
            {u | ∃ h' : ∀ i : Fin m₂, (fun j : Fin m₁ => u (finProdFinEquiv (i, j))) ∈ I₁.domain,
              (fun i => I₁.toFun ⟨fun j => u (finProdFinEquiv (i, j)), h' i⟩) ∈ I₂.domain})
          (hy : (fun j => w (.inr (), j)) ∈
            {u | ∃ h' : ∀ i : Fin m₂, (fun j : Fin m₁ => u (finProdFinEquiv (i, j))) ∈ I₁.domain,
              (fun i => I₁.toFun ⟨fun j => u (finProdFinEquiv (i, j)), h' i⟩) ∈ I₂.domain}),
          Structure.funMap f (fun k =>
              I₂.toFun ⟨fun i => I₁.toFun ⟨fun j => w (.inl k, finProdFinEquiv (i, j)),
                (hx k).choose i⟩, (hx k).choose_spec⟩) =
            I₂.toFun ⟨fun i => I₁.toFun ⟨fun j => w (.inr (), finProdFinEquiv (i, j)),
              hy.choose i⟩, hy.choose_spec⟩} := by
  let e : ((Fin n ⊕ Unit) × Fin m₂) × Fin m₁ → (Fin n ⊕ Unit) × Fin (m₂ * m₁) :=
    fun p => (p.1.1, finProdFinEquiv (p.1.2, p.2))
  convert (I₁.definable_pullback hIP hP₂ (I₂.definable_funGraph f)).preimage_comp e using 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage, mem_funGraph, e, Function.comp_def]
  constructor
  · rintro ⟨hx, hy, hf⟩
    refine ⟨fun p => ?_, fun i => (hx i).choose_spec, hy.choose_spec, hf⟩
    cases hp : p.1 with
    | inl i => exact (hx i).choose p.2
    | inr u => exact hy.choose p.2
  · rintro ⟨h₁, h₂, hy₂, hf⟩
    exact ⟨fun i => ⟨fun j => h₁ (.inl i, j), h₂ i⟩, ⟨fun j => h₁ (.inr (), j), hy₂⟩, hf⟩

/-- Compose two interpretations `I₂ : Interpretation L_B L_C B C m₂` and
`I₁ : Interpretation L_A L_B A B m₁`, using an explicit choice `reps` of `I₁`-representatives for
the parameters of `I₂`. -/
noncomputable def compWithReps (I₂ : Interpretation L_B L_C B C m₂)
    (I₁ : Interpretation L_A L_B A B m₁) (reps : Fin I₂.params.length → I₁.domain)
    (hreps : ∀ i, I₁.toFun (reps i) = I₂.params.get i) :
    Interpretation L_A L_C A C (m₂ * m₁) :=
  let P : Set A := {a | a ∈ I₁.params ++ flattenReps I₁ reps}
  have hIP : I₁.paramSet ⊆ P := fun a ha => List.mem_append_left _ (I₁.mem_paramSet.1 ha)
  have hP₂ : ∀ d ∈ I₂.paramSet, ∃ x : I₁.domain, I₁.toFun x = d ∧ ∀ j, x.val j ∈ P := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (I₂.mem_paramSet.1 hd)
    exact ⟨reps i, hreps i, fun j =>
      List.mem_append_right _ ((mem_flattenReps I₁ reps).2 ⟨i, j, rfl⟩)⟩
  { params := I₁.params ++ flattenReps I₁ reps
    domain :=
      {w | ∃ h : ∀ i : Fin m₂, (fun j : Fin m₁ => w (finProdFinEquiv (i, j))) ∈ I₁.domain,
        (fun i => I₁.toFun ⟨fun j => w (finProdFinEquiv (i, j)), h i⟩) ∈ I₂.domain}
    toFun w :=
      I₂.toFun ⟨fun i => I₁.toFun ⟨fun j => w.val (finProdFinEquiv (i, j)), w.property.choose i⟩,
        w.property.choose_spec⟩
    surjective c := by
      obtain ⟨y, rfl⟩ := I₂.surjective c
      choose x hx using fun i => I₁.surjective (y.val i)
      let w : Fin (m₂ * m₁) → A := fun k =>
        (x (finProdFinEquiv.symm k).1).val (finProdFinEquiv.symm k).2
      have hw1 (i : Fin m₂) : (fun j => w (finProdFinEquiv (i, j))) ∈ I₁.domain := by
        simp only [w, Equiv.symm_apply_apply]; exact (x i).property
      have hw2 : (fun i => I₁.toFun ⟨fun j => w (finProdFinEquiv (i, j)), hw1 i⟩) = y.val := by
        ext i; simp only [w, Equiv.symm_apply_apply]; exact hx i
      exact ⟨⟨w, ⟨hw1, hw2 ▸ y.property⟩⟩, congrArg I₂.toFun (Subtype.ext hw2)⟩
    definable_domain := by
      convert (I₁.definable_pullback hIP hP₂ I₂.definable_domain_paramSet).preimage_comp
        (finProdFinEquiv : Fin m₂ × Fin m₁ → Fin (m₂ * m₁)) using 1
      rfl
    definable_kernel := definable_comp_kernel I₂ I₁ hIP hP₂
    definable_rel R := definable_comp_rel I₂ I₁ hIP hP₂ R
    definable_fun f := definable_comp_fun I₂ I₁ hIP hP₂ f }

@[simp]
theorem params_compWithReps (I₂ : Interpretation L_B L_C B C m₂)
    (I₁ : Interpretation L_A L_B A B m₁)
    (reps : Fin I₂.params.length → I₁.domain)
    (hreps : ∀ i, I₁.toFun (reps i) = I₂.params.get i) :
    (I₂.compWithReps I₁ reps hreps).params = I₁.params ++ flattenReps I₁ reps := (rfl)

@[simp]
theorem mem_domain_compWithReps (I₂ : Interpretation L_B L_C B C m₂)
    (I₁ : Interpretation L_A L_B A B m₁) (reps : Fin I₂.params.length → I₁.domain)
    (hreps : ∀ i, I₁.toFun (reps i) = I₂.params.get i) {w : Fin (m₂ * m₁) → A} :
    w ∈ (I₂.compWithReps I₁ reps hreps).domain ↔
      ∃ h : ∀ i : Fin m₂, (fun j : Fin m₁ => w (finProdFinEquiv (i, j))) ∈ I₁.domain,
        (fun i => I₁.toFun ⟨fun j => w (finProdFinEquiv (i, j)), h i⟩) ∈ I₂.domain := Iff.rfl

@[simp]
theorem toFun_compWithReps (I₂ : Interpretation L_B L_C B C m₂) (I₁ : Interpretation L_A L_B A B m₁)
    (reps : Fin I₂.params.length → I₁.domain)
    (hreps : ∀ i, I₁.toFun (reps i) = I₂.params.get i)
    (w : Fin (m₂ * m₁) → A)
    (h₁ : ∀ i : Fin m₂, (fun j : Fin m₁ => w (finProdFinEquiv (i, j))) ∈ I₁.domain)
    (h₂ : (fun i => I₁.toFun ⟨fun j => w (finProdFinEquiv (i, j)), h₁ i⟩) ∈ I₂.domain) :
    (I₂.compWithReps I₁ reps hreps).toFun ⟨w, (mem_domain_compWithReps ..).2 ⟨h₁, h₂⟩⟩ =
      I₂.toFun ⟨fun i => I₁.toFun ⟨fun j => w (finProdFinEquiv (i, j)), h₁ i⟩, h₂⟩ := (rfl)

/-- Compose two interpretations `I₂ : Interpretation L_B L_C B C m₂` and
`I₁ : Interpretation L_A L_B A B m₁`, choosing `I₁`-representatives for the parameters of `I₂`. -/
noncomputable def comp (I₂ : Interpretation L_B L_C B C m₂) (I₁ : Interpretation L_A L_B A B m₁) :
    Interpretation L_A L_C A C (m₂ * m₁) :=
  I₂.compWithReps I₁ (fun i => Classical.choose (I₁.surjective (I₂.params.get i)))
    (fun i => Classical.choose_spec (I₁.surjective (I₂.params.get i)))

@[simp]
theorem mem_domain_comp (I₂ : Interpretation L_B L_C B C m₂) (I₁ : Interpretation L_A L_B A B m₁)
    {w : Fin (m₂ * m₁) → A} :
    w ∈ (I₂.comp I₁).domain ↔
      ∃ h : ∀ i : Fin m₂, (fun j : Fin m₁ => w (finProdFinEquiv (i, j))) ∈ I₁.domain,
        (fun i => I₁.toFun ⟨fun j => w (finProdFinEquiv (i, j)), h i⟩) ∈ I₂.domain := Iff.rfl

@[simp]
theorem toFun_comp (I₂ : Interpretation L_B L_C B C m₂) (I₁ : Interpretation L_A L_B A B m₁)
    (w : Fin (m₂ * m₁) → A)
    (h₁ : ∀ i : Fin m₂, (fun j : Fin m₁ => w (finProdFinEquiv (i, j))) ∈ I₁.domain)
    (h₂ : (fun i => I₁.toFun ⟨fun j => w (finProdFinEquiv (i, j)), h₁ i⟩) ∈ I₂.domain) :
    (I₂.comp I₁).toFun ⟨w, (mem_domain_comp ..).2 ⟨h₁, h₂⟩⟩ =
      I₂.toFun ⟨fun i => I₁.toFun ⟨fun j => w (finProdFinEquiv (i, j)), h₁ i⟩, h₂⟩ := (rfl)

/-! ### Identity laws up to definable quotient isomorphism -/

/-- The canonical `L_B`-isomorphism between the quotient of `I.comp (Interpretation.id L_A A)`
and the quotient of `I`. -/
noncomputable def compIdQuotientEquiv :
    @Language.Equiv L_B (Quotient (I.comp (Interpretation.id L_A A)).setoid) (Quotient I.setoid)
      (I.comp (Interpretation.id L_A A)).quotientStructure I.quotientStructure :=
  letI : L_B.Structure (Quotient (I.comp (Interpretation.id L_A A)).setoid) :=
    (I.comp (Interpretation.id L_A A)).quotientStructure
  letI : L_B.Structure (Quotient I.setoid) := I.quotientStructure
  I.quotientEquiv.symm.comp (I.comp (Interpretation.id L_A A)).quotientEquiv

/-- The canonical `L_B`-isomorphism between the quotient of `(Interpretation.id L_B B).comp I`
and the quotient of `I`. -/
noncomputable def idCompQuotientEquiv :
    @Language.Equiv L_B (Quotient ((Interpretation.id L_B B).comp I).setoid) (Quotient I.setoid)
      ((Interpretation.id L_B B).comp I).quotientStructure I.quotientStructure :=
  letI : L_B.Structure (Quotient ((Interpretation.id L_B B).comp I).setoid) :=
    ((Interpretation.id L_B B).comp I).quotientStructure
  letI : L_B.Structure (Quotient I.setoid) := I.quotientStructure
  I.quotientEquiv.symm.comp ((Interpretation.id L_B B).comp I).quotientEquiv

/-- Characterization of `I.compIdQuotientEquiv` in terms of `I.quotientEquiv`. -/
@[simp]
theorem quotientEquiv_compIdQuotientEquiv
    (q : Quotient (I.comp (Interpretation.id L_A A)).setoid) :
    I.quotientEquiv (I.compIdQuotientEquiv q) =
      (I.comp (Interpretation.id L_A A)).quotientEquiv q := by
  let : L_B.Structure (Quotient (I.comp (Interpretation.id L_A A)).setoid) :=
    (I.comp (Interpretation.id L_A A)).quotientStructure
  let : L_B.Structure (Quotient I.setoid) := I.quotientStructure
  unfold compIdQuotientEquiv
  exact I.quotientEquiv.apply_symm_apply _

/-- Characterization of `I.idCompQuotientEquiv` in terms of `I.quotientEquiv`. -/
@[simp]
theorem quotientEquiv_idCompQuotientEquiv
    (q : Quotient ((Interpretation.id L_B B).comp I).setoid) :
    I.quotientEquiv (I.idCompQuotientEquiv q) =
      ((Interpretation.id L_B B).comp I).quotientEquiv q := by
  let : L_B.Structure (Quotient ((Interpretation.id L_B B).comp I).setoid) :=
    ((Interpretation.id L_B B).comp I).quotientStructure
  let : L_B.Structure (Quotient I.setoid) := I.quotientStructure
  unfold idCompQuotientEquiv
  exact I.quotientEquiv.apply_symm_apply _

/-- The representative graph of `I.compIdQuotientEquiv` is definable over `I.paramSet`. -/
theorem definable_compId_graph :
    I.paramSet.Definable L_A
      {w : Fin (m * 1) ⊕ Fin m → A |
        ∃ (hx : w ∘ Sum.inl ∈ (I.comp (Interpretation.id L_A A)).domain)
          (hy : w ∘ Sum.inr ∈ I.domain),
          I.compIdQuotientEquiv (Quotient.mk _ ⟨w ∘ Sum.inl, hx⟩) =
            Quotient.mk I.setoid ⟨w ∘ Sum.inr, hy⟩} := by
  let reidx : Fin m ⊕ Fin m → Fin (m * 1) ⊕ Fin m :=
    Sum.map (fun i => finProdFinEquiv (i, 0)) id
  convert I.definable_kernelSet.preimage_comp reidx using 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage, mem_kernelSet, reidx, Sum.map_inl, Sum.map_inr, id_eq,
    Function.comp_def]
  constructor
  · rintro ⟨hx, hy, heq⟩
    have h₁ : ∀ i : Fin m, (fun j : Fin 1 => w (.inl (finProdFinEquiv (i, j)))) ∈
        (Interpretation.id L_A A).domain := fun _ => by simp [domain_id]
    have hx' : (fun i => w (.inl (finProdFinEquiv (i, 0)))) ∈ I.domain := by
      simpa only [toFun_id] using ((mem_domain_comp ..).1 hx).choose_spec
    refine ⟨hx', hy, ?_⟩
    have h := congrArg I.quotientEquiv heq
    rw [quotientEquiv_compIdQuotientEquiv, quotientEquiv_mk, quotientEquiv_mk,
      toFun_comp (h₁ := h₁) (h₂ := by simpa only [toFun_id] using hx')] at h
    simpa only [toFun_id] using h
  · rintro ⟨hx', hy, heq⟩
    have h₁ : ∀ i : Fin m, (fun j : Fin 1 => w (.inl (finProdFinEquiv (i, j)))) ∈
        (Interpretation.id L_A A).domain := fun _ => by simp [domain_id]
    have h₂ : (fun i => (Interpretation.id L_A A).toFun ⟨fun j =>
        w (.inl (finProdFinEquiv (i, j))), h₁ i⟩) ∈ I.domain := by
      simpa only [toFun_id] using hx'
    refine ⟨(mem_domain_comp ..).2 ⟨h₁, h₂⟩, hy, ?_⟩
    let : L_B.Structure (Quotient I.setoid) := I.quotientStructure
    apply I.quotientEquiv.injective
    rw [quotientEquiv_compIdQuotientEquiv, quotientEquiv_mk, quotientEquiv_mk,
      toFun_comp (h₁ := h₁) (h₂ := h₂)]
    simpa only [toFun_id] using heq

/-- The representative graph of `I.idCompQuotientEquiv` is definable over `I.paramSet`. -/
theorem definable_idComp_graph :
    I.paramSet.Definable L_A
      {w : Fin (1 * m) ⊕ Fin m → A |
        ∃ (hx : w ∘ Sum.inl ∈ ((Interpretation.id L_B B).comp I).domain)
          (hy : w ∘ Sum.inr ∈ I.domain),
          I.idCompQuotientEquiv (Quotient.mk _ ⟨w ∘ Sum.inl, hx⟩) =
            Quotient.mk I.setoid ⟨w ∘ Sum.inr, hy⟩} := by
  let reidx : Fin m ⊕ Fin m → Fin (1 * m) ⊕ Fin m :=
    Sum.map (fun j => finProdFinEquiv (0, j)) id
  convert I.definable_kernelSet.preimage_comp reidx using 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage, mem_kernelSet, reidx, Sum.map_inl, Sum.map_inr, id_eq,
    Function.comp_def]
  constructor
  · rintro ⟨hx, hy, heq⟩
    have hx' : (fun j => w (.inl (finProdFinEquiv (0, j)))) ∈ I.domain :=
      ((mem_domain_comp ..).1 hx).choose 0
    have h₁ : ∀ i : Fin 1, (fun j : Fin m => w (.inl (finProdFinEquiv (i, j)))) ∈ I.domain :=
      fun i => by simpa [Subsingleton.elim i 0] using hx'
    refine ⟨hx', hy, ?_⟩
    have h := congrArg I.quotientEquiv heq
    rw [quotientEquiv_idCompQuotientEquiv, quotientEquiv_mk, quotientEquiv_mk,
      toFun_comp (h₁ := h₁) (h₂ := by simp [domain_id])] at h
    simpa only [toFun_id] using h
  · rintro ⟨hx', hy, heq⟩
    have h₁ : ∀ i : Fin 1, (fun j : Fin m => w (.inl (finProdFinEquiv (i, j)))) ∈
        I.domain := fun i => by
      simpa [Subsingleton.elim i 0] using hx'
    refine ⟨(mem_domain_comp ..).2 ⟨h₁, by simp [domain_id]⟩, hy, ?_⟩
    let : L_B.Structure (Quotient I.setoid) := I.quotientStructure
    apply I.quotientEquiv.injective
    rw [quotientEquiv_idCompQuotientEquiv, quotientEquiv_mk, quotientEquiv_mk,
      toFun_comp (h₁ := h₁) (h₂ := by simp [domain_id])]
    simpa only [toFun_id] using heq

end TauCeti.ModelTheory.Interpretation
