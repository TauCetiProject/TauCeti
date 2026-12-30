/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.Basic
public import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Saturation.FiniteTypes
import TauCeti.ModelTheory.Semantics
import TauCeti.ModelTheory.Types

/-!
# Saturated elementary extensions

Every first-order structure has a `κ`-saturated elementary extension for every cardinal `κ`
(`FirstOrder.Language.exists_elementaryEmbedding_isSaturated`; Tent–Ziegler, *A Course in Model
Theory*, Corollary 2.2.9). When `κ` is an infinite cardinal at least the cardinality of the
language, a structure `M` has a `κ⁺`-saturated elementary extension of cardinality at most
`#M ^ κ` (`FirstOrder.Language.exists_elementaryEmbedding_isSaturated_succ_card_le`; Marker,
*Model Theory: An Introduction*, Theorem 4.3.12), and in particular if `#M ≤ 2 ^ κ` then it has a
`κ⁺`-saturated elementary extension of cardinality at most `2 ^ κ`
(`FirstOrder.Language.exists_elementaryEmbedding_isSaturated_succ_card_le_two_power`; Tent–Ziegler,
Lemma 6.1.2).

The construction starts from the one-step realizing extension: every nonempty structure `M` has
an elementary extension in which every complete one-type over all of `M` is realized
(`FirstOrder.Language.exists_modelType_elementaryDiagram_forall_typeOf_eq`), and therefore every
finitely satisfiable set of one-variable formulas with parameters from `M` is realized
(`FirstOrder.Language.exists_elementaryEmbedding_forall_realize`). When `κ ≥ max ℵ₀ L.card`,
realizing every complete one-type over each `κ`-tuple of parameters and applying downward
Löwenheim–Skolem yields a realizing extension of cardinality at most `#M ^ κ`
(`FirstOrder.Language.exists_elementaryEmbedding_forall_realize_card_le`). Iterating this step
along the initial ordinal of `κ⁺` inside a fixed ambient carrier and passing to the union at limit
stages — which is elementary over every earlier stage by Tarski's elementary chain lemma
(`FirstOrder.Language.aElementary_of_cocone`, Tent–Ziegler Theorem 2.1.4) — produces the
`κ⁺`-saturated extension, since the regularity of `κ⁺` places every set of at most `κ` parameters
in some stage below the top.

As a special case without cardinality hypotheses,
`FirstOrder.Language.exists_elementaryEmbedding_isSaturated_aleph0` gives an `ℵ₀`-saturated
elementary extension of any structure, used by the saturated extension test for quantifier
elimination.
-/

public section

open scoped Cardinal

namespace FirstOrder.Language

universe u v w w'

/-- Every nonempty structure `M` has a model of its elementary diagram, hence an elementary
extension, in which every complete one-type over all of `M` is realized. -/
theorem exists_modelType_elementaryDiagram_forall_typeOf_eq {L : Language.{u, v}} (M : Type w)
    [L.Structure M] [Nonempty M] :
    ∃ N : Theory.ModelType.{max u w, v, max u v w} (L.elementaryDiagram M),
      ∀ p : (L.elementaryDiagram M).CompleteType Unit,
        ∃ y : N, (L.elementaryDiagram M).typeOf (fun _ : Unit => y) = p := by
  classical
  let T := L.elementaryDiagram M
  -- The type `p` speaks about the variable `p`.
  let Φ : Set (L[[M]].Formula (T.CompleteType Unit)) :=
    {ψ | ∃ p : T.CompleteType Unit, ∃ σ ∈ p,
      ψ = (Formula.equivSentence.symm σ).relabel fun _ => p}
  obtain ⟨N, x, hx⟩ := T.exists_modelType_forall_realize_of_finset Φ fun s hs => by
    choose q σ hσ hq using fun ψ : s => hs ψ.property
    -- The formulas of `s` coming from `p`, as sentences of `p`.
    let t (p : T.CompleteType Unit) : Finset L[[M]][[Unit]].Sentence :=
      (Finset.univ.filter fun ψ : s => q ψ = p).image σ
    have ht (p : T.CompleteType Unit) : (t p : Set L[[M]][[Unit]].Sentence) ⊆ p := by
      intro φ hφ
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hψ).2 ▸ hσ ψ
    choose v hv using fun p =>
      Theory.CompleteType.exists_forall_mem_typeOf p (t p) (ht p)
    refine ⟨Theory.ModelType.of T M, fun p => v p (), fun ψ hψ => ?_⟩
    -- The carrier of `Theory.ModelType.of T M` is `M` by definition.
    change ψ.Realize (fun p => v p () : T.CompleteType Unit → M)
    obtain e := hq ⟨ψ, hψ⟩
    dsimp only at e
    rw [e, Formula.realize_relabel]
    -- A valuation of the single variable is determined by its value at `()`.
    have hv' : ((fun p => v p ()) ∘ fun _ : Unit => q ⟨ψ, hψ⟩) = v (q ⟨ψ, hψ⟩) :=
      funext fun _ => rfl
    rw [hv']
    exact Theory.CompleteType.mem_typeOf.1 (hv (q ⟨ψ, hψ⟩) (σ ⟨ψ, hψ⟩)
      (Finset.mem_image_of_mem _ (by simp)))
  exact ⟨N, fun p => ⟨x p, (Theory.CompleteType.eq_of_subset fun σ hσ =>
    Theory.CompleteType.mem_typeOf.2
      (Formula.realize_relabel.1 (hx _ ⟨p, σ, hσ, rfl⟩))).symm⟩⟩

/-- Every structure `M` has an elementary extension `f : M ↪ₑ[L] N` in which every set of formulas
in one variable with parameters from `M` that is finitely satisfiable in `M` is realized. -/
theorem exists_elementaryEmbedding_forall_realize {L : Language.{u, v}} (M : Type w)
    [L.Structure M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      ∀ Φ : Set (L.Formula (M ⊕ Unit)),
        (∀ s : Finset (L.Formula (M ⊕ Unit)), ↑s ⊆ Φ →
          ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim id fun _ => x)) →
        ∃ y : N, ∀ φ ∈ Φ, φ.Realize (Sum.elim f fun _ => y) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · -- An empty `M` satisfies no finite set of formulas in one variable, not even the empty one.
    let e : M ≃ ULift.{max u v} M := Equiv.ulift.symm
    let := e.inducedStructure (L := L)
    exact ⟨ULift.{max u v} M, inferInstance,
      (e.inducedStructureEquiv (L := L)).toElementaryEmbedding,
      fun Φ hΦ => (IsEmpty.false (hΦ ∅ (by simp)).choose).elim⟩
  let T := L.elementaryDiagram M
  obtain ⟨N, hN⟩ := exists_modelType_elementaryDiagram_forall_typeOf_eq (L := L) M
  let := (L.lhomWithConstants M).reduct N
  refine ⟨N, inferInstance, ElementaryEmbedding.ofModelsElementaryDiagram L M N, fun Φ hΦ => ?_⟩
  obtain ⟨p, hp⟩ := exists_completeType_of_forall_finset (γ := Unit) id Φ fun s hs =>
    let ⟨x, hx⟩ := hΦ s hs; ⟨fun _ => x, hx⟩
  obtain ⟨y, hy⟩ := hN p
  refine ⟨y, fun φ hφ => ?_⟩
  have hmem :
      Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm φ : L[[M]].Formula Unit) ∈
        T.typeOf (fun _ : Unit => y) := hy ▸ hp φ hφ
  have hcon : (fun m => (L.con m : N)) =
      (ElementaryEmbedding.ofModelsElementaryDiagram L M N : M → N) := funext fun m => by
    rw [ElementaryEmbedding.ofModelsElementaryDiagram]
    rfl
  have hreal : Formula.Realize (BoundedFormula.constantsVarsEquiv.symm φ : L[[M]].Formula Unit)
      (fun _ => y) := Theory.CompleteType.formula_mem_typeOf.1 hmem
  rw [Formula.Realize, BoundedFormula.realize_constantsVarsEquiv_symm, hcon] at hreal
  exact hreal

/-! ### Cardinality-bounded one-step realizing extension -/

section OneStep

variable {L : Language.{u, v}}

/-- One-variable specialization of `exists_realize_of_finite`. -/
private theorem exists_realize_unit_of_finite {M : Type*} [L.Structure M] [Finite M]
    {ι : Type*} (a : ι → M) (Φ : Set (L.Formula (ι ⊕ Unit)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
      ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) :
    ∃ y : M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a fun _ => y) := by
  obtain ⟨y, hy⟩ := exists_realize_of_finite (γ := Unit) a Φ fun s hs =>
    let ⟨x, hx⟩ := hΦ s hs; ⟨fun _ => x, hx⟩
  exact ⟨y (), fun φ hφ => (eq_const_of_subsingleton y ()).symm ▸ hy φ hφ⟩

/-- For a structure `M` and a cardinal `κ ≥ max ℵ₀ L.card`, some elementary extension of `M`
realizes every complete one-type over every tuple `a : κ.out → M`, indexed by a type of cardinality
at most `#M ^ κ`. -/
private theorem exists_realize_kout (M : Type w) [L.Structure M]
    (κ : Cardinal.{w}) (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    let K₀ := κ.out
    ∃ (P : Type (max u v w)) (N₀ : Type (max u v w)) (_ : L.Structure N₀) (f₀ : M ↪ₑ[L] N₀)
      (x : P → N₀), #P ≤ Cardinal.lift.{max u v} (#M ^ κ) ∧
      ∀ (a : K₀ → M),
        letI : (constantsOn K₀).Structure M := constantsOn.structure a
        ∀ (p : (L[[K₀]].completeTheory M).CompleteType Unit),
          ∃ q : P, ∀ σ ∈ p,
            Formula.Realize (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))
              (Sum.elim (f₀ ∘ a) fun _ => x q) := by
  classical
  let K₀ : Type w := κ.out
  let P : Type (max u v w) := Σ a : K₀ → M,
    letI : (constantsOn K₀).Structure M := constantsOn.structure a
    (L[[K₀]].completeTheory M).CompleteType Unit
  obtain ⟨N₀, _, f₀, hf₀⟩ := exists_elementaryEmbedding_forall_realize (L := L) M
  have hreal (q : P) :
      letI : (constantsOn K₀).Structure M := constantsOn.structure q.1
      ∃ y : N₀, ∀ σ ∈ q.2,
        Formula.Realize (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))
          (Sum.elim (f₀ ∘ q.1) fun _ => y) := by
    let : (constantsOn K₀).Structure M := constantsOn.structure q.1
    let E : L[[K₀]][[Unit]].Sentence → L.Formula (K₀ ⊕ Unit) := fun σ =>
      BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
    obtain ⟨y, hy⟩ := hf₀
      (Formula.relabel (Sum.map q.1 id) '' (E '' (q.2 : Set L[[K₀]][[Unit]].Sentence)))
      fun _ hs =>
        let ⟨x, hx⟩ := Formula.exists_forall_realize_relabel_image (a := q.1) (a' := id)
          (j := q.1) rfl
          (fun _ ht => Theory.CompleteType.exists_forall_realize_constantsVarsEquiv q.1 q.2 ht) hs
        ⟨x (), fun ψ hψ => (eq_const_of_subsingleton x ()).symm ▸ hx ψ hψ⟩
    refine ⟨y, fun σ hσ => ?_⟩
    have hσ' := hy _ ⟨E σ, ⟨σ, hσ, rfl⟩, rfl⟩
    simpa only [E, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] using hσ'
  choose x hx using hreal
  have hUnit : Cardinal.lift.{w} #(Unit : Type 0) ≤ Cardinal.lift.{0} κ := by
    simp only [Cardinal.mk_punit, Cardinal.lift_one]
    exact Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_lift.2 hκ)
  have hP : #P ≤ Cardinal.lift.{max u v} (#M ^ κ) := by
    simpa only [Cardinal.lift_id'] using card_sigma_completeType_le (L := L) (M := M)
      (K₀ := K₀) (α := Unit) hκ hL (Cardinal.mk_out κ).le hUnit
  exact ⟨P, N₀, inferInstance, f₀, x, hP, fun a p => ⟨⟨a, p⟩, hx ⟨a, p⟩⟩⟩

/-- Pad a tuple `a : ι → M` with `#ι ≤ κ` to `κ.out → M` and complete a finitely satisfiable
one-variable partial type over it. -/
private theorem exists_completeType_pad {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} {ι : Type w} (a : ι → M) (hι : #ι ≤ κ)
    (Φ : Set (L.Formula (ι ⊕ Unit)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
      ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) :
    ∃ (j : ι ↪ κ.out) (a' : κ.out → M), (∀ i, a' (j i) = a i) ∧
      letI : (constantsOn κ.out).Structure M := constantsOn.structure a'
      ∃ p : (L[[κ.out]].completeTheory M).CompleteType Unit,
        ∀ φ ∈ Φ,
          Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm
            (Formula.relabel (Sum.map j id) φ) : L[[κ.out]].Formula Unit) ∈ p := by
  classical
  obtain ⟨x₀, -⟩ := hΦ ∅ (by simp)
  obtain ⟨j⟩ := (Cardinal.le_def ι κ.out).1 (hι.trans_eq (Cardinal.mk_out κ).symm)
  let a' : κ.out → M := Function.extend j a fun _ => x₀
  have ha' (i : ι) : a' (j i) = a i := j.injective.extend_apply a (fun _ => x₀) i
  let : (constantsOn κ.out).Structure M := constantsOn.structure a'
  obtain ⟨p, hp⟩ := exists_completeType_of_forall_finset (γ := Unit) a'
    (Formula.relabel (Sum.map j id) '' Φ) fun _ hs =>
      Formula.exists_forall_realize_relabel_image (funext ha')
        (fun t ht => let ⟨x, hx⟩ := hΦ t ht; ⟨fun _ => x, hx⟩) hs
  exact ⟨j, a', ha', p, fun φ hφ => hp _ ⟨φ, hφ, rfl⟩⟩

/-- **One-step realizing extension with cardinality bound.** For an infinite cardinal `κ` at least
the cardinality of the language, every structure `M` has an elementary extension of cardinality at
most `#M ^ κ` realizing every finitely satisfiable set of one-variable formulas over at most `κ`
parameters from `M`. -/
theorem exists_elementaryEmbedding_forall_realize_card_le (M : Type w) [L.Structure M]
    (κ : Cardinal.{w}) (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    ∃ (N : Type w) (_ : L.Structure N) (f : M ↪ₑ[L] N), #N ≤ #M ^ κ ∧
      ∀ {ι : Type w} (a : ι → M), #ι ≤ κ → ∀ Φ : Set (L.Formula (ι ⊕ Unit)),
        (∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
          ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) →
        ∃ y : N, ∀ φ ∈ Φ, φ.Realize (Sum.elim (f ∘ a) fun _ => y) := by
  classical
  rcases finite_or_infinite M with _ | _
  · exact ⟨M, inferInstance, ElementaryEmbedding.refl L M,
      Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ),
      fun a _ Φ hΦ => exists_realize_unit_of_finite a Φ hΦ⟩
  obtain ⟨P, N₀, _, f₀, x, hP, hreal⟩ := exists_realize_kout M κ hκ hL
  set θ : Cardinal.{w} := #M ^ κ
  have hMθ : #M ≤ θ := Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ)
  have hθ_inf : ℵ₀ ≤ θ := (Cardinal.aleph0_le_mk M).trans hMθ
  have hS : Cardinal.lift.{w} #(Set.range f₀ ∪ Set.range x : Set N₀) ≤
      Cardinal.lift.{max u v w} θ := by
    have h1 : #(Set.range f₀) ≤ Cardinal.lift.{max u v} θ := by
      rw [← Cardinal.lift_le.{w, max u v w}, Cardinal.lift_lift]
      exact (Cardinal.mk_range_le_lift (f := f₀)).trans (Cardinal.lift_le.2 hMθ)
    simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{w}.2
      ((Cardinal.mk_union_le _ _).trans <|
        Cardinal.add_le_of_le (Cardinal.aleph0_le_lift.2 hθ_inf) h1 (Cardinal.mk_range_le.trans hP))
  have hκθ : κ ≤ θ := (Cardinal.cantor' κ (Cardinal.one_lt_iff_nontrivial.2 inferInstance)).le
  obtain ⟨N, _, g, hNcard, hsub⟩ :=
    exists_elementaryEmbedding_card_le_of_subset L (Set.range f₀ ∪ Set.range x) θ hθ_inf hS
      (hL.trans (Cardinal.lift_le.2 hκθ))
  obtain ⟨ff, hff⟩ := Set.range_subset_range_iff_exists_comp.1 (Set.subset_union_left.trans hsub)
  let f : M ↪ₑ[L] N := ⟨ff, fun _ φ v => by
    rw [← g.map_formula, ← Function.comp_assoc, ← hff, f₀.map_formula]⟩
  refine ⟨N, inferInstance, f, hNcard, fun {ι} a hι Φ hΦ => ?_⟩
  obtain ⟨j, a', ha', p, hp⟩ := exists_completeType_pad a hι Φ hΦ
  obtain ⟨q, hq⟩ := hreal a' p
  obtain ⟨y, hy⟩ := hsub (Or.inr ⟨q, rfl⟩)
  refine ⟨y, fun φ hφ => ?_⟩
  have hN₀ := hq _ (hp φ hφ)
  simp only [_root_.Equiv.symm_apply_apply, _root_.Equiv.apply_symm_apply,
    Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at hN₀
  have hgf : ⇑g ∘ ⇑f = ⇑f₀ := hff.symm
  have harg : (⇑g ∘ Sum.elim (⇑f ∘ a) fun _ : Unit => y) =
      Sum.elim ((f₀ ∘ a') ∘ j) (fun _ : Unit => x q) := by
    have hj : (f₀ ∘ a') ∘ j = f₀ ∘ a := by
      rw [Function.comp_assoc]
      exact congrArg (f₀ ∘ ·) (funext ha')
    rw [Sum.comp_elim, ← Function.comp_assoc, hgf, hj]
    exact congrArg (Sum.elim _) (funext fun _ => hy)
  rw [← g.map_formula, harg]
  exact hN₀

end OneStep

/-! ### Transfinite chains of submodels -/

section TransfiniteChain

variable {L : Language.{u, v}}

/-- A subset of an ambient universe `U` equipped with an `L`-structure. -/
private structure SubModel (L : Language.{u, v}) (U : Type w) where
  carrier : Set U
  str : L.Structure carrier

attribute [local instance] SubModel.str

/-- `A` is an elementary substructure of `B`, both presented as subsets of the same ambient type
`U`. -/
private structure ElemLe {U : Type w} (A B : SubModel L U) : Prop where
  subset : A.carrier ⊆ B.carrier
  map_formula : ∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → A.carrier),
    φ.Realize (M := B.carrier) (Set.inclusion subset ∘ x) ↔ φ.Realize (M := A.carrier) x

private def ElemLe.toElementaryEmbedding {U : Type w} {A B : SubModel L U} (h : ElemLe A B) :
    A.carrier ↪ₑ[L] B.carrier where
  toFun := Set.inclusion h.subset
  map_formula' _ φ x := h.map_formula φ x

private theorem ElemLe.coe_toElementaryEmbedding {U : Type w} {A B : SubModel L U}
    (h : ElemLe A B) :
    (h.toElementaryEmbedding : A.carrier → B.carrier) = Set.inclusion h.subset :=
  rfl

private theorem ElemLe.refl {U : Type w} (A : SubModel L U) : ElemLe A A :=
  ⟨Set.Subset.rfl, fun _ _ => Iff.rfl⟩

private theorem ElemLe.trans {U : Type w} {A B C : SubModel L U} (h₁ : ElemLe A B)
    (h₂ : ElemLe B C) : ElemLe A C :=
  ⟨h₁.subset.trans h₂.subset,
    fun φ x => (h₂.map_formula φ (Set.inclusion h₁.subset ∘ x)).trans (h₁.map_formula φ x)⟩

/-- The union of a nonempty family of submodels in an ambient type `U`, equipped with the
structure induced from stages containing the arguments. -/
private noncomputable def unionSubModel {U : Type w} {ι : Type*} [Nonempty ι]
    (S : ι → SubModel L U) : SubModel L U where
  carrier := ⋃ i : ι, (S i).carrier
  str :=
    { funMap := fun {n} f x =>
        open Classical in
        if h : ∃ i : ι, ∀ k : Fin n, (x k : U) ∈ (S i).carrier then
          ⟨((S h.choose).str.funMap f (fun k => ⟨(x k : U), h.choose_spec k⟩) : U),
            Set.mem_iUnion.2 ⟨h.choose, ((S h.choose).str.funMap f _).property⟩⟩
        else
          x ⟨0, Nat.pos_of_ne_zero fun hn =>
            h ⟨Classical.arbitrary ι, fun k => (hn ▸ k).elim0⟩⟩
      RelMap := fun {n} r x =>
        ∃ (i : ι) (hx : ∀ k : Fin n, (x k : U) ∈ (S i).carrier),
          (S i).str.RelMap r (fun k => ⟨(x k : U), hx k⟩) }

/-- When all arguments lie in a common stage of `S`, `unionSubModel` evaluates `funMap` in the
chosen witness stage. -/
private theorem unionSubModel_funMap_val {U : Type w} {ι : Type*} [Nonempty ι]
    (S : ι → SubModel L U) {n : ℕ} (f : L.Functions n)
    (x : Fin n → (unionSubModel S).carrier)
    (hex : ∃ j : ι, ∀ k : Fin n, (x k : U) ∈ (S j).carrier) :
    ((unionSubModel S).str.funMap f x : U) =
      ((S hex.choose).str.funMap f (fun k => ⟨(x k : U), hex.choose_spec k⟩) : U) := by
  classical
  exact congrArg Subtype.val (dite_eq_left hex)

private theorem elemLe_unionSubModel_fun {U : Type w} {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {S : ι → SubModel L U} (hmono : ∀ i j, i ≤ j → ElemLe (S i) (S j)) (i : ι)
    {n : ℕ} (f : L.Functions n) (x : Fin n → (S i).carrier) :
    ((S i).str.funMap f x : U) =
      ((unionSubModel S).str.funMap f (Set.inclusion (Set.subset_iUnion _ i) ∘ x) : U) := by
  have hex : ∃ j : ι, ∀ k : Fin n, (x k : U) ∈ (S j).carrier := ⟨i, fun k => (x k).property⟩
  rw [unionSubModel_funMap_val S f _ hex]
  set j := hex.choose
  set m := max i j
  have h1 := congrArg Subtype.val ((hmono i m (le_max_left i j)).toElementaryEmbedding.map_fun f x)
  have h2 := congrArg Subtype.val ((hmono j m (le_max_right i j)).toElementaryEmbedding.map_fun f
    fun k => ⟨(x k : U), hex.choose_spec k⟩)
  exact h1.trans h2.symm

private theorem elemLe_unionSubModel_rel {U : Type w} {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {S : ι → SubModel L U} (hmono : ∀ i j, i ≤ j → ElemLe (S i) (S j)) (i : ι)
    {n : ℕ} (r : L.Relations n) (x : Fin n → (S i).carrier) :
    (unionSubModel S).str.RelMap r (Set.inclusion (Set.subset_iUnion _ i) ∘ x) ↔
      (S i).str.RelMap r x := by
  constructor
  · rintro ⟨j, hj, hr⟩
    set m := max i j
    have h1 := (hmono j m (le_max_right i j)).toElementaryEmbedding.map_rel r
      (fun k => ⟨(x k : U), hj k⟩)
    have h2 := (hmono i m (le_max_left i j)).toElementaryEmbedding.map_rel r x
    exact h2.1 (h1.2 hr)
  · intro hr
    exact ⟨i, fun k => (x k).property, hr⟩

/-- Every stage of a linearly ordered elementary chain of submodels is an elementary substructure
of their union. -/
private theorem elemLe_unionSubModel {U : Type w} {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {S : ι → SubModel L U} (hmono : ∀ i j, i ≤ j → ElemLe (S i) (S j)) (i : ι) :
    ElemLe (S i) (unionSubModel S) := by
  let g (j : ι) : (S j).carrier ↪[L] (unionSubModel S).carrier :=
    { toFun := Set.inclusion (Set.subset_iUnion (fun k => (S k).carrier) j)
      inj' := Set.inclusion_injective _
      map_fun' := fun f x => Subtype.ext (elemLe_unionSubModel_fun hmono j f x)
      map_rel' := fun r x => elemLe_unionSubModel_rel hmono j r x }
  have hElem : AElementary (Fragment.firstOrder L) (g i) :=
    aElementary_of_cocone (f := fun j k hjk => (hmono j k hjk).toElementaryEmbedding.toEmbedding) g
      (fun _ _ _ _ => Subtype.ext rfl)
      (fun x => let ⟨j, hj⟩ := Set.mem_iUnion.1 x.property; ⟨j, ⟨x.val, hj⟩, Subtype.ext rfl⟩)
      (fun j k hjk => (hmono j k hjk).toElementaryEmbedding.aElementary_firstOrder) i
  exact ⟨Set.subset_iUnion (fun k => (S k).carrier) i,
    fun φ x => aElementary_firstOrder_iff.1 hElem φ x⟩

/-- If an elementary embedding `g : A.carrier ↪ₑ[L] B.carrier` acts as the subset inclusion, then
`ElemLe A B`. -/
private theorem elemLe_of_inclusion {U : Type w} {A B : SubModel L U} (hsub : A.carrier ⊆ B.carrier)
    (g : A.carrier ↪ₑ[L] B.carrier) (hcomp : ∀ a : A.carrier, g a = Set.inclusion hsub a) :
    ElemLe A B :=
  ⟨hsub, fun φ x => by
    have h := g.map_formula φ x
    rwa [show (⇑g ∘ x) = Set.inclusion hsub ∘ x from funext fun k => hcomp (x k)] at h⟩

/-- Transport an elementary extension `f : A.carrier ↪ₑ[L] B` into `I × Θ` by fixing `A` and
placing all new elements in the slice `{β} × Θ`. -/
private theorem exists_transportSubModel {I Θ : Type w} [Preorder I] (β : I)
    (A : SubModel L (I × Θ)) (hbound : A.carrier ⊆ {p | p.1 < β})
    {B : Type w} [L.Structure B] (f : A.carrier ↪ₑ[L] B) (hB : #B ≤ #Θ) :
    ∃ (B' : SubModel L (I × Θ)) (e : B ≃[L] B'.carrier),
      B'.carrier ⊆ {p | p.1 ≤ β} ∧ ElemLe A B' ∧
        ∀ a : A.carrier, (e (f a) : I × Θ) = (a : I × Θ) := by
  classical
  obtain ⟨j⟩ := (Cardinal.le_def B Θ).1 hB
  let emb : B → I × Θ := Function.extend f Subtype.val fun b => (β, j b)
  have hemb_f (a : A.carrier) : emb (f a) = (a : I × Θ) :=
    f.injective.extend_apply Subtype.val (fun b => (β, j b)) a
  have hdisj : Disjoint (Set.range (Subtype.val : A.carrier → I × Θ))
      (Set.range fun b : B => (β, j b)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact (hbound a.property).ne (congrArg Prod.fst hb).symm
  have hemb_inj : Function.Injective emb :=
    f.injective.extend_of_disjoint Subtype.val_injective
      (fun _ _ h => j.injective (congrArg Prod.snd h)) hdisj
  let eEquiv : B ≃ Set.range emb := _root_.Equiv.ofInjective emb hemb_inj
  let str : L.Structure (Set.range emb) := eEquiv.inducedStructure (L := L)
  let B' : SubModel L (I × Θ) := ⟨Set.range emb, str⟩
  let e : B ≃[L] B'.carrier := eEquiv.inducedStructureEquiv (L := L)
  have hsub : A.carrier ⊆ B'.carrier := fun u hu => ⟨f ⟨u, hu⟩, hemb_f ⟨u, hu⟩⟩
  have hB'_bound : B'.carrier ⊆ {p | p.1 ≤ β} :=
    (Set.range_extend_subset f Subtype.val fun b => (β, j b)).trans <|
      Set.union_subset
        (Set.range_subset_iff.2 fun a => (hbound a.property).le)
        (Set.image_subset_iff.2 fun _ _ => le_rfl)
  have he_val (b : B) : (e b : I × Θ) = emb b := by
    have h1 : e b = eEquiv b :=
      congrFun (_root_.Equiv.toFun_inducedStructureEquiv (L := L) eEquiv) b
    rw [h1]
    exact congrArg Subtype.val (_root_.Equiv.ofInjective_apply emb hemb_inj b)
  have hfix (a : A.carrier) : (e (f a) : I × Θ) = (a : I × Θ) :=
    (he_val (f a)).trans (hemb_f a)
  exact ⟨B', e, hB'_bound,
    elemLe_of_inclusion hsub (e.toElementaryEmbedding.comp f) (fun a => Subtype.ext <| by
      rw [ElementaryEmbedding.comp_apply, Equiv.coe_toElementaryEmbedding]
      exact hfix a),
    hfix⟩

end TransfiniteChain

/-! ### Existence of saturated elementary extensions -/

section Main

variable {L : Language.{u, v}}

attribute [local instance] SubModel.str

/-- Helper constructing the base submodel of the chain inside `{i₀} × Θ`. -/
private theorem exists_baseSubModel {M I Θ : Type w} [L.Structure M] [Preorder I] (i₀ : I)
    (hM : #M ≤ #Θ) :
    ∃ (A : SubModel L (I × Θ)) (_ : M ≃[L] A.carrier),
      A.carrier ⊆ {p | p.1 ≤ i₀} := by
  obtain ⟨j⟩ := (Cardinal.le_def M Θ).1 hM
  let emb : M → I × Θ := fun m => (i₀, j m)
  have hemb_inj : Function.Injective emb := fun _ _ h => j.injective (congrArg Prod.snd h)
  let eEquiv : M ≃ Set.range emb := _root_.Equiv.ofInjective emb hemb_inj
  let := eEquiv.inducedStructure (L := L)
  exact ⟨⟨Set.range emb, inferInstance⟩, eEquiv.inducedStructureEquiv (L := L),
    by rintro _ ⟨_, rfl⟩; simp [emb]⟩

/-- Existence of a transported successor submodel realizing all finitely satisfiable one-variable
partial types over at most `κ` parameters from `A`. -/
private theorem exists_stepSubModel {I Θ : Type w} [Preorder I] {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    {θ : Cardinal.{w}} (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (β : I) (A : SubModel L (I × Θ))
    (hbound : A.carrier ⊆ {p | p.1 < β}) (hA : #A.carrier ≤ θ) :
    ∃ (B : SubModel L (I × Θ)),
      B.carrier ⊆ {p | p.1 ≤ β} ∧
        ∃ hElem : ElemLe A B,
          ∀ {ι : Type w} (a : ι → A.carrier), #ι ≤ κ → ∀ Φ : Set (L.Formula (ι ⊕ Unit)),
            (∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
              ∃ x : A.carrier, ∀ φ ∈ s, φ.Realize (M := A.carrier) (Sum.elim a fun _ => x)) →
            ∃ y : B.carrier, ∀ φ ∈ Φ, φ.Realize (M := B.carrier)
              (Sum.elim (Set.inclusion hElem.subset ∘ a) fun _ => y) := by
  obtain ⟨B₀, _, f, hB₀, hreal⟩ := exists_elementaryEmbedding_forall_realize_card_le
    (L := L) A.carrier κ hκ hL
  have hcard : #B₀ ≤ #Θ := by
    rw [hΘ, ← hθκ]
    exact hB₀.trans (Cardinal.power_le_power_right hA)
  obtain ⟨B, e, hB_bound, hElem, hfix⟩ := exists_transportSubModel β A hbound f hcard
  refine ⟨B, hB_bound, hElem, fun a hι Φ hΦ => ?_⟩
  obtain ⟨y, hy⟩ := hreal a hι Φ hΦ
  refine ⟨e y, fun φ hφ => ?_⟩
  have hφ' := (e.toElementaryEmbedding.map_formula φ (Sum.elim (f ∘ a) fun _ => y)).2 (hy φ hφ)
  have hef : ⇑e.toElementaryEmbedding ∘ ⇑f = Set.inclusion hElem.subset := funext fun u =>
    Subtype.ext ((congrArg Subtype.val
      (congrFun (Equiv.coe_toElementaryEmbedding e) (f u))).trans (hfix u))
  have harg : (⇑e.toElementaryEmbedding ∘ Sum.elim (⇑f ∘ a) fun _ : Unit => y) =
      Sum.elim (Set.inclusion hElem.subset ∘ a) fun _ : Unit => e y := by
    rw [Sum.comp_elim, ← Function.comp_assoc, hef]
    exact congrArg (Sum.elim _) (funext fun _ => congrFun (Equiv.coe_toElementaryEmbedding e) y)
  rwa [harg] at hφ'

/-- Chosen successor step of the transfinite chain. -/
private noncomputable def stepSubModel {I Θ : Type w} [Preorder I] {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    {θ : Cardinal.{w}} (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (hIΘ : #(I × Θ) ≤ θ)
    (β : I) (A : SubModel L (I × Θ)) : SubModel L (I × Θ) :=
  open Classical in
  if h : A.carrier ⊆ {p | p.1 < β} then
    (exists_stepSubModel hκ hL hΘ hθκ β A h ((Cardinal.mk_set_le _).trans hIΘ)).choose
  else
    A

private theorem stepSubModel_spec {I Θ : Type w} [Preorder I] {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    {θ : Cardinal.{w}} (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (hIΘ : #(I × Θ) ≤ θ)
    (β : I) (A : SubModel L (I × Θ)) (hbound : A.carrier ⊆ {p | p.1 < β}) :
    let B := stepSubModel hκ hL hΘ hθκ hIΘ β A
    B.carrier ⊆ {p | p.1 ≤ β} ∧
      ∃ hElem : ElemLe A B,
        ∀ {ι : Type w} (a : ι → A.carrier), #ι ≤ κ → ∀ Φ : Set (L.Formula (ι ⊕ Unit)),
          (∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
            ∃ x : A.carrier, ∀ φ ∈ s, φ.Realize (M := A.carrier) (Sum.elim a fun _ => x)) →
          ∃ y : B.carrier, ∀ φ ∈ Φ,
            φ.Realize (M := B.carrier) (Sum.elim (Set.inclusion hElem.subset ∘ a) fun _ => y) := by
  classical
  dsimp only [stepSubModel]
  rw [dite_eq_left hbound]
  exact (exists_stepSubModel hκ hL hΘ hθκ β A hbound
    ((Cardinal.mk_set_le _).trans hIΘ)).choose_spec

/-- The transfinite chain of submodels defined by `SuccOrder.limitRecOn`. -/
private noncomputable def chainStage {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    [SuccOrder I] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    {θ : Cardinal.{w}} (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (hIΘ : #(I × Θ) ≤ θ)
    (base : SubModel L (I × Θ)) (β : I) : SubModel L (I × Θ) :=
  SuccOrder.limitRecOn β
    (fun _ _ => base)
    (fun α _ rec => stepSubModel hκ hL hΘ hθκ hIΘ (Order.succ α) rec)
    (fun γ hγ rec =>
      have : Nonempty (Set.Iio γ) :=
        let ⟨δ, hδ⟩ := not_isMin_iff.1 hγ.not_isMin; ⟨⟨δ, hδ⟩⟩
      unionSubModel fun δ : Set.Iio γ => rec δ.val δ.property)

/-- Invariant of the transfinite chain: stage `β` sits in `Iic β × Θ` and elementarily contains
every earlier stage. -/
private theorem chainStage_inv {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    [SuccOrder I] [OrderBot I] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    {θ : Cardinal.{w}} (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (hIΘ : #(I × Θ) ≤ θ)
    (base : SubModel L (I × Θ)) (hbase_bound : base.carrier ⊆ {p | p.1 ≤ ⊥}) (β : I) :
    let stage := chainStage hκ hL hΘ hθκ hIΘ base
    (stage β).carrier ⊆ {p | p.1 ≤ β} ∧ ∀ γ ≤ β, ElemLe (stage γ) (stage β) := by
  set stage := chainStage hκ hL hΘ hθκ hIΘ base
  induction β using SuccOrder.limitRecOn with
  | isMin β hβ =>
    have heq : stage β = base := SuccOrder.limitRecOn_isMin _ _ _ hβ
    have hbot : β = ⊥ := hβ.eq_bot
    refine ⟨heq ▸ hbot ▸ hbase_bound, fun γ hγ => ?_⟩
    have : γ = β := le_antisymm hγ (hbot ▸ bot_le)
    subst this; exact ElemLe.refl _
  | succ α hα ih =>
    have hα_lt : α < Order.succ α := Order.lt_succ_of_not_isMax hα
    have heq : stage (Order.succ α) =
        stepSubModel hκ hL hΘ hθκ hIΘ (Order.succ α) (stage α) :=
      SuccOrder.limitRecOn_succ_of_not_isMax _ _ _ hα
    obtain ⟨hB_bound, hαB, -⟩ :=
      stepSubModel_spec hκ hL hΘ hθκ hIΘ (Order.succ α) (stage α)
        (fun p hp => (ih.1 hp).trans_lt hα_lt)
    refine ⟨heq ▸ hB_bound, fun γ hγ => ?_⟩
    rcases hγ.eq_or_lt with rfl | hlt
    · exact ElemLe.refl _
    · exact heq ▸ (ih.2 γ (Order.le_of_lt_succ hlt)).trans hαB
  | isSuccLimit β hβ ih =>
    have : Nonempty (Set.Iio β) :=
      let ⟨δ, hδ⟩ := not_isMin_iff.1 hβ.not_isMin; ⟨⟨δ, hδ⟩⟩
    have heq : stage β = unionSubModel fun δ : Set.Iio β => stage δ.val :=
      SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hβ
    have hmono : ∀ a b : Set.Iio β, a ≤ b → ElemLe (stage a.val) (stage b.val) :=
      fun a b hab => (ih b.val b.property).2 a.val hab
    refine ⟨heq ▸ fun p hp => ?_, fun γ hγ => ?_⟩
    · obtain ⟨δ, hδ⟩ := Set.mem_iUnion.1 hp
      exact ((ih δ.val δ.property).1 hδ).trans δ.property.le
    · rcases hγ.eq_or_lt with rfl | hlt
      · exact ElemLe.refl _
      · exact heq ▸ elemLe_unionSubModel hmono ⟨γ, hlt⟩

/-- The union of the transfinite chain of length `κ⁺` is `κ⁺`-saturated. -/
private theorem isSaturated_union_chainStage {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    [SuccOrder I] [Nonempty I] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    {θ : Cardinal.{w}} (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (hIΘ : #(I × Θ) ≤ θ)
    (hcofI : Order.cof I = Order.succ κ) (base : SubModel L (I × Θ))
    (hinv : ∀ β : I,
      let stage := chainStage hκ hL hΘ hθκ hIΘ base
      (stage β).carrier ⊆ {p | p.1 ≤ β} ∧ ∀ γ ≤ β, ElemLe (stage γ) (stage β)) :
    L.IsSaturated (Order.succ κ) (unionSubModel (chainStage hκ hL hΘ hθκ hIΘ base)).carrier := by
  set stage := chainStage hκ hL hΘ hθκ hIΘ base
  set N_sub := unionSubModel stage
  have hmono_all : ∀ i j : I, i ≤ j → ElemLe (stage i) (stage j) :=
    fun i j hij => (hinv j).2 i hij
  have hemb_stage (i : I) : ElemLe (stage i) N_sub := elemLe_unionSubModel hmono_all i
  refine IsSaturated.of_forall_exists_realize fun {ι} a hι Φ hΦ => ?_
  choose idx hidx using fun i : ι => Set.mem_iUnion.1 (a i).property
  have hbdd : ∃ α : I, ∀ i : ι, idx i < α := by
    by_contra! hall
    have hle : Order.cof I ≤ #ι :=
      (Order.cof_le (s := Set.range idx)
        fun b => let ⟨i, hi⟩ := hall b; ⟨idx i, ⟨i, rfl⟩, hi⟩).trans Cardinal.mk_range_le
    rw [hcofI] at hle; exact not_le_of_gt hι hle
  obtain ⟨α, hα⟩ := hbdd
  let b : ι → (stage α).carrier := fun i =>
    ⟨(a i : I × Θ), (hmono_all (idx i) α (hα i).le).subset (hidx i)⟩
  have hb_eq : (hemb_stage α).toElementaryEmbedding ∘ b = a := by
    rw [(hemb_stage α).coe_toElementaryEmbedding]
    funext _; exact Subtype.ext rfl
  have hα_not_max : ¬ IsMax α := fun hmax => by
    have hle1 : Order.cof I ≤ 1 := Order.cof_le_one_iff.2 ⟨α, hmax.isTop⟩
    rw [hcofI] at hle1
    exact not_le_of_gt (Cardinal.one_lt_aleph0.trans_le (hκ.trans (Order.le_succ κ))) hle1
  have hα_lt : α < Order.succ α := Order.lt_succ_of_not_isMax hα_not_max
  have hstage_succ : stage (Order.succ α) =
      stepSubModel hκ hL hΘ hθκ hIΘ (Order.succ α) (stage α) :=
    SuccOrder.limitRecOn_succ_of_not_isMax _ _ _ hα_not_max
  obtain ⟨-, hElem_αβ, hstep_real⟩ :=
    stepSubModel_spec hκ hL hΘ hθκ hIΘ (Order.succ α) (stage α)
      (fun p hp => ((hinv α).1 hp).trans_lt hα_lt)
  obtain ⟨y, hy⟩ := hstep_real b (Order.lt_succ_iff.1 hι) Φ fun s hs => by
    obtain ⟨x₀, hx₀⟩ := Formula.exists_forall_realize_of_forall_realize_imp
      (fun φ => ((hemb_stage α).toElementaryEmbedding.map_formula φ b).1) s (by
        obtain ⟨x, hx⟩ := hΦ s hs
        exact ⟨fun _ => x, fun φ hφ => by simpa only [hb_eq] using hx φ hφ⟩)
    exact ⟨x₀ (), hx₀⟩
  have hemb_step : ElemLe (stepSubModel hκ hL hΘ hθκ hIΘ (Order.succ α) (stage α)) N_sub :=
    hstage_succ ▸ hemb_stage (Order.succ α)
  refine ⟨hemb_step.toElementaryEmbedding y, fun φ hφ => ?_⟩
  have hreal' := (hemb_step.toElementaryEmbedding.map_formula φ
    (Sum.elim (Set.inclusion hElem_αβ.subset ∘ b) fun _ => y)).2 (hy φ hφ)
  have hstep_eq : ⇑hemb_step.toElementaryEmbedding ∘ Set.inclusion hElem_αβ.subset ∘ b = a := by
    rw [hemb_step.coe_toElementaryEmbedding]
    funext _; exact Subtype.ext rfl
  have harg : (⇑hemb_step.toElementaryEmbedding ∘
      Sum.elim (Set.inclusion hElem_αβ.subset ∘ b) fun _ : Unit => y) =
      Sum.elim a fun _ : Unit => hemb_step.toElementaryEmbedding y := by
    rw [Sum.comp_elim, hstep_eq]
    rfl
  rwa [harg] at hreal'

/-- **Existence of `κ⁺`-saturated elementary extensions with cardinality bound**
(Marker, *Model Theory: An Introduction*, Theorem 4.3.12). For an infinite cardinal `κ` at least
the cardinality of the language, every structure `M` has a `κ⁺`-saturated elementary extension of
cardinality at most `#M ^ κ`. -/
theorem exists_elementaryEmbedding_isSaturated_succ_card_le (M : Type w) [L.Structure M]
    (κ : Cardinal.{w}) (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    ∃ (N : Type w) (_ : L.Structure N),
      L.IsSaturated (Order.succ κ) N ∧ Nonempty (M ↪ₑ[L] N) ∧ #N ≤ #M ^ κ := by
  rcases finite_or_infinite M with _ | _
  · exact ⟨M, inferInstance, IsSaturated.of_forall_exists_realize fun a _ Φ hΦ =>
      exists_realize_unit_of_finite a Φ hΦ,
      ⟨ElementaryEmbedding.refl L M⟩,
      Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ)⟩
  let θ : Cardinal.{w} := #M ^ κ
  have hMθ : #M ≤ θ := Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ)
  have hθ_inf : ℵ₀ ≤ θ := (Cardinal.aleph0_le_mk M).trans hMθ
  have hθκ : θ ^ κ = θ := by rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
  have hsuccθ : Order.succ κ ≤ θ :=
    Order.succ_le_of_lt (Cardinal.cantor' κ (Cardinal.one_lt_iff_nontrivial.2 inferInstance))
  let I : Type w := (Order.succ κ).ord.ToType
  let Θ : Type w := θ.out
  have hΘ : #Θ = θ := Cardinal.mk_out θ
  have hIcard : #I = Order.succ κ := Cardinal.mk_ord_toType (Order.succ κ)
  have : IsRegularCardinalOrder I := (Cardinal.isRegular_succ hκ).isRegularCardinalOrder_toType
  have hcofI : Order.cof I = Order.succ κ := Order.cof_eq_cardinalMk.trans hIcard
  have : Nonempty I := Cardinal.nonempty_ord_toType (Cardinal.isRegular_succ hκ).ne_zero
  let := SuccOrder.ofLinearWellFoundedLT I
  let := WellFoundedLT.toOrderBot I
  have hIΘ : #(I × Θ) ≤ θ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hIcard, hΘ]
    exact Cardinal.mul_le_of_le hθ_inf hsuccθ le_rfl
  obtain ⟨base, eBase, hbase_bound⟩ :=
    exists_baseSubModel (L := L) (Θ := Θ) (⊥ : I) (hMθ.trans_eq hΘ.symm)
  let stage := chainStage hκ hL hΘ hθκ hIΘ base
  have hinv (β : I) := chainStage_inv hκ hL hΘ hθκ hIΘ base hbase_bound β
  let N_sub : SubModel L (I × Θ) := unionSubModel stage
  have hstage_bot : stage ⊥ = base := SuccOrder.limitRecOn_isMin _ _ _ isMin_bot
  have hemb_base : ElemLe base N_sub :=
    hstage_bot ▸ elemLe_unionSubModel (fun i j hij => (hinv j).2 i hij) ⊥
  exact ⟨N_sub.carrier, inferInstance,
    isSaturated_union_chainStage hκ hL hΘ hθκ hIΘ hcofI base hinv,
    ⟨hemb_base.toElementaryEmbedding.comp eBase.toElementaryEmbedding⟩,
    (Cardinal.mk_set_le _).trans hIΘ⟩

/-- **Existence of `κ⁺`-saturated elementary extensions of size at most `2 ^ κ`**
(Tent–Ziegler, *A Course in Model Theory*, Lemma 6.1.2). For an infinite cardinal `κ` at least
the cardinality of the language, every structure of cardinality at most `2 ^ κ` has a
`κ⁺`-saturated elementary extension of cardinality at most `2 ^ κ`. -/
theorem exists_elementaryEmbedding_isSaturated_succ_card_le_two_power (M : Type w)
    [L.Structure M] (κ : Cardinal.{w}) (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) (hM : #M ≤ 2 ^ κ) :
    ∃ (N : Type w) (_ : L.Structure N),
      L.IsSaturated (Order.succ κ) N ∧ Nonempty (M ↪ₑ[L] N) ∧ #N ≤ 2 ^ κ := by
  obtain ⟨N, _, hsat, hemb, hcard⟩ :=
    exists_elementaryEmbedding_isSaturated_succ_card_le M κ hκ hL
  refine ⟨N, inferInstance, hsat, hemb, hcard.trans ?_⟩
  exact (Cardinal.power_le_power_right hM).trans_eq (by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ])

/-- **Existence of `κ`-saturated elementary extensions** (Tent–Ziegler, *A Course in Model
Theory*, Corollary 2.2.9). Every structure has a `κ`-saturated elementary extension, for every
cardinal `κ`. -/
theorem exists_elementaryEmbedding_isSaturated (M : Type w) [L.Structure M]
    (κ : Cardinal.{w'}) :
    ∃ (N : Type (max u v w w')) (_ : L.Structure N),
      L.IsSaturated κ N ∧ Nonempty (M ↪ₑ[L] N) := by
  let M' : Type (max u v w w') := ULift.{max u v w'} M
  let eM : M ≃ M' := Equiv.ulift.symm
  let := eM.inducedStructure (L := L)
  let μ : Cardinal.{max u v w w'} :=
    max (max (Cardinal.lift.{max u v w} κ) (Cardinal.lift.{max w w'} L.card)) ℵ₀
  have hμ : ℵ₀ ≤ μ := le_max_right _ _
  have hLμ :
      Cardinal.lift.{max u v w w', max u v} L.card ≤ Cardinal.lift.{max u v, max u v w w'} μ := by
    have h := Cardinal.lift_le.{max u v, max u v w w'}.2
      ((le_max_right (Cardinal.lift.{max u v w, w'} κ)
        (Cardinal.lift.{max w w', max u v} L.card)).trans (le_max_left _ ℵ₀))
    simpa only [Cardinal.lift_lift] using h
  obtain ⟨N, _, hsat, ⟨emb⟩, -⟩ := exists_elementaryEmbedding_isSaturated_succ_card_le M' μ hμ hLμ
  have hκμ :
      Cardinal.lift.{max u v w w', w'} κ ≤ Cardinal.lift.{w', max u v w w'} (Order.succ μ) := by
    have h := Cardinal.lift_le.{w', max u v w w'}.2
      ((le_max_left (Cardinal.lift.{max u v w, w'} κ)
        (Cardinal.lift.{max w w', max u v} L.card)).trans
        ((le_max_left _ ℵ₀).trans (Order.le_succ μ)))
    simpa only [Cardinal.lift_lift] using h
  exact ⟨N, inferInstance, hsat.mono_lift hκμ,
    ⟨emb.comp (eM.inducedStructureEquiv (L := L)).toElementaryEmbedding⟩⟩

/-- **Existence of `ℵ₀`-saturated elementary extensions.** Every structure has an
`ℵ₀`-saturated elementary extension. -/
theorem exists_elementaryEmbedding_isSaturated_aleph0 (M : Type w) [L.Structure M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N),
      L.IsSaturated (ℵ₀ : Cardinal.{w'}) N ∧ Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨N, _, hsat, hemb⟩ := exists_elementaryEmbedding_isSaturated (L := L) M (ℵ₀ : Cardinal.{0})
  exact ⟨N, inferInstance, hsat.mono_lift (by simp), hemb⟩

end Main

end FirstOrder.Language
