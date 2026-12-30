/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.Basic
public import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Cofinality.Enum
import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.ModelTheory.ModelExistence.DirectLimit
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Saturation.FiniteTypes
import TauCeti.ModelTheory.Semantics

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
realizing one complete type over each `κ`-tuple of parameters and applying downward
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
  -- The formulas of `Φ`, with the parameters named by constants.
  let Ψ : Set (L[[M]].Formula Unit) := BoundedFormula.constantsVarsEquiv.symm '' Φ
  obtain ⟨K, z, hz⟩ := T.exists_modelType_forall_realize_of_finset Ψ fun s hs => by
    obtain ⟨x, hx⟩ := hΦ (s.image BoundedFormula.constantsVarsEquiv) fun φ' hφ' => by
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ'
      obtain ⟨φ, hφ, rfl⟩ := hs hψ
      simpa using hφ
    refine ⟨Theory.ModelType.of T M, fun _ => x, fun ψ hψ => ?_⟩
    -- The carrier of `Theory.ModelType.of T M` is `M`, where each constant names itself.
    have : Formula.Realize (M := M) ψ fun _ => x :=
      BoundedFormula.realize_constantsVarsEquiv.1 (hx _ (Finset.mem_image_of_mem _ hψ))
    exact this
  obtain ⟨y, hy⟩ := hN (T.typeOf z)
  refine ⟨y, fun φ hφ => ?_⟩
  have hzφ := hz _ ⟨φ, hφ, rfl⟩
  have hyφ : Formula.Realize (BoundedFormula.constantsVarsEquiv.symm φ : L[[M]].Formula Unit)
      fun _ => y := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := T), hy,
      Theory.CompleteType.formula_mem_typeOf]
    exact hzφ
  have := BoundedFormula.realize_constantsVarsEquiv.2 hyφ
  rw [BoundedFormula.constantsVarsEquiv.apply_symm_apply φ] at this
  -- `f` sends `m` to the interpretation of the constant `m` in `N`.
  exact this

/-! ### Finite structures -/

/-- Over a finite structure, every finitely satisfiable set of one-variable formulas is realized
in the structure itself. -/
private theorem exists_realize_of_finite {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Finite M] {ι : Type*} (a : ι → M) (Φ : Set (L.Formula (ι ⊕ Unit)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
      ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) :
    ∃ y : M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a fun _ => y) := by
  classical
  by_contra! h
  choose φ hφ hfail using h
  have : Fintype M := Fintype.ofFinite M
  obtain ⟨x, hx⟩ := hΦ (Finset.univ.image φ) fun ψ hψ => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hψ
    exact hφ m
  exact hfail x (hx (φ x) (Finset.mem_image_of_mem _ (Finset.mem_univ x)))

/-! ### Cardinality-bounded one-step realizing extension -/

section OneStep

variable {L : Language.{u, v}}

/-- The number of complete one-types over `κ` parameters from a nonempty structure is at most
`2 ^ κ` whenever `κ` is an infinite cardinal at least the cardinality of the language. -/
private theorem card_completeType_withConstants_le {M : Type w} [L.Structure M]
    {K₀ : Type w} {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) (hK₀ : #K₀ = κ) (a : K₀ → M) :
    letI : (constantsOn K₀).Structure M := constantsOn.structure a
    #((L[[K₀]].completeTheory M).CompleteType Unit) ≤ Cardinal.lift.{max u v} (2 ^ κ) := by
  let : (constantsOn K₀).Structure M := constantsOn.structure a
  have hcard : L[[K₀]][[Unit]].card ≤ Cardinal.lift.{max u v} κ := by
    have hinf : ℵ₀ ≤ Cardinal.lift.{max u v} κ := Cardinal.aleph0_le_lift.2 hκ
    have hK₀' : Cardinal.lift.{max u v} #K₀ ≤ Cardinal.lift.{max u v} κ := by rw [hK₀]
    have hU' : (1 : Cardinal.{max u v w}) ≤ Cardinal.lift.{max u v} κ :=
      Cardinal.one_le_aleph0.trans hinf
    have hUnit : (#(Unit : Type 0) : Cardinal.{0}) = 1 := Cardinal.mk_punit
    have hL' : Cardinal.lift.{w, max u v} L.card ≤ Cardinal.lift.{max u v, w} κ := hL
    have heq : L[[K₀]][[Unit]].card =
        Cardinal.lift.{w, max u v} L.card + Cardinal.lift.{max u v, w} #K₀ + 1 := by
      simp only [card_withConstants, Cardinal.lift_add, Cardinal.lift_lift, hUnit,
        Cardinal.lift_one]
    rw [heq]
    calc
      Cardinal.lift.{w, max u v} L.card + Cardinal.lift.{max u v, w} #K₀ + 1
        ≤ Cardinal.lift.{max u v} κ + Cardinal.lift.{max u v} κ + Cardinal.lift.{max u v} κ :=
          add_le_add (add_le_add hL' hK₀') hU'
      _ = Cardinal.lift.{max u v} κ := by
          rw [Cardinal.add_eq_self hinf, Cardinal.add_eq_self hinf]
  have hSent : #L[[K₀]][[Unit]].Sentence ≤ Cardinal.lift.{max u v} κ := by
    refine (Cardinal.mk_le_of_injective
      (f := fun σ : L[[K₀]][[Unit]].Sentence =>
        (⟨0, σ⟩ : Σ n, L[[K₀]][[Unit]].BoundedFormula Empty n))
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2).trans ?_
    refine BoundedFormula.card_le.trans ?_
    have hcard' : Cardinal.lift.{0, max u v w} L[[K₀]][[Unit]].card ≤
        Cardinal.lift.{max u v, w} κ := by simpa only [Cardinal.lift_id'] using hcard
    simp only [Cardinal.mk_empty, Cardinal.lift_zero, zero_add]
    exact max_le (Cardinal.aleph0_le_lift.2 hκ) hcard'
  refine (Cardinal.mk_le_of_injective SetLike.coe_injective).trans ?_
  rw [Cardinal.mk_set]
  have hpow : (2 : Cardinal.{max u v w}) ^ Cardinal.lift.{max u v, w} κ =
      Cardinal.lift.{max u v, w} (2 ^ κ) := by
    rw [Cardinal.lift_power, Cardinal.lift_ofNat]
  exact (Cardinal.power_le_power_left
    (by exact_mod_cast (show 2 ≠ 0 by decide)) hSent).trans_eq hpow

/-- The total number of complete one-types over all `κ`-tuples from an infinite structure `M` is
at most `#M ^ κ` whenever `κ ≥ max ℵ₀ L.card`. -/
private theorem card_sigma_completeType_le {M : Type w} [L.Structure M] [Infinite M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    let K₀ : Type w := κ.out
    #(Σ a : K₀ → M,
      letI : (constantsOn K₀).Structure M := constantsOn.structure a
      (L[[K₀]].completeTheory M).CompleteType Unit) ≤ Cardinal.lift.{max u v} (#M ^ κ) := by
  let K₀ : Type w := κ.out
  have hK₀ : #K₀ = κ := Cardinal.mk_out κ
  have hsum : #(Σ a : K₀ → M,
      letI : (constantsOn K₀).Structure M := constantsOn.structure a
      (L[[K₀]].completeTheory M).CompleteType Unit) ≤
      Cardinal.sum fun _ : K₀ → M => Cardinal.lift.{max u v} (2 ^ κ) := by
    rw [Cardinal.mk_sigma]
    exact Cardinal.sum_le_sum _ _ fun a => card_completeType_withConstants_le hκ hL hK₀ a
  refine hsum.trans ?_
  have hpow : #(K₀ → M) = #M ^ #K₀ := by simpa only [Cardinal.lift_id] using Cardinal.mk_arrow K₀ M
  have h2M : (2 : Cardinal.{w}) ≤ #M := (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans
    (Cardinal.aleph0_le_mk M)
  have hinf : ℵ₀ ≤ #M ^ κ := (Cardinal.aleph0_le_mk M).trans
    (Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ))
  rw [Cardinal.sum_const,
    show Cardinal.lift.{max (max u v) w, w} #(K₀ → M) = Cardinal.lift.{max u v, w} #(K₀ → M) from
      congrFun Cardinal.lift_umax.{w, max u v} _,
    Cardinal.lift_lift,
    show Cardinal.lift.{max (max u v) w, w} (2 ^ κ) = Cardinal.lift.{max u v, w} (2 ^ κ) from
      congrFun Cardinal.lift_umax.{w, max u v} _,
    ← Cardinal.lift_mul, hpow, hK₀]
  exact Cardinal.lift_le.2 <|
    (mul_le_mul' le_rfl (Cardinal.power_le_power_right h2M)).trans_eq (Cardinal.mul_eq_self hinf)

/-- Rewrite realization of a sentence over `K₀` lifted to `L[[M]].Formula P` via
`constantsVarsEquiv`. -/
private theorem realize_toElemFormula_iff {M N : Type*} [L[[M]].Structure N]
    {K₀ P : Type*} (a : K₀ → M) (q : P) (σ : L[[K₀]][[Unit]].Sentence) (x : P → N) :
    letI : L.Structure N := (L.lhomWithConstants M).reduct N
    Formula.Realize (BoundedFormula.constantsVarsEquiv.symm
      (Formula.relabel (Sum.map a fun _ => q)
        (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))) : L[[M]].Formula P) x ↔
    Formula.Realize (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))
      (Sum.elim (fun i => (L.con (a i) : N)) fun _ => x q) := by
  let : L.Structure N := (L.lhomWithConstants M).reduct N
  have h1 := BoundedFormula.realize_constantsVarsEquiv (L := L) (M := N)
    (φ := (BoundedFormula.constantsVarsEquiv.symm
      (Formula.relabel (Sum.map a fun _ => q)
        (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))) : L[[M]].Formula P))
    (v := x) (xs := default)
  have h1a : Formula.Realize (BoundedFormula.constantsVarsEquiv.symm
      (Formula.relabel (Sum.map a fun _ => q)
        (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))) : L[[M]].Formula P) x ↔
      Formula.Realize (Formula.relabel (Sum.map a fun _ => q)
        (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)))
        (Sum.elim (fun i => (L.con i : N)) x) := by
    simpa only [Formula.Realize, _root_.Equiv.apply_symm_apply] using h1.symm
  refine h1a.trans (Formula.realize_relabel.trans ?_)
  have harg : (Sum.elim (fun i => (L.con i : N)) x ∘ Sum.map a fun _ : Unit => q) =
      Sum.elim (fun i => (L.con (a i) : N)) fun _ : Unit => x q := by
    funext z; rcases z with _ | _ <;> rfl
  rw [harg]

/-- For an infinite structure `M` and `K₀` of cardinality `κ ≥ max ℵ₀ L.card`, some elementary
extension of `M` realizes every complete one-type over every tuple `a : K₀ → M`, indexed by a
type of cardinality at most `#M ^ κ`. -/
private theorem exists_modelType_forall_realize_kout (M : Type w) [L.Structure M] [Infinite M]
    (κ : Cardinal.{w}) (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    let K₀ := κ.out
    ∃ (P : Type (max u v w)) (N₀ : Theory.ModelType.{max u w, v, max u v w} (L.elementaryDiagram M))
      (x : P → N₀),
      #P ≤ Cardinal.lift.{max u v} (#M ^ κ) ∧
      ∀ (a : K₀ → M),
        letI : (constantsOn K₀).Structure M := constantsOn.structure a
        ∀ (p : (L[[K₀]].completeTheory M).CompleteType Unit),
          letI : L.Structure N₀ := (L.lhomWithConstants M).reduct N₀
          ∃ q : P, ∀ σ ∈ p,
            Formula.Realize (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))
              (Sum.elim (ElementaryEmbedding.ofModelsElementaryDiagram L M N₀ ∘ a)
                fun _ => x q) := by
  classical
  let K₀ : Type w := κ.out
  let P : Type (max u v w) := Σ a : K₀ → M,
    letI : (constantsOn K₀).Structure M := constantsOn.structure a
    (L[[K₀]].completeTheory M).CompleteType Unit
  let T := L.elementaryDiagram M
  let toElemFormula (q : P) (σ : L[[K₀]][[Unit]].Sentence) : L[[M]].Formula P :=
    BoundedFormula.constantsVarsEquiv.symm
      (Formula.relabel (Sum.map q.1 fun _ => q)
        (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)))
  let Φ : Set (L[[M]].Formula P) :=
    {ψ | ∃ (q : P) (σ : L[[K₀]][[Unit]].Sentence), σ ∈ q.2 ∧ ψ = toElemFormula q σ}
  obtain ⟨N₀, x, hx⟩ := T.exists_modelType_forall_realize_of_finset Φ fun s hs => by
    choose q σ hσ hq using fun ψ : s => hs ψ.property
    let t (r : P) : Finset L[[K₀]][[Unit]].Sentence :=
      (Finset.univ.filter fun ψ : s => q ψ = r).image σ
    have ht (r : P) : (t r : Set L[[K₀]][[Unit]].Sentence) ⊆ r.2 := by
      intro φ hφ
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hψ).2 ▸ hσ ψ
    choose v hv using fun r : P =>
      letI : (constantsOn K₀).Structure M := constantsOn.structure r.1
      Theory.CompleteType.exists_forall_mem_typeOf r.2 (t r) (ht r)
    refine ⟨Theory.ModelType.of T M, fun r => v r (), fun ψ hψ => ?_⟩
    -- The carrier of `Theory.ModelType.of T M` is `M`, where constants interpret as `id`.
    change ψ.Realize (fun r => v r () : P → M)
    have hψeq : ψ = toElemFormula (q ⟨ψ, hψ⟩) (σ ⟨ψ, hψ⟩) := hq ⟨ψ, hψ⟩
    rw [hψeq]
    have hmem : σ ⟨ψ, hψ⟩ ∈ (letI : (constantsOn K₀).Structure M :=
        constantsOn.structure (q ⟨ψ, hψ⟩).1; (L[[K₀]].completeTheory M).typeOf (v (q ⟨ψ, hψ⟩))) :=
      hv (q ⟨ψ, hψ⟩) (σ ⟨ψ, hψ⟩) (Finset.mem_image_of_mem _ (by simp))
    let : (constantsOn K₀).Structure M := constantsOn.structure (q ⟨ψ, hψ⟩).1
    have hMφ := (Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv (q ⟨ψ, hψ⟩).1
      (σ ⟨ψ, hψ⟩) (v (q ⟨ψ, hψ⟩))).1 hmem
    exact (realize_toElemFormula_iff (L := L) (N := Theory.ModelType.of T M)
      (q ⟨ψ, hψ⟩).1 (q ⟨ψ, hψ⟩) (σ ⟨ψ, hψ⟩) (fun r => v r ())).2 hMφ
  refine ⟨P, N₀, x, card_sigma_completeType_le hκ hL, fun a p => ?_⟩
  let := (L.lhomWithConstants M).reduct N₀
  refine ⟨⟨a, p⟩, fun σ hσ => ?_⟩
  have hreal := hx (toElemFormula ⟨a, p⟩ σ) ⟨⟨a, p⟩, σ, hσ, rfl⟩
  exact (realize_toElemFormula_iff (L := L) (N := N₀) a ⟨a, p⟩ σ x).1 hreal

/-- Shrink an `L`-structure `K : Type (max u v w)` whose lifted cardinality is at most
`θ : Cardinal.{w}` to `Type w` via an elementary embedding into `N₀`. -/
private theorem shrink_elem_card_le {N₀ : Type (max u v w)} [L.Structure N₀]
    {K : Type (max u v w)} [L.Structure K] (emb : K ↪ₑ[L] N₀) {θ : Cardinal.{w}}
    (hK : Cardinal.lift.{w, max u v w} #K ≤ Cardinal.lift.{max u v w, w} θ) :
    ∃ (N : Type w) (_ : L.Structure N) (g : N ↪ₑ[L] N₀),
      #N ≤ θ ∧ Set.range emb ⊆ Set.range g := by
  have : Small.{w} K := Cardinal.small_iff_lift_mk_lt_univ.2 (by
    have h1 := Cardinal.lift_le.{w + 1, max u v w}.2 hK
    rw [Cardinal.lift_lift, Cardinal.lift_lift] at h1
    exact lt_of_le_of_lt h1 θ.lift_lt_univ')
  let e : K ≃ Shrink.{w} K := equivShrink K
  let := e.inducedStructure (L := L)
  let g : Shrink.{w} K ↪ₑ[L] N₀ :=
    emb.comp (e.inducedStructureEquiv (L := L)).symm.toElementaryEmbedding
  refine ⟨Shrink.{w} K, inferInstance, g, ?_, fun _ ⟨k, hk⟩ => ⟨e k, by simp [g, hk]⟩⟩
  rw [← Cardinal.lift_le.{max u v w, w}]
  exact (Cardinal.lift_mk_eq'.2 ⟨e.symm⟩).trans_le hK

/-- Given an elementary extension `f₀ : M ↪ₑ[L] N₀` and a family `x : P → N₀` with
`#P ≤ #M ^ κ`, downward Löwenheim–Skolem produces an elementary substructure of `N₀` of
cardinality at most `#M ^ κ` (in the same universe as `M`) containing `M` and `x`. -/
private theorem shrink_elementaryExtension_card_le {M : Type w} [L.Structure M] [Infinite M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    {N₀ : Type (max u v w)} [L.Structure N₀] (f₀ : M ↪ₑ[L] N₀)
    {P : Type (max u v w)} (x : P → N₀) (hP : #P ≤ Cardinal.lift.{max u v} (#M ^ κ)) :
    ∃ (N : Type w) (_ : L.Structure N) (g : N ↪ₑ[L] N₀),
      #N ≤ #M ^ κ ∧ Set.range f₀ ∪ Set.range x ⊆ Set.range g := by
  set θ : Cardinal.{w} := #M ^ κ
  have hθ_inf : ℵ₀ ≤ θ := (Cardinal.aleph0_le_mk M).trans
    (Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ))
  set S : Set N₀ := Set.range f₀ ∪ Set.range x
  have hMθ : #M ≤ θ := Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ)
  have h1 : #(Set.range f₀) ≤ Cardinal.lift.{max u v} θ := by
    rw [← Cardinal.lift_le.{w, max u v w}, Cardinal.lift_lift]
    exact (Cardinal.mk_range_le_lift (f := f₀)).trans (Cardinal.lift_le.2 hMθ)
  have hS : #S ≤ Cardinal.lift.{max u v} θ :=
    (Cardinal.mk_union_le _ _).trans
      ((add_le_add h1 (Cardinal.mk_range_le.trans hP)).trans_eq
        (Cardinal.add_eq_self (Cardinal.aleph0_le_lift.2 hθ_inf)))
  cases le_or_gt (Cardinal.lift.{max u v} θ) #N₀ with
  | inl hle =>
    have hκθ : κ ≤ θ := (Cardinal.cantor κ).le.trans
      (Cardinal.power_le_power_right ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans
        (Cardinal.aleph0_le_mk M)))
    have hS' : Cardinal.lift.{w, max u v w} #S ≤ Cardinal.lift.{max u v w, w} θ := by
      simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{w}.2 hS
    have hle' : Cardinal.lift.{max u v w, w} θ ≤ Cardinal.lift.{w, max u v w} #N₀ := by
      simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{w}.2 hle
    obtain ⟨K, hSK, hKcard⟩ := exists_elementarySubstructure_card_eq L S θ hθ_inf
      hS' (hL.trans (Cardinal.lift_le.2 hκθ)) hle'
    obtain ⟨N, _, g, hNcard, hsub⟩ := shrink_elem_card_le K.subtype hKcard.le
    exact ⟨N, inferInstance, g, hNcard, fun z hz => hsub ⟨⟨z, hSK hz⟩, rfl⟩⟩
  | inr hgt =>
    have hgt' : Cardinal.lift.{w, max u v w} #N₀ ≤ Cardinal.lift.{max u v w, w} θ := by
      simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{w}.2 hgt.le
    obtain ⟨N, _, g, hNcard, hsub⟩ := shrink_elem_card_le (ElementaryEmbedding.refl L N₀) hgt'
    exact ⟨N, inferInstance, g, hNcard, fun z _ => hsub ⟨z, rfl⟩⟩

/-- Extend a finitely satisfiable partial type over `a : ι → M` (`#ι ≤ κ`) to a complete type
over a padded tuple `a' : κ.out → M` extending `a` along an injection `j : ι ↪ κ.out`. -/
private theorem exists_completeType_extending_finset {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {ι : Type w} (a : ι → M) (hι : #ι ≤ κ)
    (Φ : Set (L.Formula (ι ⊕ Unit)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
      ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) :
    ∃ (j : ι ↪ κ.out) (a' : κ.out → M), (∀ i, a' (j i) = a i) ∧
      letI : (constantsOn κ.out).Structure M := constantsOn.structure a'
      ∃ p : (L[[κ.out]].completeTheory M).CompleteType Unit,
        ∀ φ ∈ Φ,
          Formula.equivSentence (Formula.relabel (Sum.map j id) φ |>
            BoundedFormula.constantsVarsEquiv.symm) ∈ p := by
  classical
  obtain ⟨j⟩ := (Cardinal.le_def ι κ.out).1 (hι.trans_eq (Cardinal.mk_out κ).symm)
  let a' : κ.out → M := fun k =>
    if h : ∃ i : ι, j i = k then a h.choose else Classical.arbitrary M
  have ha' (i : ι) : a' (j i) = a i := by
    have h : ∃ i', j i' = j i := ⟨i, rfl⟩
    simp only [a', h, dite_true, j.injective h.choose_spec]
  let : (constantsOn κ.out).Structure M := constantsOn.structure a'
  let toF : L.Formula (ι ⊕ Unit) → L[[κ.out]].Formula Unit :=
    fun φ => BoundedFormula.constantsVarsEquiv.symm (Formula.relabel (Sum.map j id) φ)
  obtain ⟨_, z, hz⟩ := (L[[κ.out]].completeTheory M).exists_modelType_forall_realize_of_finset
    (toF '' Φ) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨m, hm⟩ := hΦ t ht
      refine ⟨Theory.ModelType.of _ M, fun _ => m, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      have hM : Formula.Realize (M := M) (toF φ) fun _ => m := by
        have h1 := (BoundedFormula.realize_constantsVarsEquiv (L := L) (M := M)
          (φ := toF φ) (v := fun _ : Unit => m) (xs := default))
        have hcon : (fun i => (L.con i : M)) = a' := rfl
        rw [hcon] at h1
        have h2 : Formula.Realize (Formula.relabel (Sum.map j id) φ) (Sum.elim a' fun _ => m) := by
          rw [Formula.realize_relabel]
          have harg : (Sum.elim a' (fun _ : Unit => m) ∘ Sum.map j id) = Sum.elim a fun _ => m := by
            funext x; rcases x with i | _ <;> simp [ha']
          rw [harg]
          exact hm φ hφ
        exact h1.1 (by simpa only [Formula.Realize, toF, _root_.Equiv.apply_symm_apply] using h2)
      exact hM
  exact ⟨j, a', ha', (L[[κ.out]].completeTheory M).typeOf z, fun φ hφ =>
    Theory.CompleteType.mem_typeOf.2 (by
      simpa only [_root_.Equiv.symm_apply_apply] using hz _ ⟨φ, hφ, rfl⟩)⟩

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
  rcases finite_or_infinite M with hfin | hinf
  · exact ⟨M, inferInstance, ElementaryEmbedding.refl L M,
      Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ),
      fun a _ Φ hΦ => exists_realize_of_finite a Φ hΦ⟩
  obtain ⟨P, N₀, x, hP, hreal⟩ := exists_modelType_forall_realize_kout M κ hκ hL
  let := (L.lhomWithConstants M).reduct N₀
  let f₀ : M ↪ₑ[L] N₀ := ElementaryEmbedding.ofModelsElementaryDiagram L M N₀
  obtain ⟨N, _, g, hNcard, hsub⟩ := shrink_elementaryExtension_card_le hκ hL f₀ x hP
  choose ff hff using fun m : M => hsub (Or.inl ⟨m, rfl⟩)
  let f : M ↪ₑ[L] N := {
    toFun := ff
    map_formula' := fun _ φ v => by
      have hgcomp : g ∘ (ff ∘ v) = f₀ ∘ v := funext fun i => hff (v i)
      rw [← g.map_formula, hgcomp, f₀.map_formula] }
  refine ⟨N, inferInstance, f, hNcard, fun {ι} a hι Φ hΦ => ?_⟩
  obtain ⟨j, a', ha', p, hp⟩ := exists_completeType_extending_finset a hι Φ hΦ
  obtain ⟨q, hq⟩ := hreal a' p
  obtain ⟨y, hy⟩ := hsub (Or.inr ⟨q, rfl⟩)
  refine ⟨y, fun φ hφ => ?_⟩
  have hN₀ := hq _ (hp φ hφ)
  simp only [_root_.Equiv.symm_apply_apply, _root_.Equiv.apply_symm_apply,
    Formula.realize_relabel] at hN₀
  rw [← g.map_formula]
  have harg : (⇑g ∘ Sum.elim (⇑f ∘ a) fun _ : Unit => y) =
      Sum.elim (f₀ ∘ a') (fun _ : Unit => x q) ∘ Sum.map j id := by
    funext z
    rcases z with i | _
    · exact (hff (a i)).trans (congrArg f₀ (ha' i).symm)
    · exact hy
  rwa [harg]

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
  map_fun : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → A.carrier),
    (A.str.funMap f x : U) = (B.str.funMap f (Set.inclusion subset ∘ x) : U)
  map_rel : ∀ {n : ℕ} (r : L.Relations n) (x : Fin n → A.carrier),
    B.str.RelMap r (Set.inclusion subset ∘ x) ↔ A.str.RelMap r x
  map_formula : ∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → A.carrier),
    φ.Realize (M := B.carrier) (Set.inclusion subset ∘ x) ↔ φ.Realize (M := A.carrier) x

private def ElemLe.toEmbedding {U : Type w} {A B : SubModel L U} (h : ElemLe A B) :
    A.carrier ↪[L] B.carrier where
  toFun := Set.inclusion h.subset
  inj' := Set.inclusion_injective h.subset
  map_fun' f x := Subtype.ext (h.map_fun f x)
  map_rel' r x := h.map_rel r x

private def ElemLe.toElementaryEmbedding {U : Type w} {A B : SubModel L U} (h : ElemLe A B) :
    A.carrier ↪ₑ[L] B.carrier where
  toFun := Set.inclusion h.subset
  map_formula' _ φ x := h.map_formula φ x

private theorem ElemLe.refl {U : Type w} (A : SubModel L U) : ElemLe A A :=
  ⟨Set.Subset.rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

private theorem ElemLe.trans {U : Type w} {A B C : SubModel L U} (h₁ : ElemLe A B)
    (h₂ : ElemLe B C) : ElemLe A C where
  subset := h₁.subset.trans h₂.subset
  map_fun f x := (h₁.map_fun f x).trans (h₂.map_fun f (Set.inclusion h₁.subset ∘ x))
  map_rel r x := (h₂.map_rel r (Set.inclusion h₁.subset ∘ x)).trans (h₁.map_rel r x)
  map_formula φ x := (h₂.map_formula φ (Set.inclusion h₁.subset ∘ x)).trans (h₁.map_formula φ x)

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

private theorem elemLe_unionSubModel_fun {U : Type w} {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {S : ι → SubModel L U} (hmono : ∀ i j, i ≤ j → ElemLe (S i) (S j)) (i : ι)
    {n : ℕ} (f : L.Functions n) (x : Fin n → (S i).carrier) :
    ((S i).str.funMap f x : U) =
      ((unionSubModel S).str.funMap f (Set.inclusion (Set.subset_iUnion _ i) ∘ x) : U) := by
  classical
  have hex : ∃ j : ι, ∀ k : Fin n, (x k : U) ∈ (S j).carrier := ⟨i, fun k => (x k).property⟩
  have hval : ((unionSubModel S).str.funMap f (Set.inclusion (Set.subset_iUnion _ i) ∘ x) : U) =
      ((S hex.choose).str.funMap f (fun k => ⟨(x k : U), hex.choose_spec k⟩) : U) := by
    -- Unfold `(unionSubModel S).str.funMap` to its `dite` body so `split_ifs` can reduce it.
    change (open Classical in
      if h : ∃ j : ι, ∀ k : Fin n, (x k : U) ∈ (S j).carrier then
        (⟨((S h.choose).str.funMap f (fun k => ⟨(x k : U), h.choose_spec k⟩) : U),
          Set.mem_iUnion.2 ⟨h.choose, ((S h.choose).str.funMap f _).property⟩⟩ :
          (unionSubModel S).carrier)
      else _).val = _
    split_ifs
    rfl
  rw [hval]
  set j := hex.choose
  set m := max i j
  have h1 := (hmono i m (le_max_left i j)).map_fun f x
  have h2 := (hmono j m (le_max_right i j)).map_fun f (fun k => ⟨(x k : U), hex.choose_spec k⟩)
  exact h1.trans h2.symm

private theorem elemLe_unionSubModel_rel {U : Type w} {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {S : ι → SubModel L U} (hmono : ∀ i j, i ≤ j → ElemLe (S i) (S j)) (i : ι)
    {n : ℕ} (r : L.Relations n) (x : Fin n → (S i).carrier) :
    (unionSubModel S).str.RelMap r (Set.inclusion (Set.subset_iUnion _ i) ∘ x) ↔
      (S i).str.RelMap r x := by
  constructor
  · rintro ⟨j, hj, hr⟩
    set m := max i j
    have h1 := (hmono j m (le_max_right i j)).map_rel r (fun k => ⟨(x k : U), hj k⟩)
    have h2 := (hmono i m (le_max_left i j)).map_rel r x
    exact h2.1 (h1.2 hr)
  · intro hr
    exact ⟨i, fun k => (x k).property, hr⟩

/-- Every stage of a linearly ordered elementary chain of submodels is an elementary substructure
of their union. -/
private theorem elemLe_unionSubModel {U : Type w} {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {S : ι → SubModel L U} (hmono : ∀ i j, i ≤ j → ElemLe (S i) (S j)) (i : ι) :
    ElemLe (S i) (unionSubModel S) := by
  let g (j : ι) : (S j).carrier ↪[L] (unionSubModel S).carrier := {
    toFun := Set.inclusion (show (S j).carrier ⊆ (unionSubModel S).carrier from
      Set.subset_iUnion (fun k => (S k).carrier) j)
    inj' := Set.inclusion_injective _
    map_fun' := fun f x => Subtype.ext (elemLe_unionSubModel_fun hmono j f x)
    map_rel' := fun r x => elemLe_unionSubModel_rel hmono j r x }
  have hElem : AElementary (Fragment.firstOrder L) (g i) :=
    aElementary_of_cocone (f := fun j k hjk => (hmono j k hjk).toEmbedding) g
      (fun _ _ _ _ => Subtype.ext rfl)
      (fun x => let ⟨j, hj⟩ := Set.mem_iUnion.1 x.property; ⟨j, ⟨x.val, hj⟩, Subtype.ext rfl⟩)
      (fun j k hjk => aElementary_firstOrder_iff.2 fun _ φ x => (hmono j k hjk).map_formula φ x) i
  have hsub_i : (S i).carrier ⊆ (unionSubModel S).carrier :=
    Set.subset_iUnion (fun k => (S k).carrier) i
  have hmap : ∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → (S i).carrier),
      φ.Realize (M := (unionSubModel S).carrier) (Set.inclusion hsub_i ∘ x) ↔
        φ.Realize (M := (S i).carrier) x :=
    fun φ x => aElementary_firstOrder_iff.1 hElem φ x
  exact ⟨hsub_i, elemLe_unionSubModel_fun hmono i,
    elemLe_unionSubModel_rel hmono i, hmap⟩

/-- If an elementary embedding `g : A.carrier ↪ₑ[L] B.carrier` acts as the subset inclusion, then
`ElemLe A B`. -/
private theorem elemLe_of_inclusion {U : Type w} {A B : SubModel L U} (hsub : A.carrier ⊆ B.carrier)
    (g : A.carrier ↪ₑ[L] B.carrier) (hcomp : ∀ a : A.carrier, g a = Set.inclusion hsub a) :
    ElemLe A B := by
  refine ⟨hsub, fun f x => ?_, fun r x => ?_, fun φ x => ?_⟩
  · have h := congrArg Subtype.val (g.toEmbedding.map_fun f x)
    have harg : (⇑g.toEmbedding ∘ x) = Set.inclusion hsub ∘ x := funext fun k => hcomp (x k)
    rw [harg] at h
    exact (congrArg Subtype.val (hcomp (A.str.funMap f x))).symm.trans h
  · have h := g.toEmbedding.map_rel r x
    have harg : (⇑g.toEmbedding ∘ x) = Set.inclusion hsub ∘ x := funext fun k => hcomp (x k)
    rwa [harg] at h
  · have h := g.map_formula φ x
    have harg : (⇑g ∘ x) = Set.inclusion hsub ∘ x := funext fun k => hcomp (x k)
    rwa [harg] at h

/-- Transport an elementary extension `f : A.carrier ↪ₑ[L] B` into `I × Θ` by fixing `A` and
placing all new elements in the slice `{β} × Θ`. -/
private theorem exists_transportSubModel {I Θ : Type w} [Preorder I] (β : I)
    (A : SubModel L (I × Θ)) (hbound : A.carrier ⊆ {p | p.1 < β})
    {B : Type w} [L.Structure B] (f : A.carrier ↪ₑ[L] B) (hB : #B ≤ #Θ) :
    ∃ (B' : SubModel L (I × Θ)) (e : B ≃[L] B'.carrier),
      B'.carrier ⊆ {p | p.1 ≤ β} ∧ #B'.carrier = #B ∧ ElemLe A B' ∧
        ∀ a : A.carrier, (e (f a) : I × Θ) = (a : I × Θ) := by
  classical
  obtain ⟨j⟩ := (Cardinal.le_def _ _).1
    ((Cardinal.mk_subtype_le (fun b : B => b ∉ Set.range f)).trans hB)
  let emb : B → I × Θ := fun b =>
    if hb : b ∈ Set.range f then (hb.choose : I × Θ) else (β, j ⟨b, hb⟩)
  have hemb_f (a : A.carrier) : emb (f a) = (a : I × Θ) := by
    have ha : f a ∈ Set.range f := ⟨a, rfl⟩
    simp only [emb, ha, dite_true, f.injective ha.choose_spec]
  have hemb_inj : Function.Injective emb := by
    intro b₁ b₂ h
    by_cases h₁ : b₁ ∈ Set.range f <;> by_cases h₂ : b₂ ∈ Set.range f
    · simp only [emb, h₁, h₂, dite_true] at h
      exact h₁.choose_spec.symm.trans ((congrArg f (Subtype.ext h)).trans h₂.choose_spec)
    · simp only [emb, h₁, h₂, dite_true, dite_false] at h
      exact absurd (congrArg Prod.fst h) (hbound h₁.choose.property).ne
    · simp only [emb, h₁, h₂, dite_true, dite_false] at h
      exact absurd (congrArg Prod.fst h).symm (hbound h₂.choose.property).ne
    · simp only [emb, h₁, h₂, dite_false] at h
      exact congrArg Subtype.val (j.injective (congrArg Prod.snd h))
  let eEquiv : B ≃ Set.range emb := _root_.Equiv.ofInjective emb hemb_inj
  let str : L.Structure (Set.range emb) := eEquiv.inducedStructure (L := L)
  let B' : SubModel L (I × Θ) := ⟨Set.range emb, str⟩
  let e : B ≃[L] B'.carrier := eEquiv.inducedStructureEquiv (L := L)
  have hsub : A.carrier ⊆ B'.carrier := fun u hu => ⟨f ⟨u, hu⟩, hemb_f ⟨u, hu⟩⟩
  have hB'_bound : B'.carrier ⊆ {p | p.1 ≤ β} := by
    rintro _ ⟨b, rfl⟩
    by_cases hb : b ∈ Set.range f
    · simp only [emb, hb, dite_true]; exact (hbound hb.choose.property).le
    · simp only [emb, hb, dite_false, Set.mem_ofPred_eq, le_rfl]
  exact ⟨B', e, hB'_bound, Cardinal.mk_congr eEquiv.symm,
    elemLe_of_inclusion hsub (e.toElementaryEmbedding.comp f) (fun a => Subtype.ext (hemb_f a)),
    fun a => hemb_f a⟩

end TransfiniteChain

/-! ### Existence of saturated elementary extensions -/

section Main

variable {L : Language.{u, v}}

attribute [local instance] SubModel.str

/-- Helper constructing the base submodel of the chain inside `{i₀} × Θ`. -/
private theorem exists_baseSubModel {M I Θ : Type w} [L.Structure M] [Preorder I] (i₀ : I)
    (hM : #M ≤ #Θ) :
    ∃ (A : SubModel L (I × Θ)) (_ : M ≃[L] A.carrier),
      A.carrier ⊆ {p | p.1 ≤ i₀} ∧ #A.carrier = #M := by
  obtain ⟨j⟩ := (Cardinal.le_def M Θ).1 hM
  let emb : M → I × Θ := fun m => (i₀, j m)
  have hemb_inj : Function.Injective emb := fun _ _ h => j.injective (congrArg Prod.snd h)
  let eEquiv : M ≃ Set.range emb := _root_.Equiv.ofInjective emb hemb_inj
  let := eEquiv.inducedStructure (L := L)
  exact ⟨⟨Set.range emb, inferInstance⟩, eEquiv.inducedStructureEquiv (L := L),
    by rintro _ ⟨_, rfl⟩; simp [emb], Cardinal.mk_congr eEquiv.symm⟩

/-- Helper encoding the successor step of the transfinite chain. -/
private noncomputable def stepSubModel {I Θ : Type w} [Preorder I] {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (θ : Cardinal.{w}) (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (β : I) (A : SubModel L (I × Θ)) :
    SubModel L (I × Θ) :=
  open Classical in
  if h : A.carrier ⊆ {p | p.1 < β} ∧ #A.carrier ≤ θ then
    let hs := exists_elementaryEmbedding_forall_realize_card_le (L := L) A.carrier κ hκ hL
    letI := hs.choose_spec.choose
    let f := hs.choose_spec.choose_spec.choose
    let hcard : #hs.choose ≤ #Θ := by
      rw [hΘ, ← hθκ]
      exact hs.choose_spec.choose_spec.choose_spec.1.trans (Cardinal.power_le_power_right h.2)
    (exists_transportSubModel β A h.1 f hcard).choose
  else
    A

private theorem stepSubModel_spec {I Θ : Type w} [Preorder I] {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (θ : Cardinal.{w}) (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (β : I) (A : SubModel L (I × Θ))
    (hbound : A.carrier ⊆ {p | p.1 < β}) (hA : #A.carrier ≤ θ) :
    let B := stepSubModel hκ hL θ hΘ hθκ β A
    B.carrier ⊆ {p | p.1 ≤ β} ∧ #B.carrier ≤ θ ∧
      ∃ hElem : ElemLe A B,
        ∀ {ι : Type w} (a : ι → A.carrier), #ι ≤ κ → ∀ Φ : Set (L.Formula (ι ⊕ Unit)),
          (∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
            ∃ x : A.carrier, ∀ φ ∈ s, φ.Realize (M := A.carrier) (Sum.elim a fun _ => x)) →
          ∃ y : B.carrier, ∀ φ ∈ Φ,
            φ.Realize (M := B.carrier) (Sum.elim (Set.inclusion hElem.subset ∘ a) fun _ => y) := by
  classical
  have hcond : A.carrier ⊆ {p | p.1 < β} ∧ #A.carrier ≤ θ := ⟨hbound, hA⟩
  dsimp only [stepSubModel]
  rw [dite_eq_left hcond]
  set hs := exists_elementaryEmbedding_forall_realize_card_le (L := L) A.carrier κ hκ hL
  let := hs.choose_spec.choose
  set f := hs.choose_spec.choose_spec.choose
  set hspec := hs.choose_spec.choose_spec.choose_spec
  have hcard : #hs.choose ≤ #Θ := by
    rw [hΘ, ← hθκ]
    exact hspec.1.trans (Cardinal.power_le_power_right hA)
  set ht := exists_transportSubModel β A hbound f hcard
  set e := ht.choose_spec.choose
  obtain ⟨hB_bound, hB_eq, hElem, hfix⟩ := ht.choose_spec.choose_spec
  refine ⟨hB_bound, hB_eq.trans_le (hcard.trans_eq hΘ), hElem, fun a hι Φ hΦ => ?_⟩
  obtain ⟨y, hy⟩ := hspec.2 a hι Φ hΦ
  refine ⟨e y, fun φ hφ => ?_⟩
  have hφ' := (e.toElementaryEmbedding.map_formula φ (Sum.elim (f ∘ a) fun _ => y)).2 (hy φ hφ)
  have harg : (Sum.elim (Set.inclusion hElem.subset ∘ a) fun _ : Unit => e y) =
      ⇑e.toElementaryEmbedding ∘ Sum.elim (f ∘ a) fun _ : Unit => y := by
    funext x
    rcases x with i | _
    · exact Subtype.ext (hfix (a i)).symm
    · rfl
  rwa [harg]

/-- Helper defining the transfinite chain of submodels by well-founded recursion on `I`. -/
private noncomputable def chainStage {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (θ : Cardinal.{w}) (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (base : SubModel L (I × Θ)) :
    I → SubModel L (I × Θ) :=
  open Classical in
  WellFoundedLT.fix fun β rec =>
    if h0 : ¬∃ γ : I, γ < β then base
    else if hpred : ∃ α : I, α < β ∧ ∀ γ : I, γ < β → γ ≤ α then
      stepSubModel hκ hL θ hΘ hθκ β (rec hpred.choose hpred.choose_spec.left)
    else
      have : Nonempty (Set.Iio β) := let ⟨γ, hγ⟩ := not_not.1 h0; ⟨⟨γ, hγ⟩⟩
      unionSubModel fun γ : Set.Iio β => rec γ.val γ.property

private theorem chainStage_eq_base {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (θ : Cardinal.{w}) (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (base : SubModel L (I × Θ))
    {β : I} (h0 : ¬∃ γ : I, γ < β) :
    chainStage hκ hL θ hΘ hθκ base β = base := by
  classical
  rw [chainStage, WellFoundedLT.fix_eq, dite_eq_left h0]

private theorem chainStage_eq_step {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (θ : Cardinal.{w}) (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (base : SubModel L (I × Θ))
    {α β : I} (hαβ : α < β) (hmax : ∀ γ : I, γ < β → γ ≤ α) :
    chainStage hκ hL θ hΘ hθκ base β =
      stepSubModel hκ hL θ hΘ hθκ β (chainStage hκ hL θ hΘ hθκ base α) := by
  classical
  have h0 : ¬¬∃ γ : I, γ < β := not_not.2 ⟨α, hαβ⟩
  have hpred : ∃ α' : I, α' < β ∧ ∀ γ : I, γ < β → γ ≤ α' := ⟨α, hαβ, hmax⟩
  have heq : hpred.choose = α :=
    le_antisymm (hmax _ hpred.choose_spec.left) (hpred.choose_spec.right _ hαβ)
  rw [chainStage, WellFoundedLT.fix_eq, dite_eq_right h0, dite_eq_left hpred]
  exact congrArg (stepSubModel hκ hL θ hΘ hθκ β) (congrArg _ heq)

private theorem chainStage_eq_limit {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (θ : Cardinal.{w}) (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (base : SubModel L (I × Θ))
    {β : I} (h0 : ∃ γ : I, γ < β) (hlim : ¬∃ α : I, α < β ∧ ∀ γ : I, γ < β → γ ≤ α) :
    haveI : Nonempty (Set.Iio β) := let ⟨γ, hγ⟩ := h0; ⟨⟨γ, hγ⟩⟩
    chainStage hκ hL θ hΘ hθκ base β =
      unionSubModel fun γ : Set.Iio β => chainStage hκ hL θ hΘ hθκ base γ.val := by
  classical
  rw [chainStage, WellFoundedLT.fix_eq, dite_eq_right (not_not.2 h0), dite_eq_right hlim]

/-- Limit case of the transfinite chain invariant. -/
private theorem unionSubModel_inv {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    [IsRegularCardinalOrder I] {κ θ : Cardinal.{w}} (hθ_inf : ℵ₀ ≤ θ) (hκθ : κ ≤ θ)
    (hIcard : #I = Order.succ κ) (stage : I → SubModel L (I × Θ)) (β : I)
    [Nonempty (Set.Iio β)]
    (ih : ∀ γ < β, (stage γ).carrier ⊆ {p | p.1 ≤ γ} ∧ #(stage γ).carrier ≤ θ ∧
      ∀ δ ≤ γ, ElemLe (stage δ) (stage γ)) :
    let U := unionSubModel fun γ : Set.Iio β => stage γ.val
    U.carrier ⊆ {p | p.1 ≤ β} ∧ #U.carrier ≤ θ ∧ ∀ γ < β, ElemLe (stage γ) U := by
  have hmono : ∀ a b : Set.Iio β, a ≤ b → ElemLe (stage a.val) (stage b.val) :=
    fun a b hab => (ih b.val b.property).2.2 a.val hab
  refine ⟨?_, ?_, fun γ hlt => elemLe_unionSubModel hmono ⟨γ, hlt⟩⟩
  · rintro p hp
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hp
    exact ((ih γ.val γ.property).1 hγ).trans γ.property.le
  · have hIio : #(Set.Iio β) ≤ κ := Order.lt_succ_iff.1
      ((Cardinal.mk_Iio_lt β (Cardinal.ord_cardinalMk (α := I))).trans_eq hIcard)
    have hsup : ⨆ γ : Set.Iio β, #(stage γ.val).carrier ≤ θ :=
      ciSup_le fun γ => (ih γ.val γ.property).2.1
    calc #(⋃ γ : Set.Iio β, (stage γ.val).carrier)
        ≤ #(Set.Iio β) * ⨆ γ : Set.Iio β, #(stage γ.val).carrier := Cardinal.mk_iUnion_le _
      _ ≤ κ * θ := mul_le_mul' hIio hsup
      _ ≤ θ * θ := mul_le_mul' hκθ le_rfl
      _ = θ := Cardinal.mul_eq_self hθ_inf

/-- Invariant of the transfinite chain: stage `β` sits in `Iic β × Θ`, has cardinality at most
`θ`, and elementarily contains every earlier stage. -/
private theorem chainStage_inv {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    [IsRegularCardinalOrder I]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (θ : Cardinal.{w}) (hθ_inf : ℵ₀ ≤ θ) (hκθ : κ ≤ θ) (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ)
    (hIcard : #I = Order.succ κ) (i₀ : I) (hi₀ : ∀ β : I, i₀ ≤ β)
    (base : SubModel L (I × Θ)) (hbase_bound : base.carrier ⊆ {p | p.1 ≤ i₀})
    (hbase_card : #base.carrier ≤ θ) (β : I) :
    let stage := chainStage hκ hL θ hΘ hθκ base
    (stage β).carrier ⊆ {p | p.1 ≤ β} ∧ #(stage β).carrier ≤ θ ∧
      ∀ γ ≤ β, ElemLe (stage γ) (stage β) := by
  set stage := chainStage hκ hL θ hΘ hθκ base
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases h0 : ¬∃ γ : I, γ < β
    · have hβ : β = i₀ := le_antisymm (not_lt.1 fun h => h0 ⟨i₀, h⟩) (hi₀ β)
      have heq : stage β = base := chainStage_eq_base hκ hL θ hΘ hθκ base h0
      refine ⟨heq ▸ hβ ▸ hbase_bound, heq ▸ hbase_card, fun γ hγ => ?_⟩
      have : γ = β := le_antisymm hγ (hβ ▸ hi₀ γ)
      subst this; exact ElemLe.refl _
    · push Not at h0
      by_cases hpred : ∃ α : I, α < β ∧ ∀ γ : I, γ < β → γ ≤ α
      · obtain ⟨α, hα_lt, hα_max⟩ := hpred
        have heq : stage β = stepSubModel hκ hL θ hΘ hθκ β (stage α) :=
          chainStage_eq_step hκ hL θ hΘ hθκ base hα_lt hα_max
        obtain ⟨hα_bound, hα_card, hα_elem⟩ := ih α hα_lt
        obtain ⟨hB_bound, hB_card, hαB, -⟩ := stepSubModel_spec hκ hL θ hΘ hθκ β (stage α)
          (fun p hp => (hα_bound hp).trans_lt hα_lt) hα_card
        refine ⟨heq ▸ hB_bound, heq ▸ hB_card, fun γ hγ => ?_⟩
        rcases hγ.eq_or_lt with rfl | hlt
        · exact ElemLe.refl _
        · exact heq ▸ (hα_elem γ (hα_max γ hlt)).trans hαB
      · have : Nonempty (Set.Iio β) := let ⟨γ, hγ⟩ := h0; ⟨⟨γ, hγ⟩⟩
        have heq : stage β = unionSubModel fun γ : Set.Iio β => stage γ.val :=
          chainStage_eq_limit hκ hL θ hΘ hθκ base h0 hpred
        obtain ⟨hU_bound, hU_card, hU_elem⟩ := unionSubModel_inv hθ_inf hκθ hIcard stage β ih
        refine ⟨heq ▸ hU_bound, heq ▸ hU_card, fun γ hγ => ?_⟩
        rcases hγ.eq_or_lt with rfl | hlt
        · exact ElemLe.refl _
        · exact heq ▸ hU_elem γ hlt

/-- The union of the transfinite chain of length `κ⁺` is `κ⁺`-saturated. -/
private theorem isSaturated_union_chainStage {I Θ : Type w} [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (θ : Cardinal.{w}) (hΘ : #Θ = θ) (hθκ : θ ^ κ = θ) (hcofI : Order.cof I = Order.succ κ)
    (base : SubModel L (I × Θ)) [Nonempty (unionSubModel (chainStage hκ hL θ hΘ hθκ base)).carrier]
    (hinv : ∀ β : I,
      let stage := chainStage hκ hL θ hΘ hθκ base
      (stage β).carrier ⊆ {p | p.1 ≤ β} ∧ #(stage β).carrier ≤ θ ∧
        ∀ γ ≤ β, ElemLe (stage γ) (stage β)) :
    L.IsSaturated (Order.succ κ) (unionSubModel (chainStage hκ hL θ hΘ hθκ base)).carrier := by
  set stage := chainStage hκ hL θ hΘ hθκ base
  set N_sub := unionSubModel stage
  have hmono_all : ∀ i j : I, i ≤ j → ElemLe (stage i) (stage j) :=
    fun i j hij => (hinv j).2.2 i hij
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
  have hb_eq : (hemb_stage α).toElementaryEmbedding ∘ b = a := funext fun _ => Subtype.ext rfl
  have hex_gt : ∃ γ : I, α < γ := by
    by_contra! htop
    have hle1 : Order.cof I ≤ 1 := Order.cof_le_one_iff.2 ⟨α, htop⟩
    rw [hcofI] at hle1
    exact not_le_of_gt (Cardinal.one_lt_aleph0.trans_le (hκ.trans (Order.le_succ κ))) hle1
  let β : I := wellFounded_lt.min {γ : I | α < γ} hex_gt
  have hαβ : α < β := wellFounded_lt.min_mem {γ : I | α < γ} hex_gt
  have hβ_max : ∀ γ : I, γ < β → γ ≤ α := fun γ hγ =>
    not_lt.1 fun hαγ => wellFounded_lt.not_lt_min {γ : I | α < γ} hαγ hγ
  have hstage_β : stage β = stepSubModel hκ hL θ hΘ hθκ β (stage α) :=
    chainStage_eq_step hκ hL θ hΘ hθκ base hαβ hβ_max
  obtain ⟨hα_bound, hα_card, -⟩ := hinv α
  obtain ⟨-, -, hElem_αβ, hstep_real⟩ :=
    stepSubModel_spec hκ hL θ hΘ hθκ β (stage α) (fun p hp => (hα_bound hp).trans_lt hαβ) hα_card
  obtain ⟨y, hy⟩ := hstep_real b (Order.lt_succ_iff.1 hι) Φ fun s hs => by
    obtain ⟨x₀, hx₀⟩ := Formula.exists_forall_realize_of_forall_realize_imp
      (fun φ => ((hemb_stage α).toElementaryEmbedding.map_formula φ b).1) s (by
        obtain ⟨x, hx⟩ := hΦ s hs
        exact ⟨fun _ => x, fun φ hφ => by simpa only [hb_eq] using hx φ hφ⟩)
    exact ⟨x₀ (), hx₀⟩
  have hemb_step : ElemLe (stepSubModel hκ hL θ hΘ hθκ β (stage α)) N_sub :=
    hstage_β ▸ hemb_stage β
  refine ⟨hemb_step.toElementaryEmbedding y, fun φ hφ => ?_⟩
  have hreal' := (hemb_step.toElementaryEmbedding.map_formula φ
    (Sum.elim (Set.inclusion hElem_αβ.subset ∘ b) fun _ => y)).2 (hy φ hφ)
  have harg : (⇑hemb_step.toElementaryEmbedding ∘
      Sum.elim (Set.inclusion hElem_αβ.subset ∘ b) fun _ : Unit => y) =
      Sum.elim a fun _ : Unit => hemb_step.toElementaryEmbedding y := by
    funext x; rcases x with _ | _ <;> rfl
  rwa [harg] at hreal'

/-- Finite structures are `κ⁺`-saturated and satisfy `#M ≤ #M ^ κ`, so they serve as their own
saturated elementary extensions. -/
private theorem exists_elementaryEmbedding_isSaturated_succ_of_finite (M : Type w) [L.Structure M]
    [Finite M] (κ : Cardinal.{w}) (hκ : ℵ₀ ≤ κ) :
    ∃ (N : Type w) (_ : L.Structure N),
      L.IsSaturated (Order.succ κ) N ∧ Nonempty (M ↪ₑ[L] N) ∧ #N ≤ #M ^ κ := by
  refine ⟨M, inferInstance, ?_, ⟨ElementaryEmbedding.refl L M⟩,
    Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ)⟩
  rcases isEmpty_or_nonempty M with hM | _
  · refine ⟨fun {ι} a _ p => ?_⟩
    let : (constantsOn ι).Structure M := constantsOn.structure a
    obtain ⟨K⟩ := Theory.CompleteType.nonempty_iff.mp ⟨p⟩
    exact absurd
      (elementarilyEquivalent_iff.2
        (realize_iff_of_model_completeTheory (L := L[[ι]]) M K)).nonempty
      (not_nonempty_iff.2 hM)
  · exact IsSaturated.of_forall_exists_realize fun a _ Φ hΦ => exists_realize_of_finite a Φ hΦ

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
  · exact exists_elementaryEmbedding_isSaturated_succ_of_finite M κ hκ
  let θ : Cardinal.{w} := #M ^ κ
  have hθ_inf : ℵ₀ ≤ θ := (Cardinal.aleph0_le_mk M).trans
    (Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ))
  have hθκ : θ ^ κ = θ := by rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
  have hMθ : #M ≤ θ := Cardinal.self_le_power #M (Cardinal.one_le_aleph0.trans hκ)
  have hsuccθ : Order.succ κ ≤ θ := (Order.succ_le_of_lt (Cardinal.cantor κ)).trans
    (Cardinal.power_le_power_right ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans
      (Cardinal.aleph0_le_mk M)))
  let I : Type w := (Order.succ κ).ord.ToType
  let Θ : Type w := θ.out
  have hΘ : #Θ = θ := Cardinal.mk_out θ
  have hIcard : #I = Order.succ κ := Cardinal.mk_ord_toType (Order.succ κ)
  have : IsRegularCardinalOrder I := (Cardinal.isRegular_succ hκ).isRegularCardinalOrder_toType
  have hcofI : Order.cof I = Order.succ κ := Order.cof_eq_cardinalMk.trans hIcard
  have : Nonempty I := Cardinal.mk_ne_zero_iff.1 (by
    rw [hIcard]; exact (Cardinal.aleph0_pos.trans_le (hκ.trans (Order.le_succ κ))).ne')
  let i₀ : I := wellFounded_lt.min Set.univ Set.univ_nonempty
  have hi₀ (β : I) : i₀ ≤ β := not_lt.1 (wellFounded_lt.not_lt_min Set.univ (Set.mem_univ β))
  obtain ⟨base, eBase, hbase_bound, hbase_card⟩ :=
    exists_baseSubModel (L := L) (Θ := Θ) i₀ (hMθ.trans_eq hΘ.symm)
  let stage := chainStage hκ hL θ hΘ hθκ base
  have hinv (β : I) := chainStage_inv hκ hL θ hθ_inf ((Order.le_succ κ).trans hsuccθ) hΘ hθκ
    hIcard i₀ hi₀ base hbase_bound (hbase_card.trans_le hMθ) β
  let N_sub : SubModel L (I × Θ) := unionSubModel stage
  have hstage_i₀ : stage i₀ = base :=
    chainStage_eq_base hκ hL θ hΘ hθκ base fun ⟨γ, hγ⟩ => not_lt_of_ge (hi₀ γ) hγ
  have hemb_base : ElemLe base N_sub :=
    hstage_i₀ ▸ elemLe_unionSubModel (fun i j hij => (hinv j).2.2 i hij) i₀
  have hemb_M : M ↪ₑ[L] N_sub.carrier :=
    hemb_base.toElementaryEmbedding.comp eBase.toElementaryEmbedding
  have : Nonempty N_sub.carrier := ⟨hemb_M (Classical.arbitrary M)⟩
  have hN_card : #N_sub.carrier ≤ θ := by
    refine (Cardinal.mk_set_le _).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hIcard, hΘ]
    exact (mul_le_mul' hsuccθ le_rfl).trans_eq (Cardinal.mul_eq_self hθ_inf)
  exact ⟨N_sub.carrier, inferInstance,
    isSaturated_union_chainStage hκ hL θ hΘ hθκ hcofI base hinv, ⟨hemb_M⟩, hN_card⟩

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
  let M' : Type (max u v w) := ULift.{max u v} M
  let eM : M ≃ M' := Equiv.ulift.symm
  let := eM.inducedStructure (L := L)
  let μ : Cardinal.{max u v w} := max (Cardinal.lift.{w} L.card) ℵ₀
  have hμ : ℵ₀ ≤ μ := le_max_right _ _
  have hLμ : Cardinal.lift.{max u v w, max u v} L.card ≤ Cardinal.lift.{max u v, max u v w} μ := by
    have h := Cardinal.lift_le.{max u v, max u v w}.2 (le_max_left (Cardinal.lift.{w} L.card) ℵ₀)
    simpa only [Cardinal.lift_lift] using h
  obtain ⟨N, _, hsat, ⟨emb⟩, -⟩ := exists_elementaryEmbedding_isSaturated_succ_card_le M' μ hμ hLμ
  have hκμ :
      Cardinal.lift.{max u v w} (ℵ₀ : Cardinal.{w'}) ≤ Cardinal.lift.{w'} (Order.succ μ) := by
    rw [Cardinal.lift_aleph0]
    exact Cardinal.aleph0_le_lift.2 (hμ.trans (Order.le_succ μ))
  exact ⟨N, inferInstance, hsat.mono_lift hκμ,
    ⟨emb.comp (eM.inducedStructureEquiv (L := L)).toElementaryEmbedding⟩⟩

end Main

end FirstOrder.Language
