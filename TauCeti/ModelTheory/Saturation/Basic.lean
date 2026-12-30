/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Types
public import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.Semantics

/-!
# Saturation of first-order structures

`FirstOrder.Language.IsSaturated` requires realization of Mathlib complete one-types over
small sets of parameters. It is monotone toward smaller cardinal bounds and invariant under
equivalence of structures.

Every complete type in finitely many variables over the complete theory of a nonempty
structure `M` is finitely realized in `M`
(`FirstOrder.Language.Theory.CompleteType.exists_forall_mem_typeOf`); saturation asks for the
whole type to be realized. Complete types are maximal
(`FirstOrder.Language.Theory.CompleteType.eq_of_subset`), so a complete type contained in the
type of a tuple is that type. The sentences of a type over parameters are read as formulas in
the parameters and the variables by
`FirstOrder.Language.Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv`, and
every finite subset of those formulas for a complete type in finitely many variables is realized
in `M` (`FirstOrder.Language.Theory.CompleteType.exists_forall_realize_constantsVarsEquiv`).
A structure whose complete theory admits a complete type is nonempty
(`FirstOrder.Language.Theory.CompleteType.nonempty_structure`).
It also provides cardinality bounds on complete-type spaces
(`FirstOrder.Language.Theory.CompleteType.card_le`,
`FirstOrder.Language.Theory.CompleteType.card_le_two_power`, and
`FirstOrder.Language.card_sigma_completeType_le`).
-/

public section

namespace FirstOrder.Language

universe w

/-- An `L`-structure is `κ`-saturated if every complete one-type over a family `a`
with fewer than `κ` indices is realized. Types are taken over the complete theory in
the language naming the parameters. -/
structure IsSaturated (L : Language) (κ : Cardinal.{w}) (M : Type*) [L.Structure M] : Prop where
  /-- Every complete one-type `p` over the parameters named by `a` belongs to
  `Theory.realizedTypes` when there are fewer than `κ` indices. The nonemptiness witness
  is supplied with the realization, so no nonemptiness assumption on `M` is needed. -/
  realize {ι : Type w} (a : ι → M) (ha : Cardinal.mk ι < κ) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ p : (L[[ι]].completeTheory M).CompleteType Unit, ∃ hM : Nonempty M,
      letI := hM
      p ∈ (L[[ι]].completeTheory M).realizedTypes M Unit

namespace IsSaturated

variable {L : Language} {κ κ' : Cardinal.{w}} {M N : Type*} [L.Structure M] [L.Structure N]

/-- A `κ`-saturated structure is saturated at any smaller cardinal bound. -/
theorem mono (h : L.IsSaturated κ M) (hκ : κ' ≤ κ) : L.IsSaturated κ' M :=
  ⟨fun a ha => h.realize a (ha.trans_le hκ)⟩

/-- In a `κ`-saturated structure, each complete one-type over a set `A` of size less
than `κ` is the type of some element, with the constants interpreted by subtype inclusion. -/
theorem realize_set {M : Type w} [L.Structure M] [Nonempty M] (h : L.IsSaturated κ M)
    {A : Set M} (hA : Cardinal.mk A < κ) (p : (L[[A]].completeTheory M).CompleteType Unit) :
    ∃ x : M, (L[[A]].completeTheory M).typeOf (fun _ : Unit => x) = p := by
  obtain ⟨_, v, hv⟩ := h.realize (fun a : A => (a : M)) hA p
  have heq : (fun _ : Unit => v ()) = v := funext fun i => congrArg v (Subsingleton.elim () i)
  exact ⟨v (), heq ▸ hv⟩

/-- Saturation at `κ` is preserved by an equivalence of `L`-structures. -/
theorem of_equiv (h : L.IsSaturated κ M) (e : M ≃[L] N) : L.IsSaturated κ N := by
  refine ⟨fun {ι} a ha => ?_⟩
  let : (constantsOn ι).Structure N := constantsOn.structure a
  let : (constantsOn ι).Structure M := constantsOn.structure (e.symm ∘ a)
  let E : N ≃[L[[ι]]] M := e.symm.liftWithConstants a
  have hTheory : L[[ι]].completeTheory N = L[[ι]].completeTheory M :=
    (StrongHomClass.elementarilyEquivalent E).completeTheory_eq
  have hRealize : ∀ p : (L[[ι]].completeTheory N).CompleteType Unit,
      ∃ (hM : Nonempty M) (v : Unit → M), letI := hM
        ((L[[ι]].completeTheory M).typeOf v : L[[ι]][[Unit]].Theory) = p := by
    rw [hTheory]
    intro p
    obtain ⟨hM, v, hv⟩ := h.realize (e.symm ∘ a) ha p
    exact ⟨hM, v, congrArg Theory.CompleteType.toTheory hv⟩
  intro p
  obtain ⟨hM, v, hv⟩ := hRealize p
  let : Nonempty M := hM
  let : Nonempty N := hM.map e
  refine ⟨inferInstance, e ∘ v, SetLike.ext fun φ => ?_⟩
  have hComp : E ∘ (e ∘ v) = v := funext fun i =>
    (Equiv.liftWithConstants_apply e.symm a (e (v i))).trans (e.symm_apply_apply (v i))
  have hMem : φ ∈ (L[[ι]].completeTheory M).typeOf v ↔ φ ∈ p :=
    Set.ext_iff.mp hv φ
  rw [← hMem, Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  simpa only [hComp] using
    (StrongHomClass.realize_formula E (Formula.equivSentence.symm φ) (v := e ∘ v)).symm

end IsSaturated

-- Not `@[simp]`: neither side of the iff determines the equivalence `e`.
/-- Equivalent `L`-structures are saturated at exactly the same cardinal bounds. -/
theorem Equiv.isSaturated_iff {L : Language} {κ : Cardinal.{w}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    L.IsSaturated κ M ↔ L.IsSaturated κ N :=
  ⟨(·.of_equiv e), (·.of_equiv e.symm)⟩

/-- Complete types are maximal: a complete type contained in another is equal to it. -/
theorem Theory.CompleteType.eq_of_subset.{u, v, w₁} {L : Language.{u, v}} {T : L.Theory}
    {α : Type w₁} {p q : T.CompleteType α} (h : (p : Set L[[α]].Sentence) ⊆ q) : p = q := by
  refine SetLike.ext fun σ => ⟨fun hσ => h hσ, fun hσ => ?_⟩
  by_contra hn
  exact (q.not_mem_iff σ).1 (h ((p.not_mem_iff σ).2 hn)) hσ

/-- Finitely many sentences of a complete type in finitely many variables, over the complete
theory of a nonempty structure `M`, are realized together in `M`: the type is realized in a model
of the theory, which is elementarily equivalent to `M`. -/
theorem Theory.CompleteType.exists_forall_mem_typeOf.{u, v, w₁, w₂}
    {L : Language.{u, v}} {M : Type w₁} [L.Structure M] [Nonempty M] {α : Type w₂} [Finite α]
    (p : (L.completeTheory M).CompleteType α) (s : Finset L[[α]].Sentence)
    (hs : (s : Set L[[α]].Sentence) ⊆ p) :
    ∃ x : α → M, ∀ σ ∈ s, σ ∈ (L.completeTheory M).typeOf x := by
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
  have hNM : N ≅[L] M := (completeTheory.isComplete L M).models_elementarily_equivalent N M
  -- The sentence "some tuple satisfies all the formulas of `s`".
  let θ : L.Sentence := ((Formula.iInf fun σ : s =>
    Formula.equivSentence.symm (σ : L[[α]].Sentence)).relabel (Sum.inr : α → Empty ⊕ α)).iExs α
  have hNθ : N ⊨ θ := by
    simp only [θ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
      Sum.elim_comp_inr, Formula.realize_iInf]
    exact ⟨v, fun σ => Theory.CompleteType.mem_typeOf.1 (hv ▸ hs σ.property)⟩
  have hMθ := (hNM.realize_sentence θ).1 hNθ
  simp only [θ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
    Sum.elim_comp_inr, Formula.realize_iInf] at hMθ
  obtain ⟨x, hx⟩ := hMθ
  exact ⟨x, fun σ hσ => Theory.CompleteType.mem_typeOf.2 (hx ⟨σ, hσ⟩)⟩

/-- A sentence over the parameters `a` and the variables `α` belongs to the type of a tuple `x`
exactly when the corresponding `L`-formula in the parameters and the variables holds at `a`
and `x`. -/
theorem Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv {L : Language}
    {M : Type*} [L.Structure M] [Nonempty M] {ι α : Type*} (a : ι → M)
    (σ : L[[ι]][[α]].Sentence) (x : α → M) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    σ ∈ (L[[ι]].completeTheory M).typeOf x ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))
        (Sum.elim a x) := by
  let : (constantsOn ι).Structure M := constantsOn.structure a
  -- The chosen expansion interprets the constant `i` as `a i`.
  have ha : (fun i => (L.con i : M)) = a := rfl
  rw [Theory.CompleteType.mem_typeOf]
  simpa only [Formula.Realize, ha] using
    (BoundedFormula.realize_constantsVarsEquiv (φ := Formula.equivSentence.symm σ) (v := x)
      (xs := default)).symm

/-- A structure whose complete theory has a complete type is nonempty. -/
theorem Theory.CompleteType.nonempty_structure {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} (p : (L.completeTheory M).CompleteType α) : Nonempty M := by
  obtain ⟨K⟩ := Theory.CompleteType.nonempty_iff.mp ⟨p⟩
  exact (elementarilyEquivalent_iff.2
    (realize_iff_of_model_completeTheory (L := L) M K)).nonempty

/-- Every finite subset of the `L`-formulas corresponding to a complete type in finitely many
variables over parameters `a : ι → M` is realized in `M`. -/
theorem Theory.CompleteType.exists_forall_realize_constantsVarsEquiv.{u, v, w₁, w₂, w₃}
    {L : Language.{u, v}} {M : Type w₁} [L.Structure M]
    {ι : Type w₂} {α : Type w₃} [Finite α] (a : ι → M) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ (p : (L[[ι]].completeTheory M).CompleteType α) {s : Finset (L.Formula (ι ⊕ α))},
      (s : Set (L.Formula (ι ⊕ α))) ⊆
        (fun σ : L[[ι]][[α]].Sentence =>
          BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)) ''
          (p : Set L[[ι]][[α]].Sentence) →
        ∃ x : α → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x) := by
  classical
  let : (constantsOn ι).Structure M := constantsOn.structure a
  intro p s hs
  have : Nonempty M := p.nonempty_structure
  obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
  obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf t ht
  refine ⟨x, fun φ hφ => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hφ
  exact (Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a σ x).1 (hx σ hσ)

/-- The complete theory of a subsingleton structure has at most one complete type in any set of
variables. -/
theorem Theory.CompleteType.subsingleton_of_subsingleton {L : Language} {M : Type*}
    [L.Structure M] [Subsingleton M] {α : Type*} :
    Subsingleton ((L.completeTheory M).CompleteType α) := by
  refine Subsingleton.intro fun p q => ?_
  have htype (r : (L.completeTheory M).CompleteType α) (hM : Nonempty M) :
      letI := hM
      r = (L.completeTheory M).typeOf fun _ => Classical.arbitrary M := by
    let := hM
    obtain ⟨N, x, hx⟩ := Theory.exists_modelType_is_realized_in _ r
    obtain ⟨e⟩ :=
      ((completeTheory.isComplete L M).models_elementarily_equivalent N
        M).symm.nonempty_equiv_of_subsingleton
    rw [← hx]
    refine SetLike.ext fun φ => ?_
    simp only [Theory.CompleteType.mem_typeOf]
    rw [show (fun _ : α => Classical.arbitrary M) = e.symm ∘ x from
      funext fun _ => Subsingleton.elim _ _]
    exact (StrongHomClass.realize_formula e.symm (Formula.equivSentence.symm φ) (v := x)).symm
  have hM : Nonempty M := p.nonempty_structure
  exact (htype p hM).trans (htype q hM).symm

section TypeCard

open scoped Cardinal

/-- The number of complete `α`-types over any theory `T` is at most
`2 ^ max ℵ₀ L[[α]].card`. -/
theorem Theory.CompleteType.card_le.{u, v, w₁} {L : Language.{u, v}} (T : L.Theory)
    (α : Type w₁) : #(T.CompleteType α) ≤ 2 ^ max ℵ₀ L[[α]].card := by
  have hSent : #L[[α]].Sentence ≤ max ℵ₀ L[[α]].card := by
    refine (Cardinal.mk_le_of_injective
      (f := Sigma.mk (0 : ℕ) (β := L[[α]].BoundedFormula Empty))
      (sigma_mk_injective (i := 0))).trans ?_
    refine BoundedFormula.card_le.trans ?_
    simp only [Cardinal.mk_empty, Cardinal.lift_zero, zero_add, Cardinal.lift_id']
    exact le_rfl
  refine (Cardinal.mk_le_of_injective SetLike.coe_injective).trans ?_
  rw [Cardinal.mk_set]
  exact Cardinal.power_le_power_left (by exact_mod_cast (show 2 ≠ 0 by decide)) hSent

/-- If `κ` is an infinite cardinal bounding both `L.card` and `#α`, then any theory `T` in `L`
has at most `2 ^ κ` complete `α`-types (after universe lifting). -/
theorem Theory.CompleteType.card_le_two_power.{u, v, w₁, w₂} {L : Language.{u, v}} (T : L.Theory)
    {α : Type w₂} {κ : Cardinal.{w₁}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w₁} L.card ≤ Cardinal.lift.{max u v} κ)
    (hα : Cardinal.lift.{w₁} #α ≤ Cardinal.lift.{w₂} κ) :
    Cardinal.lift.{w₁} #(T.CompleteType α) ≤ Cardinal.lift.{max u v w₂} (2 ^ κ) := by
  have hcard := lift_card_withConstants_le hκ hL hα
  have h := Cardinal.lift_le.{w₁}.2 (Theory.CompleteType.card_le T α)
  rw [Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_max, Cardinal.lift_aleph0] at h
  have hmax : max (ℵ₀ : Cardinal.{max u v w₁ w₂}) (Cardinal.lift.{w₁} L[[α]].card) ≤
      Cardinal.lift.{max u v w₂} κ :=
    max_le (Cardinal.aleph0_le_lift.2 hκ) hcard
  exact h.trans <|
    (Cardinal.power_le_power_left (by exact_mod_cast (show 2 ≠ 0 by decide)) hmax).trans_eq
      (by rw [Cardinal.lift_power, Cardinal.lift_ofNat])

/-- The total number of complete `α`-types over all `K₀`-tuples from any structure `M` is at
most `#M ^ κ` whenever `κ` is an infinite cardinal bounding `L.card`, `#K₀`, and `#α`. -/
theorem card_sigma_completeType_le.{u, v, w₁, w₂} {L : Language.{u, v}} {M : Type w₁}
    [L.Structure M] {K₀ : Type w₁} {α : Type w₂} {κ : Cardinal.{w₁}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w₁} L.card ≤ Cardinal.lift.{max u v} κ) (hK₀ : #K₀ ≤ κ)
    (hα : Cardinal.lift.{w₁} #α ≤ Cardinal.lift.{w₂} κ) :
    #(Σ a : K₀ → M,
      letI : (constantsOn K₀).Structure M := constantsOn.structure a
      (L[[K₀]].completeTheory M).CompleteType α) ≤ Cardinal.lift.{max u v w₂} (#M ^ κ) := by
  rcases isEmpty_or_nonempty M with hM | _
  · have : IsEmpty (Σ a : K₀ → M,
        letI : (constantsOn K₀).Structure M := constantsOn.structure a
        (L[[K₀]].completeTheory M).CompleteType α) := ⟨fun ⟨a, p⟩ => by
      let : (constantsOn K₀).Structure M := constantsOn.structure a
      exact absurd p.nonempty_structure (not_nonempty_iff.2 hM)⟩
    simp
  rcases subsingleton_or_nontrivial M with _ | hnt
  · have : ∀ a : K₀ → M, Subsingleton
        (letI : (constantsOn K₀).Structure M := constantsOn.structure a
         (L[[K₀]].completeTheory M).CompleteType α) := fun a =>
      letI : (constantsOn K₀).Structure M := constantsOn.structure a
      Theory.CompleteType.subsingleton_of_subsingleton
    have : Subsingleton (Σ a : K₀ → M,
        letI : (constantsOn K₀).Structure M := constantsOn.structure a
        (L[[K₀]].completeTheory M).CompleteType α) :=
      Sigma.fst_injective.subsingleton
    rw [Cardinal.mk_eq_one M, Cardinal.one_power, Cardinal.lift_one]
    exact Cardinal.le_one_iff_subsingleton.2 inferInstance
  have hsum : #(Σ a : K₀ → M,
      letI : (constantsOn K₀).Structure M := constantsOn.structure a
      (L[[K₀]].completeTheory M).CompleteType α) ≤
      Cardinal.sum fun _ : K₀ → M => Cardinal.lift.{max u v w₂} (2 ^ κ) := by
    rw [Cardinal.mk_sigma]; refine Cardinal.sum_le_sum _ _ fun a => ?_
    let : (constantsOn K₀).Structure M := constantsOn.structure a
    have hLK₀ : Cardinal.lift.{w₁} L[[K₀]].card ≤ Cardinal.lift.{max (max u w₁) v} κ := by
      simpa only [Cardinal.lift_id', Cardinal.lift_umax] using
        lift_card_withConstants_le hκ hL (Cardinal.lift_le.2 hK₀)
    have h := Theory.CompleteType.card_le_two_power (L[[K₀]].completeTheory M) hκ hLK₀ hα
    rw [Cardinal.lift_id'.{w₁, max (max (max u w₁) v) w₂}] at h
    exact h.trans_eq (congrFun Cardinal.lift_umax.{w₁, max u v w₂} _)
  have hpow : #(K₀ → M) ≤ #M ^ κ :=
    (by simpa only [Cardinal.lift_id] using Cardinal.mk_arrow K₀ M : #(K₀ → M) = #M ^ #K₀) ▸
      Cardinal.power_le_power_left (Cardinal.mk_ne_zero M) hK₀
  have h2pow : (2 : Cardinal.{w₁}) ^ κ ≤ #M ^ κ := Cardinal.power_le_power_right
    (Cardinal.two_le_iff_one_lt.2 (Cardinal.one_lt_iff_nontrivial.2 hnt))
  refine hsum.trans ?_
  rw [Cardinal.sum_const,
    show Cardinal.lift.{max (max u v w₂) w₁, w₁} #(K₀ → M) =
      Cardinal.lift.{max u v w₂, w₁} #(K₀ → M) from congrFun Cardinal.lift_umax.{w₁, max u v w₂} _,
    Cardinal.lift_lift,
    show Cardinal.lift.{max (max u v w₂) w₁, w₁} (2 ^ κ) =
      Cardinal.lift.{max u v w₂, w₁} (2 ^ κ) from congrFun Cardinal.lift_umax.{w₁, max u v w₂} _,
    ← Cardinal.lift_mul]
  exact Cardinal.lift_le.2
    (Cardinal.mul_le_of_le ((hκ.trans (Cardinal.cantor κ).le).trans h2pow) hpow h2pow)

end TypeCard

end FirstOrder.Language
