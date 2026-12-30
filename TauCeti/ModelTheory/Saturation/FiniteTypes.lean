/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.Basic
import TauCeti.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Semantics

/-!
# Finite types in saturated structures

Saturation lets an assignment that preserves all formulas extend to one more parameter.
Iterating this extension realizes every complete type in finitely many variables over a small
parameter family. By compactness, it also realizes every finitely satisfiable partial type in
finitely many variables over that family.

In one variable, saturation is the same as realizing partial types, with formulas of `L` over
the parameters and one further variable: a `κ`-saturated structure realizes every finitely
satisfiable set of such formulas over fewer than `κ` parameters
(`FirstOrder.Language.IsSaturated.exists_realize`), and conversely any structure that does
so is `κ`-saturated (`FirstOrder.Language.IsSaturated.of_forall_exists_realize`).
Over a finite structure every finitely satisfiable partial type in finitely many variables is
already realized in the structure itself (`FirstOrder.Language.exists_realize_of_finite`), and in
any structure a finitely satisfiable partial type extends to a complete type over the same
parameters (`FirstOrder.Language.exists_completeType_of_forall_finset`).

The one-element extension is the type-realization argument used in Marker,
*Model Theory: An Introduction*, Lemma 4.3.17.
-/

public section

open scoped Cardinal

namespace FirstOrder.Language

universe w

/-- Over a finite structure, every finitely satisfiable set of formulas in finitely many variables
over an arbitrary parameter family is realized in the structure itself. -/
theorem exists_realize_of_finite {L : Language} {M : Type*} [L.Structure M] [Finite M]
    {ι γ : Type*} [Finite γ] (a : ι → M) (Φ : Set (L.Formula (ι ⊕ γ)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ γ)), ↑s ⊆ Φ →
      ∃ x : γ → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    ∃ y : γ → M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a y) := by
  classical
  by_contra! h
  choose φ hφ hfail using h
  have : Fintype (γ → M) := Fintype.ofFinite (γ → M)
  obtain ⟨x, hx⟩ := hΦ (Finset.univ.image φ) fun ψ hψ => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hψ
    exact hφ m
  exact hfail x (hx (φ x) (Finset.mem_image_of_mem _ (Finset.mem_univ x)))

/-- Every finitely satisfiable set of formulas in a nonempty family of variables over parameters
`a : ι → M` extends to a complete type over the complete theory of `M` expanded by constants for
the parameters. -/
theorem exists_completeType_of_forall_finset {L : Language} {M : Type*} [L.Structure M]
    {ι γ : Type*} [Nonempty γ] (a : ι → M) (Φ : Set (L.Formula (ι ⊕ γ)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ γ)), ↑s ⊆ Φ →
      ∃ x : γ → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∃ p : (L[[ι]].completeTheory M).CompleteType γ,
      ∀ φ ∈ Φ, Formula.equivSentence
        (BoundedFormula.constantsVarsEquiv.symm φ : L[[ι]].Formula γ) ∈ p := by
  classical
  let : (constantsOn ι).Structure M := constantsOn.structure a
  obtain ⟨x₀, -⟩ := hΦ ∅ (by simp)
  let : Nonempty M := ⟨x₀ (Classical.arbitrary γ)⟩
  let T := L[[ι]].completeTheory M
  let toF : L.Formula (ι ⊕ γ) → L[[ι]].Formula γ := BoundedFormula.constantsVarsEquiv.symm
  obtain ⟨N, z, hz⟩ := Theory.exists_modelType_forall_realize_of_finset (T := T) (toF '' Φ)
    fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := hΦ t ht
      refine ⟨Theory.ModelType.of T M, x, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      exact (BoundedFormula.realize_constantsVarsEquiv_symm (L := L) (α := ι) (M := M)).2 (hx φ hφ)
  exact ⟨T.typeOf z, fun φ hφ => Theory.CompleteType.formula_mem_typeOf.2 (hz _ ⟨φ, hφ, rfl⟩)⟩

namespace IsSaturated

variable {L : Language} {κ : Cardinal.{w}} {M N : Type*}
  [L.Structure M] [L.Structure N]

/-- If two small parameter assignments agree on all formulas, then any further element on the
source side has a match on the saturated side so that the extended assignments still agree. -/
theorem exists_realize_formula_iff_sum_unit (h : L.IsSaturated κ M)
    {ι : Type w} {a : ι → N} {b : ι → M} (hι : Cardinal.mk ι < κ)
    (hab : ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) (x : N) :
    ∃ y : M, ∀ φ : L.Formula (ι ⊕ Unit),
      φ.Realize (Sum.elim a (fun _ => x)) ↔ φ.Realize (Sum.elim b (fun _ => y)) := by
  let : (constantsOn ι).Structure N := constantsOn.structure a
  let : (constantsOn ι).Structure M := constantsOn.structure b
  have hNM : N ≅[L[[ι]]] M := elementarilyEquivalent_iff.2 fun σ =>
    (Formula.realize_equivSentence_symm N σ a).symm.trans
      ((hab (Formula.equivSentence.symm σ)).trans (Formula.realize_equivSentence_symm M σ b))
  let : Nonempty N := ⟨x⟩
  let : N ⊨ L[[ι]].completeTheory M := hNM.symm.theory_model
  let p := (L[[ι]].completeTheory M).typeOf (fun _ : Unit => x)
  obtain ⟨hM, v, hv⟩ := h.realize b hι p
  let : Nonempty M := hM
  refine ⟨v (), fun φ => ?_⟩
  let ψ : L[[ι]].Formula Unit := BoundedFormula.constantsVarsEquiv.symm φ
  have hψ : ψ.Realize (fun _ : Unit => x) ↔ ψ.Realize v := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := L[[ι]].completeTheory M),
      ← Theory.CompleteType.formula_mem_typeOf (T := L[[ι]].completeTheory M), hv]
  have hv' : (fun _ : Unit => v ()) = v := funext fun i => congrArg v (Subsingleton.elim () i)
  rw [hv']
  -- In the chosen expansions the constant indexed by i is interpreted by a i or b i.
  have ha : (fun i => (L.con i : N)) = a := rfl
  have hb : (fun i => (L.con i : M)) = b := rfl
  have hn : φ.Realize (Sum.elim a (fun _ => x)) ↔ ψ.Realize (fun _ => x) := by
    simpa only [ψ, _root_.Equiv.apply_symm_apply, Formula.Realize, ha] using
      (BoundedFormula.realize_constantsVarsEquiv (φ := ψ) (v := fun _ : Unit => x) (xs := default))
  have hm : φ.Realize (Sum.elim b v) ↔ ψ.Realize v := by
    simpa only [ψ, _root_.Equiv.apply_symm_apply, Formula.Realize, hb] using
      (BoundedFormula.realize_constantsVarsEquiv (φ := ψ) (v := v) (xs := default))
  exact hn.trans (hψ.trans hm.symm)

/-- A small parameter assignment into a saturated structure can match any finite extension
of the source assignment. -/
private theorem exists_realize_formula_iff_sum_fin (h : L.IsSaturated κ M)
    (hκ : ℵ₀ ≤ κ) {ι : Type w} {a : ι → N} {b : ι → M} (hι : Cardinal.mk ι < κ)
    (hab : ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) {n : ℕ} (x : Fin n → N) :
    ∃ y : Fin n → M, ∀ φ : L.Formula (ι ⊕ Fin n),
      φ.Realize (Sum.elim a x) ↔ φ.Realize (Sum.elim b y) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun φ => ?_⟩
    have ha : a ∘ (Fin.elim0 : Fin 0 → ι) = x := Subsingleton.elim _ _
    have hb : b ∘ (Fin.elim0 : Fin 0 → ι) = Fin.elim0 := Subsingleton.elim _ _
    simpa only [Formula.realize_relabel, Sum.comp_elim, Function.comp_id, ha, hb] using
      hab (φ.relabel (Sum.elim id Fin.elim0))
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (Fin.init x)
    have hsmall : Cardinal.mk (ι ⊕ Fin n) < κ := by
      rw [Cardinal.mk_sum, Cardinal.lift_uzero, Cardinal.lift_mk_fin]
      exact Cardinal.add_lt_of_lt hκ hι (Cardinal.natCast_lt_aleph0.trans_le hκ)
    obtain ⟨z, hz⟩ := h.exists_realize_formula_iff_sum_unit hsmall hy (x (Fin.last n))
    let f : ι ⊕ Fin (n + 1) → (ι ⊕ Fin n) ⊕ Unit :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.lastCases (Sum.inr ()) (Sum.inl ∘ Sum.inr))
    refine ⟨Fin.snoc y z, fun φ => ?_⟩
    have hφ := hz (φ.relabel f)
    simp only [Formula.realize_relabel] at hφ
    convert hφ using 2 <;>
      funext i <;> rcases i with i | i
    all_goals first | rfl | induction i using Fin.lastCases <;> simp [f, Fin.init]

/-- Every complete type in finitely many variables over fewer than `κ` named parameters is
realized in a `κ`-saturated structure when `κ` is infinite. -/
theorem realize_fin [Nonempty M] (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ)
    {ι : Type w} (a : ι → M) (hι : Cardinal.mk ι < κ) {n : ℕ} :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ p : (L[[ι]].completeTheory M).CompleteType (Fin n),
      ∃ y : Fin n → M, (L[[ι]].completeTheory M).typeOf y = p := by
  let : (constantsOn ι).Structure M := constantsOn.structure a
  intro p
  obtain ⟨N', x, hx⟩ := Theory.exists_modelType_is_realized_in _ p
  let : L.Structure N' := (L.lhomWithConstants ι).reduct N'
  let c : ι → N' := fun i => (L.con i : N')
  have hNM : N' ≅[L[[ι]]] M :=
    (completeTheory.isComplete _ M).models_elementarily_equivalent N' M
  have hac (φ : L.Formula ι) : φ.Realize c ↔ φ.Realize a :=
    (Formula.realize_equivSentence N' φ).symm.trans
      ((hNM.realize_sentence _).trans (Formula.realize_equivSentence M φ))
  obtain ⟨y, hy⟩ := h.exists_realize_formula_iff_sum_fin hκ hι hac x
  refine ⟨y, Eq.trans (SetLike.ext fun σ => ?_) hx⟩
  simp only [Theory.CompleteType.mem_typeOf]
  let φ := Formula.equivSentence.symm σ
  exact BoundedFormula.realize_constantsVarsEquiv.symm.trans
    ((hy (BoundedFormula.constantsVarsEquiv φ)).symm.trans
      BoundedFormula.realize_constantsVarsEquiv)

/-- Every finitely satisfiable partial type in finitely many variables over fewer than `κ` named
parameters is realized in a `κ`-saturated structure when `κ` is infinite. -/
theorem realize_partial_fin (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ)
    {ι : Type w} (a : ι → M) (hι : Cardinal.mk ι < κ) {n : ℕ} :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ (Φ : Set (L[[ι]].Formula (Fin n))),
      (∀ s : Finset (L[[ι]].Formula (Fin n)), ↑s ⊆ Φ →
        ∃ x : Fin n → M, ∀ φ ∈ s, φ.Realize x) →
      ∃ y : Fin n → M, ∀ φ ∈ Φ, φ.Realize y := by
  let : (constantsOn ι).Structure M := constantsOn.structure a
  intro Φ hΦ
  cases n with
  | zero =>
    refine ⟨Fin.elim0, fun φ hφ => ?_⟩
    obtain ⟨x, hx⟩ := hΦ {φ} (by simpa using hφ)
    exact Subsingleton.elim x Fin.elim0 ▸ hx φ (Finset.mem_singleton_self φ)
  | succ n =>
    obtain ⟨v, _⟩ := hΦ ∅ (by simp)
    let : Nonempty M := ⟨v 0⟩
    obtain ⟨N', x, hx⟩ := Theory.exists_modelType_forall_realize_of_finset
      (T := L[[ι]].completeTheory M) Φ fun s hs => by
        obtain ⟨v, hv⟩ := hΦ s hs
        exact ⟨Theory.ModelType.of _ M, v, hv⟩
    obtain ⟨y, hy⟩ := h.realize_fin hκ a hι ((L[[ι]].completeTheory M).typeOf x)
    exact ⟨y, fun φ hφ => Theory.CompleteType.formula_mem_typeOf.mp
      (hy ▸ Theory.CompleteType.formula_mem_typeOf.mpr (hx φ hφ))⟩

/-- A `κ`-saturated structure realizes every finitely satisfiable set of formulas in one variable
with fewer than `κ` parameters. -/
theorem exists_realize (h : L.IsSaturated κ M) {ι : Type w} (a : ι → M)
    (hι : Cardinal.mk ι < κ) (Φ : Set (L.Formula (ι ⊕ Unit)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
      ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) :
    ∃ y : M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a fun _ => y) := by
  let : (constantsOn ι).Structure M := constantsOn.structure a
  obtain ⟨p, hp⟩ := exists_completeType_of_forall_finset (γ := Unit) a Φ fun s hs =>
    let ⟨x, hx⟩ := hΦ s hs; ⟨fun _ => x, hx⟩
  obtain ⟨hM, v, hv⟩ := h.realize a hι p
  let : Nonempty M := hM
  refine ⟨v (), fun φ hφ => ?_⟩
  have hmem :
      Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm φ : L[[ι]].Formula Unit) ∈
        (L[[ι]].completeTheory M).typeOf v :=
    hv ▸ hp φ hφ
  have hv' : (fun _ : Unit => v ()) = v := funext fun u => congrArg v (Subsingleton.elim () u)
  rw [hv']
  exact (BoundedFormula.realize_constantsVarsEquiv_symm (L := L) (α := ι) (M := M)).1
    (Theory.CompleteType.formula_mem_typeOf.1 hmem)

/-- **Saturation from realization of partial types.** A structure is `κ`-saturated if every set of
formulas in one variable with fewer than `κ` parameters that is finitely satisfiable in it is
realized in it. -/
theorem of_forall_exists_realize
    (h : ∀ {ι : Type w} (a : ι → M), Cardinal.mk ι < κ → ∀ Φ : Set (L.Formula (ι ⊕ Unit)),
      (∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
        ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) →
      ∃ y : M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a fun _ => y)) :
    L.IsSaturated κ M := by
  classical
  refine ⟨fun {ι} a hι p => ?_⟩
  let : (constantsOn ι).Structure M := constantsOn.structure a
  obtain ⟨K⟩ := Theory.CompleteType.nonempty_iff.mp ⟨p⟩
  have hM : Nonempty M :=
    (elementarilyEquivalent_iff.2
      (realize_iff_of_model_completeTheory (L := L[[ι]]) M K)).nonempty
  let : Nonempty M := hM
  refine ⟨hM, ?_⟩
  let E : L[[ι]][[Unit]].Sentence ≃ L.Formula (ι ⊕ Unit) :=
    Formula.equivSentence.symm.trans BoundedFormula.constantsVarsEquiv
  -- The formulas of the type are finitely satisfiable, so they are realized; a complete type
  -- contained in the type of an element is that type.
  obtain ⟨y, hy⟩ := h a hι (E '' (p : Set L[[ι]][[Unit]].Sentence)) fun s hs => by
    obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
    obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf t ht
    refine ⟨x (), fun φ hφ => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hφ
    exact (Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a σ x).1 (hx σ hσ)
  exact ⟨fun _ => y, (Theory.CompleteType.eq_of_subset fun σ hσ =>
    (Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a σ _).2
      (hy _ ⟨σ, hσ, rfl⟩)).symm⟩

/-- A `κ`-saturated structure is saturated at any smaller cardinal bound, across universes. -/
theorem mono_lift.{w'} {κ' : Cardinal.{w'}} (h : L.IsSaturated κ M)
    (hκ : Cardinal.lift.{w} κ' ≤ Cardinal.lift.{w'} κ) :
    L.IsSaturated κ' M := by
  classical
  refine of_forall_exists_realize fun {ι} a hι Φ hΦ => ?_
  have hlt : Cardinal.lift.{w} #ι < Cardinal.lift.{w'} κ :=
    (Cardinal.lift_strictMono hι).trans_le hκ
  have : Small.{w} ι := Cardinal.small_of_lift_mk_le_lift hlt.le
  let e : Shrink.{w} ι ≃ ι := (equivShrink ι).symm
  have he : #(Shrink.{w} ι) < κ := Cardinal.lift_lt.1 (by rwa [Cardinal.lift_mk_shrink' ι])
  obtain ⟨y, hy⟩ := h.exists_realize (a ∘ e) he (Formula.relabel (Sum.map e.symm id) '' Φ)
    fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := hΦ t ht
      refine ⟨x, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, e.self_comp_symm,
        Function.comp_id]
      exact hx φ hφ
  refine ⟨y, fun φ hφ => ?_⟩
  have hφ' := hy _ ⟨φ, hφ, rfl⟩
  rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, e.self_comp_symm,
    Function.comp_id] at hφ'

end IsSaturated

end FirstOrder.Language
