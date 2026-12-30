/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.Basic
import TauCeti.ModelTheory.Satisfiability

/-!
# Finite types in saturated structures

Saturation lets an assignment that preserves all formulas extend to one more parameter.
Iterating this extension realizes every complete type in finitely many variables over a small
parameter family. By compactness, it also realizes every finitely satisfiable partial type in
finitely many variables over that family.

In one variable, saturation is the same as realizing partial types, with formulas of `L` over
the parameters and one further variable: a `κ`-saturated structure realizes every finitely
satisfiable set of such formulas over fewer than `κ` parameters
(`FirstOrder.Language.IsSaturated.exists_realize`), and conversely a nonempty structure that does
so is `κ`-saturated (`FirstOrder.Language.IsSaturated.of_forall_exists_realize`).

The one-element extension is the type-realization argument used in Marker,
*Model Theory: An Introduction*, Lemma 4.3.17.
-/

public section

open scoped Cardinal

namespace FirstOrder.Language.IsSaturated

universe w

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
  classical
  let : (constantsOn ι).Structure M := constantsOn.structure a
  obtain ⟨x₀, -⟩ := hΦ ∅ (by simp)
  let : Nonempty M := ⟨x₀⟩
  let T := L[[ι]].completeTheory M
  let E : L[[ι]][[Unit]].Sentence ≃ L.Formula (ι ⊕ Unit) :=
    Formula.equivSentence.symm.trans BoundedFormula.constantsVarsEquiv
  -- By compactness the sentences corresponding to `Φ` lie in a complete type, which is realized.
  obtain ⟨N, z, hz⟩ := Theory.exists_modelType_forall_realize_of_finset (T := T)
    (Formula.equivSentence.symm '' (E.symm '' Φ)) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨t', ht', rfl⟩ := Finset.subset_set_image_iff.1 ht
      obtain ⟨x, hx⟩ := hΦ t' ht'
      refine ⟨Theory.ModelType.of T M, fun _ => x, fun ψ hψ => ?_⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hσ
      have hM : Formula.Realize (M := M) (Formula.equivSentence.symm (E.symm φ)) fun _ => x :=
        Theory.CompleteType.mem_typeOf.1
          ((Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a _ _).2
            (by simpa [E] using hx φ hφ))
      -- The carrier of `Theory.ModelType.of T M` is `M` by definition, with the same structure.
      exact hM
  obtain ⟨_, v, hv⟩ := h.realize a hι (T.typeOf z)
  refine ⟨v (), fun φ hφ => ?_⟩
  have hmem : E.symm φ ∈ T.typeOf v :=
    hv ▸ Theory.CompleteType.mem_typeOf.2 (hz _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩)
  simpa [E] using
    (Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a (E.symm φ) v).1 hmem

/-- **Saturation from realization of partial types.** A nonempty structure is `κ`-saturated if
every set of formulas in one variable with fewer than `κ` parameters that is finitely satisfiable
in it is realized in it. -/
theorem of_forall_exists_realize [Nonempty M]
    (h : ∀ {ι : Type w} (a : ι → M), Cardinal.mk ι < κ → ∀ Φ : Set (L.Formula (ι ⊕ Unit)),
      (∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
        ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) →
      ∃ y : M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a fun _ => y)) :
    L.IsSaturated κ M := by
  classical
  refine ⟨fun {ι} a hι p => ⟨inferInstance, ?_⟩⟩
  let : (constantsOn ι).Structure M := constantsOn.structure a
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
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨fun {ι} a _ p => ?_⟩
    let : (constantsOn ι).Structure M := constantsOn.structure a
    obtain ⟨K⟩ := Theory.CompleteType.nonempty_iff.mp ⟨p⟩
    have hKM : K ≅[L[[ι]]] M :=
      elementarilyEquivalent_iff.2 (realize_iff_of_model_completeTheory M K)
    exact absurd hKM.nonempty (not_nonempty_iff.2 hM)
  · refine of_forall_exists_realize fun {ι} a hι Φ hΦ => ?_
    have hlt : Cardinal.lift.{w} #ι < Cardinal.lift.{w'} κ :=
      (Cardinal.lift_strictMono hι).trans_le hκ
    obtain ⟨c, hc, hceq⟩ := Cardinal.lt_lift_iff.1 hlt
    induction c using Cardinal.inductionOn with | _ ι₀
    obtain ⟨e⟩ := Cardinal.lift_mk_eq'.1 hceq
    obtain ⟨y, hy⟩ := h.exists_realize (a ∘ e) hc (Formula.relabel (Sum.map e.symm id) '' Φ)
      fun s hs => by
        obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
        obtain ⟨x, hx⟩ := hΦ t ht
        refine ⟨x, fun ψ hψ => ?_⟩
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
        rw [Formula.realize_relabel]
        convert hx φ hφ using 2
        ext (_ | _) <;> simp
    refine ⟨y, fun φ hφ => ?_⟩
    have hφ' := hy _ ⟨φ, hφ, rfl⟩
    rw [Formula.realize_relabel] at hφ'
    convert hφ' using 2
    ext (_ | _) <;> simp

end FirstOrder.Language.IsSaturated
