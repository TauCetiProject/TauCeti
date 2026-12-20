/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Semantics
public import TauCeti.ModelTheory.Term.Substitution

/-!
# Realization of first-order terms and closed formulas

`FirstOrder.Language.Term.realize_congr_varFinsetLeft` says that a term over `α ⊕ β` has the same
realization under two valuations of `α` that agree on the variables `Term.varFinsetLeft` it
mentions. It is derived from Mathlib's `Term.realize_restrictVarLeft'`, since Mathlib has no
direct congruence lemma of this form. In the same way,
`FirstOrder.Language.BoundedFormula.realize_congr_freeVarFinset` says that a bounded formula has
the same realization under two valuations that agree on its free variables
`BoundedFormula.freeVarFinset`; it is derived from Mathlib's
`BoundedFormula.realize_restrictFreeVar'`. In particular, changing a valuation at a variable that
is not free does not change the realization
(`FirstOrder.Language.BoundedFormula.realize_update_of_notMem_freeVarFinset`).

`FirstOrder.Language.Term.realize_liftAt_self` and
`FirstOrder.Language.Term.realize_liftAt_one_snoc` simplify the realization of a term lifted past
trailing bound variables under `Sum.elim` and `Fin.snoc`.
`FirstOrder.Language.Term.realize_sumElim_relabel_inl`,
`FirstOrder.Language.Term.realize_sumElim_var_inl`, and
`FirstOrder.Language.Term.realize_liftSubst` express the valuation of substituted and
lifted-substitution terms under `Sum.elim`.

`FirstOrder.Language.Formula.realize_iff_of_forall_finset` says that two parameter families agree
on all formulas once they agree on all formulas over every finite subfamily, since a formula has
finitely many free variables.

`FirstOrder.Language.Formula.realize_all` characterizes realization of a formula `∀'φ`, with `φ`
in one bound variable, as realization of `φ` at every value of the bound variable.

`FirstOrder.Language.Formula.boundedFormula_realize_relabel` characterizes realization of a
formula after its free variables are relabelled, some of them to free variables and the others to
bound variables of a context, as happens when a formula is substituted into a schema. It
generalizes Mathlib's `Formula.realize_relabel_sumInr`, which sends all free variables to bound
ones.

`FirstOrder.Language.Sentence.realize_relabel` says that a sentence read as a formula with free
variables holds under every assignment exactly when the sentence holds.

`FirstOrder.Language.Sentence.realize_alls` characterizes satisfaction of the universal closure
of a bounded formula with no free variables as realization at every tuple of bound variables, and
`FirstOrder.Language.Sentence.realize_exs` characterizes satisfaction of its existential closure
as realization at some tuple.

`FirstOrder.Language.Sentence.realize_ex_bdEqual_self_iff` says that a sentence `∃ x, t = t`,
such as `∃ x, x = x`, holds exactly in the nonempty structures.
-/

public section

namespace FirstOrder

namespace Language

namespace Term

variable {L : Language} {α β M : Type*} [L.Structure M]

/-- A term over `α ⊕ β` has the same realization under two valuations of `α` that agree on the
variables `Term.varFinsetLeft` of `α` it mentions. -/
theorem realize_congr_varFinsetLeft [DecidableEq α] {t : L.Term (α ⊕ β)} {v v' : α → M}
    (h : Set.EqOn v v' t.varFinsetLeft) (xs : β → M) :
    t.realize (Sum.elim v xs) = t.realize (Sum.elim v' xs) := by
  rw [← realize_restrictVarLeft' subset_rfl (v := v),
    ← realize_restrictVarLeft' subset_rfl (v := v'), ← Set.domRestrict_eq, ← Set.domRestrict_eq,
    Set.domRestrict_eq_domRestrict_iff.2 h]

/-- Lifting a term over `α ⊕ Fin n` by `k` at position `n` restricts the trailing bound-variable
valuation along `Fin.castAdd k`. -/
@[simp high]
theorem realize_liftAt_self {n k : ℕ} {t : L.Term (α ⊕ Fin n)} {v : α → M}
    {xs : Fin (n + k) → M} :
    (t.liftAt k n).realize (Sum.elim v xs) = t.realize (Sum.elim v (xs ∘ Fin.castAdd k)) := by
  rw [realize_liftAt]
  congr 1
  ext (a | i)
  · rfl
  · simp

/-- Lifting a term over `α ⊕ Fin n` by `1` at position `n` ignores the newly appended bound
variable `x` in `Fin.snoc xs x`. -/
@[simp high + 1]
theorem realize_liftAt_one_snoc {n : ℕ} {t : L.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M}
    {x : M} :
    (t.liftAt 1 n).realize (Sum.elim v (Fin.snoc xs x)) = t.realize (Sum.elim v xs) := by
  rw [liftAt_one_self, realize_relabel, Sum.elim_comp_map, Function.comp_id,
    Fin.snoc_comp_castSucc]

/-- Realizing a free-variable substitution `σ` lifted past `γ` bound positions agrees with
evaluating `σ` under `v` on the left summand and keeping `xs` on the right. -/
theorem realize_sumElim_relabel_inl {γ : Type*} (σ : α → L.Term β) (v : β → M) (xs : γ → M) :
    (fun x : α ⊕ γ =>
        (Sum.elim (relabel Sum.inl ∘ σ) (var ∘ Sum.inr) x).realize (Sum.elim v xs)) =
      Sum.elim (fun a => (σ a).realize v) xs := by
  funext x
  rcases x with a | i <;> simp

/-- Realizing a bound-variable substitution `σ` that keeps free variables unchanged gives `v` on
free variables and the realized terms of `σ` on bound positions. -/
theorem realize_sumElim_var_inl {γ δ : Type*} (σ : γ → L.Term (α ⊕ δ)) (v : α → M)
    (xs : δ → M) :
    (fun a : α ⊕ γ => (Sum.elim (var ∘ Sum.inl) σ a).realize (Sum.elim v xs)) =
      Sum.elim v fun i => (σ i).realize (Sum.elim v xs) := by
  funext a
  cases a <;> rfl

/-- Realizing a lifted bound substitution `liftSubst σ` at an extended valuation `Fin.snoc xs y`
appends `y` to the realized terms of `σ` at `xs`. -/
theorem realize_liftSubst {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (v : α → M)
    (xs : Fin k → M) (y : M) :
    (fun i => (liftSubst σ i).realize (Sum.elim v (Fin.snoc xs y))) =
      Fin.snoc (fun i => (σ i).realize (Sum.elim v xs)) y := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [Sum.elim_comp_map]

end Term

namespace BoundedFormula

variable {L : Language} {α M : Type*} [L.Structure M]

/-- A bounded formula has the same realization under two valuations that agree on its free
variables `BoundedFormula.freeVarFinset`. -/
theorem realize_congr_freeVarFinset [DecidableEq α] {n : ℕ} {φ : L.BoundedFormula α n}
    {v v' : α → M} (h : Set.EqOn v v' φ.freeVarFinset) (xs : Fin n → M) :
    φ.Realize v xs ↔ φ.Realize v' xs := by
  rw [← realize_restrictFreeVar' subset_rfl (v := v),
    ← realize_restrictFreeVar' subset_rfl (v := v')]
  rw [show v ∘ Subtype.val = v' ∘ Subtype.val from funext fun x => h x.property]

/-- Changing a valuation at a variable that does not occur free in a bounded formula does not
change its realization. -/
theorem realize_update_of_notMem_freeVarFinset [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} {a : α} (ha : a ∉ φ.freeVarFinset) (v : α → M) (m : M)
    (xs : Fin n → M) : φ.Realize (Function.update v a m) xs ↔ φ.Realize v xs :=
  realize_congr_freeVarFinset (fun x hx => Function.update_of_ne
    (fun hxa : x = a => ha (hxa ▸ hx)) m v) xs

end BoundedFormula

/-- Two parameter families agree on all formulas once they agree on all formulas over every
finite subfamily, since a formula has finitely many free variables. -/
theorem Formula.realize_iff_of_forall_finset {L : Language} {ι M N : Type*} [L.Structure M]
    [L.Structure N] {a : ι → N} {b : ι → M}
    (h : ∀ (s : Finset ι) (φ : L.Formula s), φ.Realize (a ∘ (↑)) ↔ φ.Realize (b ∘ (↑)))
    (φ : L.Formula ι) : φ.Realize a ↔ φ.Realize b := by
  classical
  have := h φ.freeVarFinset (φ.restrictFreeVar id)
  unfold Formula.Realize at this ⊢
  rwa [BoundedFormula.realize_restrictFreeVar (f := id) (v := a ∘ Subtype.val) a fun _ => rfl,
    BoundedFormula.realize_restrictFreeVar (f := id) (v := b ∘ Subtype.val) b fun _ => rfl]
    at this

/-- A formula `∀'φ`, with `φ` in one bound variable, holds exactly when `φ` holds at every value
of the bound variable. -/
@[simp]
theorem Formula.realize_all {L : Language} {α M : Type*} [L.Structure M]
    {φ : L.BoundedFormula α 1} {v : α → M} : Formula.Realize φ.all v ↔ ∀ a, φ.Realize v ![a] := by
  rw [Formula.Realize, BoundedFormula.realize_all, Subsingleton.elim default ![] ]
  simp

/-- A formula whose free variables are relabelled by `g : α → β ⊕ Fin n`, sending some of them to
free variables of `β` and the others to bound variables of a context of `n` bound variables, holds
exactly when the formula holds at the valuation `Sum.elim v xs ∘ g`. This generalizes Mathlib's
`Formula.realize_relabel_sumInr`, which sends every free variable to a bound one, to relabellings
that keep some variables free and place the others arbitrarily. -/
@[simp high]
theorem Formula.boundedFormula_realize_relabel {L : Language} {α β M : Type*} [L.Structure M]
    {n : ℕ} (φ : L.Formula α) (g : α → β ⊕ Fin n) {v : β → M} {xs : Fin n → M} :
    (BoundedFormula.relabel (k := 0) g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  exact Formula.boundedFormula_realize_eq_realize _ _ _

/-- A sentence, read as a formula with free variables in `α`, holds under an assignment exactly
when the sentence holds. -/
theorem Sentence.realize_relabel {L : Language} {α M : Type*} [L.Structure M] (φ : L.Sentence)
    (v : α → M) : (φ.relabel Empty.elim : L.Formula α).Realize v ↔ M ⊨ φ := by
  rw [Formula.realize_relabel, Sentence.Realize, Subsingleton.elim (v ∘ Empty.elim) default]

/-- A universally closed sentence holds iff its body holds at every tuple. -/
@[simp]
theorem Sentence.realize_alls {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) :
    M ⊨ φ.alls ↔ ∀ a : Fin n → M, φ.Realize Empty.elim a := by
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_alls]

/-- An existentially closed sentence holds iff its body holds at some tuple. -/
@[simp]
theorem Sentence.realize_exs {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) :
    M ⊨ φ.exs ↔ ∃ a : Fin n → M, φ.Realize Empty.elim a := by
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_exs]

/-- For every term `t` in one bound variable, the sentence `∃ x, t(x) = t(x)` holds exactly in
the nonempty structures. The case `t = x` is the sentence `∃ x, x = x`. -/
@[simp]
theorem Sentence.realize_ex_bdEqual_self_iff {L : Language} {M : Type*} [L.Structure M]
    (t : L.Term (Empty ⊕ Fin 1)) : M ⊨ (∃' (t =' t) : L.Sentence) ↔ Nonempty M := by
  simp [Sentence.Realize, Formula.Realize]

section FormulaAgreement

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

/-- Agreement of a map `g` with the inclusion of `S` on all formulas follows from agreement on
sets containing each finite part of `S`. -/
theorem Formula.realize_iff_of_forall_finset_subset {S : Set N} {g : N → M}
    (h : ∀ s : Finset S, ∃ T : Set N, (∀ x ∈ s, (x : N) ∈ T) ∧
      ∀ φ : L.Formula T, φ.Realize ((↑) : T → N) ↔ φ.Realize (g ∘ (↑)))
    (φ : L.Formula S) : φ.Realize ((↑) : S → N) ↔ φ.Realize (g ∘ (↑)) := by
  refine Formula.realize_iff_of_forall_finset (fun s ψ => ?_) φ
  obtain ⟨T, hsT, hT⟩ := h s
  let f : s → T := fun x => ⟨x.val.val, hsT x.val x.property⟩
  exact (Formula.realize_relabel (g := f)).symm.trans
    ((hT (ψ.relabel f)).trans (Formula.realize_relabel (g := f)))

/-- Over no parameters, every map agrees with the inclusion on all formulas, by elementary
equivalence. -/
theorem ElementarilyEquivalent.realize_formula_iff_of_empty (hNM : N ≅[L] M) (g : N → M)
    (φ : L.Formula (∅ : Set N)) : φ.Realize ((↑) : (∅ : Set N) → N) ↔ φ.Realize (g ∘ (↑)) := by
  have := hNM.realize_sentence (φ.relabel (isEmptyElim : (∅ : Set N) → Empty))
  simp only [Sentence.Realize, Formula.realize_relabel] at this
  convert this using 2 <;> exact Subsingleton.elim _ _

/-- Agreement over `S` together with one more element `n` gives agreement over every set
contained in `S ∪ {n}`. -/
theorem Formula.realize_iff_of_subset_insert {S T : Set N} {n : N} {g : N → M}
    (hT : ∀ x ∈ T, x ∈ S ∨ x = n)
    (h : ∀ φ : L.Formula (S ⊕ Unit), φ.Realize (Sum.elim (↑) fun _ => n) ↔
      φ.Realize (Sum.elim (g ∘ (↑)) fun _ => g n))
    (φ : L.Formula T) : φ.Realize ((↑) : T → N) ↔ φ.Realize (g ∘ (↑)) := by
  classical
  let f : T → S ⊕ Unit := fun x =>
    if hx : x.val ∈ S then Sum.inl ⟨x.val, hx⟩ else Sum.inr ()
  have hf : ∀ x, Sum.elim ((↑) : S → N) (fun _ => n) (f x) = x.val := fun x => by
    by_cases hx : x.val ∈ S
    · simp [f, hx]
    · simp [f, hx, ((hT x.val x.property).resolve_left hx).symm]
  have hgf : Sum.elim (g ∘ ((↑) : S → N)) (fun _ : Unit => g n) =
      g ∘ Sum.elim (↑) fun _ : Unit => n := by
    funext x; cases x <;> rfl
  have := h (φ.relabel f)
  rw [Formula.realize_relabel, Formula.realize_relabel, hgf] at this
  convert this using 2 <;> funext x <;> simp [hf]

end FormulaAgreement

end Language

end FirstOrder
