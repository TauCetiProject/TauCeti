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
(`FirstOrder.Language.BoundedFormula.realize_update_of_notMem_freeVarFinset`), and a formula with
free variables in `α ⊕ β` keeps its realization when its free variables of `α` are restricted to
the finitely many that occur free in it
(`FirstOrder.Language.BoundedFormula.restrictFreeVarLeft`,
`FirstOrder.Language.BoundedFormula.realize_restrictFreeVarLeft`): statements about formulas
with parameters indexed by a finite type extend to arbitrary parameter types.

`FirstOrder.Language.Term.realize_liftAt_self` and
`FirstOrder.Language.Term.realize_liftAt_one_snoc` simplify the realization of a term lifted past
trailing bound variables under `Sum.elim` and `Fin.snoc`.
`FirstOrder.Language.Term.realize_sumElim_relabel_inl`,
`FirstOrder.Language.Term.realize_sumElim_var_inl`, and
`FirstOrder.Language.Term.realize_liftSubst` express the valuation of substituted and
lifted-substitution terms under `Sum.elim`.

`FirstOrder.Language.Formula.realize_all` characterizes realization of a formula `∀'φ`, with `φ`
in one bound variable, as realization of `φ` at every value of the bound variable.

`FirstOrder.Language.Formula.boundedFormula_realize_relabel` characterizes realization of a
formula after its free variables are relabelled, some of them to free variables and the others to
bound variables of a context, as happens when a formula is substituted into a schema. It
generalizes Mathlib's `Formula.realize_relabel_sumInr`, which sends all free variables to bound
ones.

`FirstOrder.Language.Formula.realize_relabel_comp_of_leftInvOn` says that renaming the free
variables of a formula by a map with a left inverse on them does not change its truth value, when
the valuation is composed with the left inverse.

`FirstOrder.Language.Sentence.realize_relabel` says that a sentence read as a formula with free
variables holds under every assignment exactly when the sentence holds.

`FirstOrder.Language.Sentence.realize_alls` characterizes satisfaction of the universal closure
of a bounded formula with no free variables as realization at every tuple of bound variables, and
`FirstOrder.Language.Sentence.realize_exs` characterizes satisfaction of its existential closure
as realization at some tuple.

`FirstOrder.Language.Sentence.realize_ex_bdEqual_self_iff` says that a sentence `∃ x, t = t`,
such as `∃ x, x = x`, holds exactly in the nonempty structures.
`FirstOrder.Language.Sentence.realize_cardGe_two_iff` says that Mathlib's sentence
`Sentence.cardGe L 2`, asserting two distinct elements, holds exactly in the nontrivial structures.

`FirstOrder.Language.Formula.exists_forall_realize_of_forall_realize_imp` transfers satisfiability
of finite sets of formulas in finitely many additional variables `γ`: if every formula true at a
tuple `a : α → M` is true at a tuple `b : α → N`, then any finite set of formulas in those finitely
many additional variables `γ` that has a common solution over `a` has one over `b`.
`FirstOrder.Language.Formula.exists_forall_realize_image_relabel_of_forall_realize_imp` states the
relabelled form for a map `r : α → β`: if every formula true at `a : α → M` is true at
`b ∘ r : α → N`, then any set of formulas in finitely many additional variables `γ` that is
finitely satisfiable over `a` remains finitely satisfiable over `b` after relabelling its
parameters along `r`. This is how partial types in finitely many variables with parameters move
along elementary embeddings and along embeddings of substructures into models of a theory with
quantifier elimination.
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

section RestrictFreeVarLeft

variable {β : Type*} [DecidableEq α] [DecidableEq β]

/-- The bounded formula `φ` with free variables in `α ⊕ β`, its free variables of `α` restricted to
those that occur free in it, `φ.freeVarFinset.toLeft`, which form a finite type; the free variables
of `β` are kept. It is the analogue, for an arbitrary type `α`, of the restriction to finitely many
parameters that Mathlib builds inline in the proof of `Set.definable_iff_finitely_definable`. -/
def restrictFreeVarLeft {n : ℕ} (φ : L.BoundedFormula (α ⊕ β) n) :
    L.BoundedFormula (φ.freeVarFinset.toLeft ⊕ β) n :=
  φ.restrictFreeVar fun
    | ⟨.inl a, ha⟩ => .inl ⟨a, Finset.mem_toLeft.2 ha⟩
    | ⟨.inr b, _⟩ => .inr b

/-- Restricting the free variables of `α` of a bounded formula to those that occur free in it does
not change its realization. -/
@[simp]
theorem realize_restrictFreeVarLeft {n : ℕ} (φ : L.BoundedFormula (α ⊕ β) n) (v : α → M)
    (w : β → M) (xs : Fin n → M) :
    φ.restrictFreeVarLeft.Realize (Sum.elim (v ∘ (↑)) w) xs ↔ φ.Realize (Sum.elim v w) xs :=
  realize_restrictFreeVar _ fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl

/-- Restricting the free variables of `α` of a formula to those that occur free in it does not
change its realization. -/
@[simp]
theorem _root_.FirstOrder.Language.Formula.realize_restrictFreeVarLeft
    (φ : L.Formula (α ⊕ β)) (v : α → M) (w : β → M) :
    Formula.Realize φ.restrictFreeVarLeft (Sum.elim (v ∘ (↑)) w) ↔ φ.Realize (Sum.elim v w) :=
  BoundedFormula.realize_restrictFreeVarLeft φ v w default

end RestrictFreeVarLeft

end BoundedFormula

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

/-- Renaming the free variables of a formula `φ` by a map `g` with a left inverse `h` on them does
not change its truth value: the renamed formula holds at `v ∘ h` exactly when `φ` holds at `v`. -/
theorem Formula.realize_relabel_comp_of_leftInvOn {L : Language} {α β M : Type*} [L.Structure M]
    [DecidableEq α] {φ : L.Formula α} {g : α → β} {h : β → α}
    (hgh : Set.LeftInvOn h g φ.freeVarFinset) {v : α → M} :
    (φ.relabel g).Realize (v ∘ h) ↔ φ.Realize v := by
  rw [Formula.realize_relabel]
  exact BoundedFormula.realize_congr_freeVarFinset (fun a ha ↦ congrArg v (hgh ha)) _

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

/-- The sentence `Sentence.cardGe L 2`, asserting that there are two distinct elements, holds
exactly in the nontrivial structures. -/
theorem Sentence.realize_cardGe_two_iff {L : Language} {M : Type*} [L.Structure M] :
    M ⊨ Sentence.cardGe L 2 ↔ Nontrivial M := by
  rw [Sentence.realize_cardGe, Nat.cast_ofNat, Cardinal.two_le_iff_one_lt,
    Cardinal.one_lt_iff_nontrivial]

/-- If every formula true at `a : α → M` is true at `b : α → N`, then every finite set of formulas
in the further variables `γ` that is realized together over `a` is realized together over `b`. -/
theorem Formula.exists_forall_realize_of_forall_realize_imp {L : Language} {α γ M N : Type*}
    [L.Structure M] [L.Structure N] [Finite γ] {a : α → M} {b : α → N}
    (hab : ∀ φ : L.Formula α, φ.Realize a → φ.Realize b) (s : Finset (L.Formula (α ⊕ γ)))
    (hs : ∃ x : γ → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    ∃ y : γ → N, ∀ φ ∈ s, φ.Realize (Sum.elim b y) := by
  -- Apply `hab` to the existential closure of the conjunction of `s`.
  simpa using hab ((Formula.iInf fun φ : s => (φ : L.Formula (α ⊕ γ))).iExs γ) (by simpa using hs)

/-- If every formula true at `a : α → M` is true at `b ∘ r : α → N`, then any set of formulas `Φ`
in finitely many additional variables `γ` that is finitely satisfiable over `a` remains finitely
satisfiable over `b` after relabelling its parameters along `r : α → β` (every finite subset of
the relabelled image has a common realization in `N`). -/
theorem Formula.exists_forall_realize_image_relabel_of_forall_realize_imp {L : Language}
    {α β γ M N : Type*} [L.Structure M] [L.Structure N] [Finite γ] {a : α → M} {b : β → N}
    {r : α → β} (hab : ∀ φ : L.Formula α, φ.Realize a → φ.Realize (b ∘ r))
    {Φ : Set (L.Formula (α ⊕ γ))}
    (hΦ : ∀ t : Finset (L.Formula (α ⊕ γ)), ↑t ⊆ Φ →
      ∃ x : γ → M, ∀ φ ∈ t, φ.Realize (Sum.elim a x))
    (s : Finset (L.Formula (β ⊕ γ)))
    (hs : ↑s ⊆ Formula.relabel (Sum.map r id) '' Φ) :
    ∃ y : γ → N, ∀ φ ∈ s, φ.Realize (Sum.elim b y) := by
  classical
  obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
  obtain ⟨y, hy⟩ := Formula.exists_forall_realize_of_forall_realize_imp hab t (hΦ t ht)
  refine ⟨y, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ
  rw [Formula.realize_relabel, Sum.elim_comp_map]
  exact hy ψ hψ

end Language

end FirstOrder
