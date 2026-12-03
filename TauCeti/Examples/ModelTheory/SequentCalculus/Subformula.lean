/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.Subformula

/-!
# Examples: the subformula property of the sequent calculus `LK`

These examples exercise subformula instances and the subformula property, from a downstream
module through public statements only.

* For a unary relation `P` and a unary function `f`, one derivation without cuts of
  `⇒ ∃x (P(x) → P(f(x)))` uses the instances `P(x₀) → P(f(x₀))` and `P(f(x₀)) → P(f(f(x₀)))`.
  Neither is atomic nor a formula of the end sequent, and the terms `x₀` and `f(x₀)` do not occur
  in it; the subformula property places them among its subformula instances, since the property
  is about instances, not literal subformulas.
* With cuts the property fails: for an atomic `p`, a cut on `θ = ∀x P(x)` between derivations of
  `⇒ p → p, θ` and `θ ⇒ p → p` puts `θ` into a derivation of `⇒ p → p`, and `θ` is neither atomic
  nor a subformula instance of `p → p`.
-/

public section

universe u v

open FirstOrder FirstOrder.Language BoundedFormula TauCeti.SequentCalculus LKDerivation

variable {L : Language.{u, v}} (P : L.Relations 1)

/-! ### Instances at terms not in the end sequent -/

section Instances

variable (f : L.Functions 1)

-- `ψ` is the formula `P(x) → P(f(x))` with one bound position `x`.
variable (ψ : L.BoundedFormula ℕ 1) (hψ : ψ = (P.boundedFormula₁ &0).imp
  (P.boundedFormula₁ (f.apply₁ &0)))

-- Every instance `ψ[t]` of a formula `ψ` with one bound position is a subformula instance of
-- `∃x ψ`, that is of `¬∀x ¬ψ`; for `ψ = P(x) → P(f(x))` these are the formulas `P(t) → P(f(t))`.
example (t : L.Term ℕ) : IsSubformulaInstance {ψ.ex} (ψ.inst ![t]) :=
  (inst_not ψ ![t] ▸ (IsSubformulaInstance.mem rfl).impLeft.inst t).impLeft

include hψ

open Classical in
-- A derivation without cuts of `⇒ ∃x (P(x) → P(f(x)))`, of height `7`: right implication, left
-- universal at `x₀`, left implication, right implication on `P(x₀) → P(f(x₀))`, left universal at
-- `f(x₀)`, left implication, right implication on `P(f(x₀)) → P(f(f(x₀)))`, and the initial
-- sequent on `P(f(x₀))`. Its formulas include the instances at `x₀` and at `f(x₀)`, which are
-- neither atomic nor formulas of the end sequent, and which the subformula property places among
-- its subformula instances.
example : ∃ d : LKDerivation ∅ {ψ.ex}, d.cutRank = 0 ∧ d.height = 7 ∧
    ∀ t ∈ ({Term.var 0, f.apply₁ (Term.var 0)} : Set (L.Term ℕ)),
      ψ.inst ![t] ∈ d.formulas ∧ ¬(ψ.inst ![t]).IsAtomic ∧ ψ.inst ![t] ≠ ψ.ex ∧
        IsSubformulaInstance (↑(∅ : Finset (L.Formula ℕ)) ∪ ↑({ψ.ex} : Finset _))
          (ψ.inst ![t]) := by
  -- The consequent of the instance at `x₀` is the antecedent of the instance at `f(x₀)`.
  have hkey : (P.boundedFormula₁ (f.apply₁ (&0 : L.Term (ℕ ⊕ Fin 1)))).inst ![Term.var 0] =
      (P.boundedFormula₁ (&0 : L.Term (ℕ ⊕ Fin 1))).inst ![f.apply₁ (Term.var 0)] := by
    simp only [Relations.boundedFormula₁, inst_boundedFormula]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp only [Functions.apply₁, Term.subst, Matrix.cons_val_fin_one, Function.comp_apply,
      Sum.elim_inr]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  -- The membership proofs are stated so that their types are syntactically those the rules
  -- expect, which lets the equations for the cut rank, height and formulas of each rule rewrite.
  let d : LKDerivation ∅ {ψ.ex} :=
    impR ψ.not.all ⊥ (Finset.mem_singleton.2 rfl) <|
    allL ψ.not (Term.var 0) (Finset.mem_insert_self _ _) <|
    impL (ψ.inst ![Term.var 0]) ⊥ (by rw [inst_not]; exact Finset.mem_insert_self _ _)
      (impR ((P.boundedFormula₁ &0).inst ![Term.var 0])
        ((P.boundedFormula₁ (f.apply₁ &0)).inst ![Term.var 0])
        (by rw [hψ, inst_imp]; exact Finset.mem_insert_self _ _) <|
        allL ψ.not (f.apply₁ (Term.var 0)) (by simp only [Finset.mem_insert, true_or, or_true]) <|
        impL (ψ.inst ![f.apply₁ (Term.var 0)]) ⊥
          (by rw [inst_not]; exact Finset.mem_insert_self _ _)
          (impR ((P.boundedFormula₁ &0).inst ![f.apply₁ (Term.var 0)])
            ((P.boundedFormula₁ (f.apply₁ &0)).inst ![f.apply₁ (Term.var 0)])
            (by rw [hψ, inst_imp]; exact Finset.mem_insert_self _ _) <|
            ax ((P.boundedFormula₁ &0).inst ![f.apply₁ (Term.var 0)])
              (IsAtomic.inst (φ := P.boundedFormula₁ &0) (IsAtomic.rel _ _) _)
              (Finset.mem_insert_self _ _)
              (by rw [← hkey]; simp only [Finset.mem_insert, true_or, or_true]))
          (botL (Finset.mem_insert_self _ _)))
      (botL (Finset.mem_insert_self _ _))
  have hd : d.cutRank = 0 := by
    simp only [d, cutRank_impR, cutRank_allL, cutRank_impL, cutRank_ax, cutRank_botL, max_self]
  refine ⟨d, hd, by
    simp only [d, height_impR, height_allL, height_impL, height_ax, height_botL]; rfl,
    fun t ht => ?_⟩
  have hmem : ψ.inst ![t] ∈ d.formulas := by
    rcases ht with rfl | rfl <;>
    simp only [d, formulas_impR, formulas_allL, formulas_impL, formulas_ax, formulas_botL,
      Set.mem_union, Finset.mem_coe, Finset.mem_insert_self, true_or, or_true]
  have hat : ¬(ψ.inst ![t]).IsAtomic := fun h => h.ne_imp _ _ (by rw [hψ, inst_imp])
  refine ⟨hmem, hat, fun h => ?_, (d.subformula_property hd _ hmem).resolve_left hat⟩
  -- The instance has the depth of `ψ`, and `∃x ψ = ¬∀x ¬ψ` three more.
  simpa [depth_inst, depth_ex] using congrArg depth h

end Instances

/-! ### The property fails with cuts -/

section Cut

variable {p : L.Formula ℕ}

open Classical in
-- For an atomic `p`, a cut on `θ = ∀x P(x)` between `⇒ p → p, θ` and `θ ⇒ p → p` derives
-- `⇒ p → p` with cut rank `2`, and `θ` occurs in it although it is neither atomic nor a subformula
-- instance of `p → p`: the subformula instances of `p → p` are `p → p` and `p`.
example (hp : p.IsAtomic) :
    ∃ d : LKDerivation ∅ {p.imp p}, d.cutRank = 2 ∧ (P.boundedFormula₁ &0).all ∈ d.formulas ∧
      ¬((P.boundedFormula₁ &0).all : L.Formula ℕ).IsAtomic ∧
      ¬IsSubformulaInstance
        (↑(∅ : Finset (L.Formula ℕ)) ∪ ↑({p.imp p} : Finset _) : Set (L.Formula ℕ))
        (P.boundedFormula₁ &0).all := by
  let d₂ : LKDerivation (insert (P.boundedFormula₁ &0).all ∅) {p.imp p} :=
    impR p p (Finset.mem_singleton_self _) (ax p hp (Finset.mem_insert_self _ _)
      (Finset.mem_insert_self _ _))
  let d : LKDerivation ∅ {p.imp p} :=
    cut (P.boundedFormula₁ &0).all
      (impR p p (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (ax p hp (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _))) d₂
  -- Every subformula instance of `p → p` is `p → p` or `p`.
  have hsub (χ : L.Formula ℕ)
      (h : IsSubformulaInstance
        (↑(∅ : Finset (L.Formula ℕ)) ∪ ↑({p.imp p} : Finset _) : Set (L.Formula ℕ)) χ) :
      χ = p.imp p ∨ χ = p := by
    induction h with
    | mem h => exact .inl (by simpa using h)
    | @impLeft φ ψ _ ih =>
      rcases ih with h | h
      · exact .inr (imp.inj h).1
      · exact absurd h.symm (hp.ne_imp φ ψ)
    | @impRight φ ψ _ ih =>
      rcases ih with h | h
      · exact .inr (imp.inj h).2
      · exact absurd h.symm (hp.ne_imp φ ψ)
    | @inst φ t _ ih =>
      rcases ih with h | h
      · cases h
      · exact absurd (h ▸ hp) (not_all_isAtomic φ)
  refine ⟨d, ?_, ?_, not_all_isAtomic _, fun h => ?_⟩
  · simp only [d, d₂, cutRank_cut, cutRank_impR, cutRank_ax, max_self]
    simp [Relations.boundedFormula₁]
  · simp only [d, formulas_cut, Set.mem_union]
    exact .inr (d₂.coe_subset_formulas_left (Finset.mem_insert_self _ _))
  · rcases hsub _ h with h | h
    · cases h
    · exact not_all_isAtomic _ (h ▸ hp)

end Cut
