/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.FiniteTypes
public import TauCeti.ModelTheory.Order

/-!
# Saturation of linear orders

Two ways an order can fail to be saturated, both by a finitely satisfiable partial type that is
not realized.

* `(ℕ, ≤)` is not `ℵ₀`-saturated: the type over `∅` saying that `x` has at least `n` strict
  predecessors, for every `n`, is finitely satisfiable and not realized.
* A linear order without a greatest element is not `ℵ₁`-saturated when it has a countable cofinal
  subset `S`: the type `{s < x : s ∈ S}` over `S` is finitely satisfiable and not realized. This
  applies to `ℚ` and `ℝ` with `S = ℕ`.
-/

public section

namespace FirstOrder.Language

open Cardinal

universe w

/-- `atLeastPredecessors n` holds of `x` when `x` has at least `n` strict predecessors: it says
that there is a chain `y₁ < ⋯ < yₙ < x`. -/
def atLeastPredecessors : ℕ → Language.order.Formula (Fin 1)
  | 0 => ⊤
  | n + 1 => ∃' ((&0).lt (Term.var (Sum.inl 0)) ⊓
      BoundedFormula.relabel (fun _ => Sum.inr 0 : Fin 1 → Fin 1 ⊕ Fin 1)
        (atLeastPredecessors n))

/-- In `ℕ`, a number has at least `n` strict predecessors exactly when it is at least `n`. -/
@[simp]
theorem realize_atLeastPredecessors_nat (n : ℕ) (v : Fin 1 → ℕ) :
    letI := orderStructure ℕ
    (atLeastPredecessors n).Realize v ↔ n ≤ v 0 := by
  let := orderStructure ℕ
  -- Generalize over the (empty) tuple of bound variables, which the recursion changes.
  suffices h : ∀ (v : Fin 1 → ℕ) (xs : Fin 0 → ℕ),
      BoundedFormula.Realize (atLeastPredecessors n) v xs ↔ n ≤ v 0 from h v _
  induction n with
  | zero => simp [atLeastPredecessors]
  | succ n ih =>
    intro v xs
    simp only [atLeastPredecessors, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_relabel, ih, Term.realize_lt, Term.realize_var, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr]
    have hsnoc (a : ℕ) (i : Fin (0 + 1)) : Fin.snoc (α := fun _ => ℕ) xs a i = a := by
      simp [Fin.snoc]
    simp only [hsnoc]
    exact ⟨fun ⟨_, _, _⟩ => by omega, fun h => ⟨v 0 - 1, by omega, by omega⟩⟩

/-- `(ℕ, ≤)` is not `ℵ₀`-saturated: the type over `∅` saying that `x` has at least `n` strict
predecessors, for every `n`, is finitely satisfiable and not realized. -/
theorem not_isSaturated_aleph0_nat :
    letI := orderStructure ℕ
    ¬ Language.order.IsSaturated (ℵ₀ : Cardinal.{w}) ℕ := by
  let := orderStructure ℕ
  intro h
  let : (constantsOn PEmpty.{w + 1}).Structure ℕ := constantsOn.structure PEmpty.elim
  let F : ℕ → Language.order[[PEmpty.{w + 1}]].Formula (Fin 1) := fun n =>
    (Language.order.lhomWithConstants PEmpty.{w + 1}).onFormula (atLeastPredecessors n)
  have hF (n : ℕ) (v : Fin 1 → ℕ) : (F n).Realize v ↔ n ≤ v 0 :=
    (LHom.realize_onFormula _ _).trans (realize_atLeastPredecessors_nat n v)
  obtain ⟨y, hy⟩ := h.realize_partial_fin le_rfl (PEmpty.elim : PEmpty.{w + 1} → ℕ)
    ((mk_eq_zero _).trans_lt aleph0_pos)
    (Set.range F) fun s hs => by
      -- Every formula of `s` is some `F n`; a number at least every such `n` realizes them all.
      choose! f hf using fun φ (hφ : φ ∈ s) => hs hφ
      refine ⟨fun _ => s.sup f, fun φ hφ => ?_⟩
      rw [← hf φ hφ, hF]
      exact Finset.le_sup hφ
  exact (y 0).not_succ_le_self ((hF (y 0 + 1) y).1 (hy _ ⟨y 0 + 1, rfl⟩))

/-- A linear order with no greatest element and a countable cofinal subset is not
`ℵ₁`-saturated: over the cofinal set `S`, the type `{s < x : s ∈ S}` is finitely satisfiable and
not realized. -/
theorem not_isSaturated_aleph_one_of_countable {M : Type w} [LinearOrder M] [NoMaxOrder M]
    [Nonempty M] {S : Set M} (hS : S.Countable) (hcof : ∀ y, ∃ s ∈ S, y ≤ s) :
    letI := orderStructure M
    ¬ Language.order.IsSaturated (aleph 1 : Cardinal.{w}) M := by
  let := orderStructure M
  intro h
  let : (constantsOn S).Structure M := constantsOn.structure ((↑) : S → M)
  -- `F s` says `s < x`, with `s` named by its constant.
  let lt : Language.order.Formula (Fin 2) := (Term.var (Sum.inl 0)).lt (Term.var (Sum.inl 1))
  let F : S → Language.order[[S]].Formula (Fin 1) := fun s =>
    ((Language.order.lhomWithConstants S).onFormula lt).subst
      ![(Language.order.con s).term, Term.var 0]
  have hF (s : S) (v : Fin 1 → M) : (F s).Realize v ↔ (s : M) < v 0 := by
    simp only [F, Formula.Realize, BoundedFormula.realize_subst]
    rw [← Formula.Realize, LHom.realize_onFormula]
    simp [lt, Formula.Realize, Term.realize_lt]
  have hSκ : #S < (aleph 1 : Cardinal.{w}) :=
    (mk_le_aleph0_iff.mpr hS.to_subtype).trans_lt aleph0_lt_aleph_one
  obtain ⟨y, hy⟩ := h.realize_partial_fin aleph0_lt_aleph_one.le ((↑) : S → M) hSκ
    (Set.range F) fun t ht => by
      -- Every formula of `t` is some `F s`; an element above all these `s` realizes them all.
      have : Nonempty S := let ⟨s, hs, _⟩ := hcof (Classical.arbitrary M); ⟨⟨s, hs⟩⟩
      choose! g hg using fun φ (hφ : φ ∈ t) => ht hφ
      obtain ⟨b, hb⟩ := (t.image fun φ => (g φ : M)).exists_le
      obtain ⟨x, hx⟩ := exists_gt b
      refine ⟨fun _ => x, fun φ hφ => ?_⟩
      rw [← hg φ hφ, hF]
      exact (hb _ (Finset.mem_image_of_mem _ hφ)).trans_lt hx
  obtain ⟨s, hs, hys⟩ := hcof (y 0)
  exact hys.not_gt ((hF ⟨s, hs⟩ y).1 (hy _ ⟨_, rfl⟩))

end FirstOrder.Language
