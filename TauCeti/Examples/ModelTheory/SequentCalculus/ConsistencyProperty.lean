/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.ConsistencyProperty
public import TauCeti.ModelTheory.SequentCalculus.Soundness

/-!
# Examples: the consistency property of unrefutable sets

These examples exercise the consistency property of unrefutable sets of the sequent calculus `LK`
from a downstream module through public statements only. Fix a unary relation symbol `P`.

* The Henkin sentence of `P(x₀)` is `P(c₀)`, for the Henkin constant `c₀ = L.con 0`.
* The set `{∀x P(x), ¬P(c₀)}`, the set of Henkin sentences of `{∀x P(x), ¬P(x₀)}`, is not a member:
  the left universal rule at `x₀`, then left implication, derive `∀x P(x), ¬P(x₀) ⇒ ∅` without
  cuts.
* The set `{¬∀x P(x)}` is a member: a derivation of `¬∀x P(x) ⇒ ∅` would make that sequent valid,
  but the structure `{0, 1}` with `P = {0}` satisfies `¬∀x P(x)`.
-/

public section

universe u v

open FirstOrder FirstOrder.Language BoundedFormula TauCeti.SequentCalculus LKDerivation

variable {L : Language.{u, v}} (P : L.Relations 1)

-- The Henkin sentence of `P(x₀)` is `P(c₀)` for the Henkin constant `c₀`.
example : (P.formula₁ (Term.var 0)).toHenkin =
    .rel ((L.lhomWithConstants ℕ).onRelation P) ![(L.con 0).term] := by
  rw [Relations.formula₁, toHenkin_formula]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp

open Classical in
-- `{∀x P(x), ¬P(c₀)}` is not a member: `∀x P(x), ¬P(x₀) ⇒ ∅` has a derivation without cuts.
example : toHenkin '' ({(P.boundedFormula₁ &0).all, (P.formula₁ (Term.var 0)).not} :
    Set (L.Formula ℕ)) ∉ (unrefutableConsistencyProperty L).sets := by
  have hinst : (P.boundedFormula₁ &0).inst ![Term.var 0] = P.formula₁ (Term.var 0) := by
    simp only [Relations.boundedFormula₁, Relations.formula₁, inst_boundedFormula]
    congr 1
    funext i
    simp [Matrix.cons_val_fin_one, Term.subst]
  rw [← Finset.coe_pair, image_toHenkin_mem_unrefutableConsistencyProperty_iff, not_not]
  refine ⟨allL (P.boundedFormula₁ &0) (Term.var 0) (by simp) <|
    impL (P.formula₁ (Term.var 0)) ⊥ (by simp [BoundedFormula.not])
      (ax (P.formula₁ (Term.var 0)) (IsAtomic.rel _ _) (by rw [hinst]; simp) (by simp))
      (botL (by simp)), ?_⟩
  simp only [cutRank_allL, cutRank_impL, cutRank_botL]
  exact (congrArg (max · 0) (cutRank_ax _ _ _ _)).trans (max_self 0)

/-- The structure on `{0, 1}`, written `ULift Bool` with `0` as `false`, in which every relation
holds exactly of the tuples of zeros and every function is constantly zero. -/
local instance allFalseStructureOfConsistency : L.Structure (ULift.{max u v} Bool) where
  funMap _ _ := ⟨false⟩
  RelMap _ xs := ∀ i, xs i = ⟨false⟩

-- `{¬∀x P(x)}` is a member: `¬∀x P(x) ⇒ ∅` is not valid, so it has no derivation at all.
example : toHenkin '' ({(P.boundedFormula₁ &0).all.not} : Set (L.Formula ℕ)) ∈
    (unrefutableConsistencyProperty L).sets := by
  rw [← Finset.coe_singleton, image_toHenkin_mem_unrefutableConsistencyProperty_iff]
  rintro ⟨d, -⟩
  obtain ⟨ψ, hψ, -⟩ := valid_iff.1 d.valid (ULift.{max u v} Bool) (fun _ => ⟨false⟩) (by
    intro φ hφ
    rw [Finset.mem_singleton.1 hφ]
    simp [Relations.boundedFormula₁, Structure.RelMap])
  exact Finset.notMem_empty ψ hψ
