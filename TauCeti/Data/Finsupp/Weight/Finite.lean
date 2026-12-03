/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95
-/
module

public import Mathlib.Data.Finsupp.Weight

/-!
# Finite fibres of positive natural weights

Only the sublevel at the desired degree must be finite. Restriction to its finite
subtype reduces the fibre to Mathlib's finite-variable weight theorem.
-/

public section

namespace Finsupp

/-- Nonzero natural weights with a finite sublevel set at degree n have a finite exponent fibre. -/
theorem finite_of_nat_weight_eq_of_finite_le {σ : Type*} (w : σ → ℕ)
    (hw : ∀ x, w x ≠ 0) (n : ℕ) (hfin : {x | w x ≤ n}.Finite) :
    {d : σ →₀ ℕ | weight w d = n}.Finite := by
  classical
  let s : Set σ := {x | w x ≤ n}
  let e : s ↪ σ := Function.Embedding.subtype _
  have : Finite s := hfin.to_subtype
  refine ((finite_of_nat_weight_eq (fun x : s => w x) (fun x => hw x) n).image
    (embDomain e)).subset ?_
  intro d hd
  have hs : ↑d.support ⊆ Set.range e := by
    intro x hx
    have hxw : w x ≤ n := (le_weight_of_ne_zero' w (mem_support_iff.mp hx)).trans_eq hd
    exact ⟨⟨x, hxw⟩, rfl⟩
  refine ⟨comapDomain e d e.injective.injOn, ?_, embDomain_comapDomain hs⟩
  change weight (fun x : s => w x) (comapDomain e d e.injective.injOn) = n
  calc
    _ = weight w (embDomain e (comapDomain e d e.injective.injOn)) := by
      simp only [weight_apply, sum_embDomain]
      rfl
    _ = n := by rw [embDomain_comapDomain hs]; exact hd


end Finsupp
