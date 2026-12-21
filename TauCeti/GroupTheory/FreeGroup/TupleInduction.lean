/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
import TauCeti.Algebra.Group.Subgroup.TupleInduction

/-!
# Induction on tuples of words by triple products

This file proves an induction principle for finite tuples of elements of a free group. A property
holds for all tuples if it holds for the tuples whose entries are `1` or a generator, and if it
passes from the concatenation of three tuples `a`, `b`, `c` of the same length to the tuple
`a * b⁻¹ * c`. It is the case of the generators in `Subgroup.closure_tuple_induction`.

## Main declarations

* `FreeGroup.tuple_induction`: the induction principle.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.4.1.
-/

public section

namespace FreeGroup

/-- **Induction on tuples of words by triple products.** A property of finite tuples of words holds
for all tuples if it holds for the tuples whose entries are `1` or a generator, and if it passes
from the concatenation of `a`, `b` and `c` to `a * b⁻¹ * c`. -/
@[elab_as_elim]
theorem tuple_induction {α : Type*} {P : ∀ {m : ℕ}, (Fin m → FreeGroup α) → Prop}
    (base : ∀ {m : ℕ} (g : Fin m → Option α), P fun i ↦ (g i).elim 1 of)
    (step : ∀ {m : ℕ} (a b c : Fin m → FreeGroup α),
      P (Fin.append a (Fin.append b c)) → P (a * b⁻¹ * c))
    {m : ℕ} (t : Fin m → FreeGroup α) : P t := by
  refine Subgroup.closure_tuple_induction (S := Set.range fun o : Option α ↦ o.elim 1 of)
    ⟨none, rfl⟩ (fun u hu ↦ ?_) step t fun i ↦ ?_
  · choose g hg using hu
    rw [show u = fun i ↦ (g i).elim 1 of from (funext hg).symm]
    exact base g
  · have h : Set.range (of : α → FreeGroup α) ⊆ Set.range fun o : Option α ↦ o.elim 1 of := by
      rintro _ ⟨x, rfl⟩
      exact ⟨some x, rfl⟩
    exact Subgroup.closure_mono h (closure_range_of α ▸ Subgroup.mem_top _)

end FreeGroup
