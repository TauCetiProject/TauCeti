/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Decreasing enumerations of a finite family starting at a prescribed index

`Tuple.sortDesc` lists a tuple indexed by `Fin n` in decreasing order. For a family indexed by an
arbitrary finite type, any enumeration of the index type reduces to that case. The listing then
starts at *some* index of a largest member; this file shows that it can be made to start at any
prescribed one.

## Main results

* `TauCeti.exists_equiv_antitone_apply_zero_eq`: a decreasing enumeration starting at a prescribed
  index of a largest member.
-/

public section

namespace TauCeti

/-- A family in a linear order indexed by a finite type with `n + 1` elements can be enumerated in
decreasing order starting at any index `e` at which it has its largest value. -/
theorem exists_equiv_antitone_apply_zero_eq {ι α : Type*} [Fintype ι] [LinearOrder α] {n : ℕ}
    (hn : Fintype.card ι = n + 1) (f : ι → α) {e : ι} (he : ∀ i, f i ≤ f e) :
    ∃ σ : Fin (n + 1) ≃ ι, Antitone (f ∘ σ) ∧ σ 0 = e := by
  classical
  let φ : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let σ : Fin (n + 1) ≃ ι := (Tuple.sortDesc (f ∘ φ)).trans φ
  have hσ : Antitone (f ∘ σ) := Tuple.antitone_sortDesc (f ∘ φ)
  have h0 : f (σ 0) = f e := (he _).antisymm (by simpa using hσ (Fin.zero_le (σ.symm e)))
  -- Exchanging the indices `σ 0` and `e`, at which `f` has the same value, does not change `f ∘ σ`.
  refine ⟨σ.trans (Equiv.swap (σ 0) e), ?_, by simp⟩
  convert hσ using 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h0]
  · rw [h2, h0]
  · rfl

end TauCeti
