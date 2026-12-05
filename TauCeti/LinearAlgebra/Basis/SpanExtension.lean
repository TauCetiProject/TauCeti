/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Extending a linearly independent family by vectors of a spanning set

In a finite-dimensional vector space, a linearly independent family `v₀, …, v_{r-1}` extends to a
basis `w₀, …, w_{n-1}` whose first `r` vectors are the `vᵢ` and whose remaining vectors are taken
from any prescribed spanning set (`LinearIndependent.exists_castLE_eq_of_span_eq_top`). Mathlib's
`exists_linearIndependent_extension` is the analogous statement for sets; the indexed form here
keeps the given vectors in front, in their order, which is how coordinates are chosen to extend a
prescribed family of local equations.
-/

public section

open Module Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Extending to a basis by vectors of a spanning set.** A linearly independent family `v` of
`r` vectors in a finite-dimensional space extends to a basis `w` indexed by `Fin n`, for some
`n ≥ r`, whose first `r` vectors are those of `v` and whose other vectors lie in a given spanning
set `s`. -/
theorem LinearIndependent.exists_castLE_eq_of_span_eq_top {s : Set V} (hs : span K s = ⊤)
    {r : ℕ} {v : Fin r → V} (hv : LinearIndependent K v) :
    ∃ (n : ℕ) (h : r ≤ n) (w : Fin n → V), (∀ i, w (Fin.castLE h i) = v i) ∧
      (∀ j : Fin n, r ≤ (j : ℕ) → w j ∈ s) ∧ LinearIndependent K w ∧
        span K (Set.range w) = ⊤ := by
  induction hk : finrank K V - r using Nat.strong_induction_on generalizing r v with
  | _ k ih =>
  by_cases hsp : span K (Set.range v) = ⊤
  · exact ⟨r, le_rfl, v, fun i ↦ by simp, fun j hj ↦ absurd j.isLt (by omega), hv, hsp⟩
  -- Some vector of `s` lies outside the span of `v`; append it and continue.
  obtain ⟨x, hxs, hx⟩ : ∃ x ∈ s, x ∉ span K (Set.range v) := by
    by_contra! h
    exact hsp (top_le_iff.mp (hs ▸ span_le.mpr h))
  have hv' : LinearIndependent K (Fin.snoc v x : Fin (r + 1) → V) :=
    hv.finSnoc hx
  have hr : r + 1 ≤ finrank K V := by simpa using hv'.fintype_card_le_finrank
  obtain ⟨n, h, w, hw, hws, hwli, hwsp⟩ := ih (finrank K V - (r + 1)) (by omega) hv' rfl
  refine ⟨n, (Nat.le_succ r).trans h, w, fun i ↦ ?_, fun j hj ↦ ?_, hwli, hwsp⟩
  · have : Fin.castLE ((Nat.le_succ r).trans h) i = Fin.castLE h (Fin.castSucc i) := rfl
    rw [this, hw, Fin.snoc_castSucc]
  · rcases (Nat.lt_or_eq_of_le hj).symm with hj | hj
    · have : j = Fin.castLE h (Fin.last r) := Fin.ext (by simp [hj])
      rw [this, hw, Fin.snoc_last]
      exact hxs
    · exact hws j hj
