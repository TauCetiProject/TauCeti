/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.LowDimension
public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.Trace

/-!
# Examples of finite-dimensional C⋆-algebras and their tracial states

* The zero algebra is the direct sum of no matrix algebras (`eq_zero_of_subsingleton`).
* For `A = ℂ ⊕ M_2(ℂ)`, the subalgebra of block-diagonal matrices of `M_3(ℂ)`: the dimension is
  `1² + 2² = 5` (`finrank_blocks`), `A` is not commutative (`not_forall_mul_comm_blocks`), and the
  restriction of the normalized trace of `M_3(ℂ)` is a tracial state
  (`isTracialState_of_forall_eq`).
-/

public section

open Module
open scoped ComplexOrder

namespace TauCeti.FiniteDimensionalCStarAlgebraExample

/-- A decomposition of the zero algebra into matrix algebras of positive sizes has no summands. -/
theorem eq_zero_of_subsingleton {A : Type*} [NonUnitalCStarAlgebra A] [Subsingleton A] {k : ℕ}
    {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) : k = 0 := by
  have h := CStarAlgebra.finrank_eq_sum_card_sq e
  rw [finrank_zero_of_subsingleton, eq_comm, Finset.sum_eq_zero_iff] at h
  by_contra hk
  have := h ⟨0, Nat.pos_of_ne_zero hk⟩ (Finset.mem_univ _)
  simp [(hn _).ne'] at this

/-- The block sizes of `ℂ ⊕ M_2(ℂ)`. -/
abbrev size : Fin 2 → ℕ := ![1, 2]

instance (i : Fin 2) : NeZero (size i) := ⟨by fin_cases i <;> simp⟩

/-- The algebra `ℂ ⊕ M_2(ℂ)`. -/
abbrev Blocks : Type := ∀ i, CStarMatrix (Fin (size i)) (Fin (size i)) ℂ

/-- The dimension of `ℂ ⊕ M_2(ℂ)` is `5`. -/
theorem finrank_blocks : finrank ℂ Blocks = 5 := by
  rw [CStarAlgebra.finrank_eq_sum_card_sq (.refl ℂ Blocks)]
  simp [size, Fin.sum_univ_two]

/-- The algebra `ℂ ⊕ M_2(ℂ)` is not commutative. -/
theorem not_forall_mul_comm_blocks : ¬ ∀ a b : Blocks, a * b = b * a := by
  rw [CStarAlgebra.forall_mul_comm_iff_forall_subsingleton (.refl ℂ Blocks)]
  intro h
  have := Fintype.card_le_one_iff_subsingleton.2 (h 1)
  simp [size] at this

/-- On an algebra isomorphic to `ℂ ⊕ M_2(ℂ)`, the restriction of the normalized trace of `M_3(ℂ)`,
that is `(x, y) ↦ (x + y₀₀ + y₁₁) / 3`, is a tracial state. -/
theorem isTracialState_of_forall_eq {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (e : A ≃⋆ₐ[ℂ] Blocks) {τ : A →P[ℂ] ℂ}
    (hτ : ∀ a, τ a = (e a 0 0 0 + (e a 1 0 0 + e a 1 1 1)) / 3) :
    τ.IsTracialState := by
  refine (CStarAlgebra.isTracialState_iff_exists_weights e).2
    ⟨![1 / 3, 2 / 3], fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two],
      fun a ↦ ?_⟩
  -- The sizes are variables here, so that `simp` can rewrite the traces.
  have h0 {n : ℕ} [NeZero n] (hn : n = 1) (x : CStarMatrix (Fin n) (Fin n) ℂ) :
      CStarMatrix.normalizedTrace x = x 0 0 := by
    subst hn
    simp [CStarMatrix.normalizedTrace_eq_sum]
  have h1 {n : ℕ} [NeZero n] (hn : n = 2) (x : CStarMatrix (Fin n) (Fin n) ℂ) :
      CStarMatrix.normalizedTrace x = 2⁻¹ * (x 0 0 + x 1 1) := by
    subst hn
    simp [CStarMatrix.normalizedTrace_eq_sum, Fin.sum_univ_two]
  have h0' := h0 (n := size 0) rfl (e a 0)
  have h1' := h1 (n := size 1) rfl (e a 1)
  rw [hτ, Fin.sum_univ_two, h0', h1', Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

end TauCeti.FiniteDimensionalCStarAlgebraExample
