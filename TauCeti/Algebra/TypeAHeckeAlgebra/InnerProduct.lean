/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse

/-!
# Inner products and reversal in type-A Hecke representations

When the generators of a real Hecke representation act symmetrically, reversal of words
computes adjoints with respect to the inner product.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open scoped InnerProductSpace

variable {q : ℝˣ} {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : TypeAHeckeAlgebra ℝ q n →ₐ[ℝ] Module.End ℝ V} (hρ : ∀ i, (ρ (T q i)).IsSymmetric)

include hρ

/-- In a representation on a real inner product space whose generators act symmetrically, every
element and its reversal act as adjoints. -/
theorem inner_map_apply_eq_inner_apply_map_reverse (x : TypeAHeckeAlgebra ℝ q n) (u v : V) :
    ⟪ρ x u, v⟫_ℝ = ⟪u, ρ (reverse q x) v⟫_ℝ := by
  simpa only [innerₗ_apply_apply] using
    isAdjointPair_reverse_of_forall_isSelfAdjoint_T (B := innerₗ V)
      (fun i u v => by simpa only [innerₗ_apply_apply] using hρ i u v) x u v

end TauCeti.TypeAHeckeAlgebra
