/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-! # Local nilpotence of nonnegative Fock modes

For each state, every fixed nonnegative Heisenberg mode kills that state after
sufficiently many iterations. The coefficient ring, current module and bilinear
form are arbitrary; no basis, finiteness, symmetry or nondegeneracy is required.

Positive modes send creation generators to scalars and kill scalars. The existing
local-nilpotence theorem for derivations extends this generator computation to all
states of the actual Fock symmetric algebra.

The complex rank-one convention and the statement that repeated annihilation kills
any Fock vector are described in E. Frenkel, *Vertex algebras and algebraic curves*,
arXiv:math/0007054v4, Bourbaki exposé 875, §2.3, printed page 875-06. The general-ring
statement below is a project proof using the existing algebraic Fock action.
-/

public section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Every nonnegative mode kills each actual Fock state after some number of iterations. -/
theorem exists_pow_modeOperator_apply_eq_zero (p : HeisenbergFockSpace R H)
    (B : LinearMap.BilinForm R H) {n : ℤ} (hn : 0 ≤ n) (h : H) :
    ∃ k : ℕ, (modeOperator B n h ^ k) p = 0 := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, n = 0 ∨ n = j + 1 :=
    ⟨(n - 1).toNat, by omega⟩
  · exact ⟨1, by simp⟩
  · rw [modeOperator_natCast_add_one]
    apply (annihilation B j h).exists_pow_toLinearMap_apply_eq_zero_iff.2
    refine (annihilation B j h).exists_iterate_eq_zero_of_adjoin_eq_top
      (SymmetricAlgebra.adjoin_range_ι R (ℕ →₀ H)) ?_ p
    rintro _ ⟨v, rfl⟩
    exact ⟨2, by simp [Function.iterate_succ_apply, annihilation_ι]⟩

end TauCeti.HeisenbergFockSpace
