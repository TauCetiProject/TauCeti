/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-! # Local nilpotence of nonnegative Fock modes and finite positive currents

Every finitely supported positive current kills each actual Fock state after
sufficiently many powers of its combined action. The coefficient ring, current
module and bilinear form are arbitrary; no basis, finite dimension, symmetry or
nondegeneracy is required. Each fixed nonnegative mode is a special case.

Over a ℚ-algebra, this local nilpotence makes the exponential of a finite
positive-current action a finite sum on each state: all sufficiently high
powers vanish, so the factorial-weighted series truncates. This is the
statewise finiteness input for the positive-current exponential in charged
field constructions; the full charged field and its locality remain separate.

Positive currents send creation generators to scalars and kill scalars. The
existing local-nilpotence criterion for derivations extends this computation to
all states of the actual Fock symmetric algebra. A single positive mode follows
by taking a singleton current, and the zero mode vanishes.

E. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4,
Bourbaki exposé 875, §2.3, printed page 875-06, describes the complex rank-one
annihilation convention. The arbitrary-ring and combined-current assertions
below are project proofs using the existing algebraic Fock action.
-/

public section

noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Every finitely supported positive current kills each Fock state after some power. -/
theorem exists_pow_sum_positive_modeOperator_apply_eq_zero (p : HeisenbergFockSpace R H)
    (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) :
    ∃ k : ℕ, (c.sum (fun j h => modeOperator B (j + 1) h) ^ k) p = 0 := by
  let D : Derivation R (HeisenbergFockSpace R H) (HeisenbergFockSpace R H) :=
    c.sum fun j h => annihilation B j h
  have hD : (D : Module.End R (HeisenbergFockSpace R H)) =
      c.sum (fun j h => modeOperator B (j + 1) h) := by
    simp only [D, Finsupp.sum, Derivation.coe_sum_linearMap, modeOperator_natCast_add_one]
  rw [← hD]
  apply D.exists_pow_toLinearMap_apply_eq_zero_iff.2
  refine D.exists_iterate_eq_zero_of_adjoin_eq_top
    (SymmetricAlgebra.adjoin_range_ι R (ℕ →₀ H)) ?_ p
  rintro _ ⟨v, rfl⟩
  refine ⟨2, ?_⟩
  simp [Function.iterate_succ_apply, D, Finsupp.sum, annihilation_ι]


/-- Every nonnegative mode kills each actual Fock state after some number of iterations. -/
theorem exists_pow_modeOperator_apply_eq_zero (p : HeisenbergFockSpace R H)
    (B : LinearMap.BilinForm R H) {n : ℤ} (hn : 0 ≤ n) (h : H) :
    ∃ k : ℕ, (modeOperator B n h ^ k) p = 0 := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, n = 0 ∨ n = j + 1 :=
    ⟨(n - 1).toNat, by omega⟩
  · exact ⟨1, by simp⟩
  · simpa using exists_pow_sum_positive_modeOperator_apply_eq_zero p B (Finsupp.single j h)

end TauCeti.HeisenbergFockSpace
