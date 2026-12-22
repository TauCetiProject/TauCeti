/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Quadratic.Contraction
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.Defs

/-!
# The first quadratic coefficient and creation-weight eigenvalues

The intrinsic Euler operator is supplied by Fock.Grading. A finite identity
contraction makes the first quadratic field
coefficient equal to this degree derivation on every state, so each existing
Fock weight piece has its stated eigenvalue.
-/

public section
noncomputable section
open scoped VertexOperator
open SymmetricAlgebra VertexOperator

namespace TauCeti.HeisenbergFockSpace
open TauCeti TauCeti.HeisenbergFockSpace TauCeti.HeisenbergFockSpace

variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The first finite-contraction quadratic coefficient is the full Fock Euler operator. -/
theorem ncoeff_one_formalVertexAxioms_field_finiteQuadraticState [HasUniqueDiv (HeisenbergFockSpace
  R H)]
    {J : Type*} (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    ((formalVertexAxioms B hB).field
      (finiteQuadraticState s c a b))[[1]] =
      (degreeDerivation (R := R) (H := H) : Module.End R (HeisenbergFockSpace R H)) := by
  apply eq_of_apply_one_eq_of_creation_commutator_eq B
  · have hv := (formalVertexAxioms B hB).ncoeff_field_apply_vacuum_of_nonneg
      (finiteQuadraticState s c a b) 1 (by omega)
    simpa only [formalVertexAxioms_vacuum, Derivation.coeFn_coe,
      degreeDerivation.map_one_eq_zero] using hv
  · intro n hn h
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = Int.negSucc j := ⟨(-n - 1).toNat, by omega⟩
    have hx := lie_ncoeff_formalVertexAxioms_field_finiteQuadraticState_bosonField B hB s c a b hc
      h 1 (Int.negSucc j)
    simp only [ncoeff_bosonField, Ring.lie_def] at hx
    rw [hx, degreeDerivation_creation_commutator]
    simp [Int.negSucc_eq, ← Int.cast_smul_eq_zsmul R,
      ← Nat.cast_smul_eq_nsmul R, sub_eq_add_neg, add_comm]

/-- All creation-weight pieces carry their expected eigenvalue for the actual quadratic field. -/
theorem ncoeff_one_formalVertexAxioms_field_finiteQuadraticState_apply_of_mem_weightPiece
  [HasUniqueDiv (HeisenbergFockSpace R H)]
    {J : Type*} (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (basis : Module.Basis I R H) {d : ℕ} {p : HeisenbergFockSpace R H}
    (hp : p ∈ weightPiece basis d) :
    (((formalVertexAxioms B hB).field
      (finiteQuadraticState s c a b))[[1]]) p = d • p := by
  rw [ncoeff_one_formalVertexAxioms_field_finiteQuadraticState B hB s c a b hc,
    Derivation.coeFn_coe]
  exact degreeDerivation_apply_of_mem_weightPiece basis hp

/-- The true quadratic mode has the required action on every signed Fock weight piece. -/
theorem ncoeff_one_formalVertexAxioms_field_finiteQuadraticState_apply_of_mem_signedWeightPiece
  [HasUniqueDiv (HeisenbergFockSpace R H)]
    (basis : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    {d : ℤ} {p : HeisenbergFockSpace R H} (hp : p ∈ signedWeightPiece basis d) :
    (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[1]]) p =
      (d : R) • p := by
  by_cases hd : d < 0
  · rw [signedWeightPiece_eq_bot_of_neg basis hd, Submodule.mem_bot] at hp
    simp only [hp, map_zero, smul_zero]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n := ⟨d.toNat, by omega⟩
    rw [signedWeightPiece_natCast] at hp
    simpa only [finiteQuadraticState_def, Int.cast_natCast, Nat.cast_smul_eq_nsmul] using
      ncoeff_one_formalVertexAxioms_field_finiteQuadraticState_apply_of_mem_weightPiece B hB s c a
        b hc basis hp

end TauCeti.HeisenbergFockSpace

