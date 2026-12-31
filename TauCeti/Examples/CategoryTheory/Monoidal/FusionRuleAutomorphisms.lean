/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import TauCeti.CategoryTheory.Monoidal.FSymbols.MultiplicityMatrix
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Automorphisms of two systems of fusion rules

* The fusion rules `nonassociative` have labels `u, a, b` with `a² = b`, `ba = a` and
  `ab = b² = 0`. They are not associative, since `(aa)a = a` and `a(aa) = 0`. The multiplicity
  matrices of `a` and `b` have the traces `0` and `1`, so the only automorphism is the identity.
* Every bijection between two Klein four groups that preserves the identity is an isomorphism of
  their fusion rules. So the automorphism group of the fusion rules of a Klein four group is the
  group of permutations of three letters.
-/

public section

namespace TauCeti.Examples.FusionRuleAutomorphisms

/-- The fusion rules with labels `u, a, b`, here `0, 1, 2`, and `a² = b`, `ba = a`,
`ab = b² = 0`. -/
def nonassociative : FusionRules (Fin 3) where
  unit := 0
  N a b c := !![![1, 0, 0], ![0, 1, 0], ![0, 0, 1];
    ![0, 1, 0], ![0, 0, 1], ![0, 0, 0];
    ![0, 0, 1], ![0, 1, 0], ![0, 0, 0]] a b c
  N_unit_left_self := by decide
  N_unit_left_of_ne := by decide
  N_unit_right_self := by decide
  N_unit_right_of_ne := by decide

/-- The unit of `nonassociative` is the label `0`. -/
@[simp]
theorem nonassociative_unit : nonassociative.unit = 0 := (rfl)

/-- The multiplicities of `nonassociative`. -/
@[simp]
theorem nonassociative_N {a b c : Fin 3} : nonassociative.N a b c =
    !![![1, 0, 0], ![0, 1, 0], ![0, 0, 1];
    ![0, 1, 0], ![0, 0, 1], ![0, 0, 0];
    ![0, 0, 1], ![0, 1, 0], ![0, 0, 0]] a b c := (rfl)

/-- The multiplicity matrix of `a` has trace `0`. -/
theorem trace_multiplicityMatrix_nonassociative_one :
    (nonassociative.multiplicityMatrix 1).trace = 0 := by
  simp [Matrix.trace_fin_three]

/-- The multiplicity matrix of `b` has trace `1`. -/
theorem trace_multiplicityMatrix_nonassociative_two :
    (nonassociative.multiplicityMatrix 2).trace = 1 := by
  simp [Matrix.trace_fin_three]

/-- The only automorphism of the fusion rules `nonassociative` is the identity. -/
theorem nonassociative_equiv_eq_one (σ : nonassociative.Equiv nonassociative) : σ = 1 := by
  -- `σ` fixes the unit, so it is the identity or exchanges `a` and `b`.
  have h0 : σ.toEquiv ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, FusionRules.Equiv.coe_toEquiv,
      ← nonassociative_unit, σ.map_unit]
  rcases (mem_stabilizer_perm_fin_three_iff 0 σ.toEquiv).mp h0 with h | h
  · exact FusionRules.Equiv.toEquiv_injective (h.trans (Equiv.ext fun a ↦ by simp))
  · have h1 : σ 1 = 2 := by
      rw [← FusionRules.Equiv.coe_toEquiv, h]
      decide
    have ht := σ.trace_multiplicityMatrix 1
    rw [h1, trace_multiplicityMatrix_nonassociative_two,
      trace_multiplicityMatrix_nonassociative_one] at ht
    exact absurd ht one_ne_zero

/-- Every bijection between two Klein four groups that preserves the identity is an isomorphism of
their fusion rules. -/
theorem exists_equiv_of_isKleinFour (G G' : Type*) [Group G] [IsKleinFour G] [DecidableEq G]
    [Group G'] [IsKleinFour G'] [DecidableEq G'] {e : G ≃ G'} (he : e 1 = 1) :
    ∃ σ : (FusionRules.ofMul G).Equiv (FusionRules.ofMul G'), ∀ a, σ a = e a :=
  -- `IsKleinFour.mulEquiv e he` is defined with `e` as its function, so `rfl` closes the goal.
  ⟨.ofMulEquiv (IsKleinFour.mulEquiv e he), fun a ↦ by rw [FusionRules.Equiv.ofMulEquiv_apply]; rfl⟩

end TauCeti.Examples.FusionRuleAutomorphisms
