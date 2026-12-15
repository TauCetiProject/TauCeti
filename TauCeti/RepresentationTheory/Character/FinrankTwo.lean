/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Characters of two-dimensional representations at inverses

For an endomorphism `A` of a free module of rank two, the adjugate is `tr A • 1 - A` and
`adj A * A = det A • 1`. Applied to `A = ρ g`, whose inverse is `ρ g⁻¹`, this gives
`det (ρ g) * χ(g⁻¹) = χ(g)` for the character `χ` of a two-dimensional representation `ρ`
(`Representation.det_mul_character_inv_of_finrank_eq_two`).

In particular a two-dimensional representation whose action has determinant one has a character
invariant under inversion (`Representation.character_inv_of_finrank_eq_two`), that is, the same
character as its dual. This is the character form of the self-duality of the standard
representation of `SL₂` given by the determinant pairing; it makes the McKay matrix of such a
representation symmetric.
-/

public section

namespace Representation

open Module

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] [Module.Free k V]

/-- **The character of a two-dimensional representation at an inverse**: for every group
element `g`, `det (ρ g) * χ(g⁻¹) = χ(g)`, as the adjugate `det (ρ g) • ρ g⁻¹` of `ρ g` has the
same trace as `ρ g`. -/
theorem det_mul_character_inv_of_finrank_eq_two (ρ : Representation k G V)
    (hV : finrank k V = 2) (g : G) :
    LinearMap.det (ρ g) * ρ.character g⁻¹ = ρ.character g := by
  have : Nontrivial k := by
    by_contra hk
    have := not_nontrivial_iff_subsingleton.mp hk
    have : Subsingleton V := Module.subsingleton k V
    simp at hV
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  let b : Basis (Fin 2) k V := Module.finBasisOfFinrankEq k V hV
  set A := LinearMap.toMatrix b b (ρ g) with hA
  set B := LinearMap.toMatrix b b (ρ g⁻¹) with hB
  have hAB : A * B = 1 := by
    rw [hA, hB, ← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel, map_one,
      LinearMap.toMatrix_one]
  -- The adjugate of `A` is `det A • B`, and the adjugate of a `2 × 2` matrix has the same trace.
  have hadj : Matrix.adjugate A = A.det • B := by
    calc Matrix.adjugate A = Matrix.adjugate A * (A * B) := by rw [hAB, Matrix.mul_one]
      _ = A.det • B := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
          Matrix.one_mul]
  have htrace : (Matrix.adjugate A).trace = A.trace := by
    rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp [add_comm]
  rw [character, character, ← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace k b,
    LinearMap.trace_eq_matrix_trace k b, ← hA, ← hB, ← htrace, hadj, Matrix.trace_smul,
    smul_eq_mul]

/-- **Two-dimensional representations of determinant one have characters invariant under
inversion**: if `ρ g` has determinant one, then `χ(g⁻¹) = χ(g)`. -/
theorem character_inv_of_finrank_eq_two (ρ : Representation k G V) (hV : finrank k V = 2)
    {g : G} (hg : LinearMap.det (ρ g) = 1) : ρ.character g⁻¹ = ρ.character g := by
  simpa [hg] using ρ.det_mul_character_inv_of_finrank_eq_two hV g

end Representation
