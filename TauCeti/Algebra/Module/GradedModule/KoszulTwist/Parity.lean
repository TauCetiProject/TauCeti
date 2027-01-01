/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
module

public import TauCeti.Algebra.Group.AddChar.Int
public import TauCeti.Algebra.DirectSum.IsCompl
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import Mathlib.LinearAlgebra.Projection
import TauCeti.Data.ZMod.IntUnitsPower

/-!
# The fermion-number operator and Koszul signs of a parity grading

Modified port of `VOA/Maintained/Foundations/Foundations/Parity.lean` from
`jcguu95/Lean_VOA`, commit `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
The source copyright and Apache 2.0 license are retained. The original project and
accompanying book disclose assistance from Claude (Anthropic). This port is
by J. C. Guu, aided by Muse Spark and Codex.

A parity grading `𝒱 = 𝒱₀ ⊕ 𝒱₁` is an internal grading `P : InternalGrading R M (ZMod 2)`; it
imposes no conformal grading or spin-statistics condition. The purely even grading is
`InternalGrading.concentrated R M 0`, the complementarity of the two pieces is
`P.isInternal.isCompl_fin_two`, and the splitting of a vector into its even and odd components is
`TauCeti.coe_decompose_zero_add_coe_decompose_one`.

The source's fermion-number operator `(-1)^F` and its parity-dependent Koszul operator are the
Koszul twists `P.ofParity.koszulTwist 1` and `P.ofParity.koszulTwist (p.val : ℤ)` of the
`{0, 1}`-supported integer grading `P.ofParity`, so they are involutions by
`InternalGrading.koszulTwist_koszulTwist`. This file proves the bridges to the source: on a vector
of parity `q`, the twist of parameter `p.val` is multiplication by `koszulBichar R p q`; the twist
of parameter `1` fixes even vectors and negates odd vectors; and it is the projection formula
`2 π₀ - id` of Definition 3.27, where `π₀` projects onto `𝒱₀` along `𝒱₁`. The source works over
`ℂ`; the sign formula holds over any commutative ring and the other three statements over any
ring, the even action on any additive commutative monoid.

## Main results

* `TauCeti.InternalGrading.koszulTwist_ofParity_apply_of_mem`: the Koszul twist of parameter
  `p.val` acts on a vector of parity `q` as `koszulBichar R p q`.
* `TauCeti.InternalGrading.koszulTwist_ofParity_one_apply_of_mem_zero`,
  `TauCeti.InternalGrading.koszulTwist_ofParity_one_apply_of_mem_one`: the fermion-number operator
  is `+1` on even vectors and `-1` on odd vectors.
* `TauCeti.InternalGrading.koszulTwist_ofParity_one_eq_two_smul_projection_sub_id`: the
  fermion-number operator is `2 π₀ - id`.

## References

* Fedor Popov and Leonardo Rastelli, with Claude (Anthropic), *Vertex Operator Algebras in Lean*,
  release v1.1 (2026-11-17), Chapter 3, Section 3.14.4, Definition 3.27, printed page 150.
-/

public section

namespace TauCeti.InternalGrading

section Sign

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  (P : InternalGrading R M (ZMod 2))

/-- On a vector of parity `q`, the Koszul twist of parameter `p.val` of `P.ofParity` is
multiplication by the Koszul sign `koszulBichar R p q`. For `p = 1` this is the fermion-number
operator `(-1)^F`; for `p = 0` it is the identity. -/
theorem koszulTwist_ofParity_apply_of_mem (p : ZMod 2) {q : ZMod 2} {u : M}
    (hu : u ∈ P.piece q) :
    P.ofParity.koszulTwist (p.val : ℤ) u = koszulBichar R p q • u := by
  have hu' : u ∈ P.ofParity.piece (q.val : ℤ) := by
    rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) q with rfl | rfl <;>
      simpa [ZMod.val_one] using hu
  rw [koszulTwist_apply_of_mem _ hu', koszulBichar_apply, ← uzpow_intCast_eq_negOnePow]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]

end Sign

section Action

variable {R M : Type*} [Ring R]

/-- The fermion-number operator fixes every even vector. -/
theorem koszulTwist_ofParity_one_apply_of_mem_zero [AddCommMonoid M] [Module R M]
    (P : InternalGrading R M (ZMod 2)) {u : M} (hu : u ∈ P.piece 0) :
    P.ofParity.koszulTwist 1 u = u :=
  koszulTwist_apply_of_mem_zero _ (by rwa [ofParity_piece_zero]) 1

variable [AddCommGroup M] [Module R M] (P : InternalGrading R M (ZMod 2))

/-- The fermion-number operator negates every odd vector. -/
theorem koszulTwist_ofParity_one_apply_of_mem_one {u : M} (hu : u ∈ P.piece 1) :
    P.ofParity.koszulTwist 1 u = -u := by
  rw [koszulTwist_one_apply_of_mem _ (show u ∈ P.ofParity.piece 1 by rwa [ofParity_piece_one])]
  simp

/-- The fermion-number operator is `2 π₀ - id`, where `π₀` is the projection onto the even piece
along the odd piece, as in Definition 3.27 of Popov–Rastelli. -/
theorem koszulTwist_ofParity_one_eq_two_smul_projection_sub_id :
    P.ofParity.koszulTwist 1 =
      (2 : ℕ) • (P.piece 0).projection (P.piece 1) P.isInternal.isCompl_fin_two -
        LinearMap.id := by
  have hc : IsCompl (P.piece 0) (P.piece 1) := P.isInternal.isCompl_fin_two
  ext u
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self hc u]
  rw [map_add, koszulTwist_ofParity_one_apply_of_mem_zero P (Submodule.projection_apply_mem hc u),
    koszulTwist_ofParity_one_apply_of_mem_one P (Submodule.projection_apply_mem hc.symm u),
    Submodule.projection_eq_self_sub_projection hc, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  module

end Action

end TauCeti.InternalGrading
