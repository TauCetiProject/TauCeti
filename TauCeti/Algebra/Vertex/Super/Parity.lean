/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
module

public import TauCeti.Data.ZMod.Two
public import TauCeti.Algebra.Group.AddChar.Int
public import TauCeti.Algebra.DirectSum.IsCompl
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import Mathlib.LinearAlgebra.Projection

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
`ℂ`; the statements hold over any commutative ring.

## Main results

* `TauCeti.InternalGrading.koszulTwist_ofParity_apply_of_mem`: the Koszul twist of parameter
  `p.val` acts on a vector of parity `q` as `koszulBichar R p q`.
* `TauCeti.InternalGrading.koszulTwist_ofParity_one_apply_of_mem_zero`,
  `TauCeti.InternalGrading.koszulTwist_ofParity_one_apply_of_mem_one`: the fermion-number operator
  is `+1` on even vectors and `-1` on odd vectors.
* `TauCeti.InternalGrading.koszulTwist_ofParity_one_eq_projection`: the fermion-number operator is
  `2 π₀ - id`.

## References

* Fedor Popov and Leonardo Rastelli, with Claude (Anthropic), *Vertex Operator Algebras in Lean*,
  release v1.1 (2026-11-17), Chapter 3, Section 3.14.4, Definition 3.27, printed page 150.
-/

public section

namespace TauCeti.InternalGrading

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (P : InternalGrading R M (ZMod 2))

/-- On a vector of parity `q`, the Koszul twist of parameter `p.val` of `P.ofParity` is
multiplication by the Koszul sign `koszulBichar R p q`. For `p = 1` this is the fermion-number
operator `(-1)^F`; for `p = 0` it is the identity. -/
theorem koszulTwist_ofParity_apply_of_mem (p : ZMod 2) {q : ZMod 2} {u : M}
    (hu : u ∈ P.piece q) :
    P.ofParity.koszulTwist (p.val : ℤ) u = koszulBichar R p q • u := by
  rcases q.eq_zero_or_eq_one with rfl | rfl
  · rw [koszulTwist_apply_of_mem _ (show u ∈ P.ofParity.piece 0 by rwa [ofParity_piece_zero])]
    rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp
  · rw [koszulTwist_apply_of_mem _ (show u ∈ P.ofParity.piece 1 by rwa [ofParity_piece_one])]
    rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp [ZMod.val_one]

/-- The fermion-number operator fixes every even vector. -/
theorem koszulTwist_ofParity_one_apply_of_mem_zero {u : M} (hu : u ∈ P.piece 0) :
    P.ofParity.koszulTwist 1 u = u :=
  koszulTwist_apply_of_mem_zero _ (by rwa [ofParity_piece_zero]) 1

/-- The fermion-number operator negates every odd vector. -/
theorem koszulTwist_ofParity_one_apply_of_mem_one {u : M} (hu : u ∈ P.piece 1) :
    P.ofParity.koszulTwist 1 u = -u := by
  rw [koszulTwist_one_apply_of_mem _ (show u ∈ P.ofParity.piece 1 by rwa [ofParity_piece_one])]
  simp

/-- The fermion-number operator is `2 π₀ - id`, where `π₀` is the projection onto the even piece
along the odd piece, as in Definition 3.27 of Popov–Rastelli. -/
theorem koszulTwist_ofParity_one_eq_projection :
    P.ofParity.koszulTwist 1 =
      (2 : R) • (P.piece 0).projection (P.piece 1) P.isInternal.isCompl_fin_two -
        LinearMap.id := by
  have hc : IsCompl (P.piece 0) (P.piece 1) := P.isInternal.isCompl_fin_two
  ext u
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := u))
  have hp : (P.piece 0).projection (P.piece 1) hc (u₀ + u₁) = u₀ := by
    rw [map_add, Submodule.projection_apply_of_mem_left hc h₀,
      Submodule.projection_apply_of_mem_right hc h₁, add_zero]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, hp, LinearMap.id_apply, map_add,
    koszulTwist_ofParity_one_apply_of_mem_zero P h₀, koszulTwist_ofParity_one_apply_of_mem_one P h₁]
  module

end TauCeti.InternalGrading
