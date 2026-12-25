/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompactOperatorKTheory
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Sum

/-!
# Corner embeddings of rank two do not induce the stability isomorphism

Let `x` and `y` be orthogonal unit vectors of a complex Hilbert space `H`, with rank-one
projections `p = x ⊗ x*` and `q = y ⊗ y*`. The homomorphism `ℂ → K(H)`, `z ↦ z (p + q)`, sends
the generator `[1]` of `K₀(ℂ)` to `2 [p]`, twice the generator of `K₀(K(H)) ≅ ℤ`, so it does not
induce an isomorphism on `K₀`: the rank-one hypothesis of
`TauCeti.UnitizationKZero.map_smulProjection_compact_bijective` is needed.
-/

public section

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {x y : H}

/-- The homomorphism on `K₀` induced by the corner embedding of a projection of rank two is twice
the one of a projection of rank one. -/
theorem map_smulProjection_compactRankOne_self_add (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    UnitizationKZero.map ((isStarProjection_compactRankOne_self_add hx hy hxy).smulProjection ℂ) =
      2 • UnitizationKZero.map ((isStarProjection_compactRankOne_self hx).smulProjection ℂ) := by
  rw [UnitizationKZero.map_eq_add_of_orthogonal
    (φ := (isStarProjection_compactRankOne_self hx).smulProjection ℂ)
    (ψ := (isStarProjection_compactRankOne_self hy).smulProjection ℂ) (by simp)
    (by simp [smul_mul_smul_comm, hxy]), two_nsmul,
    UnitizationKZero.map_smulProjection_compact_eq (isStarProjection_compactRankOne_self hy)
      (isStarProjection_compactRankOne_self hx) (finrank_range_compactRankOne_self ℂ hy)
      (finrank_range_compactRankOne_self ℂ hx)]

/-- The class of a projection of rank two is twice the class of a projection of rank one. -/
theorem projectionClass_compactRankOne_self_add (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    UnitizationKZero.projectionClass ℂ (isStarProjection_compactRankOne_self_add hx hy hxy) =
      2 • UnitizationKZero.projectionClass ℂ (isStarProjection_compactRankOne_self hx) := by
  rw [← UnitizationKZero.map_smulProjection_one,
    map_smulProjection_compactRankOne_self_add hx hy hxy, _root_.smul_apply,
    UnitizationKZero.map_smulProjection_one]

/-- The corner embedding of a projection of rank two does not induce a surjection on `K₀`. -/
theorem not_surjective_map_smulProjection_compactRankOne_self_add (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    ¬ Function.Surjective (UnitizationKZero.map
      ((isStarProjection_compactRankOne_self_add hx hy hxy).smulProjection ℂ)) := by
  intro h
  let e := compactKZeroEquiv (isStarProjection_compactRankOne_self hx)
    (finrank_range_compactRankOne_self ℂ hx)
  obtain ⟨z, hz⟩ := h (e 1)
  rw [map_smulProjection_compactRankOne_self_add hx hy hxy, _root_.smul_apply,
    ← AddEquiv.symm_apply_eq, map_nsmul] at hz
  rw [nsmul_eq_mul] at hz
  push_cast at hz
  omega

end TauCeti
