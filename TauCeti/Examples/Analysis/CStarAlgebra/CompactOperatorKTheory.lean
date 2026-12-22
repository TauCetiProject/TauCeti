/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompactOperatorKTheory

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

/-- The sum of the rank-one projections of two orthogonal unit vectors is a projection. -/
theorem isStarProjection_compactRankOne_add (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    IsStarProjection (compactRankOne x x + compactRankOne y y) :=
  (isStarProjection_compactRankOne hx).add (isStarProjection_compactRankOne hy) <|
    Subtype.ext <| by ext z; simp [hxy]

omit [CompleteSpace H] in
/-- The products of the rank-one projections of orthogonal vectors vanish. -/
private theorem compactRankOne_mul_eq_zero (hxy : inner ℂ x y = 0) :
    compactRankOne x x * compactRankOne y y = 0 :=
  Subtype.ext <| by ext z; simp [hxy]

/-- The homomorphism on `K₀` induced by the corner embedding of a projection of rank two is twice
the one of a projection of rank one. -/
theorem map_smulProjection_compactRankOne_add (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    UnitizationKZero.map (smulProjection ℂ (isStarProjection_compactRankOne_add hx hy hxy)) =
      2 • UnitizationKZero.map (smulProjection ℂ (isStarProjection_compactRankOne hx)) := by
  rw [UnitizationKZero.map_eq_add_of_orthogonal
    (φ := smulProjection ℂ (isStarProjection_compactRankOne hx))
    (ψ := smulProjection ℂ (isStarProjection_compactRankOne hy)) (by simp)
    (by simp [smul_mul_smul_comm, compactRankOne_mul_eq_zero hxy]), two_nsmul,
    UnitizationKZero.map_smulProjection_compact_eq (isStarProjection_compactRankOne hy)
      (isStarProjection_compactRankOne hx) (finrank_range_compactRankOne hy)
      (finrank_range_compactRankOne hx)]

/-- The class of a projection of rank two is twice the class of a projection of rank one. -/
theorem projectionClass_compactRankOne_add (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    UnitizationKZero.projectionClass (isStarProjection_compactRankOne_add hx hy hxy) =
      2 • UnitizationKZero.projectionClass (isStarProjection_compactRankOne hx) := by
  rw [← UnitizationKZero.map_smulProjection_one, map_smulProjection_compactRankOne_add hx hy hxy,
    _root_.smul_apply, UnitizationKZero.map_smulProjection_one]

/-- The corner embedding of a projection of rank two does not induce a surjection on `K₀`. -/
theorem not_surjective_map_smulProjection_compactRankOne_add (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    ¬ Function.Surjective (UnitizationKZero.map
      (smulProjection ℂ (isStarProjection_compactRankOne_add hx hy hxy))) := by
  intro h
  let e := compactKZeroEquiv (isStarProjection_compactRankOne hx) (finrank_range_compactRankOne hx)
  obtain ⟨z, hz⟩ := h (e 1)
  rw [map_smulProjection_compactRankOne_add hx hy hxy, _root_.smul_apply,
    ← AddEquiv.symm_apply_eq, map_nsmul] at hz
  rw [nsmul_eq_mul] at hz
  push_cast at hz
  omega

end TauCeti
