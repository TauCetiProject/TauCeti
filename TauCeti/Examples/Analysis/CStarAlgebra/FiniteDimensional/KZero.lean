/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.MultiplicityMatrix.KZero
public import TauCeti.Examples.Analysis.CStarAlgebra.FiniteDimensional.MultiplicityMatrix

/-!
# Examples: `K₀` of matrix algebras in minimal-projection coordinates

* **Corner embeddings `M₁(ℂ) → M₂(ℂ)`**: both have multiplicity `1`, so they induce the identity
  of `ℤ` on `K₀`, sending the class of a rank-one projection to the class of a rank-one projection.
* **Scales of `M₂(ℂ)` and `M₃(ℂ)`**: both have ordered `K₀`-group `ℤ` with positive cone `ℕ`, but
  their scales are `{0, 1, 2}` and `{0, 1, 2, 3}`; the element `3` lies in the second and not in
  the first.
-/

public section

namespace TauCeti.KZeroMatrixExample

open ProjectionKZero MultiplicityMatrixExample

/-- The corner embeddings `M₁(ℂ) → M₂(ℂ)` induce the identity of `ℤ` on `K₀` in
minimal-projection coordinates. -/
theorem cstarMatrixPiRankEquiv_map_cornerEmbedding (c : Fin 2)
    (x : ProjectionKZero (Unit → CStarMatrix (Fin 1) (Fin 1) ℂ)) :
    cstarMatrixPiRankEquiv _ (map (NonUnitalStarRingHom.ofClass (cornerEmbedding c)) x) =
      cstarMatrixPiRankEquiv _ x := by
  rw [NonUnitalStarAlgHom.cstarMatrixPiRankEquiv_map, multiplicityMatrix_cornerEmbedding,
    Matrix.map_one _ Nat.cast_zero Nat.cast_one, Matrix.one_mulVec]

/-- The element `3` of `K₀(M₃(ℂ)) ≅ ℤ` is the class of a projection of `M₃(ℂ)`. -/
theorem symm_three_mem_scale_cstarMatrix_three :
    (cstarMatrixPiRankEquiv fun _ : Unit ↦ Fin 3).symm (fun _ ↦ 3) ∈
      scale (Unit → CStarMatrix (Fin 3) (Fin 3) ℂ) := by
  rw [mem_scale_iff_cstarMatrixPiRankEquiv_mem_Icc, AddEquiv.apply_symm_apply]
  exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- The element `3` of `K₀(M₂(ℂ)) ≅ ℤ` is not the class of a projection of `M₂(ℂ)`. -/
theorem symm_three_notMem_scale_cstarMatrix_two :
    (cstarMatrixPiRankEquiv fun _ : Unit ↦ Fin 2).symm (fun _ ↦ 3) ∉
      scale (Unit → CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [mem_scale_iff_cstarMatrixPiRankEquiv_mem_Icc, AddEquiv.apply_symm_apply]
  rintro ⟨-, h⟩
  have := h ()
  simp at this

end TauCeti.KZeroMatrixExample
