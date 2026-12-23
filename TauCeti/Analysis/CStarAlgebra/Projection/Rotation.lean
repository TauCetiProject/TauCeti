/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Path
public import TauCeti.LinearAlgebra.Matrix.MurrayVonNeumann

/-!
# Rotation of equivalent projections

When complex scalar multiplication is compatible with multiplication and involution,
a rectangular partial isometry gives an explicit homotopy of projections between its initial
and final projections in complementary corners. The off-diagonal phases agree with conjugation
by `exp(iπt(1 - w)/2)` for the block reflection `w = [[1 - vᴴv, vᴴ], [v, 1 - vvᴴ]]`.
The formula needs no identity element, so it stays inside matrices over a nonunital ideal.

See B. Blackadar, *K-Theory for Operator Algebras*, second edition, §4.6 for the relation
between equivalence and stable homotopy.
-/

public section

namespace Matrix

open Real unitInterval

variable {A m n : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
  [TopologicalSpace A] [ContinuousSMul ℂ A] [Fintype m] [Fintype n]

/-- Rotate the initial corner of a rectangular matrix to its final corner. At angle
`θ = πt/2` the diagonal coefficients are `cos² θ` and `sin² θ`. For a partial isometry,
see `Matrix.isStarProjection_projectionRotationPath` for the compatibility assumptions
under which every point is a star projection. -/
noncomputable def projectionRotationPath (v : Matrix n m A) :
    Path (fromBlocks (vᴴ * v) 0 0 0) (fromBlocks 0 0 0 (v * vᴴ)) where
  toFun t :=
    let c : ℂ := Real.cos (π / 2 * t)
    let s : ℂ := Real.sin (π / 2 * t)
    fromBlocks (c ^ 2 • (vᴴ * v)) ((Complex.I * c * s) • vᴴ)
      ((-Complex.I * c * s) • v) (s ^ 2 • (v * vᴴ))
  continuous_toFun := by
    refine Continuous.matrix_fromBlocks ?_ ?_ ?_ ?_ <;> fun_prop
  source' := by simp
  target' := by simp

/-- Block formula for the rotation, with the positive imaginary phase in the upper right. -/
theorem projectionRotationPath_apply (v : Matrix n m A) (t : I) :
    v.projectionRotationPath t =
      let c : ℂ := Real.cos (π / 2 * t)
      let s : ℂ := Real.sin (π / 2 * t)
      fromBlocks (c ^ 2 • (vᴴ * v)) ((Complex.I * c * s) • vᴴ)
        ((-Complex.I * c * s) • v) (s ^ 2 • (v * vᴴ)) := (rfl)

variable [StarModule ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The rotation of a rectangular partial isometry consists of star projections. -/
theorem isStarProjection_projectionRotationPath {v : Matrix n m A} (hv : v * vᴴ * v = v)
    (t : I) : IsStarProjection (v.projectionRotationPath t) := by
  rw [projectionRotationPath_apply]
  dsimp only
  set c : ℂ := (Real.cos (π / 2 * t) : ℂ)
  set s : ℂ := (Real.sin (π / 2 * t) : ℂ)
  have hc : star c = c := Complex.conj_ofReal _
  have hs : star s = s := Complex.conj_ofReal _
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    unfold c s
    exact_mod_cast Real.cos_sq_add_sin_sq (π / 2 * t)
  have hv' : vᴴ * v * vᴴ = vᴴ := by
    simpa [conjTranspose_mul, Matrix.mul_assoc] using congrArg conjTranspose hv
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, fromBlocks_multiply]
    congr 1 <;>
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hv, hv', ← Matrix.mul_assoc,
        ← add_smul]
    all_goals congr 1
    · linear_combination c ^ 2 * hcs - c ^ 2 * s ^ 2 * Complex.I_sq
    · linear_combination Complex.I * c * s * hcs
    · linear_combination -Complex.I * c * s * hcs
    · linear_combination s ^ 2 * hcs - c ^ 2 * s ^ 2 * Complex.I_sq
  · rw [IsSelfAdjoint, star_eq_conjTranspose]
    simp [fromBlocks_conjTranspose, conjTranspose_smul, star_mul', star_pow, hc, hs, hi]

/-- Equivalent projections become homotopic in complementary corners, even without a unit. -/
theorem IsMurrayVonNeumannEquivalent.exists_path_fromBlocks {p : Matrix m m A}
    {q : Matrix n n A} (h : IsMurrayVonNeumannEquivalent p q) :
    ∃ γ : Path (Matrix.fromBlocks p 0 0 0) (Matrix.fromBlocks 0 0 0 q),
      ∀ t, IsStarProjection (γ t) := by
  obtain ⟨v, rfl, rfl, hv⟩ := h.exists_mul_conjTranspose_mul_self_eq
  exact ⟨v.projectionRotationPath, isStarProjection_projectionRotationPath hv⟩

end Matrix
