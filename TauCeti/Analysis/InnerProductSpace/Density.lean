/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orientation
public import TauCeti.LinearAlgebra.Density.Orientation

/-!
# The volume density of a real inner product space

A finite-dimensional real inner product space `V` of dimension `n` carries a canonical density of
degree `n`, with no choice of orientation: on an `n`-tuple `v` it is the square root of the Gram
determinant, `√(det ⟪vᵢ, vⱼ⟫)`. It is the absolute value of the volume form of either orientation
(`TauCeti.volumeDensity_apply_eq_abs_volumeForm`), it is the density of that volume form
(`TauCeti.toDensity_volumeForm`), and it takes the value `1` on every orthonormal basis
(`TauCeti.volumeDensity_apply_orthonormal`). Fibrewise on tangent spaces it gives the Riemannian
density of a Riemannian manifold.

## Main definitions

* `TauCeti.volumeDensity V n`: the density `v ↦ √(det ⟪vᵢ, vⱼ⟫)` of degree `n = dim V`.

## Main results

* `TauCeti.volumeDensity_apply_eq_abs_volumeForm`: `volumeDensity V n v = |o.volumeForm v|`.
* `TauCeti.toDensity_volumeForm`: the density of the volume form of any orientation is the volume
  density.
* `TauCeti.volumeDensity_apply_orthonormal`: the value on an orthonormal basis is `1`.
-/

public section

noncomputable section

open Module

namespace TauCeti

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ)
  [Fact (finrank ℝ V = n)]

/-- The volume density of a real inner product space of dimension `n`: on an `n`-tuple `v` its
value is `√(det ⟪vᵢ, vⱼ⟫)`, the absolute value of the volume form of either orientation. -/
def volumeDensity : Density V n where
  toFun v := √(Matrix.gram ℝ v).det
  map_comp T v := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LinearMap.det_eq_one_of_finrank_eq_zero (Fact.out : finrank ℝ V = 0)]
    have : FiniteDimensional ℝ V :=
      Module.finite_of_finrank_pos ((Fact.out : finrank ℝ V = n) ▸ hn)
    let b : Basis (Fin n) ℝ V := finBasisOfFinrankEq ℝ V Fact.out
    simp only [← b.orientation.abs_volumeForm_apply_eq_sqrt_det_gram]
    rw [b.orientation.volumeForm.eq_smul_basis_det b]
    simp only [smul_apply, b.det_comp, smul_eq_mul, abs_mul, absHom_apply]
    ring

variable {V n}

/-- The volume density of `v` is the square root of the Gram determinant of `v`. -/
theorem volumeDensity_apply (v : Fin n → V) : volumeDensity V n v = √(Matrix.gram ℝ v).det :=
  (rfl)

/-- The volume density is nonnegative. -/
theorem volumeDensity_apply_nonneg (v : Fin n → V) : 0 ≤ volumeDensity V n v :=
  Real.sqrt_nonneg _

/-- The volume density is the absolute value of the volume form of any orientation. -/
theorem volumeDensity_apply_eq_abs_volumeForm (o : Orientation ℝ V (Fin n)) (v : Fin n → V) :
    volumeDensity V n v = |o.volumeForm v| := by
  rw [volumeDensity_apply, o.abs_volumeForm_apply_eq_sqrt_det_gram]

/-- The density of the volume form of any orientation is the volume density. -/
@[simp]
theorem toDensity_volumeForm [FiniteDimensional ℝ V] (o : Orientation ℝ V (Fin n)) :
    o.volumeForm.toDensity o = volumeDensity V n := by
  classical
  let b : Basis (Fin n) ℝ V := finBasisOfFinrankEq ℝ V Fact.out
  refine b.charDensity_ext ?_
  rw [volumeDensity_apply, AlternatingMap.toDensity_apply]
  split_ifs with hb
  · exact o.volumeForm_apply_eq_sqrt_det_gram b hb
  · rw [o.volumeForm_apply_eq_neg_sqrt_det_gram b hb, neg_neg]

/-- The volume density takes the value `1` on every orthonormal basis. -/
@[simp]
theorem volumeDensity_apply_orthonormal (b : OrthonormalBasis (Fin n) ℝ V) :
    volumeDensity V n b = 1 := by
  rw [volumeDensity_apply_eq_abs_volumeForm b.toBasis.orientation,
    Orientation.abs_volumeForm_apply_of_orthonormal]

/-- The volume density of a basis is positive. -/
theorem volumeDensity_apply_basis_pos (b : Basis (Fin n) ℝ V) : 0 < volumeDensity V n b := by
  rw [volumeDensity_apply_eq_abs_volumeForm b.orientation]
  exact abs_pos.2 (b.orientation.volumeForm_apply_pos_iff.2 rfl).ne'

end TauCeti
