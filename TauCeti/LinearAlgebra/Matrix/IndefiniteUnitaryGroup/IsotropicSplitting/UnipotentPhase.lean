/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import Mathlib.Algebra.Group.AddChar
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# The Heisenberg phase of a unipotent translate

For a splitting with isotropic frames `k,l` and core `ι`, lift a matrix slice index
`x` to the map `x kCoord` and translate this map on the right by the unipotent element
`n(c,b)`. The translated map `y` satisfies `y k = x`, and `y l` is minus `x` times half of
`j⁻¹ (b + bᴴ) + cᴴ A₀ c`. Let `B` be a hermitian matrix and `ψ` an additive character of the
ring with `ψ (star a) = ψ a` for all `a`. Then the mixed Heisenberg phase
`ψ((j/2) tr((y l)ᴴ B (y k)))` equals `ψ(tr(b xᴴ B x)/2)`. In particular the phase depends only on
the Gram matrix `xᴴ B x` of the index and the central parameter, even when the core displacement
`c` is nonzero.

For two translates, the central correction in `unipotent_mul_unipotent` contributes the
trace pairing of their core displacements (`map_trace_unipotent_mul`).

This is the trace calculation in `New.Space.Splitting.homSlice_radicalElement` in
[grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/MixedModel.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {m n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype p] [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}
  (D : IsotropicSplitting A A₀ p) [Invertible (2 : R)]
  {j : Rˣ} (hj : star (j : R) = -j)

/-- Let `B` be hermitian and `ψ` a star-invariant additive character. Evaluating the mixed
Heisenberg phase `ψ((j/2) tr((y l)ᴴ B (y k)))` on the unipotent translate `y` of a lifted matrix
index `x` gives the half-trace character `ψ(tr(b xᴴ B x)/2)` of its Gram matrix `xᴴ B x`. -/
theorem map_trace_unipotent_slice [Fintype m] {M : Type*} [Monoid M] (ψ : AddChar R M)
    (hψ : ∀ a, ψ (star a) = ψ a) {B : Matrix m m R} (hB : B.IsHermitian)
    (x : Matrix m p R) (c : Matrix n₀ p R) (b : Matrix p p R) :
    let y := x * D.kCoord * ((D.unipotent hj c b : GL n R) : Matrix n n R)
    ψ ((j : R) * ⅟2 * (((y * D.l)ᴴ * B) * (y * D.k)).trace) =
      ψ (⅟(2 : R) * (b * (xᴴ * B * x)).trace) := by
  intro y
  have hk : y * D.k = x := by simp [y, Matrix.mul_assoc]
  have hl : y * D.l = -(x * (⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + cᴴ * A₀ * c))) := by
    simp [y, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub]
  have hG := Matrix.isHermitian_conjTranspose_mul_mul x hB
  have hC := Matrix.isHermitian_conjTranspose_mul_mul c D.isHermitian_core
  have hj' : star (↑j⁻¹ : R) = -↑j⁻¹ :=
    skewAdjoint.mem_iff.mp (Units.inv_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hj))
  rw [hl, hk, conjTranspose_neg, conjTranspose_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ B x]
  simp only [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, hC.eq,
    star_invOf, star_ofNat, hj', Matrix.smul_mul, Matrix.add_mul, trace_neg, trace_smul,
    trace_add, smul_eq_mul]
  apply AddChar.map_eq_of_add_star_eq R ψ hψ
  simp only [star_mul, star_add, star_neg, star_invOf, star_ofNat, hj, hj',
    hG.star_trace_mul, conjTranspose_conjTranspose, hC.eq]
  grind [invOf_two_add_invOf_two (R := R), j.mul_inv]

omit [DecidableEq p] [Invertible (2 : R)] in
/-- Pairing two core displacements against the inverse core form gives the trace of the
cross term in the unipotent multiplication law against the Gram matrix of the slice. -/
theorem trace_slice_displacement [Fintype m] (hA : A₀.IsHermitian) (hu : IsUnit A₀)
    (B : Matrix m m R) (x : Matrix m p R) (c c' : Matrix n₀ p R) :
    ((x * c'ᴴ * A₀)ᴴ * B * (x * cᴴ * A₀) * A₀⁻¹).trace =
      (cᴴ * A₀ * c' * (xᴴ * B * x)).trace := by
  rw [Matrix.mul_assoc _ (x * cᴴ * A₀), Matrix.mul_assoc (x * cᴴ),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one,
    conjTranspose_mul, hA.eq, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc _ x cᴴ, trace_mul_comm _ cᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq p] [Invertible (2 : R)] in
/-- The scaled trace character of the central parameter of a product of two unipotents
is the product of the individual characters with the Heisenberg correction between them. -/
theorem map_trace_unipotent_mul [Fintype m] {M : Type*} [Monoid M] (ψ : AddChar R M)
    (a j : R) (hA : A₀.IsHermitian) (hu : IsUnit A₀) (B : Matrix m m R)
    (x : Matrix m p R) (c c' : Matrix n₀ p R) (b b' : Matrix p p R) :
    ψ (a * ((b + j • (cᴴ * A₀ * c') + b') * (xᴴ * B * x)).trace) =
      ψ (a * (b * (xᴴ * B * x)).trace) *
        ψ (a * (j * ((x * c'ᴴ * A₀)ᴴ * B * (x * cᴴ * A₀) * A₀⁻¹).trace)) *
        ψ (a * (b' * (xᴴ * B * x)).trace) := by
  rw [trace_slice_displacement hA hu]
  simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
    mul_add, AddChar.map_add_eq_mul]

end TauCeti.IsotropicSplitting
