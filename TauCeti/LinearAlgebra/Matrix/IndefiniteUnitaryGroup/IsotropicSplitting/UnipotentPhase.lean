/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Algebra.Group.AddChar.Star

/-!
# The Heisenberg phase of a unipotent translate

For a splitting with isotropic frames `k,l` and core `ι`, lift a matrix slice index
`x` to the map `x kCoord` and translate this map on the right by the unipotent element
`n(c,b)`. The translated map `y` has restrictions `y k = x` and `y ι = x cᴴ A₀`.
Its mixed Heisenberg phase `ψ((j/2) tr((y l)ᴴ B (y k)))` equals
`ψ(tr(b xᴴ B x)/2)`. In particular the phase depends only on the Gram matrix of the
index and the central parameter, even when the core displacement is nonzero.

This is the trace calculation in `New.Space.Splitting.homSlice_radicalElement` in
[grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/MixedModel.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

private theorem star_trace_mul_hermitian {R p : Type*} [NonUnitalNonAssocCommSemiring R]
    [StarRing R] [Fintype p] {B : Matrix p p R} (hB : B.IsHermitian)
    (z : Matrix p p R) :
    star (z * B).trace = (zᴴ * B).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, hB.eq, trace_mul_comm]

private theorem map_eq_of_add_star_eq (S : Type*) [Semiring S] [Invertible (2 : S)]
    {A : Type*} [AddCommGroup A] [StarAddMonoid A] [Module S A]
    {M : Type*} [Monoid M] (ψ : AddChar A M)
    (hψ : ∀ a, ψ (star a) = ψ a) {a b : A} (hab : a + star a = b + star b) :
    ψ a = ψ b := by
  have hskew : a - b ∈ skewAdjoint A := by
    rw [skewAdjoint.mem_iff, star_sub]
    calc
      star a - star b = (a + star a) - (b + star b) - (a - b) := by abel
      _ = -(a - b) := by rw [hab, sub_self, zero_sub]
  calc
    ψ a = ψ (a - b + b) := by rw [sub_add_cancel]
    _ = ψ b := by rw [AddChar.map_add_eq_mul, ψ.map_eq_one_of_mem_skewAdjoint S hψ hskew, one_mul]

variable {R : Type*} [CommRing R] [StarRing R]
  {m n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype p] [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}
  (D : IsotropicSplitting A A₀ p) [Invertible (2 : R)]
  {j : Rˣ} (hj : star (j : R) = -j)

/-- The three restrictions of a lifted matrix index after translation by a unipotent element.
The core component is the Heisenberg translation of the lower-dimensional slice. -/
theorem unipotent_sliceCoordinates (x : Matrix m p R) (c : Matrix n₀ p R) (b : Matrix p p R) :
    let y := x * D.kCoord * ((D.unipotent hj c b : GL n R) : Matrix n n R)
    y * D.k = x ∧ y * D.ι = x * (cᴴ * A₀) ∧
      y * D.l = -(x * (⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + cᴴ * A₀ * c))) := by
  dsimp only
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub]

/-- Evaluating the mixed Heisenberg phase on the actual unipotent translate of a
lifted matrix index gives the half-trace character of its Gram matrix. -/
theorem map_trace_unipotent_slice [Fintype m] {M : Type*} [Monoid M] (ψ : AddChar R M)
    (hψ : ∀ a, ψ (star a) = ψ a) {B : Matrix m m R} (hB : B.IsHermitian)
    (x : Matrix m p R) (c : Matrix n₀ p R) (b : Matrix p p R) :
    let y := x * D.kCoord * ((D.unipotent hj c b : GL n R) : Matrix n n R)
    ψ ((j : R) * ⅟2 * (((y * D.l)ᴴ * B) * (y * D.k)).trace) =
      ψ (⅟(2 : R) * (b * (xᴴ * B * x)).trace) := by
  dsimp only
  obtain ⟨hk, -, hl⟩ := D.unipotent_sliceCoordinates hj x c b
  let G := xᴴ * B * x
  let C := cᴴ * A₀ * c
  have hG : G.IsHermitian := by simp [G, IsHermitian, hB.eq, Matrix.mul_assoc]
  have hC : C.IsHermitian := by simp [C, IsHermitian, D.isHermitian_core.eq, Matrix.mul_assoc]
  have hj' : star (↑j⁻¹ : R) = -↑j⁻¹ :=
    skewAdjoint.mem_iff.mp (Units.inv_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hj))
  rw [hl, hk, conjTranspose_neg, conjTranspose_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ B x]
  change ψ (_ * (-((⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + C))ᴴ * G)).trace) =
    ψ (⅟(2 : R) * (b * G).trace)
  simp only [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, hC.eq,
    star_invOf, star_ofNat, hj', Matrix.smul_mul, Matrix.add_mul, trace_neg, trace_smul,
    trace_add, smul_eq_mul]
  apply map_eq_of_add_star_eq R ψ hψ
  simp only [star_mul, star_add, star_neg, star_invOf, star_ofNat, hj, hj',
    star_trace_mul_hermitian hG, conjTranspose_conjTranspose, hC.eq]
  grind [invOf_two_add_invOf_two (R := R), j.mul_inv]

end TauCeti.IsotropicSplitting
