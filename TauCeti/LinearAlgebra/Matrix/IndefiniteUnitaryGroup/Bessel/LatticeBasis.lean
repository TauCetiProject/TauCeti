/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SplitGram

/-!
# The lattice change of basis for the split Bessel frame

Let `R` be a commutative ring with involution, `ϱ` a natural number and `X` a type with a
distinguished index `k₀`. On the split Bessel space `R^(BesselIndex ϱ X)` the standard middle block
is `middleGram N = diag(1_X, -N)`, pairing the positive vectors `xᵢ` (`i ∈ X`) by the identity and
the negative line `z` by `-N`. When `N = p * star p` for a unit `p`, the single vector
`v = x_{k₀} / star p + z / N` replaces `x_{k₀}`: its change-of-basis matrix
`besselLatticeBasis p k₀` carries the standard split form to `splitGram ϱ (latticeMiddleGram N k₀)`.

`besselLatticeBasis p k₀` is the identity on the hyperbolic summands and modifies only the middle
block, replacing the column of `x_{k₀}`. The middle Gram matrix in the new basis,
`latticeMiddleGram N k₀`, has diagonal `1` on the `xᵢ` with `i ≠ k₀`, `0` at `v`, `-N` at `z` and
the cross entries `-1` between `v` and `z`.

This is the finite-adelic lattice basis of filling data: the unitary group written in this basis is
the one in which the integral points stabilise the standard lattice, so it is the change of basis
underlying the finite-adelic level structures of filling data (`TauCeti.SecondMoment.Filling`). It
parallels the diagonal `TauCeti.besselFrameDilation` of
`TauCeti/LinearAlgebra/Matrix/IndefiniteUnitaryGroup/Bessel/FrameDilation.lean`.

## Main definitions

* `TauCeti.latticeMiddleGram`: the middle Gram matrix `diag(1, -N)` written in the lattice basis.
* `TauCeti.besselLatticeBasis`: the change of basis to the lattice basis, an element of `GL`.

## Main results

* `TauCeti.gram_besselLatticeBasis`: conjugating the standard split form by
  `besselLatticeBasis p k₀` gives the split form with middle block `latticeMiddleGram N k₀`, when
  `N = p * star p`.

## References

The definitions are adapted from the Lean project grh-lean, also called riemann-hypothesis
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Spanning/Bessel/Basic.lean` (declarations `New.latticeMiddleGram`,
`New.besselLatticeBasis` and `New.gram_besselLatticeBasis`).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

/-- The middle Gram matrix `diag(1_X, -N)` written in the lattice basis in which `x_{k₀}` is
replaced by `v = x_{k₀} / star p + z / N` (with `N = p * star p`): diagonal `1` at the `xᵢ` with
`i ≠ k₀`, `0` at `v`, `-N` at `z`, and the entries `-1` at `(v, z)` and `(z, v)`. -/
def latticeMiddleGram (N : R) (k₀ : X) : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
  fromBlocks (diagonal fun j ↦ if j = k₀ then 0 else 1)
    (of fun i (_ : Unit) ↦ if i = k₀ then -1 else 0)
    (of fun (_ : Unit) j ↦ if j = k₀ then -1 else 0) (of fun _ _ ↦ -N)

/-- The middle block of a lattice change of basis over `X ⊕ {z}`: block lower triangular with
diagonal scale `a` at `x_{k₀}` (and `1` elsewhere), the entry `c` taking `x_{k₀}` to `z`, and the
identity on `z`. -/
private def latticeMid (a c : R) (k₀ : X) : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
  fromBlocks (diagonal fun j ↦ if j = k₀ then a else 1) 0
    (of fun (_ : Unit) j ↦ if j = k₀ then c else 0) 1

omit [StarRing R] in
/-- Two middle blocks `latticeMid` whose scales are inverse and whose cross entries cancel multiply
to the identity. -/
private theorem latticeMid_mul (a a' c c' : R) (k₀ : X) (ha : a * a' = 1) (hc : c * a' + c' = 0) :
    latticeMid a c k₀ * latticeMid a' c' k₀ = (1 : Matrix (X ⊕ Unit) (X ⊕ Unit) R) := by
  rw [latticeMid, latticeMid, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> ext i j <;>
    simp [Matrix.mul_apply, diagonal, Matrix.one_apply, mul_ite, ite_mul] <;> grind

omit [StarRing R] in
/-- A change of basis that is the identity outside the middle block is determined there: the product
of two such matrices is the identity exactly when their middle blocks multiply to the identity. -/
private theorem fromBlocks_latticeMid_mul (M M' : Matrix (X ⊕ Unit) (X ⊕ Unit) R)
    (h : M * M' = 1) :
    (fromBlocks 1 0 0 (fromBlocks M 0 0 1) : Matrix (BesselIndex r X) (BesselIndex r X) R) *
      fromBlocks 1 0 0 (fromBlocks M' 0 0 1) = 1 := by
  rw [fromBlocks_multiply, fromBlocks_multiply, h]
  simp [fromBlocks_one]

/-- The invertible change-of-basis matrix whose columns are the lattice basis (the hyperbolic
vectors `eₐ`, `eₐ*`; the `xᵢ` with `i ≠ k₀`; the vector `v = x_{k₀} / star p + z / (p * star p)`;
and `z`). It is the identity on the hyperbolic summands and replaces the column of `x_{k₀}`. -/
def besselLatticeBasis (p : Rˣ) (k₀ : X) : GL (BesselIndex r X) R where
  val := fromBlocks 1 0 0
    (fromBlocks (latticeMid (star (↑p⁻¹ : R)) (↑(p * star p)⁻¹ : R) k₀) 0 0 1)
  inv := fromBlocks 1 0 0
    (fromBlocks (latticeMid (star (↑p : R)) (-↑p⁻¹ : R) k₀) 0 0 1)
  val_inv := by
    refine fromBlocks_latticeMid_mul _ _ (latticeMid_mul _ _ _ _ k₀ ?_ ?_)
    · rw [← star_mul, Units.mul_inv, star_one]
    · have e1 : (↑(p * star p)⁻¹ : R) * star ↑p = ↑p⁻¹ := by
        rw [← Units.coe_star, ← Units.val_mul]
        exact congrArg Units.val
          (by rw [_root_.mul_inv_rev, mul_right_comm, _root_.inv_mul_cancel, one_mul])
      rw [e1]; ring
  inv_val := by
    refine fromBlocks_latticeMid_mul _ _ (latticeMid_mul _ _ _ _ k₀ ?_ ?_)
    · rw [← star_mul, Units.inv_mul, star_one]
    · have e2 : (↑p⁻¹ : R) * star ↑p⁻¹ = ↑(p * star p)⁻¹ := by
        rw [← Units.coe_star_inv, ← Units.val_mul]
        exact congrArg Units.val (by rw [_root_.mul_inv_rev]; exact mul_comm _ _)
      rw [← e2]; ring

/-- The matrix of `besselLatticeBasis p k₀`: the identity on the hyperbolic summands, with the
lattice middle block on the central indices. -/
private theorem coe_besselLatticeBasis (p : Rˣ) (k₀ : X) :
    (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      fromBlocks 1 0 0
        (fromBlocks (latticeMid (star (↑p⁻¹ : R)) (↑(p * star p)⁻¹ : R) k₀) 0 0 1) := (rfl)

/-- Conjugating the standard split form `splitGram ϱ (middleGram N)` by the lattice change of basis
`besselLatticeBasis p k₀` yields the split form with middle block `latticeMiddleGram N k₀`, provided
`N = p * star p`. -/
theorem gram_besselLatticeBasis (p : Rˣ) (k₀ : X) (N : R) (hN : (p : R) * star ↑p = N) :
    (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R)ᴴ *
        splitGram r (middleGram (κ := X) N) *
        (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      splitGram r (latticeMiddleGram N k₀) := by
  subst hN
  -- The norm identity that discharges the entries at the distinguished index `k₀`.
  have h_norm : (↑p : R) * star ↑p * (star ↑p⁻¹ * ↑p⁻¹) = 1 := by
    have hpp : (↑p : R) * ↑p⁻¹ = 1 := Units.mul_inv p
    have hqq : star (↑p : R) * star ↑p⁻¹ = 1 := by rw [← star_mul, Units.inv_mul, star_one]
    calc (↑p : R) * star ↑p * (star ↑p⁻¹ * ↑p⁻¹)
        = (↑p * ↑p⁻¹) * (star ↑p * star ↑p⁻¹) := by ring
      _ = 1 := by rw [hpp, hqq, mul_one]
  -- The conjugation reduces to the central block, where the entries follow from `h_norm`.
  have h_mid :
      (latticeMid (star (↑p⁻¹ : R)) (↑(p * star p)⁻¹ : R) k₀)ᴴ *
          middleGram (κ := X) ((p : R) * star ↑p) *
          latticeMid (star (↑p⁻¹ : R)) (↑(p * star p)⁻¹ : R) k₀ =
        latticeMiddleGram ((p : R) * star ↑p) k₀ := by
    ext (i | i) (j | j) <;>
      simp [latticeMid, latticeMiddleGram, middleGram_eq_fromBlocks, diagonal,
        fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_apply] <;>
      grind [star_star, star_mul, star_one, star_zero]
  rw [coe_besselLatticeBasis]
  simp only [splitGram, hyperbolicGram_eq_fromBlocks, fromBlocks_conjTranspose, conjTranspose_one,
    conjTranspose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, fromCols_mul_fromBlocks,
    fromBlocks_mul_fromRows, ← h_mid]

end TauCeti
