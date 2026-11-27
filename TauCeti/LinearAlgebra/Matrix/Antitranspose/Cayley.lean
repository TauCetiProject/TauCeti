/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CayleyChart
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

/-!
# The Cayley coordinate and the antitranspose

The Cayley coordinate `TauCeti.cayleyCoord 1`, `x ↦ (1 - x)(1 + x)⁻¹`, exchanges matrices `Y`
that are anti-fixed by the antitranspose, `Yᴬ = -Y`, with matrices `u` whose antitranspose is
their inverse, `u * uᴬ = 1`. For the antidiagonal matrix `J_l` these are the Lie algebra and the
points of the orthogonal group of `J_l`, since `J_l Yᵀ J_l = Yᴬ`.

## Main results

* `Matrix.cayleyCoord_one_mul_antitranspose_cayleyCoord_one`: for nilpotent `Y` with `Yᴬ = -Y`,
  the Cayley coordinate `u` of `Y` satisfies `u * uᴬ = 1`.
* `Matrix.antitranspose_cayleyCoord_one`: for `u * uᴬ = 1` and `1 + u` invertible, the Cayley
  coordinate `Y` of `u` satisfies `Yᴬ = -Y`.
-/

public section

open TauCeti Polynomial

namespace Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

open Finset in
/-- **The Cayley coordinate of a nilpotent `Y` with `Yᴬ = -Y` is inverted by its
antitranspose.** -/
theorem cayleyCoord_one_mul_antitranspose_cayleyCoord_one {Y : Matrix (Fin m) (Fin m) R}
    (hY : IsNilpotent Y) (hA : Y.antitranspose = -Y) :
    cayleyCoord 1 Y * (cayleyCoord 1 Y).antitranspose = 1 := by
  obtain ⟨n, hn⟩ := hY
  have hc : cayleyCoord 1 Y = aeval Y ((1 - X) * ∑ i ∈ range n, (-X : R[X]) ^ i) := by
    simp [cayleyCoord_one_eq_mul_geom_sum hn, map_sum]
  have h3 : aeval (-Y) ((1 - X) * ∑ i ∈ range n, (-X : R[X]) ^ i) =
      aeval Y ((1 + X) * ∑ i ∈ range n, (X : R[X]) ^ i) := by
    simp [map_sum]
  have h4 : ((1 - X) * ∑ i ∈ range n, (-X : R[X]) ^ i) *
      ((1 + X) * ∑ i ∈ range n, (X : R[X]) ^ i) = (1 - (-X) ^ n) * (1 - X ^ n) := by
    rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]; ring
  rw [hc, antitranspose_aeval, hA, h3, ← map_mul, h4]
  simp [neg_pow Y, hn]

/-- **The Cayley coordinate of a matrix inverted by its antitranspose is anti-fixed by the
antitranspose**: for `u * uᴬ = 1` with `1 + u` invertible, `Y = (1 - u)(1 + u)⁻¹` satisfies
`Yᴬ = -Y`. -/
theorem antitranspose_cayleyCoord_one {u : Matrix (Fin m) (Fin m) R} (hu : IsUnit (1 + u))
    (h : u * u.antitranspose = 1) :
    (cayleyCoord 1 u).antitranspose = -cayleyCoord 1 u := by
  set Y := cayleyCoord 1 u
  have h2 := congrArg antitranspose (cayleyCoord_mul_add hu)
  rw [antitranspose_mul, antitranspose_add, antitranspose_one, antitranspose_sub,
    antitranspose_one, sub_eq_add_neg] at h2
  have h3 : (1 + u) * Y.antitranspose = u - 1 := by
    calc (1 + u) * Y.antitranspose = u * ((1 + u.antitranspose) * Y.antitranspose) := by
          rw [← mul_assoc, mul_add, h, mul_one, add_comm]
      _ = u - 1 := by rw [h2, mul_add, mul_one, mul_neg, h, ← sub_eq_add_neg]
  have h5 : (1 + u) * (Y.antitranspose + Y) = 0 := by
    rw [mul_add, h3, one_add_mul_cayleyCoord_one hu]
    abel
  exact eq_neg_of_add_eq_zero_left (hu.mul_right_eq_zero.mp h5)

end Matrix
