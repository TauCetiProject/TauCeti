/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Lifting invertible matrices

An invertible matrix lifts along a surjective ring homomorphism that reflects units, such as the
quotient map by an ideal contained in the Jacobson radical: lift its entries arbitrarily, and the
determinant of the lift is a unit because its image is one.

This is the general-linear counterpart of `Matrix.SpecialLinearGroup.map_surjective`. It makes
reduction `GL_n(O) → GL_n(O ⧸ I)` surjective over a local ring `O`, so that indices of
congruence subgroups of `GL_n(O)` can be computed over `O ⧸ I`.

## Main declarations

* `Matrix.GeneralLinearGroup.map_surjective`: a surjective ring homomorphism that reflects units
  is surjective on general linear groups.
* `Matrix.GeneralLinearGroup.coe_inv_mul_eq_map`: if `A` maps to `X` and `A * A'` to `Y`, then
  `A'` maps to `X⁻¹ * Y`.
* `Matrix.GeneralLinearGroup.exists_isUnit_inv_apply_and_apply`: in `GL_n(R)` over a commutative
  local ring `R`, every column `i` has a row `r` where both `g⁻¹ i r` and `g r i` are units
  (adapted from `New.exists_v_entry_eq_one_of_mem_intGL` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean,
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace Matrix.GeneralLinearGroup

/-- If `A` maps to `X` and `A * A'` maps to `Y` under `f`, then `A'` maps to `X⁻¹ * Y`. -/
theorem coe_inv_mul_eq_map {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*} [Semiring R]
    [Semiring S] (f : R →+* S) {X Y : GL n S} {A A' : Matrix n n R}
    (hX : A.map f = X) (hY : (A * A').map f = Y) :
    ((X⁻¹ * Y : GL n S) : Matrix n n S) = A'.map f := by
  rw [Units.val_mul, ← hY, Matrix.map_mul, hX, Units.inv_mul_cancel_left]

variable {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R] [CommRing S]

/-- A surjective ring homomorphism that reflects units induces a surjection on general linear
groups, including for an empty index type. -/
theorem map_surjective (φ : R →+* S) [IsLocalHom φ] (hφ : Function.Surjective φ) :
    Function.Surjective (map (n := n) φ) := by
  intro g
  choose a ha using fun i j ↦ hφ ((g : Matrix n n S) i j)
  have hM : (Matrix.of a).map φ = g := Matrix.ext ha
  have hunit : IsUnit (Matrix.of a).det := (isUnit_map_iff φ _).mp (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  refine ⟨mk'' (Matrix.of a) hunit, ext fun i j ↦ ?_⟩
  simp [ha]

/-- For an invertible matrix `g : GL n R` over a commutative local ring `R` and any index `i : n`,
there is an index `r : n` such that both `(g⁻¹) i r` and `g r i` are units. -/
theorem exists_isUnit_inv_apply_and_apply [IsLocalRing R] (g : GL n R) (i : n) :
    ∃ r : n, IsUnit (((g⁻¹ : GL n R) : Matrix n n R) i r) ∧ IsUnit ((g : Matrix n n R) r i) := by
  have h1 : ∑ r : n, ((g⁻¹ : GL n R) : Matrix n n R) i r * (g : Matrix n n R) r i = 1 := by
    rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
  obtain ⟨r, -, hr⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ) (h1 ▸ isUnit_one)
  exact ⟨r, isUnit_of_mul_isUnit_left hr, isUnit_of_mul_isUnit_right hr⟩

end Matrix.GeneralLinearGroup
