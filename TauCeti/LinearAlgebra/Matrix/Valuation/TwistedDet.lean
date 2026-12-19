/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap

/-!
# The valuation of the determinant of a semilinear map

Let `σ` be an endomorphism of a commutative ring and let `v` be a valuation with `v ∘ σ = v`. The
valuation of the `r`-fold twisted norm `x * σ x * ⋯ * σ^(r - 1) x` is then `v x ^ r`.

Over a field, let `Φ : V → V` be a `σ`-semilinear map with a basis `e` such that
`Φ ^ r (e i) = π ^ (a i) • e i`. The `r`-fold twisted norm of the matrix `A` of `Φ` is the diagonal
matrix of the `π ^ (a i)` (`LinearMap.twistedNorm_toMatrix_eq_diagonal`), so
`v (det A) ^ r = v π ^ ∑ i, a i`. For `r > 0` and `v π = exp (-1)`, this says
`v (det A) ^ r = exp (-∑ i, a i)`, which determines `v (det A)`.

## Main results

* `Valuation.map_twistedNorm`: `v (N_r x) = v x ^ r` for the twisted norm `N_r`.
* `Valuation.map_det_toMatrix_pow_eq_zpow_sum`: the valuation of the determinant of a semilinear
  map from an eigenbasis of an iterate.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  Section 4.
-/

public section

open Module

namespace Valuation

/-- If an endomorphism `σ` preserves the valuation `v`, then the `r`-fold twisted norm of `x` has
valuation `v x ^ r`. -/
theorem map_twistedNorm {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) {σ : R →* R} (hσ : ∀ x, v (σ x) = v x) (r : ℕ) (x : R) :
    v (MonoidHom.twistedNorm σ r x) = v x ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [MonoidHom.twistedNorm_succ, map_mul, hσ, ih, pow_succ']

/-- Let `σ` preserve the valuation `v`, let `π` be nonzero and let `Φ` be a `σ`-semilinear map. If
`Φ ^ r (e i) = π ^ (a i) • e i` for a basis `e`, then the determinant of the matrix of `Φ` in this
basis satisfies `v (det A) ^ r = v π ^ ∑ i, a i`. -/
theorem map_det_toMatrix_pow_eq_zpow_sum {ι L V Γ₀ : Type*} [Fintype ι] [DecidableEq ι] [Field L]
    [AddCommGroup V] [Module L V] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    {σ : L →+* L} (hσ : ∀ x, v (σ x) = v x) {Φ : V →ₛₗ[σ] V} {e : Basis ι L V} {r : ℕ} {π : L}
    (hπ : π ≠ 0) {a : ι → ℤ} (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    v (e.toMatrix (Φ ∘ e)).det ^ r = v π ^ ∑ i, a i := by
  -- The determinant commutes with the twisted norms, since `det (σ B) = σ (det B)`.
  have hdet := MonoidHom.map_twistedNorm Matrix.detMonoidHom
    (τ := (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom) (τ' := (σ : L →* L))
    (fun B ↦ by simp [RingHom.map_det]) r (e.toMatrix (Φ ∘ e))
  rw [Matrix.coe_detMonoidHom, LinearMap.twistedNorm_toMatrix_eq_diagonal he,
    Matrix.det_diagonal] at hdet
  have hvπ : v π ≠ 0 := v.ne_zero_iff.mpr hπ
  -- The product of the powers `v π ^ a i` is the power with the summed exponent.
  have hsum (s : Finset ι) : ∏ i ∈ s, v π ^ a i = v π ^ ∑ i ∈ s, a i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ hvπ, ih]
  rw [← map_twistedNorm v (σ := (σ : L →* L)) hσ, ← hdet, map_prod, ← hsum]
  simp only [map_zpow₀]

end Valuation
