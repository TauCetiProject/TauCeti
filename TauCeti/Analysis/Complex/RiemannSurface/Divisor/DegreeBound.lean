/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Map
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic

/-!
# The degree bound for global sections of divisor sheaves

Let `X` be a compact connected Riemann surface and write `h⁰(D)` for the dimension of the global
sections of the divisor sheaf `𝒪(D)`. Adding a point `x` raises `h⁰ - h¹` by one
(`TauCeti.RiemannSurface.finrank_pointTwist_euler_characteristic`) and does not raise `h¹`
(`TauCeti.RiemannSurface.finrank_divisorCechCohomology_one_le_of_le`), so it raises `h⁰` by at
most one. Removing `deg D + 1` copies of a point from `D` leaves a divisor of negative degree,
which has no global sections, so `h⁰(D) ≤ deg D + 1` whenever `deg D ≥ -1`.

## Main results

* `TauCeti.RiemannSurface.finrank_divisorSheaf_add_nsmul_ofPoint_le`: `h⁰(D + m x) ≤ h⁰(D) + m`.
* `TauCeti.RiemannSurface.finrank_divisorSheaf_le_toNat_degree_add_one`: `h⁰(D) ≤ deg D + 1`,
  read as `0` when `deg D + 1 < 0`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §16.
-/

public section

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- **Adding a point raises `h⁰` by at most one**: `h⁰(D + x) ≤ h⁰(D) + 1`, since adding a point
raises `h⁰ - h¹` by one and does not raise `h¹`. -/
theorem finrank_divisorSheaf_add_ofPoint_le (D : WeilDivisor X) (x : X) :
    Module.finrank ℂ ((divisorSheaf (D + WeilDivisor.ofPoint x)).obj.obj (op ⊤)) ≤
      Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) + 1 := by
  have h := finrank_pointTwist_euler_characteristic D x
  have h₁ := finrank_divisorCechCohomology_one_le_of_le
    (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg x) : D ≤ D + WeilDivisor.ofPoint x)
  omega

/-- **Adding `m` points raises `h⁰` by at most `m`**: `h⁰(D + m x) ≤ h⁰(D) + m`. -/
theorem finrank_divisorSheaf_add_nsmul_ofPoint_le (D : WeilDivisor X) (x : X) (m : ℕ) :
    Module.finrank ℂ ((divisorSheaf (D + m • WeilDivisor.ofPoint x)).obj.obj (op ⊤)) ≤
      Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) + m := by
  induction m with
  | zero => rw [zero_smul, add_zero, add_zero]
  | succ m ih =>
    rw [succ_nsmul, ← add_assoc]
    exact (finrank_divisorSheaf_add_ofPoint_le _ x).trans (by omega)

/-- **`h⁰(D) ≤ deg D + 1`**, where the right side is read as `0` when `deg D + 1 < 0`: removing
`deg D + 1` copies of a point leaves a divisor of negative degree, with no global sections, and
adding each copy back raises `h⁰` by at most one. -/
theorem finrank_divisorSheaf_le_toNat_degree_add_one (D : WeilDivisor X) :
    Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) ≤ (WeilDivisor.degree D + 1).toNat := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := X)
  have hneg : WeilDivisor.degree
      (D - (WeilDivisor.degree D + 1).toNat • WeilDivisor.ofPoint x) < 0 := by
    rw [map_sub, map_nsmul, WeilDivisor.degree_ofPoint, nsmul_eq_mul, mul_one]
    omega
  have h := finrank_divisorSheaf_add_nsmul_ofPoint_le
    (D - (WeilDivisor.degree D + 1).toNat • WeilDivisor.ofPoint x) x
    (WeilDivisor.degree D + 1).toNat
  rwa [sub_add_cancel, finrank_divisorSheaf_eq_zero_of_degree_neg hneg, zero_add] at h

end TauCeti.RiemannSurface
