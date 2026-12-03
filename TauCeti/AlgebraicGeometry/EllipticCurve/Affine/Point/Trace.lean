/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent

/-!
# The Galois trace and average of a point

Let `W` be a Weierstrass curve over a commutative ring `R`, and `L/K` a finite Galois extension of
fields over `R`, of degree `h`. The **trace** of a point `P ∈ W(L)` is the sum of its Galois
conjugates, `Tr(P) = ∑_{σ ∈ Gal(L/K)} σ P`. It is fixed by `Gal(L/K)`, so by Galois descent
(`WeierstrassCurve.Affine.Point.mem_range_baseChange_iff_fixed`) it is the base change of a unique
point of `W(K)`; this point of `W(K)` is `WeierstrassCurve.Affine.Point.trace K L P`.

The **normalised average** of `P` is `Av(P) = (1 / h) ⊗ Tr(P)`, an element of the rational
Mordell–Weil space `ℚ ⊗[ℤ] W(K)` rather than of `W(K)`: dividing by `h` is in general only
possible after tensoring with `ℚ`. On a point already defined over `K` the trace is
multiplication by `h` and the average is the point itself.

The trace is the form in which Heegner points enter the Gross–Zagier formula of
Cai–Shu–Tian (`P_K(f) = Tr_{H/K} f(P)`), while character averages of Galois orbits are written with
`Av`; the two differ by the factor `h`, hence by `h²` in every height.

## Main definitions

* `WeierstrassCurve.Affine.Point.trace`: the trace `W(L) →+ W(K)` of a finite Galois extension.
* `WeierstrassCurve.Affine.Point.average`: the normalised average `W(L) →+ ℚ ⊗[ℤ] W(K)`.

## Main results

* `WeierstrassCurve.Affine.Point.baseChange_trace`: the base change of `Tr(P)` to `L` is the sum
  of the Galois conjugates of `P`; `WeierstrassCurve.Affine.Point.trace_eq_iff` characterises
  the trace by this property.
* `WeierstrassCurve.Affine.Point.trace_map`: the trace is constant on Galois orbits.
* `WeierstrassCurve.Affine.Point.trace_baseChange`: on a point of `W(K)`, the trace is
  multiplication by `[L : K]`.
* `WeierstrassCurve.Affine.Point.finrank_smul_average`: `h • Av(P) = 1 ⊗ Tr(P)`.
* `WeierstrassCurve.Affine.Point.average_baseChange`: the average of a point of `W(K)` is the
  point itself.

## References

* L. Cai, J. Shu, Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number
  Theory 8 (2014), no. 10, 2523–2572, §1.
-/

public section

open scoped TensorProduct WeierstrassCurve.Affine
open TensorProduct Module

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] (K L : Type*) [Field K] [Field L] [Algebra R K] [Algebra R L]
  [Algebra K L] [IsScalarTower R K L] [DecidableEq L] {W : WeierstrassCurve R}
  [FiniteDimensional K L]

omit [FiniteDimensional K L] in
/-- Acting by `σ` and then by `τ` on a point is acting by `τ * σ`. -/
private theorem map_map_toAlgHom (τ σ : L ≃ₐ[K] L) (P : (W⁄L).toAffine.Point) :
    map τ.toAlgHom (map σ.toAlgHom P) = map (τ * σ).toAlgHom P := by
  rw [map_map]
  exact congrArg (map · P) (AlgHom.ext fun x ↦ (AlgEquiv.mul_apply τ σ x).symm)

/-- An automorphism of `L/K` permutes the Galois conjugates of a point, so it fixes their sum. -/
private theorem map_sum_map (τ : L ≃ₐ[K] L) (P : (W⁄L).toAffine.Point) :
    map τ.toAlgHom (∑ σ : L ≃ₐ[K] L, map σ.toAlgHom P) = ∑ σ : L ≃ₐ[K] L, map σ.toAlgHom P := by
  simp_rw [map_sum, map_map_toAlgHom]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ rfl

variable [DecidableEq K] [IsGalois K L]

/-- The sum of the Galois conjugates of a point of `W(L)` is defined over `K`. -/
private theorem sum_map_mem_range (P : (W⁄L).toAffine.Point) :
    (∑ σ : L ≃ₐ[K] L, map σ.toAlgHom P) ∈ (baseChange (W' := W) K L).range :=
  AddMonoidHom.mem_range.mpr <| (Point.mem_range_baseChange_iff_fixed _).mpr (map_sum_map K L · P)

/-- **The trace of a point** along a finite Galois extension `L/K`: the point of `W(K)` whose base
change to `L` is the sum `∑_{σ ∈ Gal(L/K)} σ P` of the Galois conjugates of `P`. -/
noncomputable def trace : (W⁄L).toAffine.Point →+ (W⁄K).toAffine.Point :=
  (AddMonoidHom.ofInjective (map_injective (W' := W) (Algebra.ofId K L))).symm.toAddMonoidHom.comp
    ((∑ σ : L ≃ₐ[K] L, map (W' := W) σ.toAlgHom).codRestrict _ fun P ↦ by
      rw [AddMonoidHom.finsetSum_apply]
      exact sum_map_mem_range K L P)

/-- **The trace is the sum of the Galois conjugates**, read in `W(L)`. -/
theorem baseChange_trace (P : (W⁄L).toAffine.Point) :
    baseChange K L (trace K L P) = ∑ σ : L ≃ₐ[K] L, map σ.toAlgHom P := by
  rw [trace, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.apply_ofInjective_symm, AddMonoidHom.codRestrict_apply]
  exact AddMonoidHom.finsetSum_apply _ _ _

/-- The trace is the unique point of `W(K)` whose base change is the sum of the Galois
conjugates. -/
theorem trace_eq_iff {P : (W⁄L).toAffine.Point} {Q : (W⁄K).toAffine.Point} :
    trace K L P = Q ↔ baseChange K L Q = ∑ σ : L ≃ₐ[K] L, map σ.toAlgHom P := by
  rw [← baseChange_trace, (map_injective (W' := W) (Algebra.ofId K L)).eq_iff, eq_comm]

/-- **The trace is constant on Galois orbits.** -/
@[simp]
theorem trace_map (σ : L ≃ₐ[K] L) (P : (W⁄L).toAffine.Point) :
    trace K L (map σ.toAlgHom P) = trace K L P := by
  rw [trace_eq_iff, baseChange_trace]
  simp_rw [map_map_toAlgHom]
  exact (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ ↦ rfl).symm

/-- **The trace of a point of `W(K)` is `[L : K]` times the point**: each of the `[L : K]` Galois
conjugates of its base change is the base change itself. -/
@[simp]
theorem trace_baseChange (Q : (W⁄K).toAffine.Point) :
    trace K L (baseChange K L Q) = finrank K L • Q := by
  rw [trace_eq_iff, map_nsmul]
  simp_rw [map_baseChange]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

/-- **The normalised average of a point** along a finite Galois extension `L/K`: the element
`(1 / [L : K]) ⊗ Tr(P)` of the rational Mordell–Weil space `ℚ ⊗[ℤ] W(K)`. -/
noncomputable def average : (W⁄L).toAffine.Point →+ ℚ ⊗[ℤ] (W⁄K).toAffine.Point :=
  (TensorProduct.mk ℤ ℚ (W⁄K).toAffine.Point (finrank K L : ℚ)⁻¹).toAddMonoidHom.comp
    (trace K L)

/-- The average of `P` is `(1 / [L : K]) ⊗ Tr(P)`. -/
theorem average_apply (P : (W⁄L).toAffine.Point) :
    average K L P = (finrank K L : ℚ)⁻¹ ⊗ₜ trace K L P := by
  simp [average]

/-- **The trace is `[L : K]` times the average**, in `ℚ ⊗[ℤ] W(K)`. -/
theorem finrank_smul_average (P : (W⁄L).toAffine.Point) :
    (finrank K L : ℚ) • average K L P = 1 ⊗ₜ trace K L P := by
  rw [average_apply, smul_tmul', smul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne')]

/-- **The average is constant on Galois orbits.** -/
@[simp]
theorem average_map (σ : L ≃ₐ[K] L) (P : (W⁄L).toAffine.Point) :
    average K L (map σ.toAlgHom P) = average K L P := by
  rw [average_apply, average_apply, trace_map]

/-- **The average of a point of `W(K)` is the point itself**, viewed in `ℚ ⊗[ℤ] W(K)`. -/
@[simp]
theorem average_baseChange (Q : (W⁄K).toAffine.Point) :
    average K L (baseChange K L Q) = 1 ⊗ₜ Q := by
  rw [average_apply, trace_baseChange, ← smul_tmul, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne')]

end WeierstrassCurve.Affine.Point

end
