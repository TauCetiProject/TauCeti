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
# The trace and the normalised average of a Galois orbit of points

Let `W` be a Weierstrass curve and `L/K` a finite Galois extension of degree `h = [L : K]`. The
trace of a point `P ∈ W(L)` is the sum `Tr_{L/K}(P) = ∑_{σ ∈ Gal(L/K)} σ P` of its conjugates.
It is fixed by `Gal(L/K)`, so by Galois descent it is the base change of a unique point of `W(K)`,
and `Tr_{L/K}` is a homomorphism `W(L) →+ W(K)`. The normalised average of the Galois orbit
of `P` is `Av(P) = (1 / h) ⊗ Tr_{L/K}(P)`; it is not in general a point of `W(K)`, but it lies in
the rational space `ℚ ⊗[ℤ] W(K)`, where `h • Av(P) = 1 ⊗ Tr_{L/K}(P)`.

Heegner points are the motivating example: the trace from a ring class field `H` to `K` of a
Heegner point is a point of `E(K)`, and formulas for its height are written either with the trace
or with the average, which differ by the factor `h ^ 2` in every height.

## Main definitions

* `WeierstrassCurve.Affine.Point.trace`: the trace `W(L) →+ W(K)`.
* `WeierstrassCurve.Affine.Point.average`: the normalised average `W(L) →+ ℚ ⊗[ℤ] W(K)`.

## Main results

* `WeierstrassCurve.Affine.Point.map_toAlgHom_mul`: `Gal(L/K)` acts on `W(L)`.
* `WeierstrassCurve.Affine.Point.baseChange_trace`: the base change of `Tr_{L/K}(P)` to `L` is
  the sum of the conjugates of `P`.
* `WeierstrassCurve.Affine.Point.trace_baseChange`: the trace of a point of `W(K)` is `h` times
  that point.
* `WeierstrassCurve.Affine.Point.trace_map`: conjugate points have the same trace.
* `WeierstrassCurve.Affine.Point.finrank_smul_average`: `h • Av(P) = 1 ⊗ Tr_{L/K}(P)`.
* `WeierstrassCurve.Affine.Point.average_baseChange`: the average of a point of `W(K)` is that
  point.

## References

* L. Cai, J. Shu, Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number
  Theory 8 (2014), no. 10, 2523–2572, §1.
-/

public section

open scoped TensorProduct WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} (K L : Type*) [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
  [FiniteDimensional K L] [IsGalois K L]

omit [DecidableEq K] [FiniteDimensional K L] [IsGalois K L] in
/-- **`Gal(L/K)` acts on points**: the point map along a product of automorphisms is the
composite of the point maps. -/
theorem map_toAlgHom_mul (σ τ : Gal(L/K)) (P : (W⁄L).toAffine.Point) :
    map (σ * τ).toAlgHom P = map σ.toAlgHom (map τ.toAlgHom P) := by
  rw [map_map]
  exact congrArg (map · P) (AlgHom.ext fun x ↦ by simp [AlgEquiv.mul_apply])

omit [DecidableEq K] [IsGalois K L] in
/-- Conjugating the sum of the conjugates of a point permutes its summands. -/
private theorem map_sum_map (τ : Gal(L/K)) (P : (W⁄L).toAffine.Point) :
    map τ.toAlgHom (∑ σ : Gal(L/K), map σ.toAlgHom P) = ∑ σ : Gal(L/K), map σ.toAlgHom P := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ (map_toAlgHom_mul K L τ σ P).symm

/-- The sum of the conjugates of a point is the base change of a point over `K`. -/
private theorem sum_map_mem_range_baseChange (P : (W⁄L).toAffine.Point) :
    ∑ σ : Gal(L/K), map σ.toAlgHom P ∈ (baseChange (W' := W) K L).range :=
  (mem_range_baseChange_iff_fixed _).2 fun τ ↦ map_sum_map K L τ P

/-- **The trace of a point** over a finite Galois extension `L/K`: the point of `W(K)` whose base
change to `L` is the sum `∑_{σ ∈ Gal(L/K)} σ P` of the conjugates of `P`. -/
noncomputable def trace : (W⁄L).toAffine.Point →+ (W⁄K).toAffine.Point :=
  (AddMonoidHom.ofInjective (map_injective (W' := W) (Algebra.ofId K L))).symm.toAddMonoidHom.comp
    ((∑ σ : Gal(L/K), map (W' := W) σ.toAlgHom).codRestrict _ fun P ↦ by
      simpa only [AddMonoidHom.finsetSum_apply] using sum_map_mem_range_baseChange K L P)

/-- **The base change of the trace is the sum of the conjugates.** -/
@[simp]
theorem baseChange_trace (P : (W⁄L).toAffine.Point) :
    baseChange K L (trace K L P) = ∑ σ : Gal(L/K), map σ.toAlgHom P := by
  rw [trace, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.apply_ofInjective_symm, AddMonoidHom.codRestrict_apply]
  exact AddMonoidHom.finsetSum_apply _ _ _

/-- The trace of `P` is the point of `W(K)` whose base change is the sum of the conjugates of
`P`. -/
theorem trace_eq_iff {P : (W⁄L).toAffine.Point} {Q : (W⁄K).toAffine.Point} :
    trace K L P = Q ↔ baseChange K L Q = ∑ σ : Gal(L/K), map σ.toAlgHom P := by
  rw [← baseChange_trace, (map_injective _).eq_iff, eq_comm]

/-- **The trace of a point of `W(K)` is `[L : K]` times that point.** -/
@[simp]
theorem trace_baseChange (Q : (W⁄K).toAffine.Point) :
    trace K L (baseChange K L Q) = Module.finrank K L • Q := by
  rw [trace_eq_iff, map_nsmul, ← IsGalois.card_aut_eq_finrank]
  simp [map_baseChange]

/-- **Conjugate points have the same trace.** -/
@[simp]
theorem trace_map (τ : Gal(L/K)) (P : (W⁄L).toAffine.Point) :
    trace K L (map τ.toAlgHom P) = trace K L P := by
  rw [trace_eq_iff, baseChange_trace]
  exact (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ (map_toAlgHom_mul K L σ τ P).symm).symm

/-- **The normalised average of a Galois orbit**: `Av(P) = [L : K]⁻¹ ⊗ Tr_{L/K}(P)` in the
rational space `ℚ ⊗[ℤ] W(K)`. -/
noncomputable def average : (W⁄L).toAffine.Point →+ ℚ ⊗[ℤ] (W⁄K).toAffine.Point :=
  (TensorProduct.mk ℤ ℚ _ (Module.finrank K L : ℚ)⁻¹).toAddMonoidHom.comp (trace K L)

/-- The average of `P` is `[L : K]⁻¹ ⊗ Tr_{L/K}(P)`. -/
theorem average_apply (P : (W⁄L).toAffine.Point) :
    average K L P = (Module.finrank K L : ℚ)⁻¹ ⊗ₜ trace K L P := by
  simp [average]

/-- **The average is the trace divided by the degree**: `[L : K] • Av(P) = 1 ⊗ Tr_{L/K}(P)`. -/
theorem finrank_smul_average (P : (W⁄L).toAffine.Point) :
    (Module.finrank K L : ℚ) • average K L P = 1 ⊗ₜ trace K L P := by
  rw [average_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

/-- **The average of a point of `W(K)` is that point.** -/
@[simp]
theorem average_baseChange (Q : (W⁄K).toAffine.Point) :
    average K L (baseChange K L Q) = 1 ⊗ₜ Q := by
  rw [average_apply, trace_baseChange, ← Nat.cast_smul_eq_nsmul ℤ, ← TensorProduct.smul_tmul,
    zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

/-- **Conjugate points have the same average.** -/
@[simp]
theorem average_map (τ : Gal(L/K)) (P : (W⁄L).toAffine.Point) :
    average K L (map τ.toAlgHom P) = average K L P := by
  rw [average_apply, average_apply, trace_map]

end WeierstrassCurve.Affine.Point
