/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Trace
public import TauCeti.RepresentationTheory.BaseChange

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Rational Galois descent of Mordell–Weil spaces

Let `W` be a Weierstrass curve and `L/K` a field extension. The automorphisms `σ ∈ Gal(L/K)` act
on the points of `W` over `L` by group automorphisms; this is the integral representation
`galoisRepresentation`, and its scalar extension `Representation.baseChange` is the action on the
rational space `ℚ ⊗[ℤ] W(L)`. Base change of points
`W(K) → W(L)` induces a `ℚ`-linear map `baseChangeRat : ℚ ⊗[ℤ] W(K) → ℚ ⊗[ℤ] W(L)` with image in
the invariants.

When `L/K` is finite Galois of degree `h = [L : K]`, this map is an isomorphism onto the
invariants:

`ℚ ⊗[ℤ] W(K) ≃ (ℚ ⊗[ℤ] W(L))^{Gal(L/K)}`,

and its inverse is the extension `averageRat` of the normalised average
`P ↦ h⁻¹ ⊗ Tr_{L/K}(P)` of a Galois orbit. Indeed `averageRat` is a left inverse of
`baseChangeRat`, and `baseChangeRat ∘ averageRat` is the averaging projector
`x ↦ h⁻¹ ∑_σ σ x` onto the invariants. Abstractly, flat base change of invariants
(`Representation.invariantsBaseChangeEquiv`) already identifies `ℚ ⊗[ℤ] W(L)^{Gal(L/K)}` with the
invariants of `ℚ ⊗[ℤ] W(L)`; the point of the construction here is the explicit inverse, which is
how averaged Heegner points are written.

The descent is a statement about rational vector spaces, not about points: a point `P ∈ W(L)`
whose conjugates `σ P` differ from `P` by torsion gives an invariant vector `1 ⊗ P` without being
the base change of a point over `K`. The vector it does come from is the average of `P`, whose
`h`-th multiple is `1 ⊗ Tr_{L/K}(P)`.

This is the form in which Heegner points enter the Gross–Zagier formula: a combination of
Galois-conjugate points over a ring class field which is invariant under the Galois group is
read as a vector of `ℚ ⊗[ℤ] E(K)`.

## Main definitions

* `WeierstrassCurve.Affine.Point.galoisRepresentation`: the representation of `Gal(L/K)` on
  `W(L)`, viewed as a `ℤ`-module.
* `WeierstrassCurve.Affine.Point.baseChangeRat`: the base change `ℚ ⊗[ℤ] W(K) →ₗ[ℚ] ℚ ⊗[ℤ] W(L)`.
* `WeierstrassCurve.Affine.Point.averageRat`: the normalised average
  `ℚ ⊗[ℤ] W(L) →ₗ[ℚ] ℚ ⊗[ℤ] W(K)`.
* `WeierstrassCurve.Affine.Point.baseChangeRatEquivInvariants`: the isomorphism
  `ℚ ⊗[ℤ] W(K) ≃ₗ[ℚ] (ℚ ⊗[ℤ] W(L))^{Gal(L/K)}`, whose inverse is `averageRat`.

## Main results

* `WeierstrassCurve.Affine.Point.averageRat_baseChangeRat`: averaging undoes base change.
* `WeierstrassCurve.Affine.Point.baseChangeRat_averageRat`: base change after averaging is
  Mathlib's averaging projector `Representation.averageMap`.
* `WeierstrassCurve.Affine.Point.range_baseChangeRat`: the image of base change is the subspace
  of invariants.
* `WeierstrassCurve.Affine.Point.one_tmul_mem_invariants_iff`: `1 ⊗ P` is invariant exactly when
  the conjugates of `P` differ from `P` by torsion.

## References

* L. Cai, J. Shu, Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number
  Theory 8 (2014), no. 10, 2523–2572, §1.2.
-/

public section

open scoped TensorProduct WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} (K L : Type*) [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]

omit [DecidableEq K] in
/-- **The Galois representation on points** of `W` over `L/K`: an automorphism `σ ∈ Gal(L/K)`
acts on the group `W(L)`, viewed as a `ℤ`-module, by applying `σ` to the coordinates of the
points. Its scalar extension `Representation.baseChange ℚ` is the action on the rational space
`ℚ ⊗[ℤ] W(L)`. -/
noncomputable def galoisRepresentation :
    Representation ℤ Gal(L/K) (W⁄L).toAffine.Point where
  toFun σ := (map (W' := W) σ.toAlgHom).toIntLinearMap
  map_one' := LinearMap.ext map_id
  map_mul' σ τ := LinearMap.ext (map_toAlgHom_mul K L σ τ)

omit [DecidableEq K] in
/-- The Galois representation on points applies `σ` to the coordinates. -/
@[simp]
theorem galoisRepresentation_apply (σ : Gal(L/K)) (P : (W⁄L).toAffine.Point) :
    galoisRepresentation K L σ P = map σ.toAlgHom P :=
  (rfl)

/-- **Base change of rational points**: the `ℚ`-linear map `ℚ ⊗[ℤ] W(K) → ℚ ⊗[ℤ] W(L)` induced
by the inclusion `W(K) → W(L)`. -/
noncomputable def baseChangeRat :
    ℚ ⊗[ℤ] (W⁄K).toAffine.Point →ₗ[ℚ] ℚ ⊗[ℤ] (W⁄L).toAffine.Point :=
  (baseChange (W' := W) K L).toIntLinearMap.baseChange ℚ

/-- Base change of rational points applies base change to the point of a pure tensor. -/
@[simp]
theorem baseChangeRat_tmul (q : ℚ) (P : (W⁄K).toAffine.Point) :
    baseChangeRat K L (q ⊗ₜ P) = q ⊗ₜ[ℤ] baseChange (W' := W) K L P :=
  (rfl)

/-- **Base change commutes with the Galois action**: every `σ ∈ Gal(L/K)` fixes the base change
of a vector of `ℚ ⊗[ℤ] W(K)`. -/
@[simp]
theorem baseChange_galoisRepresentation_baseChangeRat (σ : Gal(L/K))
    (x : ℚ ⊗[ℤ] (W⁄K).toAffine.Point) :
    (galoisRepresentation (W := W) K L σ).baseChange ℚ (baseChangeRat K L x) =
      baseChangeRat K L x := by
  induction x using TensorProduct.inductionOn with
  | tmul q P => simp [map_baseChange]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change of a vector of `ℚ ⊗[ℤ] W(K)` is invariant under `Gal(L/K)`. -/
theorem baseChangeRat_mem_invariants (x : ℚ ⊗[ℤ] (W⁄K).toAffine.Point) :
    baseChangeRat K L x ∈ ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants :=
  fun σ ↦ by simp

/-- **Base change of rational points is injective**, because `ℚ` is flat over `ℤ`. -/
theorem baseChangeRat_injective :
    Function.Injective (baseChangeRat (W := W) K L) := by
  rw [baseChangeRat, LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (map_injective _)

omit [DecidableEq K] in
/-- **Points fixed up to torsion**: the vector `1 ⊗ P` of a point `P ∈ W(L)` is invariant under
`Gal(L/K)` exactly when every conjugate `σ P` differs from `P` by a point of finite order. -/
theorem one_tmul_mem_invariants_iff (P : (W⁄L).toAffine.Point) :
    (1 : ℚ) ⊗ₜ[ℤ] P ∈ ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants ↔
      ∀ σ : Gal(L/K), IsOfFinAddOrder (map σ.toAlgHom P - P) := by
  simp only [Representation.mem_invariants, Representation.baseChange_apply,
    LinearMap.baseChange_tmul, galoisRepresentation_apply,
    ← TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder (A := ℚ), TensorProduct.tmul_sub, sub_eq_zero]

variable [FiniteDimensional K L] [IsGalois K L]

/-- **The normalised average** on rational points: the `ℚ`-linear extension
`ℚ ⊗[ℤ] W(L) →ₗ[ℚ] ℚ ⊗[ℤ] W(K)` of the average `P ↦ [L : K]⁻¹ ⊗ Tr_{L/K}(P)` of a Galois
orbit. -/
noncomputable def averageRat :
    ℚ ⊗[ℤ] (W⁄L).toAffine.Point →ₗ[ℚ] ℚ ⊗[ℤ] (W⁄K).toAffine.Point :=
  (average (W := W) K L).toIntLinearMap.liftBaseChange ℚ

/-- The normalised average of a pure tensor `q ⊗ P` is `q` times the average of `P`. -/
@[simp]
theorem averageRat_tmul (q : ℚ) (P : (W⁄L).toAffine.Point) :
    averageRat K L (q ⊗ₜ P) = q • average K L P :=
  (rfl)

/-- **Conjugate vectors have the same average.** -/
@[simp]
theorem averageRat_baseChange_galoisRepresentation (σ : Gal(L/K))
    (x : ℚ ⊗[ℤ] (W⁄L).toAffine.Point) :
    averageRat K L ((galoisRepresentation (W := W) K L σ).baseChange ℚ x) =
      averageRat K L x := by
  induction x using TensorProduct.inductionOn with
  | tmul q P => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Averaging undoes base change**: the average of the base change of a vector of
`ℚ ⊗[ℤ] W(K)` is that vector. -/
@[simp]
theorem averageRat_baseChangeRat (x : ℚ ⊗[ℤ] (W⁄K).toAffine.Point) :
    averageRat K L (baseChangeRat K L x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul q P => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Base change after averaging is the averaging projector** `x ↦ |G|⁻¹ ∑_σ σ x` of the Galois
representation onto its invariants. -/
theorem baseChangeRat_averageRat [Invertible (Fintype.card Gal(L/K) : ℚ)]
    (x : ℚ ⊗[ℤ] (W⁄L).toAffine.Point) :
    baseChangeRat K L (averageRat K L x) =
      ((galoisRepresentation (W := W) K L).baseChange ℚ).averageMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul q P =>
    have hcard : (Fintype.card Gal(L/K) : ℚ) = Module.finrank K L := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    simp [average_apply, GroupAlgebra.average, TensorProduct.smul_tmul', ← TensorProduct.tmul_sum,
      hcard, invOf_eq_inv, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Every invariant vector is the base change of its average.** -/
theorem baseChangeRat_averageRat_of_mem_invariants {x : ℚ ⊗[ℤ] (W⁄L).toAffine.Point}
    (hx : x ∈ ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants) :
    baseChangeRat K L (averageRat K L x) = x := by
  let _ : Invertible (Fintype.card Gal(L/K) : ℚ) := invertibleOfNonzero (by simp)
  rw [baseChangeRat_averageRat, Representation.averageMap_id _ _ hx]

/-- **A point fixed up to torsion descends rationally to its average**: if every conjugate of
`P ∈ W(L)` differs from `P` by a point of finite order, then `1 ⊗ P` is the base change of the
average `[L : K]⁻¹ ⊗ Tr_{L/K}(P)` of its Galois orbit. -/
theorem baseChangeRat_average_of_isOfFinAddOrder {P : (W⁄L).toAffine.Point}
    (hP : ∀ σ : Gal(L/K), IsOfFinAddOrder (map σ.toAlgHom P - P)) :
    baseChangeRat K L (average K L P) = 1 ⊗ₜ P := by
  simpa using baseChangeRat_averageRat_of_mem_invariants K L
    ((one_tmul_mem_invariants_iff K L P).2 hP)

/-- **Rational Galois descent**: over a finite Galois extension `L/K`, the image of
`ℚ ⊗[ℤ] W(K)` in `ℚ ⊗[ℤ] W(L)` is the subspace of `Gal(L/K)`-invariants. -/
theorem range_baseChangeRat :
    LinearMap.range (baseChangeRat (W := W) K L) =
      ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact baseChangeRat_mem_invariants K L x) fun _ hx ↦
    ⟨_, baseChangeRat_averageRat_of_mem_invariants K L hx⟩

/-- **Rational Galois descent of Mordell–Weil spaces**: over a finite Galois extension `L/K`,
base change is an isomorphism from `ℚ ⊗[ℤ] W(K)` onto the `Gal(L/K)`-invariants of
`ℚ ⊗[ℤ] W(L)`, whose inverse is the normalised average. -/
noncomputable def baseChangeRatEquivInvariants :
    ℚ ⊗[ℤ] (W⁄K).toAffine.Point ≃ₗ[ℚ]
      ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants where
  toLinearMap := (baseChangeRat K L).codRestrict _ (baseChangeRat_mem_invariants K L)
  invFun y := averageRat K L y
  left_inv := averageRat_baseChangeRat K L
  right_inv y := Subtype.ext (baseChangeRat_averageRat_of_mem_invariants K L y.property)

/-- The descent isomorphism is base change. -/
@[simp]
theorem baseChangeRatEquivInvariants_apply (x : ℚ ⊗[ℤ] (W⁄K).toAffine.Point) :
    (baseChangeRatEquivInvariants K L x : ℚ ⊗[ℤ] (W⁄L).toAffine.Point) = baseChangeRat K L x :=
  (rfl)

/-- The inverse of the descent isomorphism is the normalised average. -/
@[simp]
theorem baseChangeRatEquivInvariants_symm_apply
    (y : ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants) :
    (baseChangeRatEquivInvariants K L).symm y = averageRat K L y :=
  (rfl)

end WeierstrassCurve.Affine.Point
