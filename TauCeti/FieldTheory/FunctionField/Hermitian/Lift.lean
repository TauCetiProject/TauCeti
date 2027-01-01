/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# The universal property of Hermitian coordinates

Let `q > 1` and let `x, y` be Hermitian coordinates on `F / K`: `F = K(x, y)` with `x`
transcendental and `y ^ q + y = x ^ (q + 1)`. For every field `L ⊇ K` and every solution
`(u, w)` of the same equation in `L` with `u` transcendental over `K`, there is exactly one
`K`-algebra homomorphism `F → L` with `x ↦ u` and `y ↦ w`
(`TauCeti.IsHermitianCoordinates.liftAlgHom`). So `F` is the field of rational functions on the
curve `y ^ q + y = x ^ (q + 1)`, and its `K`-endomorphisms correspond to the solutions `(u, w)` in
`F` with `u` transcendental over `K`: the translations of
`TauCeti.FieldTheory.FunctionField.Hermitian.Translation` and the projective transformations of
`TauCeti.FieldTheory.FunctionField.Hermitian.Unitary` are built this way.

The homomorphism is built in two steps. Since `x` and `u` are transcendental, `K(x)` maps to `L`
by `x ↦ u`. The minimal polynomial of `y` over `K(x)` is `T ^ q + T - x ^ (q + 1)`
(`TauCeti.IsHermitianCoordinates.minpoly_adjoin_x`), so `F = K(x)[T] / (T ^ q + T - x ^ (q + 1))`
maps to `L` by `T ↦ w`.

## Main definitions

* `TauCeti.IsHermitianCoordinates.liftAlgHom`: the `K`-algebra homomorphism `F → L` with
  `x ↦ u` and `y ↦ w`.

## Main results

* `TauCeti.IsHermitianCoordinates.liftAlgHom_apply_x` and
  `TauCeti.IsHermitianCoordinates.liftAlgHom_apply_y`: the values on the coordinates.
* `TauCeti.IsHermitianCoordinates.algHom_ext`: a `K`-algebra homomorphism out of `F` is determined
  by its values on `x` and `y`.
* `TauCeti.IsHermitianCoordinates.eq_liftAlgHom_iff`: a homomorphism is
  `TauCeti.IsHermitianCoordinates.liftAlgHom` exactly when it has these values.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.IsHermitianCoordinates

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y)
include h

/-- **Homomorphisms out of a field with Hermitian coordinates are determined by the
coordinates**: two `K`-algebra homomorphisms `F → A` agreeing on `x` and on `y` are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra K A] {φ ψ : F →ₐ[K] A} (hx : φ x = ψ x)
    (hy : φ y = ψ y) : φ = ψ := by
  refine IntermediateField.algHom_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl)
  exacts [hx, hy]

/-- The identification of `F` with `K(x)[T] / (T ^ q + T - x ^ (q + 1))`. -/
private noncomputable def adjoinRootEquiv : AdjoinRoot (minpoly K⟮x⟯ y) ≃ₐ[K⟮x⟯] F :=
  (IntermediateField.adjoinRootEquivAdjoin K⟮x⟯ h.isIntegral_adjoin_x).trans
    ((IntermediateField.equivOfEq h.adjoin_adjoin_eq_top).trans IntermediateField.topEquiv)

private theorem adjoinRootEquiv_root : h.adjoinRootEquiv (AdjoinRoot.root _) = y := by
  simp [adjoinRootEquiv, IntermediateField.adjoinRootEquivAdjoin_apply_root]

variable (hq : 1 < q) {u w : L} (hu : Transcendental K u) (hw : w ^ q + w = u ^ (q + 1))

include hq hw in
/-- `w` is a root of the image of the minimal polynomial of `y` under `x ↦ u`. -/
private theorem eval₂_minpoly :
    (minpoly K⟮x⟯ y).eval₂ (h.transcendental_x.algHomAdjoin hu) w = 0 := by
  simpa [h.minpoly_adjoin_x hq, sub_eq_zero, eval₂_pow] using hw

/-- **The universal property of Hermitian coordinates**: for `q > 1`, the `K`-algebra
homomorphism `F → L` sending the Hermitian coordinates `x, y` of `F` to a solution `(u, w)` of
`w ^ q + w = u ^ (q + 1)` in a field `L ⊇ K` with `u` transcendental over `K`. -/
noncomputable def liftAlgHom : F →ₐ[K] L :=
  (AdjoinRoot.liftAlgHom _ _ _ (h.eval₂_minpoly hq hu hw)).comp
    ((h.adjoinRootEquiv).symm.restrictScalars K).toAlgHom

private theorem liftAlgHom_algebraMap (z : K⟮x⟯) :
    h.liftAlgHom hq hu hw (algebraMap K⟮x⟯ F z) = h.transcendental_x.algHomAdjoin hu z := by
  rw [← (h.adjoinRootEquiv).commutes z]
  simp [liftAlgHom, AdjoinRoot.algebraMap_eq]

/-- The homomorphism `TauCeti.IsHermitianCoordinates.liftAlgHom` sends `x` to `u`. -/
@[simp]
theorem liftAlgHom_apply_x : h.liftAlgHom hq hu hw x = u := by
  have := h.liftAlgHom_algebraMap hq hu hw (IntermediateField.AdjoinSimple.gen K x)
  rwa [IntermediateField.AdjoinSimple.algebraMap_gen, Transcendental.algHomAdjoin_gen] at this

/-- The homomorphism `TauCeti.IsHermitianCoordinates.liftAlgHom` sends `y` to `w`. -/
@[simp]
theorem liftAlgHom_apply_y : h.liftAlgHom hq hu hw y = w := by
  have : h.liftAlgHom hq hu hw (h.adjoinRootEquiv (AdjoinRoot.root _)) = w := by
    simp [liftAlgHom]
  rwa [h.adjoinRootEquiv_root] at this

/-- **Uniqueness of the lift**: a `K`-algebra homomorphism `F → L` is
`TauCeti.IsHermitianCoordinates.liftAlgHom` exactly when it sends `x` to `u` and `y` to `w`. -/
theorem eq_liftAlgHom_iff {φ : F →ₐ[K] L} : φ = h.liftAlgHom hq hu hw ↔ φ x = u ∧ φ y = w := by
  refine ⟨by rintro rfl; simp, fun ⟨hx, hy⟩ ↦ h.algHom_ext ?_ ?_⟩ <;> simp [hx, hy]

end TauCeti.IsHermitianCoordinates
