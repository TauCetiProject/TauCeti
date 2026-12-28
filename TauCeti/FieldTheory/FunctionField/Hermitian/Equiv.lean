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
# Hermitian coordinates determine the field

Let `q > 1`. If `x, y` are Hermitian coordinates on `F / K` and `u, w` are Hermitian coordinates
on `L / K`, both with parameter `q`, there is exactly one `K`-algebra isomorphism `F ≃ₐ[K] L`
sending `x` to `u` and `y` to `w` (`TauCeti.IsHermitianCoordinates.algEquiv`). So a field with
Hermitian coordinates is determined up to unique isomorphism by the parameter `q`, and every pair
of Hermitian coordinates on `F` itself gives a `K`-automorphism of `F`. This is how the
automorphisms of the Hermitian function field (Stichtenoth, Section 6.4) are constructed: the
translations in `TauCeti.FieldTheory.FunctionField.Hermitian.Translation`, the scalings and the
inversion in `TauCeti.FieldTheory.FunctionField.Hermitian.Orbit`.

The isomorphism is built in two steps. Since `x` and `u` are transcendental, `K(x)` maps to `L`
by `x ↦ u`. The minimal polynomial of `y` over `K(x)` is `T ^ q + T - x ^ (q + 1)`
(`TauCeti.IsHermitianCoordinates.minpoly_adjoin_x`), so `F = K(x)[T] / (T ^ q + T - x ^ (q + 1))`
maps to `L` by `T ↦ w`, and this map is onto because `u` and `w` generate `L`.

## Main definitions

* `TauCeti.IsHermitianCoordinates.algEquiv`: the `K`-algebra isomorphism `F ≃ₐ[K] L` with
  `x ↦ u` and `y ↦ w`.

## Main results

* `TauCeti.IsHermitianCoordinates.of_mem_adjoin`: a transcendental `u` and a `w` with
  `w ^ q + w = u ^ (q + 1)` are Hermitian coordinates on `F` as soon as `x` and `y` are
  rational functions of them.
* `TauCeti.IsHermitianCoordinates.algEquiv_apply_x` and
  `TauCeti.IsHermitianCoordinates.algEquiv_apply_y`: the values on the coordinates.
* `TauCeti.IsHermitianCoordinates.eq_algEquiv_iff`: an isomorphism is
  `TauCeti.IsHermitianCoordinates.algEquiv` exactly when it has these values, and
  `TauCeti.IsHermitianCoordinates.algEquiv_self`: for `u, w = x, y` it is the identity.
* `TauCeti.IsHermitianCoordinates.algEquiv_symm` and
  `TauCeti.IsHermitianCoordinates.algEquiv_trans`: the inverse and the composite of these
  isomorphisms are again of this form.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.IsHermitianCoordinates

variable {K F L M : Type*} [Field K] [Field F] [Field L] [Field M]
variable [Algebra K F] [Algebra K L] [Algebra K M]
variable {q : ℕ} {x y : F} {u w : L}

/-- **Recognizing Hermitian coordinates**: if `u` is transcendental, `w ^ q + w = u ^ (q + 1)`,
and the Hermitian coordinates `x, y` of `F` are rational functions of `u` and `w`, then `u, w` are
Hermitian coordinates of `F` as well. -/
theorem of_mem_adjoin (h : IsHermitianCoordinates K q x y) {u w : F} (hu : Transcendental K u)
    (hw : w ^ q + w = u ^ (q + 1)) (hx : x ∈ K⟮u, w⟯) (hy : y ∈ K⟮u, w⟯) :
    IsHermitianCoordinates K q u w where
  transcendental_x := hu
  adjoin_eq_top := by
    rw [eq_top_iff, ← h.adjoin_eq_top, IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    exacts [hx, hy]
  equation := hw

section Lift

variable (h : IsHermitianCoordinates K q x y)
include h

/-- The identification of `F` with `K(x)[T] / (T ^ q + T - x ^ (q + 1))`. -/
private noncomputable def adjoinRootEquiv : AdjoinRoot (minpoly K⟮x⟯ y) ≃ₐ[K⟮x⟯] F :=
  (IntermediateField.adjoinRootEquivAdjoin K⟮x⟯ h.isIntegral_adjoin_x).trans
    ((IntermediateField.equivOfEq h.adjoin_adjoin_eq_top).trans IntermediateField.topEquiv)

private theorem adjoinRootEquiv_root : h.adjoinRootEquiv (AdjoinRoot.root _) = y := by
  simp [adjoinRootEquiv, IntermediateField.adjoinRootEquivAdjoin_apply_root]

variable (hq : 1 < q) (hu : Transcendental K u) (hw : w ^ q + w = u ^ (q + 1))

include hq hw in
/-- `w` is a root of the image of the minimal polynomial of `y` under `x ↦ u`. -/
private theorem eval₂_minpoly :
    (minpoly K⟮x⟯ y).eval₂ (h.transcendental_x.algHomAdjoin hu) w = 0 := by
  simpa [h.minpoly_adjoin_x hq, sub_eq_zero, eval₂_pow] using hw

/-- The `K`-algebra map `F → L` with `x ↦ u` and `y ↦ w`, before it is shown to be bijective. -/
private noncomputable def liftAlgHom : F →ₐ[K] L :=
  (AdjoinRoot.liftAlgHom _ _ _ (h.eval₂_minpoly hq hu hw)).comp
    ((h.adjoinRootEquiv).symm.restrictScalars K).toAlgHom

private theorem liftAlgHom_algebraMap (z : K⟮x⟯) :
    h.liftAlgHom hq hu hw (algebraMap K⟮x⟯ F z) = h.transcendental_x.algHomAdjoin hu z := by
  rw [← (h.adjoinRootEquiv).commutes z]
  simp [liftAlgHom, AdjoinRoot.algebraMap_eq]

private theorem liftAlgHom_apply_x : h.liftAlgHom hq hu hw x = u := by
  have := h.liftAlgHom_algebraMap hq hu hw (IntermediateField.AdjoinSimple.gen K x)
  rwa [IntermediateField.AdjoinSimple.algebraMap_gen, Transcendental.algHomAdjoin_gen] at this

private theorem liftAlgHom_apply_y : h.liftAlgHom hq hu hw y = w := by
  have : h.liftAlgHom hq hu hw (h.adjoinRootEquiv (AdjoinRoot.root _)) = w := by
    simp [liftAlgHom]
  rwa [h.adjoinRootEquiv_root] at this

end Lift

/-- **Hermitian coordinates determine the field**: for `q > 1`, the `K`-algebra isomorphism
`F ≃ₐ[K] L` sending the Hermitian coordinates `x, y` of `F` to the Hermitian coordinates `u, w`
of `L`. It is unique, since `x` and `y` generate `F`. -/
noncomputable def algEquiv (h : IsHermitianCoordinates K q x y)
    (h' : IsHermitianCoordinates K q u w) (hq : 1 < q) : F ≃ₐ[K] L :=
  AlgEquiv.ofBijective (h.liftAlgHom hq h'.transcendental_x h'.equation)
    ⟨(h.liftAlgHom hq h'.transcendental_x h'.equation).injective, by
      -- The image is an intermediate field containing the generators `u` and `w` of `L`.
      rw [← AlgHom.fieldRange_eq_top, eq_top_iff, ← h'.adjoin_eq_top,
        IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact AlgHom.mem_fieldRange.mpr ⟨x, h.liftAlgHom_apply_x hq _ _⟩
      · exact AlgHom.mem_fieldRange.mpr ⟨y, h.liftAlgHom_apply_y hq _ _⟩⟩

variable (h : IsHermitianCoordinates K q x y) (h' : IsHermitianCoordinates K q u w) (hq : 1 < q)

/-- The isomorphism `TauCeti.IsHermitianCoordinates.algEquiv` sends `x` to `u`. -/
@[simp]
theorem algEquiv_apply_x : h.algEquiv h' hq x = u :=
  h.liftAlgHom_apply_x hq h'.transcendental_x h'.equation

/-- The isomorphism `TauCeti.IsHermitianCoordinates.algEquiv` sends `y` to `w`. -/
@[simp]
theorem algEquiv_apply_y : h.algEquiv h' hq y = w :=
  h.liftAlgHom_apply_y hq h'.transcendental_x h'.equation

/-- **Uniqueness of the coordinate isomorphism**: a `K`-algebra isomorphism `F ≃ₐ[K] L` is
`TauCeti.IsHermitianCoordinates.algEquiv` exactly when it sends `x` to `u` and `y` to `w`. -/
theorem eq_algEquiv_iff {σ : F ≃ₐ[K] L} : σ = h.algEquiv h' hq ↔ σ x = u ∧ σ y = w := by
  refine ⟨by rintro rfl; simp, fun ⟨hx, hy⟩ ↦ ?_⟩
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl) <;> simp [hx, hy]

/-- The isomorphism `x ↦ x`, `y ↦ y` is the identity. -/
@[simp]
theorem algEquiv_self : h.algEquiv h hq = 1 :=
  ((h.eq_algEquiv_iff h hq).mpr ⟨rfl, rfl⟩).symm

/-- The inverse of the isomorphism `x ↦ u`, `y ↦ w` is the isomorphism `u ↦ x`, `w ↦ y`. -/
@[simp]
theorem algEquiv_symm : (h.algEquiv h' hq).symm = h'.algEquiv h hq := by
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h'.adjoin_eq_top ?_
  rintro z (rfl | rfl)
  · rw [AlgEquiv.symm_apply_eq, algEquiv_apply_x, algEquiv_apply_x]
  · rw [AlgEquiv.symm_apply_eq, algEquiv_apply_y, algEquiv_apply_y]

/-- The composite of the isomorphisms `x ↦ u`, `y ↦ w` and `u ↦ s`, `w ↦ t` is the isomorphism
`x ↦ s`, `y ↦ t`. -/
@[simp]
theorem algEquiv_trans {s t : M} (h'' : IsHermitianCoordinates K q s t) :
    (h.algEquiv h' hq).trans (h'.algEquiv h'' hq) = h.algEquiv h'' hq := by
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl) <;> simp

end TauCeti.IsHermitianCoordinates
