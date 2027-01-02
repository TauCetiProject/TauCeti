/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic
import Mathlib.RingTheory.IsAdjoinRoot
import TauCeti.Algebra.Group.Pow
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
scalings and inversion below, and the translations in
`TauCeti.FieldTheory.FunctionField.Hermitian.Translation`.

The isomorphism is built in two steps. Since `x` and `u` are transcendental, `K(x)` maps to `L`
by `x ↦ u`. The minimal polynomial of `y` over `K(x)` is `T ^ q + T - x ^ (q + 1)`
(`TauCeti.IsHermitianCoordinates.minpoly_adjoin_x`), so `F = K(x)[T] / (T ^ q + T - x ^ (q + 1))`
maps to `L` by `T ↦ w`, and this map is onto because `u` and `w` generate `L`.

## Main definitions

* `TauCeti.IsHermitianCoordinates.algEquiv`: the `K`-algebra isomorphism `F ≃ₐ[K] L` with
  `x ↦ u` and `y ↦ w`.
* `TauCeti.IsHermitianCoordinates.scaling`: the automorphism `x ↦ c x`, `y ↦ c ^ (q + 1) y`,
  with `TauCeti.IsHermitianCoordinates.scaling_one`, `TauCeti.IsHermitianCoordinates.scaling_mul`
  and `TauCeti.IsHermitianCoordinates.scaling_inv` its group laws.
* `TauCeti.IsHermitianCoordinates.inversion`: the involution `x ↦ x / y`, `y ↦ 1 / y`, with
  `TauCeti.IsHermitianCoordinates.inversion_mul_self` and
  `TauCeti.IsHermitianCoordinates.inversion_symm`.

## Main results

* `TauCeti.IsHermitianCoordinates.of_mem_adjoin`: `u` and `w` with `w ^ q + w = u ^ (q + 1)`
  are Hermitian coordinates on `F` as soon as `x` and `y` are rational functions of them.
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

/-- **Recognizing Hermitian coordinates**: if `w ^ q + w = u ^ (q + 1)` and the Hermitian
coordinates `x, y` of `F` are rational functions of `u` and `w`, then `u, w` are Hermitian
coordinates of `F` as well. The transcendence of `u` is automatic: if `u` were algebraic, so would
be `w`, and then all of `F = K(u, w)`, although `x` is transcendental. -/
theorem of_mem_adjoin (h : IsHermitianCoordinates K q x y) {u w : F}
    (hw : w ^ q + w = u ^ (q + 1)) (hx : x ∈ K⟮u, w⟯) (hy : y ∈ K⟮u, w⟯) :
    IsHermitianCoordinates K q u w := by
  have htop : K⟮u, w⟯ = ⊤ := by
    rw [eq_top_iff, ← h.adjoin_eq_top, IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    exacts [hx, hy]
  refine ⟨fun hu ↦ h.transcendental_x ?_, htop, hw⟩
  -- `T ^ q + T` is transcendental, since it maps `y` to the transcendental `x ^ (q + 1)`, so
  -- `w` is algebraic, as `T ^ q + T` maps it to the algebraic `u ^ (q + 1)`.
  have hT : Transcendental K (X ^ q + X : K[X]) := .of_aeval (r := y) <| by
    simpa [h.equation] using h.transcendental_x.pow q.succ_pos
  have hw' : IsAlgebraic K w := .of_aeval_of_transcendental (by simpa [hw] using hu.pow (q + 1)) hT
  -- Hence `K(u, w)` is algebraic over `K`, and it contains `x`.
  have := IntermediateField.isAlgebraic_adjoin (K := K) (S := {u, w}) (by
    rintro z (rfl | rfl)
    exacts [hu.isIntegral, hw'.isIntegral])
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : K⟮u, w⟯)).algHom K⟮u, w⟯.val

section Lift

variable (h : IsHermitianCoordinates K q x y)

/-- The presentation `F = K(x)[T] / (minpoly K(x) y)`, as `y` generates `F` over `K(x)`. -/
private noncomputable abbrev isAdjoinRoot : IsAdjoinRoot F (minpoly K⟮x⟯ y) :=
  .mkOfPrimitiveElement h.isIntegral_adjoin_x h.adjoin_adjoin_eq_top

variable (hq : 1 < q) (hu : Transcendental K u) (hw : w ^ q + w = u ^ (q + 1))
include hq hw

/-- `w` is a root of the image of the minimal polynomial of `y` under `x ↦ u`. -/
private theorem eval₂_minpoly :
    (minpoly K⟮x⟯ y).eval₂ (h.transcendental_x.algHomAdjoin hu) w = 0 := by
  simpa [h.minpoly_adjoin_x hq, sub_eq_zero, eval₂_pow] using hw

/-- The `K`-algebra map `F → L` with `x ↦ u` and `y ↦ w`, before it is shown to be bijective: the
lift of `x ↦ u` along the presentation `TauCeti.IsHermitianCoordinates.isAdjoinRoot`. -/
private noncomputable def liftAlgHom : F →ₐ[K] L where
  __ := h.isAdjoinRoot.lift _ w (h.eval₂_minpoly hq hu hw)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply K K⟮x⟯ F]
    exact (h.isAdjoinRoot.lift_algebraMap _ _).trans (AlgHom.commutes _ a)

private theorem liftAlgHom_apply_x : h.liftAlgHom hq hu hw x = u := by
  have := h.isAdjoinRoot.lift_algebraMap (h.eval₂_minpoly hq hu hw)
    (IntermediateField.AdjoinSimple.gen K x)
  rw [IntermediateField.AdjoinSimple.algebraMap_gen] at this
  exact this.trans (h.transcendental_x.algHomAdjoin_gen hu)

private theorem liftAlgHom_apply_y : h.liftAlgHom hq hu hw y = w := by
  have := h.isAdjoinRoot.lift_root (h.eval₂_minpoly hq hu hw)
  rwa [IsAdjoinRoot.mkOfAdjoinEqTop_root] at this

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
theorem algEquiv_symm : (h.algEquiv h' hq).symm = h'.algEquiv h hq :=
  (h'.eq_algEquiv_iff h hq).mpr ⟨by simp [AlgEquiv.symm_apply_eq], by simp [AlgEquiv.symm_apply_eq]⟩

/-- The composite of the isomorphisms `x ↦ u`, `y ↦ w` and `u ↦ s`, `w ↦ t` is the isomorphism
`x ↦ s`, `y ↦ t`. -/
@[simp]
theorem algEquiv_trans {s t : M} (h'' : IsHermitianCoordinates K q s t) :
    (h.algEquiv h' hq).trans (h'.algEquiv h'' hq) = h.algEquiv h'' hq :=
  (h.eq_algEquiv_iff h'' hq).mpr ⟨by simp, by simp⟩

section Automorphisms

include h in
/-- The scaled coordinates `c x` and `c ^ (q + 1) y` are again Hermitian coordinates when
`c ^ (q ^ 2) = c ≠ 0`. -/
private theorem scale {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) :
    IsHermitianCoordinates K q (algebraMap K F c * x) (algebraMap K F (c ^ (q + 1)) * y) := by
  have hd : (c ^ (q + 1)) ^ q = c ^ (q + 1) := by
    rw [pow_succ, mul_pow, pow_pow_eq_self_of_pow_sq_eq_self hc, mul_comm]
  have hu := IntermediateField.mem_adjoin_pair_left K (algebraMap K F c * x)
    (algebraMap K F (c ^ (q + 1)) * y)
  have hw := IntermediateField.mem_adjoin_pair_right K (algebraMap K F c * x)
    (algebraMap K F (c ^ (q + 1)) * y)
  refine h.of_mem_adjoin ?_ ?_ ?_
  · rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hd]
    linear_combination algebraMap K F (c ^ (q + 1)) * h.equation
  · simpa [hc0] using mul_mem (IntermediateField.algebraMap_mem _ c⁻¹) hu
  · simpa [hc0] using mul_mem (IntermediateField.algebraMap_mem _ (c ^ (q + 1))⁻¹) hw

include h in
/-- `x / y` and `1 / y` are again Hermitian coordinates. -/
private theorem invert : IsHermitianCoordinates K q (x / y) y⁻¹ := by
  have hy0 := h.transcendental_y.ne_zero
  have hu := IntermediateField.mem_adjoin_pair_left K (x / y) y⁻¹
  have hw := IntermediateField.mem_adjoin_pair_right K (x / y) y⁻¹
  refine h.of_mem_adjoin ?_ ?_ ?_
  · rw [div_pow, inv_pow, ← h.equation]
    field_simp
    ring
  · convert mul_mem hu (inv_mem hw) using 1
    field_simp
  · convert inv_mem hw using 1
    rw [inv_inv]

/-- **The scaling `x ↦ c x`, `y ↦ c ^ (q + 1) y`** of the Hermitian function field, for
`c ^ (q ^ 2) = c ≠ 0`. -/
noncomputable def scaling {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) : F ≃ₐ[K] F :=
  h.algEquiv (h.scale hc hc0) hq

/-- The scaling by `c` maps `x` to `c x`. -/
@[simp]
theorem scaling_apply_x {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) :
    h.scaling hq hc hc0 x = algebraMap K F c * x :=
  h.algEquiv_apply_x _ hq

/-- The scaling by `c` maps `y` to `c ^ (q + 1) y`. -/
@[simp]
theorem scaling_apply_y {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) :
    h.scaling hq hc hc0 y = algebraMap K F (c ^ (q + 1)) * y :=
  h.algEquiv_apply_y _ hq

/-- The scaling by `1` is the identity. -/
@[simp]
theorem scaling_one (hc : (1 : K) ^ q ^ 2 = 1) (hc0 : (1 : K) ≠ 0) : h.scaling hq hc hc0 = 1 :=
  ((h.eq_algEquiv_iff h hq).mpr ⟨by simp, by simp⟩).trans (h.algEquiv_self hq)

/-- The composite of the scalings by `c` and `c'` is the scaling by `c c'`. -/
theorem scaling_mul {c c' : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) (hc' : c' ^ q ^ 2 = c')
    (hc0' : c' ≠ 0) :
    h.scaling hq hc hc0 * h.scaling hq hc' hc0' =
      h.scaling hq (by rw [mul_pow, hc, hc']) (mul_ne_zero hc0 hc0') := by
  refine (h.eq_algEquiv_iff _ hq).mpr ⟨?_, ?_⟩ <;>
    simp only [AlgEquiv.mul_apply, scaling_apply_x, scaling_apply_y, map_mul, AlgEquiv.commutes,
      mul_pow] <;> ring

/-- The inverse of the scaling by `c` is the scaling by `c⁻¹`. -/
theorem scaling_inv {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) :
    (h.scaling hq hc hc0)⁻¹ = h.scaling hq (by rw [inv_pow, hc]) (inv_ne_zero hc0) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [h.scaling_mul hq]
  exact ((h.eq_algEquiv_iff h hq).mpr ⟨by simp [hc0], by simp [hc0]⟩).trans (h.algEquiv_self hq)

/-- **The inversion `x ↦ x / y`, `y ↦ 1 / y`** of the Hermitian function field: since
`y⁻¹ ^ q + y⁻¹ = (y + y ^ q) / y ^ (q + 1) = (x / y) ^ (q + 1)`, the pair `(x / y, 1 / y)` again
consists of Hermitian coordinates. -/
noncomputable def inversion : F ≃ₐ[K] F :=
  h.algEquiv h.invert hq

/-- The inversion maps `x` to `x / y`. -/
@[simp]
theorem inversion_apply_x : h.inversion hq x = x / y :=
  h.algEquiv_apply_x _ hq

/-- The inversion maps `y` to `1 / y`. -/
@[simp]
theorem inversion_apply_y : h.inversion hq y = y⁻¹ :=
  h.algEquiv_apply_y _ hq

/-- **The inversion is an involution.** -/
@[simp]
theorem inversion_mul_self : h.inversion hq * h.inversion hq = 1 := by
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl) <;> simp [h.transcendental_y.ne_zero]

/-- The inversion is its own inverse. -/
@[simp]
theorem inversion_symm : (h.inversion hq).symm = h.inversion hq :=
  inv_eq_of_mul_eq_one_right (h.inversion_mul_self hq)

end Automorphisms

end TauCeti.IsHermitianCoordinates
