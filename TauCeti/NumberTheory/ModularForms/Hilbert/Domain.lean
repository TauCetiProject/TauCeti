/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The domain and action for Hilbert modular forms

The Hilbert upper half-space has one upper half-plane for each infinite place of a totally real
field. Matrices with totally positive determinant act by the real Möbius action at each place.
When the field has finitely many infinite places, the action is holomorphic in the product
complex structure.
Over a number field the only matrices acting trivially are the scalars.

The coordinate formulas and trivial-action criterion use Mathlib's
`UpperHalfPlane.coe_smul_of_det_pos`, `UpperHalfPlane.im_smul_eq_div_normSq` and
`UpperHalfPlane.forall_smul_eq_self_iff_mem_center`. Product holomorphy uses Mathlib's
`UpperHalfPlane.mdifferentiable_smul` at each place. The kernel proof reflects centrality along a
real embedding using Mathlib's `Subgroup.comap_center_le_center` and Tau Ceti's
`Matrix.GeneralLinearGroup.map_injective`.

The projections `entry` and `det₀` have formulas for the identity, products, inverses, and
scalar matrices. The determinant is nonzero (`det₀_ne_zero`) and totally positive
(`isTotallyPositive_det₀`). At each infinite place `InfinitePlace.det_toGLReal` computes the
determinant of an invertible matrix, and `det_toGLReal` expresses the subgroup formula via `det₀`.
The coordinate equation is `smul_apply`, the Möbius denominators at each place form a cocycle
(`denom_toGLReal_mul`), holomorphy is `mdifferentiable_const_smul`,
and `forall_smul_eq_self_iff` characterizes the kernel.
-/

public section

open NumberField Matrix
open scoped UpperHalfPlane Manifold

namespace TauCeti.HilbertModularForm

variable {F : Type*} [Field F]

/-- The product of upper half-planes indexed by the infinite places of the field. -/
abbrev UpperHalfSpace (F : Type*) [Field F] := InfinitePlace F → ℍ

/-- The subgroup of invertible two-by-two matrices with totally positive determinant. -/
noncomputable def gl2Pos (F : Type*) [Field F] : Subgroup (GL (Fin 2) F) :=
  totallyPositiveUnits.comap GeneralLinearGroup.det

/-- Membership in the positive-determinant subgroup is total positivity of the determinant. -/
@[simp]
theorem mem_gl2Pos {g : GL (Fin 2) F} : g ∈ gl2Pos F ↔ IsTotallyPositive (g.det : F) := by
  rw [gl2Pos, Subgroup.mem_comap, mem_totallyPositiveUnits]

/-- The `(i, j)` entry of a matrix in the positive-determinant subgroup. -/
def entry (g : gl2Pos F) (i j : Fin 2) : F := (g.val : Matrix (Fin 2) (Fin 2) F) i j

/-- The entry projection is evaluation of the underlying matrix. -/
theorem entry_def (g : gl2Pos F) (i j : Fin 2) :
    entry g i j = (g.val : Matrix (Fin 2) (Fin 2) F) i j := (rfl)

/-- The determinant of a matrix in the positive-determinant subgroup, viewed in the field. -/
def det₀ (g : gl2Pos F) : F := g.val.det

/-- The determinant projection is the field value of the underlying determinant unit. -/
theorem det₀_def (g : gl2Pos F) : det₀ g = (g.val.det : F) := (rfl)

/-- The field-valued determinant is nonzero. -/
@[simp]
theorem det₀_ne_zero (g : gl2Pos F) : det₀ g ≠ 0 := by
  rw [det₀_def]
  exact g.val.det.ne_zero

/-- The field-valued determinant is totally positive. -/
theorem isTotallyPositive_det₀ (g : gl2Pos F) : IsTotallyPositive (det₀ g) := by
  rw [det₀_def]
  exact mem_gl2Pos.mp g.property

/-- The entry projection of the identity is the corresponding entry of the identity matrix. -/
@[simp]
theorem entry_one (i j : Fin 2) :
    entry (1 : gl2Pos F) i j = (1 : Matrix (Fin 2) (Fin 2) F) i j := by
  rw [entry_def, OneMemClass.coe_one, GeneralLinearGroup.coe_one]

/-- Each entry of a product is the sum of the two row-by-column terms. -/
theorem entry_mul (g h : gl2Pos F) (i j : Fin 2) :
    entry (g * h) i j = entry g i 0 * entry h 0 j + entry g i 1 * entry h 1 j := by
  simp [entry_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The identity matrix has determinant one. -/
@[simp]
theorem det₀_one : det₀ (1 : gl2Pos F) = 1 := by
  simp [det₀_def]

/-- The field-valued determinant is multiplicative. -/
@[simp]
theorem det₀_mul (g h : gl2Pos F) : det₀ (g * h) = det₀ g * det₀ h := by
  simp [det₀_def]

/-- The determinant of an inverse is the inverse determinant. -/
@[simp]
theorem det₀_inv (g : gl2Pos F) : det₀ g⁻¹ = (det₀ g)⁻¹ := by
  simp [det₀_def]

/-- The upper-left entry of the inverse is the lower-right entry divided by the determinant. -/
@[simp]
theorem entry_inv_zero_zero (g : gl2Pos F) :
    entry g⁻¹ 0 0 = (det₀ g)⁻¹ * entry g 1 1 := by
  simp [entry_def, det₀_def, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]

/-- The upper-right entry of the inverse is the negated upper-right entry divided by the
determinant. -/
@[simp]
theorem entry_inv_zero_one (g : gl2Pos F) :
    entry g⁻¹ 0 1 = (det₀ g)⁻¹ * -entry g 0 1 := by
  simp [entry_def, det₀_def, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]

/-- The lower-left entry of the inverse is the negated lower-left entry divided by the
determinant. -/
@[simp]
theorem entry_inv_one_zero (g : gl2Pos F) :
    entry g⁻¹ 1 0 = (det₀ g)⁻¹ * -entry g 1 0 := by
  simp [entry_def, det₀_def, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]

/-- The lower-right entry of the inverse is the upper-left entry divided by the determinant. -/
@[simp]
theorem entry_inv_one_one (g : gl2Pos F) :
    entry g⁻¹ 1 1 = (det₀ g)⁻¹ * entry g 0 0 := by
  simp [entry_def, det₀_def, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]

/-- A nonzero scalar gives an element of the positive-determinant subgroup. -/
noncomputable def scalar (F : Type*) [Field F] : Fˣ →* gl2Pos F :=
  (GeneralLinearGroup.scalar (Fin 2)).codRestrict (gl2Pos F) fun a ↦
    mem_gl2Pos.mpr (by simpa [GeneralLinearGroup.det_scalar] using
      isTotallyPositive_sq (Units.ne_zero a))

/-- The underlying general linear matrix of a Hilbert scalar matrix. -/
@[simp]
theorem coe_scalar {a : Fˣ} : (scalar F a : GL (Fin 2) F) =
    GeneralLinearGroup.scalar (Fin 2) a := (rfl)

/-- The entries of a Hilbert scalar matrix are those of the corresponding diagonal matrix. -/
@[simp]
theorem entry_scalar {a : Fˣ} (i j : Fin 2) :
    entry (scalar F a) i j = Matrix.scalar (Fin 2) (a : F) i j := by
  rw [entry_def, coe_scalar, GeneralLinearGroup.coe_scalar]

/-- The determinant of a two-by-two scalar matrix is the square of its scalar. -/
@[simp]
theorem det₀_scalar {a : Fˣ} : det₀ (scalar F a) = (a : F) ^ 2 := by
  simp only [det₀_def, coe_scalar, GeneralLinearGroup.det_scalar, Fintype.card_fin,
    Units.val_pow_eq_pow_val]

variable [IsTotallyReal F]

/-- Apply a real embedding entrywise to an invertible matrix. -/
noncomputable abbrev _root_.NumberField.InfinitePlace.toGLReal (w : InfinitePlace F) :
    GL (Fin 2) F →* GL (Fin 2) ℝ :=
  GeneralLinearGroup.map w.realEmbedding

/-- Taking the determinant commutes with applying the real embedding of a place. -/
@[simp↓ low]
theorem _root_.NumberField.InfinitePlace.det_toGLReal (w : InfinitePlace F) (g : GL (Fin 2) F) :
    ((w.toGLReal g).det : ℝ) = w.realEmbedding (g.det : F) := by
  rw [GeneralLinearGroup.map_det, Units.coe_map, MonoidHom.coe_ofClass]

/-- The real determinant of a matrix in the positive subgroup is the image of `det₀`. -/
@[simp↓]
theorem det_toGLReal (g : gl2Pos F) (w : InfinitePlace F) :
    ((w.toGLReal g.val).det : ℝ) = w.realEmbedding (det₀ g) := by
  rw [w.det_toGLReal, det₀_def]

/-- At each place the real matrix of an element of `gl2Pos F` has positive determinant. -/
theorem det_toGLReal_pos (g : gl2Pos F) (w : InfinitePlace F) :
    0 < ((w.toGLReal g.val).det : ℝ) := by
  rw [det_toGLReal]
  exact isTotallyPositive_iff.mp (isTotallyPositive_det₀ g) w (IsTotallyReal.isReal w)

/-- The positive-determinant subgroup acts by Möbius transformations at all places. -/
noncomputable instance : MulAction (gl2Pos F) (UpperHalfSpace F) :=
  MulAction.compHom (UpperHalfSpace F)
    (MonoidHom.pi fun w : InfinitePlace F ↦ w.toGLReal.comp (gl2Pos F).subtype)

/-- Evaluation at a place intertwines the Hilbert action and the real Möbius action. -/
@[simp]
theorem smul_apply (g : gl2Pos F) (z : UpperHalfSpace F) (w : InfinitePlace F) :
    (g • z) w = w.toGLReal g.val • z w := (rfl)

/-- At each place the action has the usual Möbius formula. -/
theorem coe_smul_apply (g : gl2Pos F) (z : UpperHalfSpace F) (w : InfinitePlace F) :
    (↑((g • z) w) : ℂ) =
      UpperHalfPlane.num (w.toGLReal g.val) (z w) /
        UpperHalfPlane.denom (w.toGLReal g.val) (z w) := by
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (det_toGLReal_pos g w)]

/-- The imaginary part is multiplied by the real determinant divided by the squared absolute
value of the Möbius denominator. -/
theorem im_smul_apply (g : gl2Pos F) (z : UpperHalfSpace F) (w : InfinitePlace F) :
    ((g • z) w).im = w.realEmbedding (det₀ g) * (z w).im /
      Complex.normSq (UpperHalfPlane.denom (w.toGLReal g.val) (z w)) := by
  rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos (det_toGLReal_pos g w),
    det_toGLReal]

/-- The Möbius denominator at a place is a cocycle for the action on the Hilbert upper
half-space. -/
theorem denom_toGLReal_mul (g h : gl2Pos F) (z : UpperHalfSpace F) (w : InfinitePlace F) :
    UpperHalfPlane.denom (w.toGLReal (g * h).val) (z w) =
      UpperHalfPlane.denom (w.toGLReal g.val) ((h • z) w) *
        UpperHalfPlane.denom (w.toGLReal h.val) (z w) := by
  rw [Subgroup.coe_mul, map_mul, UpperHalfPlane.denom_cocycle _ _ (z w).im_ne_zero,
    coe_smul_apply, UpperHalfPlane.num, UpperHalfPlane.denom]

instance : ContinuousConstSMul (gl2Pos F) (UpperHalfSpace F) where
  continuous_const_smul g := continuous_pi fun w ↦ by
    simpa only [smul_apply, Function.comp_def] using
      (continuous_const_smul (w.toGLReal g.val)).comp (continuous_apply w)

/-- For finitely many places, each matrix acts holomorphically on the product complex manifold. -/
theorem mdifferentiable_const_smul [Fintype (InfinitePlace F)] (g : gl2Pos F) :
    MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ))
      (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ))
      (fun z : UpperHalfSpace F ↦ g • z) := by
  rw [mdifferentiable_pi_iff]
  intro w
  simpa only [smul_apply, Function.comp_def] using
    (UpperHalfPlane.mdifferentiable_smul (det_toGLReal_pos g w)).comp
      (mdifferentiable_apply (i := w))

/-- Scalar matrices fix every point of the Hilbert upper half-space. -/
@[simp↓]
theorem scalar_smul {a : Fˣ} (z : UpperHalfSpace F) : scalar F a • z = z := by
  funext w
  rw [smul_apply, coe_scalar, GeneralLinearGroup.map_scalar]
  exact UpperHalfPlane.glScalar_smul _ _

/-- If there is a real place, a matrix fixes every point exactly when it is a Hilbert
scalar matrix. -/
theorem forall_smul_eq_self_iff [Nonempty (InfinitePlace F)] (g : gl2Pos F) :
    (∀ z : UpperHalfSpace F, g • z = z) ↔ g ∈ (scalar F).range := by
  constructor
  · intro h
    obtain ⟨w⟩ := ‹Nonempty (InfinitePlace F)›
    have hreal : w.toGLReal g.val ∈ Subgroup.center (GL (Fin 2) ℝ) :=
      UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp fun τ ↦ by
        simpa only [smul_apply] using congrFun (h (fun _ ↦ τ)) w
    have hcenter := Subgroup.comap_center_le_center (f := w.toGLReal)
      (GeneralLinearGroup.map_injective w.realEmbedding.injective) hreal
    rw [GeneralLinearGroup.center_eq_range_scalar] at hcenter
    obtain ⟨a, ha⟩ := hcenter
    exact ⟨a, Subtype.ext (coe_scalar.trans ha)⟩
  · rintro ⟨a, rfl⟩ z
    exact scalar_smul z

end TauCeti.HilbertModularForm
