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

The projections `entry` and `det₀` have multiplication and inverse formulas. The determinant
is nonzero (`det₀_ne_zero`) and totally positive (`det₀_totallyPositive`).
The coordinate equation is `smul_apply`, holomorphy is `mdifferentiable_const_smul`,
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
abbrev entry (g : gl2Pos F) (i j : Fin 2) : F := g.val i j

/-- The determinant of a matrix in the positive-determinant subgroup, viewed in the field. -/
abbrev det₀ (g : gl2Pos F) : F := g.val.val.det

/-- The field-valued determinant is nonzero. -/
@[simp]
theorem det₀_ne_zero (g : gl2Pos F) : det₀ g ≠ 0 :=
  g.val.det_ne_zero

/-- The field-valued determinant is totally positive. -/
theorem det₀_totallyPositive (g : gl2Pos F) : IsTotallyPositive (det₀ g) :=
  mem_gl2Pos.mp g.property

/-- Each entry of a product is the sum of the two row-by-column terms. -/
theorem entry_mul (g h : gl2Pos F) (i j : Fin 2) :
    entry (g * h) i j = entry g i 0 * entry h 0 j + entry g i 1 * entry h 1 j := by
  simp [entry, Matrix.mul_apply, Fin.sum_univ_two]

/-- The identity matrix has determinant one. -/
@[simp]
theorem det₀_one : det₀ (1 : gl2Pos F) = 1 := by
  simp [det₀]

/-- The field-valued determinant is multiplicative. -/
@[simp]
theorem det₀_mul (g h : gl2Pos F) : det₀ (g * h) = det₀ g * det₀ h := by
  simp [det₀]

/-- The determinant of an inverse is the inverse determinant. -/
@[simp]
theorem det₀_inv (g : gl2Pos F) : det₀ g⁻¹ = (det₀ g)⁻¹ := by
  simp [det₀]

/-- The entries of the inverse are the entries of the adjugate divided by the determinant. -/
theorem entry_inv (g : gl2Pos F) :
    entry g⁻¹ 0 0 = (det₀ g)⁻¹ * entry g 1 1 ∧
    entry g⁻¹ 0 1 = (det₀ g)⁻¹ * -entry g 0 1 ∧
    entry g⁻¹ 1 0 = (det₀ g)⁻¹ * -entry g 1 0 ∧
    entry g⁻¹ 1 1 = (det₀ g)⁻¹ * entry g 0 0 := by
  simp [entry, det₀, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]

/-- A nonzero scalar gives an element of the positive-determinant subgroup. -/
noncomputable def scalar (F : Type*) [Field F] : Fˣ →* gl2Pos F :=
  (GeneralLinearGroup.scalar (Fin 2)).codRestrict (gl2Pos F) fun a ↦
    mem_gl2Pos.mpr (by simpa [GeneralLinearGroup.det_scalar] using
      isTotallyPositive_sq (Units.ne_zero a))

/-- The underlying general linear matrix of a Hilbert scalar matrix. -/
@[simp]
theorem _root_.Units.val_hilbertScalar (a : Fˣ) : (scalar F a : GL (Fin 2) F) =
    GeneralLinearGroup.scalar (Fin 2) a := (rfl)

variable [IsTotallyReal F]

/-- Apply a real embedding entrywise to an invertible matrix. -/
noncomputable abbrev _root_.NumberField.InfinitePlace.toGLReal (w : InfinitePlace F) :
    GL (Fin 2) F →* GL (Fin 2) ℝ :=
  GeneralLinearGroup.map w.realEmbedding

/-- At each place the real matrix of an element of `gl2Pos F` has positive determinant. -/
theorem _root_.NumberField.InfinitePlace.det_toGLReal_pos (w : InfinitePlace F) (g : gl2Pos F) :
    0 < ((w.toGLReal g.val).det : ℝ) := by
  rw [GeneralLinearGroup.map_det, Units.coe_map]
  exact isTotallyPositive_iff.mp (det₀_totallyPositive g) w (IsTotallyReal.isReal w)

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
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (w.det_toGLReal_pos g)]

/-- The imaginary part is multiplied by the real determinant divided by the squared absolute
value of the Möbius denominator. -/
theorem im_smul_apply (g : gl2Pos F) (z : UpperHalfSpace F) (w : InfinitePlace F) :
    ((g • z) w).im = w.realEmbedding (det₀ g) * (z w).im /
      Complex.normSq (UpperHalfPlane.denom (w.toGLReal g.val) (z w)) := by
  rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos (w.det_toGLReal_pos g),
    GeneralLinearGroup.map_det, Units.coe_map, MonoidHom.coe_ofClass,
    GeneralLinearGroup.val_det_apply]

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
    (UpperHalfPlane.mdifferentiable_smul (w.det_toGLReal_pos g)).comp
      (mdifferentiable_apply (i := w))

/-- If there is a real place, a matrix fixes every point exactly when it is a scalar matrix. -/
theorem forall_smul_eq_self_iff [Nonempty (InfinitePlace F)] (g : gl2Pos F) :
    (∀ z : UpperHalfSpace F, g • z = z) ↔
      g.val ∈ (GeneralLinearGroup.scalar (Fin 2)).range := by
  rw [← GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨fun h ↦ ?_, fun h z ↦ funext fun w ↦ ?_⟩
  · obtain ⟨w⟩ := ‹Nonempty (InfinitePlace F)›
    have hreal : w.toGLReal g.val ∈ Subgroup.center (GL (Fin 2) ℝ) :=
      UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp fun τ ↦ by
        simpa only [smul_apply] using congrFun (h (fun _ ↦ τ)) w
    exact Subgroup.comap_center_le_center (f := w.toGLReal)
      (GeneralLinearGroup.map_injective w.realEmbedding.injective) hreal
  · rw [smul_apply]
    exact UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mpr
      (GeneralLinearGroup.map_center_le w.realEmbedding h) (z w)

/-- Scalar matrices fix every point of the Hilbert upper half-space. -/
@[simp↓]
theorem _root_.Units.hilbertScalar_smul (a : Fˣ) (z : UpperHalfSpace F) : scalar F a • z = z := by
  funext w
  rw [smul_apply, a.val_hilbertScalar, GeneralLinearGroup.map_scalar]
  exact UpperHalfPlane.glScalar_smul _ _

end TauCeti.HilbertModularForm
