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
The determinant condition makes the action holomorphic in the product complex structure.
Over a number field the only matrices acting trivially are the scalars.

The coordinate formulas and trivial-action criterion use Mathlib's
`UpperHalfPlane.coe_smul_of_det_pos`, `UpperHalfPlane.im_smul_eq_div_normSq` and
`UpperHalfPlane.forall_smul_eq_self_iff_mem_center`.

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

/-- A nonzero scalar gives an element of the positive-determinant subgroup. -/
noncomputable def scalar (F : Type*) [Field F] : Fˣ →* gl2Pos F :=
  (GeneralLinearGroup.scalar (Fin 2)).codRestrict (gl2Pos F) fun a ↦
    mem_gl2Pos.mpr (by simpa [GeneralLinearGroup.det_scalar] using
      isTotallyPositive_sq (Units.ne_zero a))

/-- The underlying general linear matrix of a Hilbert scalar matrix. -/
@[simp]
theorem coe_scalar (a : Fˣ) : (scalar F a : GL (Fin 2) F) =
    GeneralLinearGroup.scalar (Fin 2) a := (rfl)

variable [IsTotallyReal F]

/-- The real embedding corresponding to an infinite place of a totally real field. -/
noncomputable abbrev realEmbedding (w : InfinitePlace F) : F →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)

/-- Apply a real embedding entrywise to an invertible matrix. -/
noncomputable abbrev toGLReal (w : InfinitePlace F) : GL (Fin 2) F →* GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (realEmbedding w)

/-- At each place the real matrix of an element of `gl2Pos F` has positive determinant. -/
theorem det_toGLReal_pos (w : InfinitePlace F) (g : gl2Pos F) :
    0 < ((toGLReal w g.val).det : ℝ) := by
  rw [GeneralLinearGroup.map_det, Units.coe_map]
  exact isTotallyPositive_iff.mp (mem_gl2Pos.mp g.property) w (IsTotallyReal.isReal w)

/-- The positive-determinant subgroup acts by Möbius transformations at all places. -/
noncomputable instance : MulAction (gl2Pos F) (UpperHalfSpace F) :=
  MulAction.compHom (UpperHalfSpace F)
    (MonoidHom.pi fun w ↦ (toGLReal w).comp (gl2Pos F).subtype)

/-- Evaluation at a place intertwines the Hilbert action and the real Möbius action. -/
theorem smul_apply (g : gl2Pos F) (z : UpperHalfSpace F) (w : InfinitePlace F) :
    (g • z) w = toGLReal w g.val • z w := (rfl)

/-- At each place the action has the usual Möbius formula. -/
theorem coe_smul_apply (g : gl2Pos F) (z : UpperHalfSpace F) (w : InfinitePlace F) :
    (↑((g • z) w) : ℂ) =
      UpperHalfPlane.num (toGLReal w g.val) (z w) /
        UpperHalfPlane.denom (toGLReal w g.val) (z w) := by
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (det_toGLReal_pos w g)]

/-- The imaginary part transforms by the real determinant divided by the squared denominator. -/
theorem im_smul_apply (g : gl2Pos F) (z : UpperHalfSpace F) (w : InfinitePlace F) :
    ((g • z) w).im = realEmbedding w (g.val.det : F) * (z w).im /
      Complex.normSq (UpperHalfPlane.denom (toGLReal w g.val) (z w)) := by
  rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos (det_toGLReal_pos w g),
    GeneralLinearGroup.map_det, Units.coe_map, MonoidHom.coe_ofClass]

instance : ContinuousConstSMul (gl2Pos F) (UpperHalfSpace F) where
  continuous_const_smul g := continuous_pi fun w ↦ by
    simpa only [smul_apply, Function.comp_def] using
      (continuous_const_smul (toGLReal w g.val)).comp (continuous_apply w)

/-- For finitely many places, each matrix acts holomorphically on the product complex manifold. -/
theorem mdifferentiable_const_smul [Fintype (InfinitePlace F)] (g : gl2Pos F) :
    MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ))
      (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ))
      (fun z : UpperHalfSpace F ↦ g • z) := by
  rw [mdifferentiable_pi_iff]
  intro w
  simpa only [smul_apply, Function.comp_def] using
    (UpperHalfPlane.mdifferentiable_smul (det_toGLReal_pos w g)).comp
      (mdifferentiable_apply (i := w))

/-- If there is a real place, a matrix fixes every point exactly when it is a scalar matrix. -/
theorem forall_smul_eq_self_iff [Nonempty (InfinitePlace F)] (g : gl2Pos F) :
    (∀ z : UpperHalfSpace F, g • z = z) ↔
      g.val ∈ (GeneralLinearGroup.scalar (Fin 2)).range := by
  rw [← GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨fun h ↦ ?_, fun h z ↦ funext fun w ↦ ?_⟩
  · obtain ⟨w⟩ := ‹Nonempty (InfinitePlace F)›
    have hreal : toGLReal w g.val ∈ Subgroup.center (GL (Fin 2) ℝ) :=
      UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp fun τ ↦ by
        simpa only [smul_apply] using congrFun (h (fun _ ↦ τ)) w
    exact Subgroup.comap_center_le_center (f := toGLReal w)
      (GeneralLinearGroup.map_injective (realEmbedding w).injective) hreal
  · rw [smul_apply]
    exact UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mpr
      (GeneralLinearGroup.map_center_le (realEmbedding w) h) (z w)

/-- Scalar matrices fix every point of the Hilbert upper half-space. -/
@[simp]
theorem scalar_smul (a : Fˣ) (z : UpperHalfSpace F) : scalar F a • z = z := by
  funext w
  rw [smul_apply, coe_scalar, GeneralLinearGroup.map_scalar]
  exact UpperHalfPlane.glScalar_smul _ _

end TauCeti.HilbertModularForm
