/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Generation
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent
public import Mathlib.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Change of coordinates for symplectic isometries

The symplectic coordinate equivalence identifies the linear action of an
isometry with its conjugate in standard coordinates. In all ranks, this
preserves unipotence and the dimension of the fixed submodule.

## Main declarations

* `LinearMap.BilinForm.toLin_isometryGroupEquivGLSymplecticFin`: the coordinate action is conjugate
  to the original action.
* `LinearMap.BilinForm.isUnipotent_isometryGroupEquivGLSymplecticFin_iff`: unipotence is invariant.
* `LinearMap.BilinForm.finrank_fixedSubmodule_isometryGroupEquivGLSymplecticFin`: fixed dimensions
  are invariant.
-/

public section

open Function Matrix Module TauCeti

namespace LinearMap.BilinForm

section Coordinates

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {ω : LinearMap.BilinForm R V} {m : ℕ} {e : V ≃ₗ[R] (Fin (m + m) → R)}
  (he : ∀ x y, ω x y = e x ⬝ᵥ (JFin m R *ᵥ e y))

/-- The standard representation in symplectic coordinates is conjugate to the
original action on the underlying module. -/
theorem toLin_isometryGroupEquivGLSymplecticFin (g : ω.isometryGroup) :
    Matrix.GeneralLinearGroup.toLin (isometryGroupEquivGLSymplecticFin he g).val =
      GeneralLinearGroup.congrLinearEquiv e (GeneralLinearGroup.ofLinearEquiv g.val) := by
  apply Units.ext
  apply LinearMap.ext
  intro u
  rw [Matrix.GeneralLinearGroup.coe_toLin, Matrix.mulVecLin_apply,
    GeneralLinearGroup.congrLinearEquiv_apply]
  simp only [GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.trans_apply,
    GeneralLinearGroup.coe_toLinearEquiv]
  exact isometryGroupEquivGLSymplecticFin_apply_mulVec he g u

/-- Unipotence of an isometry can be tested in any symplectic coordinates. -/
theorem isUnipotent_isometryGroupEquivGLSymplecticFin_iff (g : ω.isometryGroup) :
    (Matrix.GeneralLinearGroup.toLin (isometryGroupEquivGLSymplecticFin he g).val).IsUnipotent ↔
      (GeneralLinearGroup.ofLinearEquiv g.val).IsUnipotent := by
  rw [toLin_isometryGroupEquivGLSymplecticFin, GeneralLinearGroup.isUnipotent_congrLinearEquiv_iff]

/-- Symplectic coordinates preserve the dimension of the fixed submodule. -/
theorem finrank_fixedSubmodule_isometryGroupEquivGLSymplecticFin (g : ω.isometryGroup) :
    finrank R (Matrix.GeneralLinearGroup.toLin
      (isometryGroupEquivGLSymplecticFin he g).val).toLinearEquiv.toLinearMap.fixedSubmodule =
    finrank R g.val.toLinearMap.fixedSubmodule := by
  have hconj :
      (GeneralLinearGroup.congrLinearEquiv e
        (GeneralLinearGroup.ofLinearEquiv g.val)).toLinearEquiv.toLinearMap =
        e.conj g.val.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp only [GeneralLinearGroup.congrLinearEquiv_apply, LinearEquiv.coe_toLinearMap,
      GeneralLinearGroup.coe_toLinearEquiv, GeneralLinearGroup.coe_ofLinearEquiv,
      LinearEquiv.trans_apply, LinearEquiv.conj_apply_apply]
  rw [toLin_isometryGroupEquivGLSymplecticFin, hconj, LinearMap.fixedSubmodule_eq_ker,
    LinearMap.fixedSubmodule_eq_ker]
  have h := e.finrank_ker_conj (g.val.toLinearMap - LinearMap.id)
  rw [map_sub, LinearEquiv.conj_id] at h
  exact h

end Coordinates

end LinearMap.BilinForm
