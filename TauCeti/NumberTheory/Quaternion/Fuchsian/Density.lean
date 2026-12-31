/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Fuchsian.PositiveUnits
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic
import Mathlib.Topology.Algebra.IntermediateField
import TauCeti.Topology.Algebra.Group.DenseRange
import TauCeti.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.DenseRange

/-!
# Density at a real splitting of a quaternion algebra

A real splitting has dense image in the full matrix algebra and sends the units to a dense
subgroup of `GL (Fin 2) ℝ`. The positive units therefore project densely onto `PSL(2, ℝ)`.
This supplies the dense subgroup used in the commensurator criterion for arithmetic
Fuchsian groups.

## References

* J. Voight, *Quaternion Algebras*, §§38.2–38.3.
-/

public section

open Matrix
open scoped Quaternion MatrixGroups

namespace TauCeti.RealSplitting

variable {k : Type*} [Field k] {a b : k} (S : RealSplitting k a b)

/-- The image of a real splitting is dense in the full matrix algebra. -/
theorem denseRange_splitting : DenseRange S.splitting := by
  have hd : DenseRange S.place := by
    rw [DenseRange, ← RingHom.coe_fieldRange]
    exact Subfield.dense_iff_topologicalClosure_eq_top.mpr
      (Real.subfield_eq_of_closed S.place.fieldRange.isClosed_topologicalClosure)
  -- Approximate the four coordinates before applying the real linear equivalence.
  let e := (QuaternionAlgebra.linearEquivTuple (S.place a) 0 (S.place b)).symm.trans
    S.realAlgEquiv.toLinearEquiv
  have he := e.surjective.denseRange.comp (DenseRange.piMap fun _ : Fin 4 ↦ hd)
    e.toLinearMap.continuous_of_finiteDimensional
  have hcomp : ⇑S.splitting = e ∘ Pi.map (fun _ : Fin 4 ↦ ⇑S.place) ∘
      QuaternionAlgebra.equivTuple a 0 b := by
    funext x
    rw [← S.realAlgEquiv_map, QuaternionAlgebra.map_eq_comp_piMap]
    simp only [e, Function.comp_apply, LinearEquiv.trans_apply, AlgEquiv.coe_toLinearEquiv,
      QuaternionAlgebra.coe_linearEquivTuple_symm]
  rw [hcomp, ← Function.comp_assoc,
    (QuaternionAlgebra.equivTuple a 0 b).surjective.denseRange_comp_iff]
  exact he

/-- Quaternion units are dense in the real general linear group under the splitting. -/
theorem denseRange_unitsToGL : DenseRange S.unitsToGL := by
  -- A quaternion is a unit as soon as its image is, because the determinant of the image is the
  -- norm form.
  have : IsLocalHom (S.splitting : ℍ[k,a,b] →* Matrix (Fin 2) (Fin 2) ℝ) := ⟨fun x hx ↦ by
    rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, isUnit_iff_ne_zero,
      ← map_ne_zero S.place, ← S.det_splitting]
    exact ((isUnit_iff_isUnit_det _).1 hx).ne_zero⟩
  have h : S.unitsToGL = Units.map (S.splitting : ℍ[k,a,b] →* Matrix (Fin 2) (Fin 2) ℝ) :=
    MonoidHom.ext fun g ↦ Units.ext (by simp)
  rw [h]
  exact DenseRange.units_map_of_isLocalHom S.denseRange_splitting

/-- The projective image of the positive units is dense in `PSL(2, ℝ)`. -/
theorem denseRange_toPSL : DenseRange S.toPSL := by
  have hd := S.denseRange_unitsToGL.subgroupComap GLPos.isOpen
  refine (GLPos.toPSL_surjective.denseRange.comp hd GLPos.continuous_toPSL).mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g, S.posUnits_eq_comap.ge g.property⟩, S.toPSL_apply _⟩

end TauCeti.RealSplitting
