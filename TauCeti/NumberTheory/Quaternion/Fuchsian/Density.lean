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
import TauCeti.Topology.Algebra.Quaternion.ModuleTopology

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
open scoped MatrixGroups Quaternion

namespace TauCeti.RealSplitting

variable {k : Type*} [Field k] {a b : k} (S : RealSplitting k a b)

/-- The real place of a real splitting has dense image. -/
theorem denseRange_place : DenseRange S.place := by
  rw [DenseRange, ← RingHom.coe_fieldRange]
  exact Subfield.dense_iff_topologicalClosure_eq_top.mpr
    (Real.subfield_eq_of_closed S.place.fieldRange.isClosed_topologicalClosure)

/-- The image of a real splitting is dense in the full matrix algebra. -/
theorem denseRange_splitting : DenseRange S.splitting := by
  let : TopologicalSpace ℍ[ℝ,S.place a,S.place b] := moduleTopology ℝ _
  have : IsModuleTopology ℝ ℍ[ℝ,S.place a,S.place b] := ⟨rfl⟩
  have h := S.realAlgEquiv.surjective.denseRange.comp
    (QuaternionAlgebra.denseRange_map a 0 b S.place rfl (map_zero _) rfl S.denseRange_place)
    (IsModuleTopology.continuous_of_linearMap S.realAlgEquiv.toLinearMap)
  rwa [show ⇑S.splitting = S.realAlgEquiv ∘ QuaternionAlgebra.map a 0 b S.place rfl (map_zero _) rfl
    from funext fun x ↦ (S.realAlgEquiv_map x).symm]

/-- Quaternion units are dense in the real general linear group under the splitting. -/
theorem denseRange_unitsToGL : DenseRange S.unitsToGL := by
  let : TopologicalSpace ℍ[ℝ,S.place a,S.place b] := moduleTopology ℝ _
  have : IsModuleTopology ℝ ℍ[ℝ,S.place a,S.place b] := ⟨rfl⟩
  let e := Units.map S.realAlgEquiv.toMulEquiv.toMonoidHom
  have he : Function.Surjective e := (Units.mapEquiv S.realAlgEquiv.toMulEquiv).surjective
  have h := he.denseRange.comp
    (QuaternionAlgebra.denseRange_units_map a 0 b S.place rfl (map_zero _) rfl S.denseRange_place)
    (Units.continuous_map
      (IsModuleTopology.continuous_of_linearMap S.realAlgEquiv.toLinearMap))
  refine h.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x, Units.ext (by rw [coe_unitsToGL_apply, ← S.realAlgEquiv_map]; rfl)⟩

/-- The projective image of the positive units is dense in `PSL(2, ℝ)`. -/
theorem denseRange_toPSL : DenseRange S.toPSL := by
  have hd := S.denseRange_unitsToGL.subgroupComap GLPos.isOpen
  refine (GLPos.toPSL_surjective.denseRange.comp hd GLPos.continuous_toPSL).mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g, S.posUnits_eq_comap.ge g.property⟩, S.toPSL_apply _⟩

end TauCeti.RealSplitting
