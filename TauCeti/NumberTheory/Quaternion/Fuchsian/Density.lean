/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Fuchsian.PositiveUnits
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic
import TauCeti.Topology.Algebra.Field
import TauCeti.Topology.Algebra.Group.DenseRange
import TauCeti.Topology.Algebra.IsOpenUnits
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

/-- The image of a real splitting is dense in the full matrix algebra. -/
theorem denseRange_splitting : DenseRange S.splitting := by
  let : TopologicalSpace ℍ[ℝ,S.place a,S.place b] := moduleTopology ℝ _
  have : IsModuleTopology ℝ ℍ[ℝ,S.place a,S.place b] := ⟨rfl⟩
  have hd := S.place.denseRange_of_denseRange_ratCast Rat.denseRange_cast
  have h := S.realAlgEquiv.surjective.denseRange.comp
    (QuaternionAlgebra.denseRange_map a 0 b S.place rfl (map_zero _) rfl hd)
    (IsModuleTopology.continuous_of_linearMap S.realAlgEquiv.toLinearMap)
  rwa [show ⇑S.splitting = S.realAlgEquiv ∘ QuaternionAlgebra.map a 0 b S.place rfl (map_zero _) rfl
    from funext fun x ↦ (S.realAlgEquiv_map x).symm]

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
