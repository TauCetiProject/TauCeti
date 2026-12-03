/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# Support of the zeroth Fitting ideal of a finite direct image

The annihilator of the direct image of the structure sheaf is the kernel ideal of the
morphism. Its support, also the support of the zeroth Fitting ideal, is the closed image.
-/

public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The annihilator of the finite direct image of the structure sheaf is the kernel ideal
of the morphism. -/
theorem annihilator_pushforward_unit {Z Y : Scheme.{u}} (d : Z ⟶ Y) [IsFinite d] :
    ((Modules.pushforward d).obj (𝟙_ Z.Modules)).annihilator
      (fun U ↦ Modules.finite_sections_pushforward _ d U.val U.property) = d.ker := by
  apply IdealSheafData.ext
  funext U
  rw [Modules.annihilator_ideal, d.ker_apply]
  let := (d.app U.val).hom.toAlgebra
  rw [(Modules.pushforwardUnitSectionsLinearEquiv d U.val).annihilator_eq]
  ext r
  simp only [Module.mem_annihilator, RingHom.mem_ker, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra]
  constructor
  · intro hr
    simpa only [mul_one] using hr 1
  · intro hr x
    rw [hr, zero_mul]

/-- The zeroth Fitting ideal of the finite direct image of the structure sheaf has support
equal to the range of the morphism. -/
@[simp]
theorem support_fittingIdeal_pushforward_unit {Z Y : Scheme.{u}} (d : Z ⟶ Y)
    [IsFinite d] :
    (((Modules.pushforward d).obj (𝟙_ Z.Modules)).fittingIdeal
      (fun U ↦ Modules.finite_sections_pushforward _ d U.val U.property) 0).support =
      Set.range d := by
  rw [← Modules.support_annihilator, d.annihilator_pushforward_unit, d.support_ker,
    d.isClosedMap.isClosed_range.closure_eq]

end AlgebraicGeometry.Scheme.Hom
