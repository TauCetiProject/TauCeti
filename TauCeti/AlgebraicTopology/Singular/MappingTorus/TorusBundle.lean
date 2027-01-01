/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Topology.MappingTorus.Refl

/-!
# Torus bundles `M_A` as mapping tori of linear torus automorphisms

Let `T² = Fin 2 → AddCircle 1` be the two-torus, with the integral linear action of
`GL(Fin 2, ℤ)` on `T²` given by `A • x` (the map induced by the integer matrix `A` on the
universal cover `Fin 2 → ℝ`). Each `A` acts by a homeomorphism `torusLinearHomeomorph A` with
inverse `A⁻¹ • ·`. The **torus bundle** `M_A` is the mapping torus of this homeomorphism:
`torusBundle A = MappingTorus (torusLinearHomeomorph A)`.

The mapping torus of the identity is the product `S¹ × T²`: `torusBundle 1 ≃ₜ UnitAddCircle × T²`,
by `MappingTorus.reflHomeomorph` and `Homeomorph.prodComm`. For every `A`, `M_A` fibres over the
circle (`MappingTorus.FibersOverCircle`), with projection `torusBundleProj A`, closed fibre
`MappingTorus.fiber (torusLinearHomeomorph A)` and fibre inclusion `torusBundleIncl A`.

## Main results

* `TauCeti.torusLinearHomeomorph`: the linear torus homeomorphism induced by `A : GL(Fin 2, ℤ)`.
* `TauCeti.torusLinearHomeomorph_one`: for `A = 1` it is the identity homeomorphism.
* `TauCeti.torusBundle`: the torus bundle `M_A = MappingTorus (torusLinearHomeomorph A)`.
* `TauCeti.torusBundleOneHomeomorph`: `M_1 ≃ₜ S¹ × T²`.
* `TauCeti.torusBundleProj`, `torusBundleProj_surjective`, `torusBundleProj_mk`: the bundle
  projection to the circle.
* `TauCeti.torusBundleIncl`, `torusBundleIncl_range_eq_fiber`: the fibre inclusion and its image.
* `TauCeti.torusBundle_fibersOverCircle`: `M_A` fibres over the circle.
-/

public section

noncomputable section

open scoped Topology
open unitInterval

namespace TauCeti

/-- The linear torus homeomorphism induced by an invertible integer `2 × 2` matrix `A`:
`x ↦ A • x`, with inverse `x ↦ A⁻¹ • x`. -/
def torusLinearHomeomorph (A : GL (Fin 2) ℤ) :
    (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) where
  toFun x := A • x
  invFun x := A⁻¹ • x
  left_inv x := by
    change A⁻¹ • (A • x) = x
    rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv x := by
    change A • (A⁻¹ • x) = x
    rw [← mul_smul, mul_inv_cancel, one_smul]
  continuous_toFun := continuous_const_smul A
  continuous_invFun := continuous_const_smul A⁻¹

/-- The linear torus homeomorphism acts by `A • x`. -/
@[simp]
theorem torusLinearHomeomorph_apply (A : GL (Fin 2) ℤ) (x : Fin 2 → AddCircle (1 : ℝ)) :
    torusLinearHomeomorph A x = A • x :=
  by simp [torusLinearHomeomorph]

/-- The linear torus homeomorphism of the identity matrix is the identity homeomorphism. -/
@[simp]
theorem torusLinearHomeomorph_one :
    torusLinearHomeomorph (1 : GL (Fin 2) ℤ) =
      Homeomorph.refl (Fin 2 → AddCircle (1 : ℝ)) := by
  apply Homeomorph.ext
  intro x
  simp [torusLinearHomeomorph]

/-- The torus bundle `M_A`: the mapping torus of the linear torus automorphism induced by
`A : GL(Fin 2, ℤ)`. -/
abbrev torusBundle (A : GL (Fin 2) ℤ) : Type :=
  MappingTorus (torusLinearHomeomorph A)

/-- **`M_1` is `S¹ × T²`.** The torus bundle of the identity matrix is the product of the unit
circle with the two-torus. -/
def torusBundleOneHomeomorph :
    torusBundle (1 : GL (Fin 2) ℤ) ≃ₜ
      UnitAddCircle × (Fin 2 → AddCircle (1 : ℝ)) := by
  change MappingTorus (torusLinearHomeomorph 1) ≃ₜ
    UnitAddCircle × (Fin 2 → AddCircle (1 : ℝ))
  rw [torusLinearHomeomorph_one]
  exact (MappingTorus.reflHomeomorph (F := Fin 2 → AddCircle (1 : ℝ))).trans
    (Homeomorph.prodComm (Fin 2 → AddCircle (1 : ℝ)) UnitAddCircle)

/-- The projection of the torus bundle `M_A` onto the base circle. -/
def torusBundleProj (A : GL (Fin 2) ℤ) : C(torusBundle A, UnitAddCircle) :=
  ⟨MappingTorus.proj (torusLinearHomeomorph A), MappingTorus.continuous_proj _⟩

/-- The projection of `M_A` to the circle is surjective. -/
theorem torusBundleProj_surjective (A : GL (Fin 2) ℤ) :
    Function.Surjective (torusBundleProj A) :=
  MappingTorus.proj_surjective (torusLinearHomeomorph A)

/-- The projection of `M_A` sends the class of `(x, t)` to `[t]`. -/
@[simp]
theorem torusBundleProj_mk (A : GL (Fin 2) ℤ) (x : Fin 2 → AddCircle (1 : ℝ)) (t : ℝ) :
    torusBundleProj A (MappingTorus.mk (torusLinearHomeomorph A) x t) =
      (t : UnitAddCircle) :=
  MappingTorus.proj_mk (torusLinearHomeomorph A) x t

/-- The inclusion of the fibre `T²` into the torus bundle `M_A` at time `0`. -/
def torusBundleIncl (A : GL (Fin 2) ℤ) :
    C(Fin 2 → AddCircle (1 : ℝ), torusBundle A) :=
  MappingTorus.incl (torusLinearHomeomorph A)

/-- The range of the fibre inclusion is the fibre over `0` of the projection. -/
theorem torusBundleIncl_range_eq_fiber (A : GL (Fin 2) ℤ) :
    Set.range (torusBundleIncl A) =
      MappingTorus.fiber (torusLinearHomeomorph A) :=
  MappingTorus.range_incl (torusLinearHomeomorph A)

/-- Every torus bundle `M_A` fibres over the circle. -/
theorem torusBundle_fibersOverCircle (A : GL (Fin 2) ℤ) :
    FibersOverCircle (torusBundle A) :=
  fibersOverCircle_mappingTorus (torusLinearHomeomorph A)

end TauCeti
