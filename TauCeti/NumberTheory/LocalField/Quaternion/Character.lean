/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Algebra.Quaternion.Commutator
import TauCeti.NumberTheory.LocalField.Quaternion.NormImage
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Characters of a quaternion algebra over a local field

Let `K` be a nonarchimedean local field in which `2` is invertible, and let `a, b ∈ Kˣ`. The reduced
norm `ℍ[K,a,b]ˣ → Kˣ` is an open quotient map whose kernel is the commutator subgroup. Hence every
continuous homomorphism from `ℍ[K,a,b]ˣ` to a commutative monoid is `χ ∘ Nrd` for a unique
continuous `χ` on `Kˣ`. When `ℍ[K,a,b]` is a division algebra these are the one-dimensional
representations that correspond to twists of the Steinberg representation of `GL₂(K)` under the
local Jacquet–Langlands correspondence.

## Main results

*
  `TauCeti.QuaternionAlgebra.isOpenQuotientMap_units_map_normFormMonoidHom_of_isNonarchimedeanLocalField`:
  the reduced norm on units is an open quotient map.
* `TauCeti.QuaternionAlgebra.unitsHomEquivOfIsNonarchimedeanLocalField`: composition with the
  reduced norm is a bijection on continuous homomorphisms to a commutative monoid.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, LNM 114, Springer (1970), §4.
-/

public section

noncomputable section

open Topology
open scoped Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Invertible (2 : K)] (a b : Kˣ)
  [TopologicalSpace ℍ[K,(a : K),(b : K)]] [IsModuleTopology K ℍ[K,(a : K),(b : K)]]

/-- **The reduced norm over a local field is an open quotient map** `ℍ[K,a,b]ˣ → Kˣ`. -/
theorem isOpenQuotientMap_units_map_normFormMonoidHom_of_isNonarchimedeanLocalField :
    IsOpenQuotientMap (Units.map (normFormMonoidHom (a : K) 0 (b : K))) := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,(a : K),(b : K)]
  have hsurj := MonoidHom.range_eq_top.mp
    (range_units_map_normFormMonoidHom_eq_top_of_isNonarchimedeanLocalField a b)
  have hcont := continuous_units_map_normFormMonoidHom (a : K) 0 (b : K)
  exact ⟨hsurj, hcont, MonoidHom.isOpenMap_of_sigmaCompact _ hsurj hcont⟩

variable {M : Type*} [CommMonoid M] [TopologicalSpace M]

/-- **Characters of quaternion units over a local field.** Composition with the reduced norm is a
bijection from the continuous homomorphisms `Kˣ → M` onto the continuous homomorphisms
`ℍ[K,a,b]ˣ → M`, for every commutative topological monoid `M`. -/
def unitsHomEquivOfIsNonarchimedeanLocalField :
    (Kˣ →ₜ* M) ≃ (ℍ[K,(a : K),(b : K)]ˣ →ₜ* M) :=
  (ContinuousMonoidHom.homEquivOfIsQuotientMap
    ⟨Units.map (normFormMonoidHom (a : K) 0 (b : K)), continuous_units_map_normFormMonoidHom ..⟩
    (isOpenQuotientMap_units_map_normFormMonoidHom_of_isNonarchimedeanLocalField
      a b).isQuotientMap).trans <|
      Equiv.subtypeUnivEquiv fun π ↦ (ker_units_map_normFormMonoidHom a b).trans_le <|
        (Group.Abelianization.commutator_le_ker π.toMonoidHom.toHomUnits).trans
          (MonoidHom.ker_toHomUnits _).le

/-- `unitsHomEquivOfIsNonarchimedeanLocalField` is composition with the reduced norm. -/
@[simp]
theorem unitsHomEquivOfIsNonarchimedeanLocalField_apply (χ : Kˣ →ₜ* M)
    (x : ℍ[K,(a : K),(b : K)]ˣ) :
    unitsHomEquivOfIsNonarchimedeanLocalField a b χ x =
      χ (Units.map (normFormMonoidHom (a : K) 0 (b : K)) x) :=
  DFunLike.congr_fun (ContinuousMonoidHom.homEquivOfIsQuotientMap_apply_coe ..) x

/-- The homomorphism on `Kˣ` attached to `π` by the inverse of
`unitsHomEquivOfIsNonarchimedeanLocalField` takes the value `π x` at the reduced norm of `x`. -/
@[simp]
theorem unitsHomEquivOfIsNonarchimedeanLocalField_symm_apply_units_map
    (π : ℍ[K,(a : K),(b : K)]ˣ →ₜ* M) (x : ℍ[K,(a : K),(b : K)]ˣ) :
    (unitsHomEquivOfIsNonarchimedeanLocalField a b).symm π
      (Units.map (normFormMonoidHom (a : K) 0 (b : K)) x) = π x := by
  rw [← unitsHomEquivOfIsNonarchimedeanLocalField_apply, Equiv.apply_symm_apply]

end TauCeti.QuaternionAlgebra
