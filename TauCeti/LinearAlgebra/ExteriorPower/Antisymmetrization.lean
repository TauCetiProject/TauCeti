/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.TensorSquare
import TauCeti.Data.Fin.Basic

/-!
# Antisymmetrization in the binary tensor square

The alternating map from the exterior square into the degree-two indexed
tensor power, expressed in the ordinary binary tensor product. The binary formula and
naturality proof follow [Tau Ceti PR #59335](https://github.com/TauCetiProject/TauCeti/pull/59335).
-/

public section

open scoped TensorProduct

namespace exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Binary antisymmetrization sends an ordered wedge to the difference of the two
ordered tensors. -/
noncomputable def antisymmetrizeTwo : ⋀[R]^2 M →ₗ[R] M ⊗[R] M :=
  (TauCeti.tensorProductEquivTensorSquare R M).symm.toLinearMap ∘ₗ toTensorPower R M 2

/-- Antisymmetrization on a pure wedge has coefficient one on the first ordering. -/
@[simp]
theorem antisymmetrizeTwo_ιMulti (u v : M) :
    antisymmetrizeTwo (ιMulti R 2 ![u, v]) = u ⊗ₜ v - v ⊗ₜ u := by
  have h : (fun i ↦ (![u, v] : Fin 2 → M) (Equiv.swap 0 1 i)) = ![v, u] := by
    ext i
    fin_cases i <;> simp
  simp only [antisymmetrizeTwo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [toTensorPower_apply_ιMulti, Equiv.Perm.univ_fin_two,
    Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_swap (by decide)]
  simp [h, sub_eq_add_neg]

/-- Binary antisymmetrization is natural in the coefficient module. -/
theorem antisymmetrizeTwo_comp_map (f : M →ₗ[R] N) :
    antisymmetrizeTwo ∘ₗ map 2 f = TensorProduct.map f f ∘ₗ antisymmetrizeTwo := by
  apply linearMap_ext_ιMulti_two
  intro u v
  simp only [LinearMap.comp_apply, map_apply_ιMulti_two, antisymmetrizeTwo_ιMulti,
    map_sub, TensorProduct.map_tmul]

end exteriorPower
