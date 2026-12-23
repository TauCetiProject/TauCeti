/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.Hopf.NormCentralizer

/-!
# Tests for the comparison of twisted centralizers with centralizers of norms

These checks fix the conventions of `TauCeti.AlgHom.fixedSubgroupConjCompEquivCentralizer` for a
cyclic Galois extension of fields `L / K` with generator `σ`: a point of the twisted centralizer
satisfies `δ * σ x = x * δ`, and for `[L : K] = 2` the norm is `δ * σ δ`, in this order.
-/

open Algebra.TensorProduct TauCeti TensorProduct WithConv
open AlgHom (mapValue)

variable {K L H : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Semiring H] [HopfAlgebra K H] {σ : Gal(L/K)} (δ : WithConv (H →ₐ[K] L))

/-- *twisted_equation*: membership in the twisted centralizer is `δ * σ x = x * δ`. -/
example (x : WithConv (H →ₐ[K] L ⊗[K] L)) :
    x ∈ fixedSubgroup ((MulAut.conj (mapValue (includeRight : L →ₐ[K] L ⊗[K] L) δ) : _ →* _).comp
        (mapValue (H := H) (map (.id K L) (MulSemiringAction.toAlgHom K L σ)))) ↔
      mapValue includeRight δ * mapValue (map (.id K L) (MulSemiringAction.toAlgHom K L σ)) x =
        x * mapValue includeRight δ := by
  rw [← MulEquiv.toMonoidHom_eq_coe, MonoidHom.mem_fixedSubgroup_conj_comp_iff,
    mul_inv_eq_iff_eq_mul]

/-- *norm_quadratic*: for a quadratic extension the norm is `δ * σ δ`. -/
example (hσ : orderOf σ = 2) :
    (mapValue (MulSemiringAction.toAlgHom K L σ)).twistedNorm (orderOf σ) δ =
      δ * mapValue (MulSemiringAction.toAlgHom K L σ) δ := by
  rw [hσ, MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_zero,
    map_one, mul_one]

/-- *galois_extension*: for a cyclic Galois extension of fields, the twisted centralizer over `L`
is isomorphic to the centralizer of the norm in the group of `L`-valued points. -/
noncomputable example (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    ↥(fixedSubgroup ((MulAut.conj (mapValue (includeRight : L →ₐ[K] L ⊗[K] L) δ) : _ →* _).comp
        (mapValue (H := H) (map (.id K L) (MulSemiringAction.toAlgHom K L σ))))) ≃*
      ↥(Subgroup.centralizer
        {(mapValue (MulSemiringAction.toAlgHom K L σ)).twistedNorm (orderOf σ) δ}) :=
  (TauCeti.AlgHom.fixedSubgroupConjCompEquivCentralizer L hσ δ).trans <| .subgroupCongr <| by
    rw [show IsScalarTower.toAlgHom K L L = .id K L from AlgHom.ext fun _ ↦ by simp,
      AlgHom.mapValue_id, MonoidHom.id_apply]
