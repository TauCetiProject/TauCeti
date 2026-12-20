/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Block diagonal actions on modules over a monoid algebra

Let `M` be a module over the monoid algebra `k[G]`, let `U` be a submodule, and let `p` be a
`k`-linear projection of `M` onto `U`. The action of `G` on `M` has a block diagonal part with
respect to `p`. This is the action on `U × (M ⧸ U)`, transported to `M`.

## Main results

* `Submodule.nonempty_linearEquiv_prod_quotient_of_blockDiagonal_conj`: if the action is
  conjugate to its block diagonal part, then `M` is isomorphic to `U × (M ⧸ U)`.
-/

public section

open scoped MonoidAlgebra

namespace Submodule

variable {k G : Type*} [CommRing k] [Monoid G]

/-- Let `U` be a submodule of a module `M` over the monoid algebra `k[G]`, and let `p` be a
`k`-linear projection of `M` onto `U`. If a `k`-linear automorphism `e` of `M` conjugates the action
of `G` to its block diagonal part `v ↦ g • v - p (g • v) + g • p v`, then `M` is isomorphic to the
direct sum of `U` and `M ⧸ U` over `k[G]`. -/
theorem nonempty_linearEquiv_prod_quotient_of_blockDiagonal_conj {M : Type*} [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] (U : Submodule k[G] M) {p : M →ₗ[k] M}
    (mem : ∀ v, p v ∈ U) (fix : ∀ v ∈ U, p v = v) (e : M ≃ₗ[k] M)
    (he : ∀ (g : G) (v : M), e (MonoidAlgebra.single g (1 : k) • v) =
      MonoidAlgebra.single g (1 : k) • e v - p (MonoidAlgebra.single g (1 : k) • e v) +
        MonoidAlgebra.single g (1 : k) • p (e v)) : Nonempty (M ≃ₗ[k[G]] U × (M ⧸ U)) := by
  -- The projection and the quotient map together are a `k`-linear isomorphism `M ≃ U × (M ⧸ U)`.
  let π : M →ₗ[k] U.restrictScalars k := p.codRestrict (U.restrictScalars k) mem
  have hπ (u : U.restrictScalars k) : π u = u := Subtype.ext (fix u u.property)
  let L : M ≃ₗ[k] U × (M ⧸ U) := e.trans <|
    LinearMap.equivProdOfSurjectiveOfIsCompl π (U.mkQ.restrictScalars k)
      (LinearMap.range_eq_of_proj hπ) (LinearMap.range_eq_top.mpr U.mkQ_surjective) <| by
        rw [LinearMap.ker_restrictScalars, ker_mkQ]
        exact (LinearMap.isCompl_of_proj hπ).symm
  have hq (v : M) : U.mkQ (p v) = 0 := (Quotient.mk_eq_zero U).mpr (mem v)
  have h₁ (g : G) (v : M) : p (e (MonoidAlgebra.single g (1 : k) • v)) =
      MonoidAlgebra.single g (1 : k) • p (e v) := by
    simp [he, fix _ (mem _), fix _ (U.smul_mem _ (mem _))]
  have h₂ (g : G) (v : M) : U.mkQ (e (MonoidAlgebra.single g (1 : k) • v)) =
      MonoidAlgebra.single g (1 : k) • U.mkQ (e v) := by
    simp only [he, map_add, map_sub, map_smul, hq, smul_zero, sub_zero, add_zero]
  have hL (g : G) (v : M) :
      L (MonoidAlgebra.single g (1 : k) • v) = MonoidAlgebra.single g (1 : k) • L v :=
    -- The two components of `L v` are `p (e v)` and the class of `e v` by definition.
    Prod.ext (Subtype.ext (h₁ g v)) (h₂ g v)
  refine ⟨.ofBijective (MonoidAlgebra.equivariantOfLinearOfComm L.toLinearMap hL) ?_⟩
  have h : ⇑(MonoidAlgebra.equivariantOfLinearOfComm L.toLinearMap hL) = L :=
    funext (MonoidAlgebra.equivariantOfLinearOfComm_apply L.toLinearMap hL)
  rw [h]
  exact L.bijective

end Submodule
