/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Block diagonal actions on modules over a monoid algebra

Let `M` be a module over the monoid algebra `k[G]`, let `U` be a submodule, and let `p` be a
`k`-linear projection of `M` onto `U`. The action of `G` on `M` has a block diagonal part with
respect to `p`. This is the action on `U × (M ⧸ U)`, transported to `M`.

## Main results

* `MonoidAlgebra.nonempty_linearEquiv_prod_quotient_of_blockDiagonal_conj`: if the action is
  conjugate to its block diagonal part, then `M` is isomorphic to `U × (M ⧸ U)`.
-/

public section

open scoped MonoidAlgebra

namespace MonoidAlgebra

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
  let L : M →ₗ[k] U × (M ⧸ U) :=
    ((p.codRestrict (U.restrictScalars k) mem).prod (U.mkQ.restrictScalars k)) ∘ₗ e.toLinearMap
  have hL₁ (v : M) : ((L v).1 : M) = p (e v) := rfl
  have hL₂ (v : M) : (L v).2 = U.mkQ (e v) := rfl
  have hL (g : G) (v : M) :
      L (MonoidAlgebra.single g (1 : k) • v) = MonoidAlgebra.single g (1 : k) • L v := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [Prod.smul_fst, Submodule.coe_smul, hL₁, hL₁, he, map_add, map_sub, fix _ (mem _),
        sub_self, zero_add, fix _ (U.smul_mem _ (mem _))]
    · rw [Prod.smul_snd, hL₂, hL₂, ← map_smul, he, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, add_sub_right_comm, sub_sub_cancel_left, neg_add_eq_sub]
      exact U.sub_mem (U.smul_mem _ (mem _)) (mem _)
  refine ⟨.ofBijective (MonoidAlgebra.equivariantOfLinearOfComm L hL)
    ⟨(injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_, fun ⟨u, q⟩ ↦ ?_⟩⟩
  · have hv : L v = 0 := hv
    have h1 : p (e v) = 0 := by rw [← hL₁, hv, Prod.fst_zero, Submodule.coe_zero]
    have h2 : e v ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U, ← Submodule.mkQ_apply, ← hL₂, hv, Prod.snd_zero]
    exact e.map_eq_zero_iff.mp ((fix _ h2).symm.trans h1)
  · obtain ⟨w, rfl⟩ := U.mkQ_surjective q
    refine ⟨e.symm (u + (w - p w)), ?_⟩
    change L _ = _
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [hL₁, e.apply_symm_apply, map_add, map_sub, fix _ (mem _), sub_self, add_zero,
        fix _ u.property]
    · rw [hL₂, e.apply_symm_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg]
      exact U.sub_mem u.property (mem _)

end MonoidAlgebra
