/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.HopfAlgebra.Module.Dual

/-!
# The dual of a simple module over a Hopf algebra

Let `H` be a Hopf algebra over a field `k` with surjective antipode, and let `M` be an `H`-module.
The common kernel of the functionals in a submodule of the contragredient dual of `M` is a submodule
of `M`. Hence the dual of a finite-dimensional simple module is simple.

## Main definitions

* `TauCeti.BialgebraModule.dualCoannihilator`: the common kernel of a submodule of the dual.

## Main results

* `TauCeti.BialgebraModule.isSimpleModule_dual`: the dual of a finite-dimensional simple module is
  simple.
-/

public section

namespace TauCeti.BialgebraModule

variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid M]
  [Module R M] [Module H M] [IsScalarTower R H M]

/-- The common kernel of the functionals in an `H`-submodule of the contragredient dual of `M`, as
an `H`-submodule of `M`. The antipode of `H` is assumed to be surjective. -/
def dualCoannihilator (hS : Function.Surjective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (N : Submodule H (Dual R H M)) : Submodule H M where
  carrier := {m | ∀ φ ∈ N, dualEquiv R H M φ m = 0}
  add_mem' ha hb φ hφ := by rw [map_add, ha φ hφ, hb φ hφ, add_zero]
  zero_mem' φ _ := map_zero _
  smul_mem' h m hm φ hφ := by
    obtain ⟨h, rfl⟩ := hS h
    rw [← dualEquiv_smul_apply]
    exact hm _ (N.smul_mem h hφ)

@[simp]
theorem mem_dualCoannihilator {hS : Function.Surjective (HopfAlgebra.antipode R : H →ₗ[R] H)}
    {N : Submodule H (Dual R H M)} {m : M} :
    m ∈ dualCoannihilator hS N ↔ ∀ φ ∈ N, dualEquiv R H M φ m = 0 :=
  Iff.rfl

/-- **The contragredient dual of a finite-dimensional simple module is simple**, over a Hopf algebra
with surjective antipode. -/
theorem isSimpleModule_dual {k H M : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M]
    [Module k M] [Module H M] [IsScalarTower k H M] [FiniteDimensional k M] [IsSimpleModule H M]
    (hS : Function.Surjective (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    IsSimpleModule H (Dual k H M) := by
  have := IsSimpleModule.nontrivial H M
  have : Nontrivial (Dual k H M) := (dualEquiv k H M).toEquiv.nontrivial
  refine { eq_bot_or_eq_top := fun N => ?_ }
  rcases eq_bot_or_eq_top (dualCoannihilator hS N) with h | h
  · right
    -- A subspace of the dual with trivial common kernel is the whole dual.
    let W : Submodule k (Module.Dual k M) :=
      (N.restrictScalars k).comap (dualEquiv k H M).symm.toLinearMap
    have hW : W.dualCoannihilator = ⊥ := by
      refine eq_bot_iff.2 fun m hm => ?_
      have hm' : m ∈ dualCoannihilator hS N := mem_dualCoannihilator.2 fun φ hφ =>
        (Submodule.mem_dualCoannihilator m).1 hm (dualEquiv k H M φ)
          (show (dualEquiv k H M).symm (dualEquiv k H M φ) ∈ N by
            rwa [LinearEquiv.symm_apply_apply])
      rw [h] at hm'
      exact (Submodule.mem_bot k).2 ((Submodule.mem_bot H).1 hm')
    have hT : W = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hW,
        Submodule.dualAnnihilator_bot]
    refine eq_top_iff.2 fun φ _ => ?_
    have hφ : dualEquiv k H M φ ∈ W := hT ▸ Submodule.mem_top
    have hφ' : (dualEquiv k H M).symm (dualEquiv k H M φ) ∈ N := hφ
    rwa [LinearEquiv.symm_apply_apply] at hφ'
  · left
    refine eq_bot_iff.2 fun φ hφ => (Submodule.mem_bot H).2 ?_
    refine (dualEquiv k H M).injective (LinearMap.ext fun m => ?_)
    rw [map_zero, LinearMap.zero_apply]
    exact mem_dualCoannihilator.1 (h ▸ Submodule.mem_top : m ∈ dualCoannihilator hS N) φ hφ

end TauCeti.BialgebraModule
