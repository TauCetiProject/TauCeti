/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.HopfAlgebra.Module.Dual.Basic

/-!
# The dual of a simple module over a Hopf algebra

Let `H` be a Hopf algebra over a field `k` with surjective antipode, and let `M` be an `H`-module.
The common kernel of the functionals in a submodule of the contragredient dual of `M` is a submodule
of `M`. Hence the dual of a finite-dimensional simple module is simple.

## Main definitions

* `TauCeti.BialgebraModule.dualCoannihilator`: the common kernel of a submodule of the dual,
  refining `Submodule.dualCoannihilator`.

## Main results

* `TauCeti.BialgebraModule.dualCoannihilator_eq_top_iff`: the common kernel of `N` is `M` exactly
  when `N = 0`.
* `TauCeti.BialgebraModule.dualCoannihilator_eq_bot_iff`: for a finite-dimensional vector space `M`
  the common kernel of `N` is `0` exactly when `N` is the whole dual.
* `TauCeti.BialgebraModule.isSimpleModule_dual`: the dual of a finite-dimensional simple module is
  simple.
-/

public section

namespace TauCeti.BialgebraModule

variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid M]
  [Module R M] [Module H M] [IsScalarTower R H M]

/-- The common kernel of the functionals in an `H`-submodule of the contragredient dual of `M`, as
an `H`-submodule of `M`. The antipode of `H` is assumed to be surjective. -/
noncomputable def dualCoannihilator (hS : Function.Surjective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (N : Submodule H (Dual R H M)) : Submodule H M where
  __ := ((N.restrictScalars R).map (dualEquiv R H M).toLinearMap).dualCoannihilator
  smul_mem' h m hm := by
    simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
      Submodule.mem_toAddSubmonoid, Submodule.mem_dualCoannihilator, Submodule.mem_map,
      Submodule.restrictScalars_mem, LinearEquiv.coe_toLinearMap, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hm ⊢
    intro φ hφ
    obtain ⟨h, rfl⟩ := hS h
    rw [← dualEquiv_smul_apply]
    exact hm _ (N.smul_mem h hφ)

section

variable {hS : Function.Surjective (HopfAlgebra.antipode R : H →ₗ[R] H)}
  {N : Submodule H (Dual R H M)}

variable (hS N) in
/-- As an `R`-submodule, the common kernel is Mathlib's `Submodule.dualCoannihilator`. -/
@[simp]
theorem restrictScalars_dualCoannihilator :
    (dualCoannihilator hS N).restrictScalars R =
      ((N.restrictScalars R).map (dualEquiv R H M).toLinearMap).dualCoannihilator :=
  (rfl)

@[simp]
theorem mem_dualCoannihilator {m : M} :
    m ∈ dualCoannihilator hS N ↔ ∀ φ ∈ N, dualEquiv R H M φ m = 0 := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_dualCoannihilator]
  simp only [Submodule.mem_dualCoannihilator, Submodule.mem_map, Submodule.restrictScalars_mem,
    LinearEquiv.coe_toLinearMap, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- The common kernel of a submodule of the dual is the whole module exactly when the submodule is
zero. -/
@[simp]
theorem dualCoannihilator_eq_top_iff : dualCoannihilator hS N = ⊤ ↔ N = ⊥ := by
  simp only [Submodule.eq_top_iff', mem_dualCoannihilator, Submodule.eq_bot_iff]
  refine ⟨fun h φ hφ => (dualEquiv R H M).injective (LinearMap.ext fun m => ?_), fun h m φ hφ => ?_⟩
  · rw [h m φ hφ, map_zero, LinearMap.zero_apply]
  · rw [h φ hφ, map_zero, LinearMap.zero_apply]

end

section Field

variable {k H M : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]
  [Module H M] [IsScalarTower k H M] [FiniteDimensional k M]

/-- For a finite-dimensional vector space `M`, the common kernel of a submodule of the dual is zero
exactly when the submodule is the whole dual. -/
@[simp]
theorem dualCoannihilator_eq_bot_iff
    {hS : Function.Surjective (HopfAlgebra.antipode k : H →ₗ[k] H)}
    {N : Submodule H (Dual k H M)} : dualCoannihilator hS N = ⊥ ↔ N = ⊤ := by
  have hN : (N.restrictScalars k).map (dualEquiv k H M).toLinearMap = ⊤ ↔ N = ⊤ := by
    rw [Submodule.map_eq_top_iff, Submodule.restrictScalars_eq_top_iff]
  rw [← Submodule.restrictScalars_eq_bot_iff k, restrictScalars_dualCoannihilator, ← hN]
  refine ⟨fun h => ?_, fun h => by rw [h, Submodule.dualCoannihilator_top]⟩
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (K := k) (V := M)
    (W := (N.restrictScalars k).map (dualEquiv k H M).toLinearMap), h,
    Submodule.dualAnnihilator_bot]

/-- **The contragredient dual of a finite-dimensional simple module is simple**, over a Hopf algebra
with surjective antipode. -/
theorem isSimpleModule_dual [IsSimpleModule H M]
    (hS : Function.Surjective (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    IsSimpleModule H (Dual k H M) := by
  have := IsSimpleModule.nontrivial H M
  have : Nontrivial (Dual k H M) := (dualEquiv k H M).toEquiv.nontrivial
  refine { eq_bot_or_eq_top := fun N => ?_ }
  rw [← dualCoannihilator_eq_top_iff (hS := hS), ← dualCoannihilator_eq_bot_iff (hS := hS)]
  exact (eq_bot_or_eq_top _).symm

end Field

end TauCeti.BialgebraModule
