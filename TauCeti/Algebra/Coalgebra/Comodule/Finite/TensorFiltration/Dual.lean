/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorFiltration.Basic

/-!
# The dual tensor filtration

Evaluation and coevaluation force the step of index `a` on the dual to be the annihilator
of the step of index `1 - a` on the original comodule. This works over any field, without
a splitting of the tensor filtration.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, proof of Lemma 4.2.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.TensorFiltration

universe u v

variable {k : Type u} {H : Type v} [Field k] [Semiring H] [HopfAlgebra k H]
  (F : TensorFiltration k H)

/-- The step of index `a` on the dual is the annihilator of the step of index `1 - a`. -/
@[simp]
theorem step_dual (M : FGComoduleCat.{u, v, u} k H) (a : ℤ) :
    F.step (FGComoduleCat.dual k H M) a = (F.step M (1 - a)).dualAnnihilator := by
  refine le_antisymm (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
  · -- Evaluation of these two steps lies in the zero subspace at index one.
    refine (Submodule.mem_dualAnnihilator φ).mpr fun m hm ↦ ?_
    have he := F.map_mem_step (FGComoduleCat.dualEvaluation k H M) (F.tmul_mem_step hφ hm)
    rw [FGComoduleCat.dualEvaluation_apply, F.step_tensorUnit, ite_eq_right (by omega)] at he
    exact (Submodule.mem_bot k).mp he
  · -- Contract the coevaluation tensor on the left by φ.
    let c := (TensorProduct.lid k (Module.Dual k M)).toLinearMap ∘ₗ φ.rTensor (Module.Dual k M)
    have hc_apply (m : M) (ψ : Module.Dual k M) : c (m ⊗ₜ[k] ψ) = φ m • ψ := by
      simp only [c, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul]
    have hc : F.step (M ⊗ FGComoduleCat.dual k H M) 0 ≤
        (F.step (FGComoduleCat.dual k H M) a).comap c := by
      rw [F.step_tensorObj]
      refine iSup_le fun i ↦ Submodule.map₂_le.mpr fun m hm ψ hψ ↦ ?_
      rw [Submodule.mem_comap, TensorProduct.mk_apply, hc_apply]
      by_cases hi : 1 - a ≤ i
      · rw [(Submodule.mem_dualAnnihilator φ).mp hφ m (F.step_antitone M hi hm), zero_smul]
        exact Submodule.zero_mem _
      exact Submodule.smul_mem _ _ (F.step_antitone _ (by omega) hψ)
    have h1 : (1 : k) ∈ F.step (𝟙_ (FGComoduleCat.{u, v, u} k H)) 0 := by simp
    have h := hc (F.map_mem_step (FGComoduleCat.dualCoevaluation k H M) h1)
    rw [Submodule.mem_comap, FGComoduleCat.dualCoevaluation_apply_one, map_sum] at h
    simpa only [hc_apply, Module.Basis.sum_dual_apply_smul_coord] using h

end TauCeti.TensorFiltration
