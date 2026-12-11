/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import TauCeti.Algebra.Lie.Dual
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Duality of the weight filtration

For any Lie algebra element over a characteristic-zero integral domain, the increasing
weight filtration on the contragredient dual satisfies `W_i(M*) ≤ Ann(W_(-i-1)(M))`.
Equality holds when the element is the neutral element of a zero-inclusive sl₂ triple
acting on a finite-dimensional module over a characteristic-zero field:
`W_i(M*) = Ann(W_(-i-1)(M))`. This identifies the filtration on the dual with the usual
dual filtration, including for the zero triple. The shift by one reflects that a dual
eigenvector of weight `j ≤ i` pairs only with vectors of weight `-j ≥ -i > -i-1`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2, Definition 2.2.
-/

public section

open LieModule Module

namespace TauCeti

section Domain

variable {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] {h : L}

/-- Opposite filtration steps pair to zero under evaluation, even without a triple or a
finite-dimensionality hypothesis. -/
theorem weightFiltration_dual_le_dualAnnihilator (i : ℤ) :
    weightFiltration K h (Dual K M) i ≤ (weightFiltration K h M (-i - 1)).dualAnnihilator := by
  refine weightFiltration_le_iff.mpr fun j hj φ hφ ↦ ?_
  rw [Submodule.mem_dualAnnihilator]
  have H : weightFiltration K h M (-i - 1) ≤ LinearMap.ker φ := by
    refine weightFiltration_le_iff.mpr fun k hk m hm ↦ ?_
    exact φ.apply_eq_zero_of_mem_eigenspace hφ hm (by
      exact_mod_cast (show j + k ≠ 0 by omega))
  exact fun m hm ↦ H hm

end Domain

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M] {h e f : L}

/-- The weight filtration of the contragredient dual is the annihilator of the complementary
step of the original filtration. This includes the zero triple and requires no algebraic
closure of the field. -/
theorem IsSl2TripleOrZero.weightFiltration_dual_eq_dualAnnihilator
    (t : IsSl2TripleOrZero h e f) (i : ℤ) :
    weightFiltration K h (Dual K M) i = (weightFiltration K h M (-i - 1)).dualAnnihilator := by
  let A := (weightFiltration K h M (-i - 1)).dualAnnihilator
  have hA : Set.MapsTo (toEnd K L (Dual K M) h) A A := by
    intro φ hφ
    simp only [SetLike.mem_coe, A, Submodule.mem_dualAnnihilator] at hφ ⊢
    intro m hm
    simp only [toEnd_apply_apply, Module.Dual.lie_apply,
      hφ _ (lie_mem_weightFiltration hm), neg_zero]
  have H := A.inf_iSup_iInf_eigenspace (f := fun _ : Unit ↦ toEnd K L (Dual K M) h)
    (fun _ ↦ hA) (fun j : ℤ ↦ fun _ : Unit ↦ (j : K))
  simp only [iInf_const, t.iSup_eigenspace_toEnd_intCast_eq_top, inf_top_eq] at H
  refine le_antisymm (weightFiltration_dual_le_dualAnnihilator i) ?_
  dsimp only [A] at H
  rw [H]
  refine iSup_le fun j φ hφ ↦ ?_
  rcases le_or_gt j i with hj | hj
  · exact eigenspace_le_weightFiltration hj hφ.2
  have hker : (⊤ : Submodule K M) ≤ LinearMap.ker φ := by
    rw [← t.iSup_eigenspace_toEnd_intCast_eq_top (M := M)]
    refine iSup_le fun k m hm ↦ ?_
    by_cases hk : k ≤ -i - 1
    · exact (Submodule.mem_dualAnnihilator φ).mp hφ.1 m
        (eigenspace_le_weightFiltration hk hm)
    · exact φ.apply_eq_zero_of_mem_eigenspace hφ.2 hm (by
        exact_mod_cast (show j + k ≠ 0 by omega))
  have hzero : φ = 0 := LinearMap.ext fun m ↦ hker (Submodule.mem_top : m ∈ ⊤)
  simp [hzero]

end TauCeti
