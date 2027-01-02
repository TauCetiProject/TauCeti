/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Unimodular

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Maximal-ideal criterion for unimodularity in projective modules

Over a commutative semiring, an element of a projective module is unimodular if and only if it
lies in `I • M` for no maximal ideal `I`
(`TauCeti.Module.isUnimodular_iff_forall_isMaximal_notMem_smul_top`). This extends the local
criterion to arbitrary commutative semirings via the dual characterization
`Module.forall_dual_apply_mem_iff`.
-/

public section

namespace TauCeti.Module

/-- Over a commutative semiring, an element of a projective module is unimodular if and only if
it lies in `I • M` for no maximal ideal `I`. The reverse implication uses the dual
characterization `Module.forall_dual_apply_mem_iff`. -/
theorem isUnimodular_iff_forall_isMaximal_notMem_smul_top {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module.Projective R M] {v : M} :
    Module.IsUnimodular R v ↔
      ∀ I : Ideal R, I.IsMaximal → v ∉ I • (⊤ : Submodule R M) := by
  refine ⟨fun hv I hI ↦ hv.notMem_smul_top hI.ne_top, fun h ↦ ?_⟩
  have htop : LinearMap.range (LinearMap.applyₗ (R := R) (M := M) (M₂ := R) v) = ⊤ := by
    by_contra hne
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hne
    refine h I hI ((Module.forall_dual_apply_mem_iff I v).1 fun φ ↦ ?_)
    simpa only [LinearMap.applyₗ_apply_apply] using hle (LinearMap.mem_range_self _ φ)
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp ((Ideal.eq_top_iff_one _).1 htop)
  rw [LinearMap.applyₗ_apply_apply] at hf
  exact Module.isUnimodular_of_apply_eq_one hf

end TauCeti.Module
