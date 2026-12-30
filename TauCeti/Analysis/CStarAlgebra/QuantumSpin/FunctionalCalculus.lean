/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import TauCeti.Analysis.CStarAlgebra.QuantumSpin.GibbsState

/-!
# Functional calculus and positivity under local-algebra inclusions

The inclusion `TauCeti.QuantumSpin.inclusion` of finite-volume quantum-spin local algebras commutes
with the real continuous functional calculus (`TauCeti.QuantumSpin.cfc_inclusion`) and preserves
positive semidefiniteness (`TauCeti.QuantumSpin.posSemidef_inclusion`), and reflects it when the
local state space is nonempty (`TauCeti.QuantumSpin.posSemidef_inclusion_iff`).
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace TauCeti.QuantumSpin

variable {L S 𝕜 : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜] {Λ Λ' : Finset L}

/-- The inclusion of local algebras commutes with the real continuous functional calculus. -/
theorem cfc_inclusion (h : Λ ⊆ Λ') (f : ℝ → ℝ) (x : Matrix (Λ → S) (Λ → S) 𝕜) :
    cfc f (inclusion h x) = inclusion h (cfc f x) := by
  by_cases hS : Nonempty S
  · have hSA_iff : IsSelfAdjoint (inclusion h x) ↔ IsSelfAdjoint x :=
      (inclusion_injective h).isSelfAdjoint_apply_iff (inclusion h)
    by_cases hx : IsSelfAdjoint x
    · exact (StarAlgHom.map_cfc (inclusion h) f x
        (x.finite_real_spectrum.continuousOn f) (continuous_inclusion h) hx
        (hSA_iff.2 hx)).symm
    · rw [cfc_apply_of_not_predicate _ hx, cfc_apply_of_not_predicate _ (mt hSA_iff.1 hx),
        map_zero]
  · have hSempty : IsEmpty S := not_nonempty_iff.1 hS
    by_cases hΛ' : Λ'.Nonempty
    · have : IsEmpty (Λ' → S) := isEmpty_fun.mpr ⟨Finset.nonempty_coe_sort.mpr hΛ', hSempty⟩
      exact Subsingleton.elim _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hΛ'
      subst hΛ'
      obtain rfl := Finset.subset_empty.mp h
      simp

/-- The inclusion of a positive semidefinite local observable is positive semidefinite. -/
theorem posSemidef_inclusion (h : Λ ⊆ Λ') {x : Matrix (Λ → S) (Λ → S) 𝕜} (hx : x.PosSemidef) :
    (inclusion h x).PosSemidef :=
  nonneg_iff_posSemidef.mp (map_nonneg (inclusion h) hx.nonneg)

/-- When there is at least one basis state, the inclusion reflects positive semidefiniteness. -/
@[simp]
theorem posSemidef_inclusion_iff [Nonempty S] (h : Λ ⊆ Λ') {x : Matrix (Λ → S) (Λ → S) 𝕜} :
    (inclusion h x).PosSemidef ↔ x.PosSemidef :=
  ⟨fun hx => by simpa only [expectation_inclusion] using hx.quantumSpinExpectation h,
    posSemidef_inclusion h⟩

end TauCeti.QuantumSpin
