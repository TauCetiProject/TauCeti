/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Semisimple
public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Basic

/-!
# Semisimplicity of Temperley–Lieb diagram algebras

The cellular criterion only needs Gram determinants for through-strand counts
below the strand count and of the same parity. All other determinants are one.
-/

public section

namespace TauCeti.TLAlg

/-- Semisimplicity is equivalent to nonvanishing of the Gram determinants for cells
below the all-through cell with the same parity as the strand count. -/
theorem isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero {K : Type*} [Field K] (δ : K)
    (n : ℕ) : IsSemisimpleRing (TLAlg K δ n) ↔
      ∀ k : Fin (n + 1), k ≠ Fin.last n → Even (n + k.val) →
        ((cellularBasis K δ n).gramMatrix k).det ≠ 0 := by
  rw [(cellularBasis K δ n).isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero]
  refine ⟨fun h k _ _ ↦ h k, fun h k ↦ ?_⟩
  by_cases hk : k = Fin.last n
  · rw [hk, det_gramMatrix_cellularBasis_last]
    exact one_ne_zero
  rcases Nat.even_or_odd (n + k.val) with he | ho
  · exact h k hk he
  · rw [det_gramMatrix_cellularBasis_of_odd δ ho]
    exact one_ne_zero

end TauCeti.TLAlg
