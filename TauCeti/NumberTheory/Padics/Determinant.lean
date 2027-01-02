/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.LinearAlgebra.FreeModule.CardQuotient
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The `p`-adic absolute value of a determinant is the inverse of an index

Let `f` be an endomorphism of a finite free `ℤ_p`-module `M`. Then `|det f|_p = [M : f(M)]⁻¹`
(`LinearMap.norm_det_eq_inv_index_range`). When `det f = 0` the index is infinite, and both sides
are `0` for Mathlib's convention `AddSubgroup.index = 0` for subgroups of infinite index.
-/

public section

variable {p : ℕ} [Fact p.Prime]

/-- **The `p`-adic absolute value of the determinant** of an endomorphism `f` of a finite free
`ℤ_p`-module `M` is the inverse of the index of `f(M)` in `M`. -/
theorem LinearMap.norm_det_eq_inv_index_range {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M] (f : M →ₗ[ℤ_[p]] M) :
    ‖LinearMap.det f‖ = ((range f).toAddSubgroup.index : ℝ)⁻¹ := by
  rw [← Submodule.cardQuot, Submodule.cardQuot_apply]
  by_cases hf : LinearMap.det f = 0
  · have := infinite_quotient_range_of_det_eq_zero hf
    rw [hf, norm_zero, Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero]
  · rw [card_quotient_range_eq_card_quotient_span_det hf, PadicInt.natCard_quotient_span hf,
      PadicInt.norm_eq_zpow_neg_valuation hf]
    simp
