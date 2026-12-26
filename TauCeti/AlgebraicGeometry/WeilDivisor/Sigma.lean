/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-!
# Weil divisors on disjoint unions

The finite support of a divisor meets only finitely many summands of a disjoint union.
-/

public section

namespace TauCeti.AlgebraicGeometry.WeilDivisor

/-- If a divisor restricts to a nonzero divisor on every summand, the index type is finite. -/
lemma finite_index_of_pullback_sigmaMk_ne_zero {ι : Type*} {X : ι → Type*}
    {D : WeilDivisor (Σ i, X i)}
    (hD : ∀ i, pullback (f := Sigma.mk i) sigma_mk_injective D ≠ 0) : Finite ι := by
  refine Finite.of_surjective (fun i : D.splitSupport ↦ i.val) fun i ↦ ⟨⟨i, ?_⟩, rfl⟩
  refine (Finsupp.mem_splitSupport_iff_ne_zero D i).mpr fun h ↦ hD i ?_
  refine (pullback_eq_zero_iff _).mpr fun x ↦ ?_
  rw [← Finsupp.split_apply, h, zero_apply]

end TauCeti.AlgebraicGeometry.WeilDivisor
