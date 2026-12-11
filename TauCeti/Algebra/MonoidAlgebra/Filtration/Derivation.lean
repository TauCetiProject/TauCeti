/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Filtration.Basic
public import TauCeti.Algebra.MonoidAlgebra.MonomialDerivation

/-!
# Logarithmic derivations and monomial filtrations

A logarithmic derivation whose shift is an allowed increment raises the filtration
order by any nonnegative lower bound on the degree of that shift. This bound is
used for the tropical vertex Lie action.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/MonoidAlgebra/Filtration.lean` at commit `b8e87a259d4a511370e5f8365cc9bc604614d979`
(Apache 2.0). Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex. See T. Mandel, *Scattering diagrams, theta functions, and refined tropical
curve counts*, Example 2.1(i), for the application to logarithmic fields.
-/

public section

open AddMonoidAlgebra

namespace AddSubmonoid

variable {M : Type*} [AddCommMonoid M] (P : AddSubmonoid M) (δ : M →+ ℤ)

/-- A monomial logarithmic derivation whose degree is an allowed increment raises the
filtration by any nonnegative lower bound on that degree. -/
theorem monomialDerivation_mem_monomialFiltration_ideal {S : Type*} [CommSemiring S]
    {n : M} (hn : n ∈ P) (m : M →+ S) {a b : ℕ} (ha : (a : ℤ) ≤ δ n)
    {f : S[M]} (hf : f ∈ (P.monomialFiltration δ S).ideal b) :
    TauCeti.monomialDerivation n m f ∈ (P.monomialFiltration δ S).ideal (a + b) := by
  classical
  rw [← f.sum_coeff_single, map_finsuppSum]
  apply Submodule.sum_mem
  intro p hp
  obtain ⟨r, hr, hb, q, rfl⟩ := (P.mem_monomialFiltration_ideal_iff δ).mp hf p hp
  simp only [TauCeti.monomialDerivation_single, single_mem_monomialFiltration_ideal_iff]
  refine Or.inr ⟨n + r, P.add_mem hn hr, ?_, q, by ac_rfl⟩
  simpa only [map_add, Nat.cast_add] using add_le_add ha hb

end AddSubmonoid
