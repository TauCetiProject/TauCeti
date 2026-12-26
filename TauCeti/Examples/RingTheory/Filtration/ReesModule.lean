/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.Filtration.ReesModule.GradedModule

/-!
# Rees modules of adic filtrations: examples

The Rees module `⊕ₙ IⁿM tⁿ ⊆ M[t]` of an `R`-module `M` contains every constant `m t⁰`, even for
`I = 0`, while for `I = 0` it contains no monomial of positive degree with nonzero coefficient.
It is not the tensor product `M ⊗_R R[It]`: for `R = ℤ`, `I = (2)` and `M = ℤ/2`, the monomial
`1 · t` is not in the Rees module because `2M = 0`, whereas the degree-one part `ℤ/2 ⊗ 2ℤ` of the
tensor product is nonzero.

## References

* K. Česnavičius, *Macaulayfication of Noetherian schemes*, Duke Math. J. 170 (2021), §3.13.
-/

public section

open PolynomialModule

namespace Ideal

/-- Every constant `m t⁰` lies in the Rees module, even for the zero ideal. -/
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) :
    single R 0 m ∈ ((⊥ : Ideal R).stableFiltration (⊤ : Submodule R M)).submodule :=
  mem_submodule_stableFiltration_bot_iff.mpr
    ⟨Submodule.mem_top, fun n hn ↦ by rw [coeff_single, Finsupp.single_eq_of_ne hn]⟩

/-- For `R = M = ℤ` and the zero ideal, the monomial `1 · t` is not in the Rees module. -/
example : single ℤ 1 (1 : ℤ) ∉ ((⊥ : Ideal ℤ).stableFiltration (⊤ : Submodule ℤ ℤ)).submodule := by
  rw [mem_submodule_stableFiltration_bot_iff, not_and_or]
  exact Or.inr fun h ↦ by simpa [coeff_single] using h 1 one_ne_zero

/-- For `R = ℤ`, `I = (2)` and `M = ℤ/2`, the monomial `1 · t` is not in the Rees module, since
`2M = 0`. -/
example : single ℤ 1 (1 : ZMod 2) ∉
    ((Ideal.span {(2 : ℤ)}).stableFiltration (⊤ : Submodule ℤ (ZMod 2))).submodule := by
  rw [mem_submodule_stableFiltration_iff, not_forall]
  refine ⟨1, ?_⟩
  rw [coeff_single, Finsupp.single_eq_same, pow_one, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  rintro ⟨b, -, hb⟩
  revert b
  decide

end Ideal
