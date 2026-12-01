/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.AddChar
public import TauCeti.RingTheory.Subring.ResidueClass

/-!
# Integrals of linear characters over residue classes

For a subring `R` and a unit `g`, the residue class `x₀ + g R^ι` is a coset of the lattice
`g R^ι`, so by `AddChar.setIntegral_vadd_addSubgroup_eq_zero` the integral over it of a linear
character `x ↦ ψ(ℓ ⬝ᵥ x)`, against any right-invariant measure on `ι → A`, vanishes as soon as
`ψ(ℓ_i g r) ≠ 1` for some coordinate `i` and some `r ∈ R`. This vanishing is the orthogonality
input of Weyl differencing for quadratic Gauss integrals over residue classes.

## Main results

* `Subring.setIntegral_addChar_dotProduct_residueClass_eq_zero`: integrals over a residue class of
  linear characters that are nontrivial on its lattice vanish.

## References

This is a step of the Weyl differencing bound for class Gauss sums, whose plan follows
`New.Floors.IntegralPlace.enorm_classGaussSum_sq_le` in
`grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open MeasureTheory Matrix
open scoped Pointwise

namespace Subring

variable {A ι : Type*} [Ring A] [Fintype ι] [MeasurableSpace A] [MeasurableAdd A]
  (R : Subring A) (ν : Measure (ι → A)) [ν.IsAddRightInvariant]
  (ψ : AddChar A Circle) (g : Aˣ) (x₀ : ι → A)

/-- **Integrals of linear characters over a class.** If the character `x ↦ ψ(ℓ ⬝ᵥ x)` is
nontrivial on the lattice `g R^ι`, as witnessed by `ψ(ℓ_i g r) ≠ 1` for some `r ∈ R`, then its
integral over every class `x₀ + g R^ι` vanishes, for any right-invariant measure `ν`. -/
theorem setIntegral_addChar_dotProduct_residueClass_eq_zero (ℓ : ι → A) {i : ι} {r : A}
    (hr : r ∈ R) (hψ : ψ (ℓ i * (g * r)) ≠ 1) :
    ∫ x in R.residueClass g x₀, (ψ (ℓ ⬝ᵥ x) : ℂ) ∂ν = 0 := by
  classical
  rw [R.residueClass_eq_vadd]
  refine AddChar.setIntegral_vadd_addSubgroup_eq_zero
    (ψ.compAddMonoidHom (AddMonoidHom.mk' (ℓ ⬝ᵥ ·) (dotProduct_add ℓ))) _ _ x₀
    (v := Pi.single i ((g : A) * r)) ?_ ?_
  · refine (R.mem_latticeMultiple g _).2 fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa [← mul_assoc] using hr
    · simp [hj]
  · simpa [dotProduct_single] using hψ

end Subring
