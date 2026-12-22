/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Character
public import TauCeti.Algebra.Lie.KacMoody.EulerProduct
public import TauCeti.Algebra.Lie.KacMoody.Verma.Basis

/-!
# The character of a Kac–Moody Verma module

Let `R` be a realization of an integer matrix over a field `K` of characteristic zero, with a
finite index set, and let `𝔤 = TauCeti.KacMoody.PresentedLieAlgebra R`. This file computes the
formal character of the Verma module `M(λ)`:

$$\operatorname{ch} M(λ) = e^{λ} \prod_{α > 0} (1 - e^{-α})^{-\operatorname{mult} α}.$$

The Euler product `TauCeti.KacMoody.eulerProduct R ℤ` is the infinite product
`∏_{α > 0} (1 - e^{-α})^{mult α}` in the character ring, over the positive roots counted with
multiplicity `TauCeti.KacMoody.rootFamily R`, and its inverse is their partition series.

By the Poincaré–Birkhoff–Witt basis of `M(λ)` made of root vectors, `dim M(λ)_μ` is the number of
root partitions of `λ - μ` (`TauCeti.KacMoody.finrank_weightSpace_vermaModule`). So the character
of `M(λ)` is `e^λ` times the partition series of the positive roots
(`TauCeti.KacMoody.formalCharacter_vermaModule`), and the partition series inverts the Euler
product. The Verma character formula follows
(`TauCeti.KacMoody.formalCharacter_vermaModule_mul_eulerProduct` and
`TauCeti.KacMoody.formalCharacter_vermaModule_eq_formalExp_mul_ringInverse`). In particular all
Verma characters are shifts of one another,
`ch M(λ) = e^λ ch M(0)` (`TauCeti.KacMoody.formalCharacter_vermaModule_eq_formalExp_mul`).

The weight `λ` is required to vanish on the kernel of `TauCeti.KacMoody.cartanElement`, the
condition for the generator of `M(λ)` to be nonzero; for a generalized Cartan matrix every `λ`
satisfies it, by `TauCeti.KacMoody.cartanElement_injective`.

## Main results

* `TauCeti.KacMoody.formalCharacter_vermaModule`: `ch M(λ)` is `e^λ` times the partition series
  of the positive roots.
* `TauCeti.KacMoody.formalCharacter_vermaModule_mul_eulerProduct`:
  `ch M(λ) ∏_{α > 0} (1 - e^{-α})^{mult α} = e^λ`.
* `TauCeti.KacMoody.formalCharacter_vermaModule_eq_formalExp_mul_ringInverse`:
  `ch M(λ) = e^λ ∏_{α > 0} (1 - e^{-α})^{-mult α}`.
* `TauCeti.KacMoody.formalCharacter_vermaModule_eq_formalExp_mul`: `ch M(λ) = e^λ ch M(0)`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.7 (the character of a Verma
  module).
-/

public section

open Module TauCeti.ConeExponent

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H] [Finite I]
  {A : Matrix I I ℤ} {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}

/-- **The character of a Verma module is a shifted partition series**: `ch M(λ)` is `e^λ` times
`∑_ν P(ν) e^{-ν}`, where `P(ν)` counts the root partitions of `ν`. -/
theorem formalCharacter_vermaModule {lam : Module.Dual K H}
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) :
    formalCharacter (isCategoryO_vermaModule R lam) =
      R.formalExp ℤ (.ofAdd lam) *
        CartanRealization.partitionSeries ℤ (isPartitionFamily_rootFamily R) := by
  ext x
  rw [← toConeExponent_ofConeExponent x]
  generalize x.ofConeExponent = μ
  rw [coeff_formalCharacter, finrank_weightSpace_vermaModule hlam,
    CartanRealization.formalExp_ofAdd, HahnSeries.coeff_single_mul, one_mul, ← toConeExponent_sub,
    CartanRealization.coeff_partitionSeries, neg_sub]
  simp only [Finsupp.weight_apply, rootFamily_apply]

/-- **The Verma character formula**: `ch M(λ) ∏_{α > 0} (1 - e^{-α})^{mult α} = e^λ`. -/
theorem formalCharacter_vermaModule_mul_eulerProduct {lam : Module.Dual K H}
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) :
    formalCharacter (isCategoryO_vermaModule R lam) * eulerProduct R ℤ =
      R.formalExp ℤ (.ofAdd lam) := by
  rw [formalCharacter_vermaModule hlam, mul_assoc, eulerProduct_def,
    CartanRealization.partitionSeries_mul_eulerProduct, mul_one]

/-- **The Verma character formula**: `ch M(λ) = e^λ ∏_{α > 0} (1 - e^{-α})^{-mult α}`. -/
theorem formalCharacter_vermaModule_eq_formalExp_mul_ringInverse {lam : Module.Dual K H}
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) :
    formalCharacter (isCategoryO_vermaModule R lam) =
      R.formalExp ℤ (.ofAdd lam) * Ring.inverse (eulerProduct R ℤ) := by
  rw [ringInverse_eulerProduct, formalCharacter_vermaModule hlam]

/-- **Verma characters are shifts of each other**: `ch M(λ) = e^λ ch M(0)`. -/
theorem formalCharacter_vermaModule_eq_formalExp_mul {lam : Module.Dual K H}
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) :
    formalCharacter (isCategoryO_vermaModule R lam) =
      R.formalExp ℤ (.ofAdd lam) * formalCharacter (isCategoryO_vermaModule R 0) := by
  rw [formalCharacter_vermaModule hlam, formalCharacter_vermaModule (by simp), ofAdd_zero,
    map_one, one_mul]

end TauCeti.KacMoody
