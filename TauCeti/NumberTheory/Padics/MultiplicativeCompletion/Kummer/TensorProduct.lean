/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Cohomology
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.TensorProduct
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Nonsurjective

/-!
# The algebraic tensor map in p-adic Kummer theory

For a field `K` in which `p` is invertible, `padicKummerOfTensorProduct` sends
`a ⊗ u` to `a` times the Kummer class of `u` in continuous `H¹(G_K, ℤ_p(1))`.
Its reduction at level `m` is the Kummer class of `u ^ a.appr m`.

Over the rationals this map fails to be surjective. Under the Kummer identification
`padicKummerCohomologyEquiv`, a completed product of distinct primes has infinite prime
support, whereas every algebraic tensor has finite prime support.

## References

* K. Rubin, *Euler Systems*, Chapter I, §2, Example 2.1.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.5, (10.7)–(10.8).
-/

public section

noncomputable section

open scoped TensorProduct
open TopRep

namespace TauCeti

open ContCohomology

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- The algebraic tensor map to continuous Kummer cohomology, obtained by composing
the tensor map to multiplicative completion with the inverse Kummer equivalence. -/
def padicKummerOfTensorProduct (hp : IsUnit (p : K)) :
    ℤ_[p] ⊗[ℤ] Additive Kˣ →ₗ[ℤ_[p]] continuousCohomology 1 (compactTateCoefficients p K) :=
  (padicKummerCohomologyEquiv p K hp).symm.toLinearMap.comp
    (padicCompletionUnitsOfTensorProduct p K)

/-- Kummer comparison sends the class of a tensor to its multiplicative completion. -/
@[simp]
theorem padicKummerCohomologyEquiv_padicKummerOfTensorProduct (hp : IsUnit (p : K))
    (z : ℤ_[p] ⊗[ℤ] Additive Kˣ) :
    padicKummerCohomologyEquiv p K hp (padicKummerOfTensorProduct p K hp z) =
      padicCompletionUnitsOfTensorProduct p K z :=
  (padicKummerCohomologyEquiv p K hp).apply_symm_apply _

/-- A pure tensor gives a scalar multiple of the class of the underlying unit. -/
@[simp]
theorem padicKummerOfTensorProduct_tmul (hp : IsUnit (p : K)) (a : ℤ_[p]) (u : Additive Kˣ) :
    padicKummerOfTensorProduct p K hp (a ⊗ₜ u) =
      a • (padicKummerCohomologyEquiv p K hp).symm
        (Additive.ofMul (padicCompletionUnitsOf p K u.toMul)) := by
  apply (padicKummerCohomologyEquiv p K hp).injective
  simp

/-- The projection of the class of `a ⊗ u` to coefficients in the `p ^ m`-th roots
of unity is the finite Kummer class of the corresponding truncated power of `u`. -/
theorem coeffMap_padicKummerOfTensorProduct_tmul (hp : IsUnit (p : K))
    (a : ℤ_[p]) (u : Additive Kˣ) (m : ℕ) :
    (continuousCohomologyFunctor _ _ 1).map (compactTateCoeffProj p K m)
        ((restrictScalarsIntEquiv (compactTateCoefficients p K) 1).symm
          (padicKummerOfTensorProduct p K hp (a ⊗ₜ u))) =
      explicitH1AddEquivContinuousCohomology _ _
        (Multiplicative.toAdd (kummerMap K (p ^ m) (hp.natCast_pow m) (u.toMul ^ a.appr m))) := by
  apply coeffMap_padicKummerCohomologyEquiv_symm_of_eq p K hp
  rw [padicCompletionUnitsOfTensorProduct_tmul_apply, QuotientGroup.mk'_apply]

/-- The Kummer tensor map is surjective exactly when the tensor map to the
multiplicative completion is surjective. -/
theorem padicKummerOfTensorProduct_surjective_iff (hp : IsUnit (p : K)) :
    Function.Surjective (padicKummerOfTensorProduct p K hp) ↔
      Function.Surjective (padicCompletionUnitsOfTensorProduct p K) :=
  Equiv.comp_surjective (padicCompletionUnitsOfTensorProduct p K)
    (padicKummerCohomologyEquiv p K hp).symm.toEquiv

/-- Over `ℚ`, the algebraic tensor product of the multiplicative group with `ℤ_[p]`
does not surject onto continuous `H¹(G_ℚ, ℤ_p(1))`. -/
theorem padicKummerOfTensorProduct_not_surjective_rat :
    ¬ Function.Surjective (padicKummerOfTensorProduct p ℚ
      (isUnit_iff_ne_zero.mpr (NeZero.ne _))) := by
  rw [padicKummerOfTensorProduct_surjective_iff]
  exact padicCompletionUnitsOfTensorProduct_not_surjective_rat p

end TauCeti
