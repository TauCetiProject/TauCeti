/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Cohomology
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Topology

/-!
# The topology of compact Tate Kummer cohomology

The quotient topology on continuous `H¹(G_K, ℤ_p(1))` agrees with the inverse-limit topology
of the discrete finite-level Kummer cohomology groups. Consequently, if the power-class
quotients of `Kˣ` are discrete, the p-adic Kummer equivalence with the multiplicative completion
is a homeomorphism. Over a nonarchimedean local field in which `p` is invertible, the
power-class quotients are finite and discrete, so this compares the profinite topologies.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2, Propositions 2.3 and 2.7.
-/

public section

noncomputable section

open TopRep

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

variable [TopologicalSpace K]
  [∀ m : ℕ, DiscreteTopology (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range)]

/-- For discrete power-class quotients, the p-adic Kummer isomorphism identifies the
quotient topology on continuous cohomology with the topology on the multiplicative
completion. -/
def padicKummerCohomologyContinuousLinearEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (compactTateCoefficients p K) ≃L[ℤ_[p]]
      Additive (padicCompletionUnits p K) :=
  (compactTateH1LimitContinuousLinearEquiv p K hp).trans
    (padicKummerContinuousLinearEquiv p K hp).symm

/-- The underlying linear equivalence of the topological comparison is
`padicKummerCohomologyEquiv`. -/
@[simp]
theorem padicKummerCohomologyContinuousLinearEquiv_toLinearEquiv (hp : IsUnit (p : K)) :
    (padicKummerCohomologyContinuousLinearEquiv p K hp).toLinearEquiv =
      padicKummerCohomologyEquiv p K hp := by
  simp only [padicKummerCohomologyContinuousLinearEquiv, ContinuousLinearEquiv.trans_toLinearEquiv,
    compactTateH1LimitContinuousLinearEquiv_toLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    padicKummerContinuousLinearEquiv_toLinearEquiv]
  apply LinearEquiv.ext
  intro x
  apply (padicKummerEquiv p K hp).injective
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, padicKummerEquiv_apply,
    padicKummerMap_padicKummerCohomologyEquiv]

/-- The continuous comparison acts by `padicKummerCohomologyEquiv`. -/
@[simp]
theorem padicKummerCohomologyContinuousLinearEquiv_apply (hp : IsUnit (p : K))
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    padicKummerCohomologyContinuousLinearEquiv p K hp x = padicKummerCohomologyEquiv p K hp x :=
  congrArg (fun e : _ ≃ₗ[ℤ_[p]] _ ↦ e x)
    (padicKummerCohomologyContinuousLinearEquiv_toLinearEquiv p K hp)

/-- The inverse continuous comparison acts by the inverse of `padicKummerCohomologyEquiv`. -/
@[simp]
theorem padicKummerCohomologyContinuousLinearEquiv_symm_apply (hp : IsUnit (p : K))
    (a : Additive (padicCompletionUnits p K)) :
    (padicKummerCohomologyContinuousLinearEquiv p K hp).symm a =
      (padicKummerCohomologyEquiv p K hp).symm a :=
  congrArg (fun e : _ ≃ₗ[ℤ_[p]] _ ↦ e.symm a)
    (padicKummerCohomologyContinuousLinearEquiv_toLinearEquiv p K hp)

end TauCeti
