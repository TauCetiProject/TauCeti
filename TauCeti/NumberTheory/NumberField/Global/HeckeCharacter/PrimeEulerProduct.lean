/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.UnitaryWeight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitaryWeight

/-!
# Partial Euler products of Hecke characters

Omit the primes of the finite conductor and, optionally, another finite set of primes. The
partial product of a Hecke character's unitary part is the Dirichlet series of its restricted
ideal weight. In particular, cancellation of the primitive ideal weight suffices to continue
all these partial products across `Re s = 1`, independently of the choice of uniformizers.

This is the Euler product used in Tate's thesis (1950) and in
`New.IsHeckeOfType.exists_analyticAt_one_eulerProd` of lsernau/grh-lean (`72fead1`,
`grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean`).
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- The incomplete Euler product of the unitary part of `χ`, with the primes in `S` and those
of the finite conductor omitted, agrees with the Dirichlet series of the restricted weight.
Only uniformizers at the retained places are used. -/
theorem LSeries_normCoeff_restrictAway_eq_primeEulerProduct (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (u : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.adicCompletion K)ˣ)
    (hu : ∀ v ∉ S, ¬ v.asIdeal ∣ χ.finiteConductor →
      Valued.v (u v : v.adicCompletion K) = WithZero.exp (-1))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K
      (χ.unitaryIdealWeight.restrictAway _ S.finite_toSet).toIdealArithmeticFunction) s =
      primeEulerProduct (fun v ↦ if v ∈ S ∨ v.asIdeal ∣ χ.finiteConductor then 0
        else (χ.unitaryPart.finiteComponent v (u v) : ℂ)) s := by
  rw [UnitaryIdealWeight.LSeries_normCoeff_eq_primeEulerProduct _ hs]
  congr 1
  funext v
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
    Ideal.isPrimeTo_asIdeal_iff, Finset.mem_coe]
  by_cases hv : v ∈ S
  · simp [hv]
  · by_cases hc : v.asIdeal ∣ χ.finiteConductor
    · simp [hv, hc, χ.unitaryIdealWeight_apply_of_dvd hc]
    · simp [hv, hc, χ.unitaryIdealWeight_apply_prime v hc (u v) (hu v hv hc)]

open Classical in
/-- If the primitive unitary ideal weight has cancellation, each partial Euler product has
an analytic continuation at `1`. The same cancellation estimate suffices for every choice
of the additional finite set of omitted primes. -/
theorem exists_analyticAt_one_eqOn_primeEulerProduct_of_hasCancellation (χ : HeckeCharacter K)
    (hχ : HasCancellation χ.unitaryIdealWeight)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (u : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.adicCompletion K)ˣ)
    (hu : ∀ v ∉ S, ¬ v.asIdeal ∣ χ.finiteConductor →
      Valued.v (u v : v.adicCompletion K) = WithZero.exp (-1)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ Set.EqOn F
      (primeEulerProduct (fun v ↦ if v ∈ S ∨ v.asIdeal ∣ χ.finiteConductor then 0
        else (χ.unitaryPart.finiteComponent v (u v) : ℂ))) {s | 1 < s.re} := by
  let w := χ.unitaryIdealWeight.restrictAway _ S.finite_toSet
  refine ⟨continuedLFunctionOfWeight w, ?_, fun s hs ↦ ?_⟩
  · have hdiff := differentiableOn_continuedLFunctionOfWeight (hχ.restrictAway _ S.finite_toSet)
    exact hdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa using cancellationExponent_lt_one (K := K)))
  · exact (continuedLFunctionOfWeight_eq_LSeries w hs).trans
      (χ.LSeries_normCoeff_restrictAway_eq_primeEulerProduct S u hu hs)

end TauCeti.GlobalNumberFields.HeckeCharacter
