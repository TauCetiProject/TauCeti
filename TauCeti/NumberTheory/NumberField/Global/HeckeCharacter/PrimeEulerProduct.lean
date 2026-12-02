/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.UnitaryWeight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitaryWeight

/-!
# Partial Euler products of Hecke characters

Omit the primes of the finite conductor and, optionally, another finite set of primes. The
partial product of a Hecke character's unitary part agrees with the Dirichlet series of its
restricted ideal weight on `Re s > 1`. Cancellation of the primitive ideal weight suffices to
continue all these partial products analytically to `Re s > 1 - 1 / [K : ℚ]`, independently of
the choice of uniformizers.

This is the partial Hecke Euler product from Tate's thesis (1950). For real `s > 1` it corresponds
to the product in `New.IsHeckeOfType.exists_analyticAt_one_eulerProd` of lsernau/grh-lean
(`72fead1`, `grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean`) when that product's omitted set
includes the finite conductor primes as well as the additional omitted primes. The cited
construction takes a right-hand limit at `s = 1`; here agreement with the `tprod` is asserted only
on `Re s > 1`.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- At retained primes the restricted weight gives the unitary character's uniformizer value;
at the omitted primes it is zero. -/
private theorem unitaryIdealWeight_restrictAway_apply_prime (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (u : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.adicCompletion K)ˣ)
    (hu : ∀ v ∉ S, ¬ v.asIdeal ∣ χ.finiteConductor →
      Valued.v (u v : v.adicCompletion K) = WithZero.exp (-1)) :
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      (χ.unitaryIdealWeight.restrictAway _ S.finite_toSet).val v.asIdeal) =
      fun v ↦ if v ∈ S ∨ v.asIdeal ∣ χ.finiteConductor then 0
        else (χ.unitaryPart.finiteComponent v (u v) : ℂ) := by
  funext v
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
    Ideal.isPrimeTo_asIdeal_iff, Finset.mem_coe]
  by_cases hv : v ∈ S
  · simp [hv]
  · by_cases hc : v.asIdeal ∣ χ.finiteConductor
    · simp [hv, hc, χ.unitaryIdealWeight_apply_of_dvd hc]
    · simp [hv, hc, χ.unitaryIdealWeight_apply_prime v hc (u v) (hu v hv hc)]

open Classical in
/-- The incomplete Euler product of the unitary part of `χ`, with the primes in `S` and those
of the finite conductor omitted, agrees with the Dirichlet series of the restricted weight on
`Re s > 1`. Only uniformizers at the retained places are used. -/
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
  rw [← unitaryIdealWeight_restrictAway_apply_prime χ S u hu, primeEulerProduct_def]
  let w := χ.unitaryIdealWeight.restrictAway _ S.finite_toSet
  have hsum := summable_idealTerm_of_unitary_of_one_lt_re w hs
  rw [w.toIdealArithmeticFunction_eq_val] at hsum ⊢
  exact (w.val.hasProd_eulerFactor hsum).tprod_eq.symm

open Classical in
/-- If the primitive unitary ideal weight has cancellation, each partial Euler product has
an analytic continuation to `Re s > 1 - 1 / [K : ℚ]`. The same cancellation estimate suffices
for every choice of the additional finite set of omitted primes. -/
theorem exists_analyticOnNhd_eqOn_primeEulerProduct_of_hasCancellation (χ : HeckeCharacter K)
    (hχ : HasCancellation χ.unitaryIdealWeight)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (u : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.adicCompletion K)ˣ)
    (hu : ∀ v ∉ S, ¬ v.asIdeal ∣ χ.finiteConductor →
      Valued.v (u v : v.adicCompletion K) = WithZero.exp (-1)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
      Set.EqOn F (primeEulerProduct (fun v ↦ if v ∈ S ∨ v.asIdeal ∣ χ.finiteConductor then 0
        else (χ.unitaryPart.finiteComponent v (u v) : ℂ))) {s | 1 < s.re} := by
  rw [← unitaryIdealWeight_restrictAway_apply_prime χ S u hu]
  exact UnitaryIdealWeight.exists_analyticOnNhd_eqOn_primeEulerProduct_of_hasCancellation
    (hχ.restrictAway _ S.finite_toSet)

end TauCeti.GlobalNumberFields.HeckeCharacter
