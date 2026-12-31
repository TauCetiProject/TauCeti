/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearMap.CoefficientCutoff
public import TauCeti.NumberTheory.ModularForms.PrincipalParts.BoundedCongruence

/-!
# Finite augmented coefficient keys for vector-valued weak forms

Let `η` be an exponent for a representation `ρ` of `SL₂(ℤ)`, and let `P_η` be the inclusive
principal-part map on weak forms of weight `k` for `ρ`. A weak form is determined by `P_η F`
together with its coefficients `a_F(n)` in the gauge `η` at all positive indices `n`
(`eq_zero_of_gaugePrincipalMap_eq_zero_of_gaugeCoeff_eq_zero`). When the kernel `M^(η + 1)` of
`P_η` is finite-dimensional, finitely many positive coefficients suffice. There is a single
cutoff `L` such that `P_η F` and the coefficients `a_F(1), …, a_F(L)` in each component
determine `F`.

* `exists_positiveCoefficientKey_gaugePrincipalMap_injective`: some cutoff `L` makes the
  augmented key `F ↦ (P_η F, (a_F(n))_(j, 0 < n ≤ L))` injective on all weak forms.
* `exists_forall_eq_of_gaugeCoeff_eq`: the same cutoff works for every pole bound `N`. Two
  members of `W_N` whose coefficients agree at all indices `-N j ≤ n ≤ L` are equal, so finitely
  many coefficients in the gauge `η` determine the members of `W_N`.
* `exists_forall_eq_of_gaugeCoeff_eq_of_congruence`: the finite kernel, and hence such a cutoff,
  exists when the principal congruence subgroup `Γ(n)`, `n ≠ 0`, acts trivially.

At an injective cutoff, the retained coefficients of any basis of `M^(η + 1)` are linearly
independent (`LinearMap.linearIndependent_of_positiveCoefficientKey_injective`, applied with
`gaugeCoeffLinearMap`). These statements
assert that a cutoff exists; they compute none.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, Contrib. Math. Comput. Sci. 8,
  Springer, 2014, 247–286 (arXiv:1310.4458), Theorem 3.2 and §3.
-/

public section

open Function CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}

/-- If the kernel of `P_η` is finite-dimensional, then for some cutoff `L` the principal part
`P_η F` together with the coefficients `a_F(n)`, `0 < n ≤ L`, in every component determines the
weak form `F`. -/
theorem exists_positiveCoefficientKey_gaugePrincipalMap_injective (hη : IsExponent ρ η)
    [FiniteDimensional ℂ (LinearMap.ker (gaugePrincipalMap k ρ η hη))] :
    ∃ L : ℕ, Injective ((gaugePrincipalMap k ρ η hη).positiveCoefficientKey
      (fun j n ↦ gaugeCoeffLinearMap k ρ η hη j n) L) :=
  LinearMap.exists_positiveCoefficientKey_injective _ _ fun _ hP hpos ↦
    eq_zero_of_gaugePrincipalMap_eq_zero_of_gaugeCoeff_eq_zero hη hP fun j n hn ↦ by
      simpa using hpos j n hn

/-- **A finite coefficient window determines bounded weak forms.** If the kernel of `P_η` is
finite-dimensional, there is a cutoff `L` such that, for every pole bound `N`, two weak forms in
`W_N` whose coefficients in the gauge `η` agree at every index `-N j ≤ n ≤ L` in every component
`j` are equal. -/
theorem exists_forall_eq_of_gaugeCoeff_eq (hη : IsExponent ρ η)
    [FiniteDimensional ℂ (LinearMap.ker (gaugePrincipalMap k ρ η hη))] :
    ∃ L : ℕ, ∀ (N : ι → ℕ) (F G : boundedWeakForms k ρ η hη N),
      (∀ j (n : ℤ), -(N j : ℤ) ≤ n → n ≤ L →
        gaugeCoeff η F.val j n = gaugeCoeff η G.val j n) → F = G := by
  obtain ⟨L, hL⟩ := exists_positiveCoefficientKey_gaugePrincipalMap_injective (k := k) hη
  refine ⟨L, fun N F G h ↦ Subtype.ext (hL ?_)⟩
  rw [LinearMap.positiveCoefficientKey_eq_iff]
  refine ⟨funext fun j ↦ Finsupp.ext fun m ↦ ?_, fun j n hn hnL ↦ by
    simpa using h j n (by omega) (by omega)⟩
  rw [gaugePrincipalMap_apply, gaugePrincipalMap_apply]
  by_cases hm : m ≤ N j
  · exact h j (-(m : ℤ)) (by omega) (by omega)
  · rw [mem_boundedWeakForms_iff.mp F.property j _ (by omega),
      mem_boundedWeakForms_iff.mp G.property j _ (by omega)]

/-- If the principal congruence subgroup `Γ(n)`, `n ≠ 0`, acts trivially, there is a cutoff `L`
such that, for every pole bound `N`, two weak forms in `W_N` whose coefficients in the gauge `η`
agree at every index `-N j ≤ m ≤ L` in every component `j` are equal. -/
theorem exists_forall_eq_of_gaugeCoeff_eq_of_congruence {n : ℕ} [NeZero n] (hη : IsExponent ρ η)
    (hker : ∀ γ ∈ Γ(n), ρ γ = 1) :
    ∃ L : ℕ, ∀ (N : ι → ℕ) (F G : boundedWeakForms k ρ η hη N),
      (∀ j (m : ℤ), -(N j : ℤ) ≤ m → m ≤ L →
        gaugeCoeff η F.val j m = gaugeCoeff η G.val j m) → F = G :=
  have := finiteDimensional_ker_gaugePrincipalMap (k := k) hη hker
  exists_forall_eq_of_gaugeCoeff_eq hη

end TauCeti.PrincipalPartsOfVectorValuedModularForms
