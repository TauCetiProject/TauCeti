/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Realization.Regular
public import TauCeti.FieldTheory.Hilbertian.Basic
import TauCeti.FieldTheory.Hilbertian.FullGroup
import TauCeti.FieldTheory.Hilbertian.NumberField

/-!
# Specializing realizations over Hilbertian fields

Over a Hilbertian field `K`, a group realized over the rational function field `K(T)` is realized
over `K`: a polynomial realization `f ∈ K(T)[Y]` of `G` specializes, at infinitely many
parameters `t ∈ K`, to a polynomial realization `f(t, Y) ∈ K[Y]` of `G`. Since `ℚ` is Hilbertian,
this shows that the regular inverse Galois problem over `ℚ(T)` implies the inverse Galois problem
over `ℚ`.

The specialization theorem holds for every realization over `K(T)`; regular realizations
(`TauCeti.HasRegularRealization`) are a special case.

## Main results

* `TauCeti.PolynomialRealization.infinite_setOf_specialize`: over a Hilbertian field, a
  polynomial realization over `K(T)` specializes to polynomial realizations of the same group at
  infinitely many parameters, with regular coefficients and preserved degree.
* `TauCeti.HasRealization.of_ratFunc`: over a Hilbertian field, a group realized over `K(T)` is
  realized over `K`.
* `TauCeti.HasRegularRealization.hasRealization`: over a Hilbertian field, a group with a regular
  realization over `K(T)` is realized over `K`.
* `TauCeti.inverseGaloisProblem_of_regular`: the regular inverse Galois problem implies the
  inverse Galois problem.

## References

* J.-P. Serre, *Topics in Galois Theory*, Introduction and §3.3.
-/

public section

open Polynomial

namespace TauCeti

open RationalSpecialization

universe u w

variable {K : Type u} [Field K] {G : Type w} [Group G]

/-- **Specialization of a polynomial realization.** Over a Hilbertian field `K`, a polynomial
realization `f ∈ K(T)[Y]` of `G` specializes to a polynomial realization `f(t, Y) ∈ K[Y]` of `G`
at infinitely many parameters `t ∈ K`, at each of which every coefficient of `f` is regular and
the degree of `f` is preserved. -/
theorem PolynomialRealization.infinite_setOf_specialize (hK : IsHilbertian K)
    {f : (RatFunc K)[X]} (ρ : PolynomialRealization f G) :
    {t : K | (∀ n, (f.coeff n).denom.eval t ≠ 0) ∧ (specialize t f).natDegree = f.natDegree ∧
      Nonempty (PolynomialRealization (specialize t f) G)}.Infinite := by
  refine (hK.infinite_full_group ρ.separable).mono fun t ht ↦ ?_
  obtain ⟨hreg, hdeg, hsep, ⟨e⟩⟩ := ht
  exact ⟨hreg, hdeg, ⟨⟨hsep, e.trans ρ.mulEquiv⟩⟩⟩

/-- **Hilbert specialization of realizations.** Over a Hilbertian field `K`, every group realized
over the rational function field `K(T)` is realized over `K`. -/
theorem HasRealization.of_ratFunc (hK : IsHilbertian K) (h : HasRealization (RatFunc K) G) :
    HasRealization K G := by
  obtain ⟨f, ⟨ρ⟩⟩ := hasRealization_iff_exists_polynomialRealization.mp h
  obtain ⟨t, -, -, ⟨ρt⟩⟩ := (ρ.infinite_setOf_specialize hK).nonempty
  exact ρt.hasRealization

/-- **Specialization of regular realizations.** Over a Hilbertian field `K`, a group with a
regular realization over `K(T)` is realized over `K`. Regularity is not needed for this; see
`TauCeti.HasRealization.of_ratFunc`. -/
theorem HasRegularRealization.hasRealization (hK : IsHilbertian K)
    (h : HasRegularRealization K G) : HasRealization K G :=
  h.hasRealization_ratFunc.of_ratFunc hK

/-- The regular inverse Galois problem implies the inverse Galois problem: by Hilbert's
irreducibility theorem, `ℚ` is Hilbertian, so regular realizations over `ℚ(T)` specialize to
realizations over `ℚ`. -/
theorem inverseGaloisProblem_of_regular (h : RegularInverseGaloisProblem) :
    InverseGaloisProblem :=
  inverseGaloisProblem_iff.mpr fun G _ _ ↦
    (regularInverseGaloisProblem_iff.mp h G).hasRealization isHilbertian_rat

end TauCeti
