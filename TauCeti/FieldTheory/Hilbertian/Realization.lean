/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Realization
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

A regular realization of `G` over `K(T)` is a finite Galois extension `L/K(T)` with group `G` in
which `K` is algebraically closed. Regularity is what the constructions of regular realizations
(rigidity, for instance) produce, and what keeps the realization alive after extending the
constants; the specialization theorem itself holds for every realization over `K(T)`.

## Main definitions

* `TauCeti.HasRegularRealization K G`: `G` is the Galois group of a finite Galois extension of
  `K(T)` in which `K` is algebraically closed.
* `TauCeti.InverseGaloisProblem` and `TauCeti.RegularInverseGaloisProblem`: every finite group is
  realized over `ℚ`, respectively regularly over `ℚ(T)`. Both are open problems.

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

/-- The group `G` has a **regular realization** over `K(T)`: it is the Galois group of a finite
Galois extension `L` of `K(T)` in which `K` is algebraically closed. The extension is taken in the
universe of `K`. -/
def HasRegularRealization (K : Type u) [Field K] (G : Type w) [Group G] : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra (RatFunc K) L) (_ : Algebra K L)
    (_ : IsScalarTower K (RatFunc K) L),
    Nonempty (FieldRealization (RatFunc K) L G) ∧ IsIntegrallyClosedIn K L

/-- A group with a regular realization over `K(T)` is realized over `K(T)`. -/
theorem HasRegularRealization.hasRealization_ratFunc (h : HasRegularRealization K G) :
    HasRealization (RatFunc K) G :=
  let ⟨_, _, _, _, _, ⟨ρ⟩, _⟩ := h
  ρ.hasRealization

/-- **Specialization of regular realizations.** Over a Hilbertian field `K`, a group with a
regular realization over `K(T)` is realized over `K`. Regularity is not needed for this; see
`TauCeti.HasRealization.of_ratFunc`. -/
theorem HasRegularRealization.hasRealization (hK : IsHilbertian K)
    (h : HasRegularRealization K G) : HasRealization K G :=
  h.hasRealization_ratFunc.of_ratFunc hK

/-- The **inverse Galois problem** over `ℚ`: every finite group is the Galois group of a finite
Galois extension of `ℚ`. This is an open problem. -/
def InverseGaloisProblem : Prop :=
  ∀ (G : Type) [Group G] [Finite G], HasRealization ℚ G

/-- The **regular inverse Galois problem** over `ℚ`: every finite group is the Galois group of a
finite Galois extension of `ℚ(T)` in which `ℚ` is algebraically closed. This is an open
problem. -/
def RegularInverseGaloisProblem : Prop :=
  ∀ (G : Type) [Group G] [Finite G], HasRegularRealization ℚ G

/-- The regular inverse Galois problem implies the inverse Galois problem: by Hilbert's
irreducibility theorem, `ℚ` is Hilbertian, so regular realizations over `ℚ(T)` specialize to
realizations over `ℚ`. -/
theorem inverseGaloisProblem_of_regular (h : RegularInverseGaloisProblem) :
    InverseGaloisProblem :=
  fun G _ _ ↦ (h G).hasRealization isHilbertian_rat

end TauCeti
