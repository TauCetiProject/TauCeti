/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Purity.Operations
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.RepresentationTheory.Rep.Subrepresentation

/-!
# Integral Frobenius polynomials on rational subquotients

A subrepresentation or quotient of a representation with integer Frobenius polynomials has
integer Frobenius polynomials provided its own Frobenius polynomials are rational. Rationality
is essential: the two eigenlines of an operator with characteristic polynomial `X² - 2` have
polynomials `X - √2` and `X + √2`.

The divisibility criterion `Representation.HasIntegralCharpolyOutside.of_charpoly_dvd` applies
Mathlib's `IsIntegrallyClosed.eq_map_mul_C_of_dvd` over `ℤ ⊆ ℚ`, after descending the divisibility
from the coefficient field to `ℚ`. Injective and surjective intertwiners then give the
subquotient statements, including invariant submodules and their quotients. The coefficient
field need not be algebraically closed, and no purity assumption is required.
-/

public section

open Polynomial

namespace Representation

variable {E G V W κ : Type*} [Field E] [Algebra ℚ E] [Group G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]
  {ρ : Representation E G V} {σ : Representation E G W}
  {I : κ → Subgroup G} {F : κ → G} {T : Set κ}

/-- An unramified representation whose Frobenius polynomials are rational monic factors of
integer Frobenius polynomials has integer Frobenius polynomials. Rationality of the factors
cannot be replaced by integrality of their roots. -/
theorem HasIntegralCharpolyOutside.of_charpoly_dvd (h : ρ.HasIntegralCharpolyOutside I F T)
    (hσ : σ.IsUnramifiedOutside I T)
    (hrat : ∀ v ∉ T, (σ (F v)).charpoly ∈ lifts (algebraMap ℚ E))
    (hd : ∀ v ∉ T, (σ (F v)).charpoly ∣ (ρ (F v)).charpoly) :
    σ.HasIntegralCharpolyOutside I F T := by
  refine ⟨hσ, fun v hv ↦ ?_⟩
  obtain ⟨P, hPmonic, hP⟩ := h.exists_monic_map_eq hv
  obtain ⟨Q, hQ⟩ := (mem_lifts _).mp (hrat v hv)
  have hQmonic : Q.Monic := monic_of_injective (algebraMap ℚ E).injective
    (hQ.symm ▸ (σ (F v)).charpoly_monic)
  have hdQ : Q ∣ P.map (algebraMap ℤ ℚ) := by
    apply (map_dvd_map' (algebraMap ℚ E)).mp
    simpa only [map_map, ← IsScalarTower.algebraMap_eq, hQ, hP] using hd v hv
  obtain ⟨Q₀, hQ₀⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hPmonic hdQ
  have hQ₀map : Q₀.map (algebraMap ℤ ℚ) = Q := by
    simpa only [hQmonic.leadingCoeff, C_1, mul_one] using hQ₀
  refine (mem_lifts _).mpr ⟨Q₀, ?_⟩
  rw [IsScalarTower.algebraMap_eq ℤ ℚ E, ← map_map, hQ₀map, hQ]

/-- A representation mapping injectively into one with integer Frobenius polynomials inherits
that property if its own Frobenius polynomials are rational. -/
theorem HasIntegralCharpolyOutside.of_injective (h : ρ.HasIntegralCharpolyOutside I F T)
    (i : IntertwiningMap σ ρ) (hi : Function.Injective i)
    (hrat : ∀ v ∉ T, (σ (F v)).charpoly ∈ lifts (algebraMap ℚ E)) :
    σ.HasIntegralCharpolyOutside I F T :=
  h.of_charpoly_dvd (h.isUnramifiedOutside.of_injective i hi) hrat fun v _ ↦
    LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp _ _ i.toLinearMap hi
      (i.isIntertwining' (F v))

/-- A representation onto which one with integer Frobenius polynomials maps surjectively
inherits that property if its own Frobenius polynomials are rational. -/
theorem HasIntegralCharpolyOutside.of_surjective (h : ρ.HasIntegralCharpolyOutside I F T)
    (π : IntertwiningMap ρ σ) (hπ : Function.Surjective π)
    (hrat : ∀ v ∉ T, (σ (F v)).charpoly ∈ lifts (algebraMap ℚ E)) :
    σ.HasIntegralCharpolyOutside I F T :=
  h.of_charpoly_dvd (h.isUnramifiedOutside.of_surjective π hπ) hrat fun v _ ↦
    LinearMap.charpoly_dvd_of_surjective_of_comp_eq_comp _ _ π.toLinearMap hπ
      (π.isIntertwining' (F v))

/-- An invariant submodule inherits integer Frobenius polynomials when the polynomials of its
restricted action are rational. -/
theorem HasIntegralCharpolyOutside.subrepresentation
    (h : ρ.HasIntegralCharpolyOutside I F T) (U : Submodule E V) (hU : ∀ g, U ≤ U.comap (ρ g))
    (hrat : ∀ v ∉ T, ((ρ.subrepresentation U hU) (F v)).charpoly ∈ lifts (algebraMap ℚ E)) :
    (ρ.subrepresentation U hU).HasIntegralCharpolyOutside I F T :=
  h.of_injective (Rep.subtype (Rep.of ρ) U hU).hom
    (by rw [Rep.coe_subtype_hom]; exact U.injective_subtype) hrat

/-- A quotient by an invariant submodule inherits integer Frobenius polynomials when the
polynomials of its quotient action are rational. -/
theorem HasIntegralCharpolyOutside.quotient
    (h : ρ.HasIntegralCharpolyOutside I F T) (U : Submodule E V) (hU : ∀ g, U ≤ U.comap (ρ g))
    (hrat : ∀ v ∉ T, ((ρ.quotient U hU) (F v)).charpoly ∈ lifts (algebraMap ℚ E)) :
    (ρ.quotient U hU).HasIntegralCharpolyOutside I F T :=
  h.of_surjective (Rep.mkQ (Rep.of ρ) U hU).hom
    (by rw [Rep.coe_mkQ_hom]; exact U.mkQ_surjective) hrat

end Representation
