/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.RingTheory.UniqueFactorizationDomain.PrimePower
public import TauCeti.RingTheory.Polynomial.Monic.Factorization

/-!
# Factorization of Weil polynomials

A monic integral polynomial is Weil precisely when its monic irreducible factors are Weil.
Over the rationals these same factors occur with the same multiplicities. Thus the rational
factor multiset used for isogeny classes can be read entirely in terms of integral polynomials.
-/

public section

namespace TauCeti

open _root_.Polynomial UniqueFactorizationMonoid

variable {q : ℕ} {P : ℤ[X]}

/-- Weilness of a monic polynomial can be checked on its normalized factors. -/
theorem _root_.Polynomial.Monic.isWeilPolynomial_iff_forall_mem_normalizedFactors
    (hP : P.Monic) :
    IsWeilPolynomial q P ↔ ∀ f ∈ normalizedFactors P, IsWeilPolynomial q f := by
  refine ⟨fun h _ hf ↦ h.of_dvd (hP.monic_of_mem_normalizedFactors hf)
    (dvd_of_mem_normalizedFactors hf), fun h ↦ ?_⟩
  simpa only [prod_normalizedFactors_eq hP.ne_zero, hP.normalize_eq_self] using
    isWeilPolynomial_multiset_prod h

/-- Each normalized rational factor of a Weil polynomial comes from an irreducible
integral Weil polynomial. -/
theorem IsWeilPolynomial.exists_of_mem_normalizedFactors_map (hP : IsWeilPolynomial q P)
    {f : ℚ[X]} (hf : f ∈ normalizedFactors (P.map (algebraMap ℤ ℚ))) :
    ∃ g : ℤ[X], IsWeilPolynomial q g ∧ Irreducible g ∧ g.map (algebraMap ℤ ℚ) = f := by
  rw [hP.monic.normalizedFactors_map_fraction_map ℚ, Multiset.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨g, hP.monic.isWeilPolynomial_iff_forall_mem_normalizedFactors.mp hP g hg,
    irreducible_of_normalized_factor _ hg, rfl⟩

/-- Isotypy over the rationals is equivalent to being a positive power of a single
irreducible integral Weil polynomial. Here Mathlib's `IsPrimePow` expresses isotypy
since prime and irreducible coincide in `ℚ[X]`. -/
theorem IsWeilPolynomial.isPrimePow_map_iff (hP : IsWeilPolynomial q P) :
    IsPrimePow (P.map (algebraMap ℤ ℚ)) ↔
      ∃ (g : ℤ[X]) (n : ℕ), IsWeilPolynomial q g ∧ Irreducible g ∧ 0 < n ∧ g ^ n = P := by
  rw [hP.monic.isPrimePow_map_fraction_map_iff ℚ]
  constructor
  · rintro ⟨g, n, hg, hi, hn, rfl⟩
    exact ⟨g, n, hP.of_dvd hg (dvd_pow_self g hn.ne'), hi, hn, rfl⟩
  · rintro ⟨g, n, hg, hi, hn, he⟩
    exact ⟨g, n, hg.monic, hi, hn, he⟩

end TauCeti
