/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.RingTheory.UniqueFactorizationDomain.PrimePower
public import TauCeti.RingTheory.Polynomial.Monic.GaussLemma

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
theorem isWeilPolynomial_iff_forall_mem_normalizedFactors (hP : P.Monic) :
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
  exact ⟨g, (isWeilPolynomial_iff_forall_mem_normalizedFactors hP.monic).mp hP g hg,
    irreducible_of_normalized_factor _ hg, rfl⟩

/-- Isotypy over the rationals is equivalent to being a positive power of a single
irreducible integral Weil polynomial. Here Mathlib's `IsPrimePow` expresses isotypy
since prime and irreducible coincide in `ℚ[X]`. -/
theorem IsWeilPolynomial.isPrimePow_map_iff (hP : IsWeilPolynomial q P) :
    IsPrimePow (P.map (algebraMap ℤ ℚ)) ↔
      ∃ (g : ℤ[X]) (n : ℕ), IsWeilPolynomial q g ∧ Irreducible g ∧ 0 < n ∧ g ^ n = P := by
  constructor
  · rintro ⟨f, n, hf, hn, he⟩
    have hm := hP.monic.map (algebraMap ℤ ℚ)
    have hfac := normalizedFactors_of_irreducible_pow hf.irreducible n
    rw [he] at hfac
    have hmem : normalize f ∈ normalizedFactors (P.map (algebraMap ℤ ℚ)) := by
      rw [hfac, Multiset.mem_replicate]
      exact ⟨hn.ne', rfl⟩
    obtain ⟨g, hg, hi, heq⟩ := hP.exists_of_mem_normalizedFactors_map hmem
    refine ⟨g, n, hg, hi, hn, ?_⟩
    apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [Polynomial.map_pow, heq]
    simpa only [hfac, Multiset.prod_replicate, hm.normalize_eq_self] using
      prod_normalizedFactors_eq hm.ne_zero
  · rintro ⟨g, n, hg, hi, hn, rfl⟩
    rw [Polynomial.map_pow]
    exact ⟨_, n, irreducible_iff_prime.mp
      (hg.monic.irreducible_iff_irreducible_map_fraction_map.mp hi), hn, rfl⟩

end TauCeti
