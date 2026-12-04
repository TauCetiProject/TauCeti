/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.FiniteIsocrystal.Splitting
public import TauCeti.RingTheory.WittVector.DifferenceEquation

/-!
# Splitting extensions of isocrystals over the Witt vector fraction field

Let `k` be an algebraically closed field of characteristic `p` and `K(p, k) = W(k)[1/p]` the
fraction field of its Witt vectors. Every epimorphism of finite isocrystals over `K(p, k)` has
a Frobenius-equivariant section when the coefficient automorphism `σ` is a positive power `φ^f`
of the Witt vector Frobenius. For `f = 1` these are the isocrystals over `ℚ_p`; for `f > 1`
they are the isocrystals over the unramified extension of `ℚ_p` of degree `f`, whose
coefficient automorphism is the arithmetic `p^f`-Frobenius.

So every short exact sequence of such isocrystals splits. Together with the existence of a
simple standard sub-block in every nonzero isocrystal, this gives the semisimplicity part of the
Dieudonné–Manin classification over `K(p, k)`. The coefficient input is the surjectivity of
every nonzero scalar difference polynomial in `φ^f` on `K(p, k)`
(`TauCeti.WittVector.FractionRing.surjective_sum_mul_iterate_frobenius`).
-/

public section

open CategoryTheory
open scoped Isocrystal

namespace TauCeti.FiniteIsocrystal

variable {p : ℕ} [Fact p.Prime] {k E : Type*} [Field k] [CharP k p] [IsAlgClosed k] [CommRing E]
  [Algebra E K(p, k)] {f : ℕ} {σ : K(p, k) ≃ₐ[E] K(p, k)} {D D' : FiniteIsocrystal σ}

/-- Every epimorphism of finite isocrystals over the fraction field of the Witt vectors of an
algebraically closed field splits when the coefficient automorphism is a positive power of the
Witt vector Frobenius. -/
theorem isSplitEpi_of_epi_of_eq_frobenius_pow
    (hσ : σ.toRingEquiv = WittVector.FractionRing.frobenius p k ^ f) (hf : 0 < f)
    (g : D ⟶ D') [Epi g] : IsSplitEpi g := by
  apply isSplitEpi_of_surjective_sum_mul_iterate _ g
  intro s a ha
  simpa only [hσ, RingAut.coe_pow, ← Function.iterate_mul] using
    WittVector.FractionRing.surjective_sum_mul_iterate_frobenius hf s a ha

/-- A short exact sequence of finite isocrystals over the fraction field of the Witt vectors of
an algebraically closed field splits when the coefficient automorphism is a positive power of the
Witt vector Frobenius. -/
noncomputable def splittingOfShortExactOfEqFrobeniusPow
    (hσ : σ.toRingEquiv = WittVector.FractionRing.frobenius p k ^ f) (hf : 0 < f)
    (S : ShortComplex (FiniteIsocrystal σ)) (hS : S.ShortExact) : S.Splitting := by
  letI := hS.epi_g
  letI := isSplitEpi_of_epi_of_eq_frobenius_pow hσ hf S.g
  exact ShortComplex.Splitting.ofExactOfSection S hS.exact (section_ S.g)
    (IsSplitEpi.id _) hS.mono_f

end TauCeti.FiniteIsocrystal
