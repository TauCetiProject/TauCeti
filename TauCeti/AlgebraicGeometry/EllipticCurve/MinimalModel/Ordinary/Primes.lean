/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Ordinary.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Continuous
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Frobenius
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Infinitely many primes of good ordinary reduction

An elliptic curve `W` over a number field `K` has good ordinary reduction at infinitely many
finite places of `K`, and these can be taken of prime norm.

By Chebotarev's density theorem there are infinitely many places `v` of prime norm `q` with a
Frobenius element acting trivially on `W[3]`. Such a Frobenius element has trace `2` on `W[3]`, and
its trace is the Frobenius trace `a_v` modulo `3`, so `a_v ≠ 0`. For `q ≥ 5` the reduction is
supersingular only if `a_v = 0`, by the Hasse bound
(`WeierstrassCurve.isSupersingular_iff_frobeniusTrace_eq_zero`). So it is ordinary.

## Main results

* `WeierstrassCurve.hasGoodOrdinaryReduction_absNorm_iff_not_dvd_frobeniusTrace`: the trace
  criterion for ordinary reduction at a place of prime norm.
* `WeierstrassCurve.infinite_setOf_prime_absNorm_hasGoodOrdinaryReduction`: infinitely many places
  of prime norm have good ordinary reduction.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.1.1 and V.4.1.
-/

public section

open IsDedekindDomain IsLocalRing NumberField TauCeti TauCeti.GaloisRep

namespace WeierstrassCurve

section DedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The residue field at a place of prime norm `q` has characteristic `q`. -/
private theorem expChar_residueField {v : HeightOneSpectrum R}
    (hv : (Ideal.absNorm v.asIdeal).Prime) :
    ExpChar (ResidueField (Localization.AtPrime v.asIdeal)) (Ideal.absNorm v.asIdeal) := by
  have := Fact.mk hv
  have := FiniteField.charP_of_natCard_eq_prime_pow (f := 1)
    (v.absNorm_eq_natCard_residueField.symm.trans (pow_one _).symm)
  exact .prime hv

/-- **Good ordinary reduction at a place of prime norm by the trace of Frobenius**: if `v` has prime
norm `q` and `W` has good reduction at `v`, then the reduction is ordinary exactly when `q` does
not divide the Frobenius trace `a_v`. -/
theorem hasGoodOrdinaryReduction_absNorm_iff_not_dvd_frobeniusTrace
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {W : WeierstrassCurve K}
    {v : HeightOneSpectrum R} (hv : (Ideal.absNorm v.asIdeal).Prime)
    [Finite (ResidueField (Localization.AtPrime v.asIdeal))]
    [W.HasGoodReduction (Localization.AtPrime v.asIdeal)] :
    W.HasGoodOrdinaryReduction (Localization.AtPrime v.asIdeal) (Ideal.absNorm v.asIdeal) ↔
      ¬(Ideal.absNorm v.asIdeal : ℤ) ∣
        (W.reduction (Localization.AtPrime v.asIdeal)).frobeniusTrace := by
  have := expChar_residueField hv
  exact hasGoodOrdinaryReduction_iff_not_dvd_frobeniusTrace

end DedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- If a Frobenius element above a place `v ∤ 3` of good reduction acts trivially on `W[3]`, then
the Frobenius trace of the reduction at `v` is not zero: it is `2` modulo `3`. -/
private theorem frobeniusTrace_ne_zero_of_torsionGaloisRepresentation_eq_one
    [DecidableEq (AlgebraicClosure K)] {W : WeierstrassCurve K} [W.IsElliptic]
    {v : HeightOneSpectrum (𝓞 K)} [W.HasGoodReduction (Localization.AtPrime v.asIdeal)]
    (h3 : ((3 : ℕ) : 𝓞 K) ∉ v.asIdeal) {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K}
    (hσ : σ ∈ frobeniusSet {v})
    (hσ1 : W.torsionGaloisRepresentation (AlgebraicClosure K) 3 σ = 1) :
    (W.reduction (Localization.AtPrime v.asIdeal)).frobeniusTrace ≠ 0 := by
  intro h0
  have h := trace_torsionGaloisRepresentation_of_mem_frobeniusSet (W := W) hσ h3
  have : NeZero ((3 : ℕ) : AlgebraicClosure K) := ⟨by simp⟩
  rw [hσ1, h0, LinearMap.trace_one, finrank_torsionBy _ (by decide) (NeZero.ne _)] at h
  exact absurd h (by decide)

/-- **Infinitely many primes of good ordinary reduction.** An elliptic curve over a number field
`K` has good ordinary reduction at infinitely many finite places of `K` of prime norm. -/
theorem infinite_setOf_prime_absNorm_hasGoodOrdinaryReduction (W : WeierstrassCurve K)
    [W.IsElliptic] :
    {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal).Prime ∧
      W.HasGoodOrdinaryReduction (Localization.AtPrime v.asIdeal)
        (Ideal.absNorm v.asIdeal)}.Infinite := by
  classical
  intro hfin
  -- the primes of prime norm outside a finite set have density one
  have hPl {B : Set (HeightOneSpectrum (𝓞 K))} (hB : B.Finite) :
      NumberField.Set.HasDirichletDensity ((higherDegreePrimes K)ᶜ ∩ Bᶜ) 1 :=
    hasDirichletDensity_compl_higherDegreePrimes.inter_of_hasDirichletDensity_one
      (NumberField.Set.hasDirichletDensity_one_of_finite_compl (by rwa [compl_compl]))
  have hgood := Filter.eventually_cofinite.mp
    (eventually_hasGoodReduction_localizationAtPrime (𝓞 K) W)
  have h6 := finite_setOf_mem_asIdeal (R := 𝓞 K) (x := 6) (by norm_num)
  -- so one of them does not contain `6`, has good reduction that is not ordinary, and has a
  -- Frobenius element acting trivially on `W[3]`
  obtain ⟨σ, hσ1, hσ⟩ := (dense_frobeniusSet
    (hPl ((hfin.union h6).union hgood))).inter_open_nonempty _
    (W.isOpen_ker_torsionGaloisRepresentation (K := AlgebraicClosure K) three_ne_zero)
    ⟨1, one_mem _⟩
  obtain ⟨v, ⟨hdeg, hv⟩, hσ⟩ := mem_frobeniusSet.mp hσ
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hv
  obtain ⟨⟨hord, hv6⟩, _⟩ := hv
  have hq : (Ideal.absNorm v.asIdeal).Prime := by
    rwa [Set.mem_compl_iff, mem_higherDegreePrimes_iff_not_prime_absNorm, not_not] at hdeg
  have hqv := Ideal.absNorm_mem v.asIdeal
  have hdvd {d : ℕ} (hd : d ∣ 6) : (d : 𝓞 K) ∉ v.asIdeal := fun h ↦ hv6 <|
    Ideal.mem_of_dvd _ (by exact_mod_cast Nat.cast_dvd_cast (α := 𝓞 K) hd) h
  have hq5 : 5 ≤ Ideal.absNorm v.asIdeal := hq.five_le_of_ne_two_of_ne_three
    (fun h ↦ hdvd (by decide) (h ▸ hqv)) fun h ↦ hdvd (by decide) (h ▸ hqv)
  have := expChar_residueField hq
  have := (hasGoodReduction_iff_isElliptic_reduction (R := Localization.AtPrime v.asIdeal)
    (W := W)).mp ‹_›
  have h0 := frobeniusTrace_ne_zero_of_torsionGaloisRepresentation_eq_one (W := W)
    (hdvd (by decide)) (mem_frobeniusSet.mpr ⟨v, rfl, hσ⟩) hσ1
  refine hord hq (hasGoodOrdinaryReduction_iff_isOrdinary_reduction.mpr ?_)
  rwa [← not_isSupersingular, isSupersingular_iff_frobeniusTrace_eq_zero _ _
    v.absNorm_eq_natCard_residueField.symm hq5]

end WeierstrassCurve
