/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Strongly generic primes of residue degree one

Let a residual representation of a number field be given on a finite Galois quotient.
At a prime away from the coefficient characteristic, strong genericity asks that the
representation kill inertia and that Frobenius have distinct eigenvalues, with no ratio
of two distinct eigenvalues equal to the residue cardinality.

In positive coefficient characteristic, one strongly generic prime gives infinitely many of
absolute residue degree one. To select these primes, use a Frobenius class in the compositum with
the cyclotomic extension of level the coefficient characteristic. This fixes both the Frobenius
action on the representation up to conjugacy and the residue cardinality in the coefficient field.
The initial prime may be ramified in the chosen finite Galois extension, since its inertia can act
trivially on the representation.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary
  Shimura varieties*, Ann. of Math. 186 (2017), Definition 1.9 and Remark 6.3.3.
-/

public section

open Ideal IsDedekindDomain NumberField
open scoped Pointwise

namespace MonoidHom

variable {F L k n : Type*} [Field F] [NumberField F] [Field L] [Algebra F L]
  [Field k] [Fintype n] [DecidableEq n]

/-- At a prime `v` away from the coefficient characteristic, a finite Galois representation is
strongly generic if every inertia group above `v` acts trivially and the chosen arithmetic
Frobenius at each prime above `v` satisfies the strong eigenvalue condition at the residue
cardinality of `v`. By `isStronglyGenericPrime_iff`, the condition holds for every choice of
lift.
The predicate forces positive coefficient characteristic (see
`IsStronglyGenericPrime.ringChar_ne_zero`). -/
def IsStronglyGenericPrime [NumberField L] [IsGalois F L]
    (r : Gal(L/F) →* GL n k) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  (ringChar k : 𝓞 F) ∉ v.asIdeal ∧
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      letI : Finite (𝓞 L ⧸ Q) :=
        Ring.HasFiniteQuotients.finiteQuotient (ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
      r.IsStronglyGenericAt (Q.inertia Gal(L/F)) (arithFrobAt (𝓞 F) Gal(L/F) Q) (absNorm v.asIdeal)

variable [NumberField L] [IsGalois F L]
  {r : Gal(L/F) →* GL n k} {v : HeightOneSpectrum (𝓞 F)}

/-- Strong genericity at a number field prime holds for every arithmetic Frobenius lift. -/
theorem isStronglyGenericPrime_iff :
    r.IsStronglyGenericPrime v ↔ (ringChar k : 𝓞 F) ∉ v.asIdeal ∧
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] (σ : Gal(L/F)),
        IsArithFrobAt (𝓞 F) σ Q →
          r.IsStronglyGenericAt (Q.inertia Gal(L/F)) σ (absNorm v.asIdeal) := by
  unfold IsStronglyGenericPrime
  refine and_congr_right fun _ ↦ forall_congr' fun Q ↦ ?_
  refine forall_congr' fun hQ ↦ forall_congr' fun hQv ↦ ?_
  let : Finite (𝓞 L ⧸ Q) :=
    Ring.HasFiniteQuotients.finiteQuotient (ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  have hFrob := IsArithFrobAt.arithFrobAt (𝓞 F) Gal(L/F) Q
  exact ⟨fun h σ hσ ↦ (isStronglyGenericAt_iff_of_mul_inv_mem
    (hFrob.mul_inv_mem_inertia hσ)).mp h, fun h ↦ h _ hFrob⟩

/-- A strongly generic prime does not contain the coefficient characteristic. -/
theorem IsStronglyGenericPrime.ringChar_not_mem (hv : r.IsStronglyGenericPrime v) :
    (ringChar k : 𝓞 F) ∉ v.asIdeal :=
  (isStronglyGenericPrime_iff.mp hv).1

/-- A strongly generic prime forces positive coefficient characteristic. -/
theorem IsStronglyGenericPrime.ringChar_ne_zero (hv : r.IsStronglyGenericPrime v) :
    ringChar k ≠ 0 :=
  fun h ↦ hv.ringChar_not_mem (by simp [h])

/-- Extending the coefficient field preserves and reflects strong genericity at a prime. -/
@[simp]
theorem isStronglyGenericPrime_map_iff {K : Type*} [Field K] [Algebra k K] :
    ((Matrix.GeneralLinearGroup.map (algebraMap k K)).comp r).IsStronglyGenericPrime v ↔
      r.IsStronglyGenericPrime v := by
  have hcast : (absNorm v.asIdeal : K) = algebraMap k K (absNorm v.asIdeal : k) :=
    (map_natCast (algebraMap k K) _).symm
  simp only [isStronglyGenericPrime_iff, ← Algebra.ringChar_eq k K, hcast,
    isStronglyGenericAt_map_iff]

/-- Strong genericity at a prime can be checked at one prime above it and one arithmetic Frobenius
there. -/
theorem isStronglyGenericPrime_iff_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] {σ : Gal(L/F)} (hσ : IsArithFrobAt (𝓞 F) σ Q) :
    r.IsStronglyGenericPrime v ↔ (ringChar k : 𝓞 F) ∉ v.asIdeal ∧
      r.IsStronglyGenericAt (Q.inertia Gal(L/F)) σ (absNorm v.asIdeal) := by
  rw [isStronglyGenericPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h Q σ hσ, fun h P _ _ τ hτ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q P Gal(L/F)
  have hgen : r.IsStronglyGenericAt (P.inertia Gal(L/F)) (γ * σ * γ⁻¹)
      (absNorm v.asIdeal) := by
    rw [← hγ, Ideal.inertia_smul]
    exact (isStronglyGenericAt_conj_source γ).mpr h
  have hconj := hγ ▸ hσ.conj γ
  exact (isStronglyGenericAt_iff_of_mul_inv_mem (hconj.mul_inv_mem_inertia hτ)).mp hgen

/-- A strongly generic prime of any residue degree forces infinitely many strongly generic
primes of absolute residue degree one. The initial prime forces positive coefficient
characteristic. -/
theorem IsStronglyGenericPrime.infinite_setOf_isStronglyGenericPrime_degree_one
    (hv : r.IsStronglyGenericPrime v) :
    {w | r.IsStronglyGenericPrime w ∧ (absNorm w.asIdeal).Prime}.Infinite := by
  have hk := hv.ringChar_ne_zero
  let ℓ := ringChar k
  have : NeZero ℓ := ⟨hk⟩
  let N := CyclotomicField ℓ L
  have : NumberField N := IsCyclotomicExtension.numberField {ℓ} L N
  have : IsGalois F N := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension
    F L N {ℓ}
  have hζ := IsCyclotomicExtension.zeta_spec ℓ L N
  obtain ⟨⟨P, hP, hPv⟩⟩ : Nonempty (v.asIdeal.primesOver (𝓞 N)) := inferInstance
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt F P (ne_bot_of_liesOver_of_ne_bot v.ne_bot P)
  have hgen := (isStronglyGenericPrime_iff.mp hv).2 (P.under (𝓞 L)) _ hσ.restrictNormal
  have hfinite : {w : HeightOneSpectrum (𝓞 F) | (ℓ : 𝓞 F) ∈ w.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := span {(ℓ : 𝓞 F)}) ?_).subset ?_
    · simpa only [ne_eq, Ideal.zero_eq_bot, span_singleton_eq_bot, Nat.cast_eq_zero] using hk
    · exact fun w hw ↦ Ideal.dvd_span_singleton.mpr hw
  refine ((Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one F N
    (ConjClasses.mk σ)).sdiff hfinite).mono ?_
  rintro w ⟨⟨hw, hdeg⟩, hℓw⟩
  have hcast : (absNorm w.asIdeal : k) = absNorm v.asIdeal := by
    have h :=
      Chebotarev.natCast_absNorm_eq_of_mem_frobeniusPrimeSet hζ hv.ringChar_not_mem P hσ hw hℓw
    rw [ZMod.natCast_eq_natCast_iff] at h
    exact (CharP.natCast_eq_natCast k ℓ).mpr h
  obtain ⟨⟨Q, hQ, hQw⟩, hσQ⟩ := Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw
  have : Algebra.IsUnramifiedAt (𝓞 F) Q :=
    Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hw Q
  have : Algebra.IsUnramifiedAt (𝓞 F) (Q.under (𝓞 L)) :=
    Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) (Q.under (𝓞 L)) Q
  have hI := (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F) (Q.under (𝓞 L))).mp inferInstance
  refine ⟨(isStronglyGenericPrime_iff_of_isArithFrobAt _ hσQ.restrictNormal).2 ⟨hℓw, ?_⟩, ?_⟩
  · rw [hcast]
    exact isStronglyGenericAt_iff.mpr ⟨hI ▸ bot_le, (isStronglyGenericAt_iff.mp hgen).2⟩
  · rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, hdeg, pow_one]
    exact TauCeti.prime_rationalPrimeBelow w

end MonoidHom

end
