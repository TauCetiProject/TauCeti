/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.ArithmeticEquivalence.Basic
import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.Chebotarev.Density.SplittingType
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Perlis' theorem for fixed fields

For subgroups of a single finite Galois group over `ℚ`, equality of the Dedekind zeta
functions of their fixed fields is equivalent to almost conjugacy
(`Subgroup.dedekindZeta_eq_iff_almostConjugate`).

In fact, for the converse it suffices to compare the coefficients at unramified rational
primes. An ideal of prime norm is a prime of residue degree one. Thus the coefficient
counts the one-cycles of Frobenius on the cosets, and Chebotarev supplies a prime for
each conjugacy class. The other implication is Gassmann's theorem in
`TauCeti.NumberTheory.NumberField.ArithmeticEquivalence.Basic`.

## References

* R. Perlis, *On the equation ζ_K(s) = ζ_K′(s)*, J. Number Theory 9 (1977), 342–360,
  Theorem 1.
-/

public section

open Ideal IntermediateField MulAction NumberField
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField Pointwise

namespace TauCeti

/-- Equal Dedekind zeta functions give equal counts of integral ideals of every norm.
The zero coefficient is treated separately since the L-series omits it. -/
theorem dedekindZetaCoeff_eq_of_dedekindZeta_eq {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] (h : dedekindZeta F = dedekindZeta E) :
    dedekindZetaCoeff F = dedekindZetaCoeff E := by
  have hs : LSeries (fun n ↦ (dedekindZetaCoeff F n : ℂ)) =
      LSeries (fun n ↦ (dedekindZetaCoeff E n : ℂ)) := by
    funext s
    rw [← dedekindZeta_eq_LSeries_dedekindZetaCoeff,
      ← dedekindZeta_eq_LSeries_dedekindZetaCoeff, h]
  funext n
  obtain rfl | hn := eq_or_ne n 0
  · simp
  exact Nat.cast_injective
    ((LSeries_eq_iff_of_abscissaOfAbsConv_lt_top (by simp [← EReal.coe_one])
      (by simp [← EReal.coe_one])).mp hs n hn)

open scoped Classical in
/-- The coefficient of the Dedekind zeta function at a rational prime counts the primes of
residue degree one above it, including when the rational prime ramifies. -/
theorem dedekindZetaCoeff_eq_count_one_map_inertiaDeg (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    dedekindZetaCoeff F (absNorm v.asIdeal) =
      ((Finset.univ : Finset (v.asIdeal.primesOver (𝓞 F))).val.map
        (fun P ↦ P.val.inertiaDeg (𝓞 ℚ))).count 1 := by
  have hp := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have hmem {I : Ideal (𝓞 F)} (hI : absNorm I = absNorm v.asIdeal) :
      I ∈ v.asIdeal.primesOver (𝓞 F) := by
    have hprime : (absNorm I).Prime := hI.symm ▸ hp
    have : I.LiesOver (Ideal.span {(absNorm v.asIdeal : ℤ)}) := by
      rw [← hI]
      exact Ideal.liesOver_span_absNorm_of_prime hprime
    exact ⟨Ideal.isPrime_of_irreducible_absNorm hprime,
      Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v I⟩
  rw [dedekindZetaCoeff_eq_ncard, ← Nat.card_coe_set_eq, Multiset.count_map,
    ← Finset.filter_val, ← Finset.card_def,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtype hmem).symm.trans
    (Equiv.subtypeEquivRight fun P ↦ ?_))
  have := P.property.1
  have := P.property.2
  rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal P.val, Nat.pow_eq_self_iff hp.one_lt, eq_comm]

end TauCeti

namespace Subgroup

open NumberField.Chebotarev TauCeti

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
  (H K : Subgroup (L ≃ₐ[ℚ] L))

/-- At a prime with Frobenius class represented by `σ`, the Dedekind zeta coefficient of
the fixed field of `H` counts the left cosets of `H` fixed by `σ`. -/
theorem dedekindZetaCoeff_fixedField_eq_natCard_fixedBy
    {v : HeightOneSpectrum (𝓞 ℚ)} {σ : L ≃ₐ[ℚ] L}
    (hv : v ∈ frobeniusPrimeSet ℚ L (ConjClasses.mk σ)) :
    dedekindZetaCoeff (fixedField H) (absNorm v.asIdeal) =
      Nat.card (fixedBy ((L ≃ₐ[ℚ] L) ⧸ H) σ) := by
  classical
  rw [dedekindZetaCoeff_eq_count_one_map_inertiaDeg,
    map_inertiaDeg_eq_fullCycleType_of_mem_frobeniusPrimeSet ℚ L (fixedField H) hv,
    IntermediateField.fixingSubgroup_fixedField,
    Equiv.Perm.count_one_fullCycleType_eq_card_filter, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp [MulAction.mem_fixedBy]

/-- Equality of the prime coefficients of the two fixed fields suffices for almost
conjugacy. It is enough to compare one prime in each Frobenius class. -/
theorem almostConjugate_of_dedekindZetaCoeff_fixedField_eq_on_primes
    (h : ∀ p : ℕ, p.Prime →
      dedekindZetaCoeff (fixedField H) p = dedekindZetaCoeff (fixedField K) p) :
    H.AlmostConjugate K := by
  apply almostConjugate_iff_forall_natCard_fixedBy_eq.mpr
  intro σ
  obtain ⟨v, hv⟩ := (infinite_frobeniusPrimeSet ℚ L (ConjClasses.mk σ)).nonempty
  rw [← H.dedekindZetaCoeff_fixedField_eq_natCard_fixedBy hv,
    ← K.dedekindZetaCoeff_fixedField_eq_natCard_fixedBy hv]
  exact h _ (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v)

/-- **Perlis' theorem.** Two subgroups of the Galois group of a Galois number field over
`ℚ` are almost conjugate exactly when their fixed fields have the same Dedekind zeta function. -/
theorem dedekindZeta_eq_iff_almostConjugate :
    dedekindZeta (fixedField H) = dedekindZeta (fixedField K) ↔ H.AlmostConjugate K :=
  ⟨fun h ↦ H.almostConjugate_of_dedekindZetaCoeff_fixedField_eq_on_primes K fun p _ ↦
    congrFun (dedekindZetaCoeff_eq_of_dedekindZeta_eq h) p,
   fun h ↦ funext (H.dedekindZeta_fixedField_eq_of_almostConjugate K h)⟩

-- Equal subgroups give identical fixed fields and satisfy both sides.
example : fixedField H = fixedField H ∧
    dedekindZeta (fixedField H) = dedekindZeta (fixedField H) ∧ H.AlmostConjugate H :=
  ⟨rfl, rfl, (dedekindZeta_eq_iff_almostConjugate H H).mp rfl⟩

-- Conjugating the subgroup transports its fixed field by the same automorphism.
example (σ : L ≃ₐ[ℚ] L) :
    Nonempty (fixedField H ≃ₐ[ℚ] fixedField (MulAut.conj σ • H)) ∧
      dedekindZeta (fixedField H) = dedekindZeta (fixedField (MulAut.conj σ • H)) ∧
        H.AlmostConjugate (MulAut.conj σ • H) := by
  have h := almostConjugate_conj_smul σ H
  refine ⟨?_, (dedekindZeta_eq_iff_almostConjugate _ _).mpr h, h⟩
  rw [← map_conj_eq_conj_smul, fixedField_map_conj]
  exact ⟨(fixedField H).equivMap σ.toAlgHom⟩

-- Distinct normal subgroups have different zeta functions even when their indices agree.
-- In a quotient group, a translation has a fixed point precisely when it is the identity.
example [H.Normal] [K.Normal] (hne : H ≠ K) :
    dedekindZeta (fixedField H) ≠ dedekindZeta (fixedField K) ∧ ¬ H.AlmostConjugate K := by
  have hmem (N : Subgroup (L ≃ₐ[ℚ] L)) [N.Normal] (σ : L ≃ₐ[ℚ] L) :
      σ ∈ N ↔ 0 < Nat.card (fixedBy ((L ≃ₐ[ℚ] L) ⧸ N) σ) := by
    rw [← QuotientGroup.eq_one_iff, Nat.card_pos_iff, and_iff_left (by infer_instance : Finite _)]
    change _ ↔ Nonempty {x : (L ≃ₐ[ℚ] L) ⧸ N // (σ : (L ≃ₐ[ℚ] L) ⧸ N) * x = x}
    simp [nonempty_subtype]
  have hnot : ¬ H.AlmostConjugate K := by
    intro h
    apply hne
    ext σ
    rw [hmem H, hmem K, almostConjugate_iff_forall_natCard_fixedBy_eq.mp h σ]
  exact ⟨mt (dedekindZeta_eq_iff_almostConjugate H K).mp hnot, hnot⟩

end Subgroup
