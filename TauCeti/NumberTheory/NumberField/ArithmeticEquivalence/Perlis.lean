/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.ArithmeticEquivalence.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ResidueDegrees
import TauCeti.NumberTheory.Chebotarev.Density.SplittingType
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Perlis' theorem for fixed fields and embeddings

For subgroups of a single finite Galois group over `ℚ`, equality of the Dedekind zeta
functions of their fixed fields is equivalent to almost conjugacy
(`Subgroup.dedekindZeta_eq_iff_almostConjugate`).
For embeddings into a common Galois number field, `AlgHom.dedekindZeta_eq_iff_almostConjugate`
expresses the same criterion using the fixing subgroups of their images.

By `Subgroup.almostConjugate_of_dedekindZetaCoeff_fixedField_eq_on_primes`, equality of
the coefficients at all but finitely many rational primes already implies almost conjugacy.
At an unramified prime the coefficient counts the cosets fixed by Frobenius
(`Subgroup.dedekindZetaCoeff_fixedField_eq_natCard_fixedBy`).
The other implication is Gassmann's theorem in
`TauCeti.NumberTheory.NumberField.ArithmeticEquivalence.Basic`.

## References

* R. Perlis, *On the equation ζ_K(s) = ζ_K′(s)*, J. Number Theory 9 (1977), 342–360,
  Theorem 1.
-/

public section

open Ideal IntermediateField MulAction NumberField
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField Pointwise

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

/-- If the Dedekind zeta coefficients of the two fixed fields agree at every rational prime
outside a finite set, then the subgroups are almost conjugate. -/
theorem almostConjugate_of_dedekindZetaCoeff_fixedField_eq_on_primes
    {s : Set ℕ} (hs : s.Finite) (h : ∀ p : ℕ, p.Prime → p ∉ s →
      dedekindZetaCoeff (fixedField H) p = dedekindZetaCoeff (fixedField K) p) :
    H.AlmostConjugate K := by
  apply almostConjugate_iff_forall_natCard_fixedBy_eq.mpr
  intro σ
  obtain ⟨_, ⟨v, hv, rfl⟩, hvs⟩ :=
    (infinite_image_absNorm_frobeniusPrimeSet_sdiff (ConjClasses.mk σ) hs).nonempty
  rw [← H.dedekindZetaCoeff_fixedField_eq_natCard_fixedBy hv,
    ← K.dedekindZetaCoeff_fixedField_eq_natCard_fixedBy hv]
  exact h _ (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v) hvs

/-- **Perlis' theorem.** Two subgroups of the Galois group of a Galois number field over
`ℚ` are almost conjugate exactly when their fixed fields have the same Dedekind zeta function. -/
theorem dedekindZeta_eq_iff_almostConjugate :
    dedekindZeta (fixedField H) = dedekindZeta (fixedField K) ↔ H.AlmostConjugate K :=
  ⟨fun h ↦ H.almostConjugate_of_dedekindZetaCoeff_fixedField_eq_on_primes K
    Set.finite_empty fun p _ _ ↦ congrFun (dedekindZetaCoeff_eq_of_dedekindZeta_eq h) p,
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

-- A normal subgroup is distinguished from every other subgroup, even of the same index.
example [H.Normal] (hne : H ≠ K) :
    dedekindZeta (fixedField H) ≠ dedekindZeta (fixedField K) ∧ ¬ H.AlmostConjugate K := by
  have hnot : ¬ H.AlmostConjugate K := fun h ↦
    hne (eq_of_forall_mem_natCard_fixedBy_le fun g _ ↦
      (almostConjugate_iff_forall_natCard_fixedBy_eq.mp h g).ge)
  exact ⟨mt (dedekindZeta_eq_iff_almostConjugate H K).mp hnot, hnot⟩

end Subgroup

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Perlis' criterion for arbitrary embeddings of two number fields into a Galois number
field. The zeta functions are those of the source fields. -/
theorem AlgHom.dedekindZeta_eq_iff_almostConjugate {N : Type*} [Field N] [NumberField N]
    [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N) :
    dedekindZeta K = dedekindZeta L ↔
      i.fieldRange.fixingSubgroup.AlmostConjugate j.fieldRange.fixingSubgroup := by
  rw [← Subgroup.dedekindZeta_eq_iff_almostConjugate,
    IsGalois.fixedField_fixingSubgroup, IsGalois.fixedField_fixingSubgroup,
    i.equivFieldRange.toRingEquiv.dedekindZeta_eq, j.equivFieldRange.toRingEquiv.dedekindZeta_eq]
