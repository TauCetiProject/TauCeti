/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Chebotarev.CyclotomicRamification
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Image
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Inertia of `G_ℚ` above `2` moves `√-1`

Let `ι ∈ ℚ^alg` be a square root of `-1` and `Q` a prime ideal of the integral closure `O` of
`𝓞 ℚ` in `ℚ^alg` above the rational prime `2`. Then the inertia group `I_Q` contains an element
sending `ι` to `-ι`, so neither `I_Q` nor the decomposition group `D_Q` acts trivially on `ι`.

The field `E = ℚ(ι)` is the cyclotomic field of level `4`, in which `2` ramifies
(`NumberField.Chebotarev.mem_ramifiedPrimes_of_natCast_mem`). As `E / ℚ` is Galois, the prime
`Q ∩ 𝓞 E` is ramified, so `I_Q` does not fix `E` pointwise
(`TauCeti.GaloisRep.inertiaGroup_le_fixingSubgroup_iff`), and an element of `I_Q` moving `E`
moves its generator `ι`.

This is the ramified case of the first Check of `ArithmeticGaloisRepresentations` §2.1: in `ℚ(i)`,
the inertia group of a prime above `p` acts nontrivially on `i` iff `p = 2`.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.Examples.GaussianInertia

open TauCeti.GaloisRep

/-- `G_ℚ` as the automorphism group of `ℚ^alg`, to apply its elements to `ι`. -/
local notation "Γ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

variable {ι : AlgebraicClosure ℚ} {v : HeightOneSpectrum (𝓞 ℚ)}
  {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))}

/-- **Inertia above `2` moves `√-1`.** If `Q` is a prime of `O` above the rational prime `2`, some
element of the inertia group `I_Q` sends the square root `ι` of `-1` to `-ι`. -/
theorem exists_mem_inertiaGroup_apply_eq_neg (hι : ι ^ 2 = -1) [Q.IsPrime]
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hp : Ideal.absNorm v.asIdeal = 2) :
    ∃ σ ∈ inertiaGroup ℚ Q, DFunLike.coe (F := Γ) σ ι = -ι := by
  have hζ := TauCeti.isPrimitiveRoot_four_of_sq_eq_neg_one hι
  set E : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ι}
  have : IsCyclotomicExtension {4} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField E := IsCyclotomicExtension.numberField {4} ℚ E
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {4} ℚ E
  -- `2` ramifies in `E = ℚ(ζ₄)`
  have hv : v ∈ Chebotarev.ramifiedPrimes ℚ E := by
    refine Chebotarev.mem_ramifiedPrimes_of_natCast_mem E 4 (fun _ ↦ dvd_rfl) ?_
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hp]
    norm_num
  -- so the prime `P = Q ∩ 𝓞 E` above it is ramified, as `E / ℚ` is Galois
  let P : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := Q.comap (ringOfIntegersToIntegralClosure E)
      isPrime := Ideal.comap_isPrime _ Q
      ne_bot := by
        have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
        have : (Q.comap (ringOfIntegersToIntegralClosure E)).LiesOver v.asIdeal :=
          Ideal.comap_liesOver Q v.asIdeal _
        exact Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _ }
  have hPv : P.under (𝓞 ℚ) = v := by
    ext1
    have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
    have : P.asIdeal.LiesOver v.asIdeal :=
      Ideal.comap_liesOver Q v.asIdeal (ringOfIntegersToIntegralClosure E)
    exact (Ideal.over_def P.asIdeal v.asIdeal).symm
  have hram : ¬ Algebra.IsUnramifiedAt (𝓞 ℚ) P.asIdeal := by
    rw [← Chebotarev.under_notMem_ramifiedPrimes_iff_isUnramifiedAt, hPv, not_not]
    exact hv
  -- hence `I_Q` does not fix `E`, and an element moving `E` moves `ι`
  rw [← inertiaGroup_le_fixingSubgroup_iff E Q] at hram
  obtain ⟨σ, hσ, hσE⟩ := not_le_iff_exists_mem_notMem.mp hram
  refine ⟨σ, hσ, ?_⟩
  -- `G_ℚ` is defined as `Gal(ℚ^alg/ℚ)`
  let τ : Γ := σ
  have h2 : (τ ι) ^ 2 = ι ^ 2 := by
    rw [← map_pow, hι, map_neg, map_one]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp h2).resolve_left fun hfix ↦ hσE ?_
  change τ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  -- `τ` fixes `ι`, hence the field `ℚ(ι)` that it generates
  have hle : E ≤ IntermediateField.fixedField (Subgroup.zpowers τ) := by
    rw [IntermediateField.adjoin_simple_le_iff]
    rintro ⟨ρ, hρ⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hρ
    have hs : τ ∈ MulAction.stabilizer Γ ι := hfix
    exact (MulAction.stabilizer Γ ι).zpow_mem hs n
  exact hle hx ⟨τ, Subgroup.mem_zpowers _⟩

/-- **The decomposition group above `2` moves `√-1`.** If `Q` is a prime of `O` above the rational
prime `2`, the decomposition group `D_Q` does not fix the square root `ι` of `-1`, since it
contains the inertia group. -/
theorem not_forall_mem_decompositionGroup_apply_eq (hι : ι ^ 2 = -1) [Q.IsPrime]
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hp : Ideal.absNorm v.asIdeal = 2) :
    ¬ ∀ σ ∈ decompositionGroup ℚ Q, DFunLike.coe (F := Γ) σ ι = ι := by
  intro h
  obtain ⟨σ, hσ, hσι⟩ := exists_mem_inertiaGroup_apply_eq_neg hι hQv hp
  have hι0 : ι ≠ 0 := by
    rintro rfl
    norm_num at hι
  have := h σ (Ideal.inertia_le_stabilizer Q hσ)
  rw [hσι, neg_eq_iff_add_eq_zero, ← two_mul] at this
  exact hι0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)

end TauCeti.Examples.GaussianInertia
