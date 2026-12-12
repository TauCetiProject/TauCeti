/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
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
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  have : (Q.comap (ringOfIntegersToIntegralClosure E :
      𝓞 E →+* integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))).LiesOver v.asIdeal :=
    Ideal.comap_liesOver Q v.asIdeal _
  let P : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := Q.comap (ringOfIntegersToIntegralClosure E :
        𝓞 E →+* integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))
      isPrime := Ideal.comap_isPrime _ (K := Q)
      ne_bot := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _ }
  have hPv : P.under (𝓞 ℚ) = v :=
    HeightOneSpectrum.ext (Ideal.over_def P.asIdeal v.asIdeal).symm
  have hram : ¬ Algebra.IsUnramifiedAt (𝓞 ℚ) P.asIdeal := by
    rw [← Chebotarev.under_notMem_ramifiedPrimes_iff_isUnramifiedAt, hPv, not_not]
    exact hv
  -- hence `I_Q` does not fix `E`, and an element moving `E` moves `ι`
  rw [← inertiaGroup_le_fixingSubgroup_iff E Q] at hram
  obtain ⟨σ, hσ, hσE⟩ := not_le_iff_exists_mem_notMem.mp hram
  refine ⟨σ, hσ, ?_⟩
  -- `G_ℚ` is defined as `Gal(ℚ^alg/ℚ)`; fixing `E = ℚ(ι)` means fixing its generator `ι`
  let τ : Γ := σ
  have hτ : τ ι ≠ ι := by
    have hτE : τ ∉ E.fixingSubgroup := hσE
    rwa [IntermediateField.fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff,
      AlgEquiv.smul_def] at hτE
  exact (τ.apply_eq_or_eq_neg_of_sq_eq (R := ℚ) (c := -1)
    (by rw [hι, map_neg, map_one])).resolve_left hτ

/-- **The decomposition group above `2` moves `√-1`.** If `Q` is a prime of `O` above the rational
prime `2`, the decomposition group `D_Q` does not fix the square root `ι` of `-1`. -/
theorem not_forall_mem_decompositionGroup_apply_eq (hι : ι ^ 2 = -1) [Q.IsPrime]
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hp : Ideal.absNorm v.asIdeal = 2) :
    ¬ ∀ σ ∈ decompositionGroup ℚ Q, DFunLike.coe (F := Γ) σ ι = ι := by
  intro h
  obtain ⟨σ, hσ, hσι⟩ := exists_mem_inertiaGroup_apply_eq_neg hι hQv hp
  have hι0 : ι ≠ 0 := by
    rintro rfl
    norm_num at hι
  -- `D_Q` contains the inertia group `I_Q`
  have := h σ (Ideal.inertia_le_stabilizer Q hσ)
  exact hι0 (CharZero.neg_eq_self_iff.mp (hσι ▸ this))

end TauCeti.Examples.GaussianInertia
