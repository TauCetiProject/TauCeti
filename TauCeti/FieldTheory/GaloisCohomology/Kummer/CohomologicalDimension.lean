/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
import TauCeti.FieldTheory.GaloisCohomology.Kummer.CoeffProP
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Divisible multiplicative groups and cohomological dimension zero

Let `K` be a field with absolute Galois group `G_K`, let `Kˢ` be its separable closure, and let `ℓ`
be a prime invertible in `K`. By Kummer theory, `H¹(Gal(Kˢ/F), μ_ℓ) = Fˣ / (Fˣ)^ℓ` for an
intermediate field `F` of `Kˢ / K`, so this group vanishes when every element of `F` is an `ℓ`-th
power. Let `N` be a closed subgroup of `G_K` such that every element of `F` is an `ℓ`-th power for
every `F` containing the fixed field of `N`. This applies to the fixed field `F` of a Sylow
pro-`ℓ` subgroup `S` of `N`. The group `S` acts trivially on `μ_ℓ`, which is therefore `𝔽_ℓ`, so
`H¹(S, 𝔽_ℓ) = 0` and `cd_ℓ N ≤ cd_ℓ S = 0`.

## Main results

* `TauCeti.cohomologicalDimensionAt_eq_zero_of_forall_exists_pow_eq`: `cd_ℓ N = 0`.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. II, §2.2–2.3.
-/

public section

namespace TauCeti

open ContCohomology IntermediateField

universe u

variable {K : Type u} [Field K]

/-- **A closed subgroup of `G_K` over whose fixed field all elements are `ℓ`-th powers has
`ℓ`-cohomological dimension zero.** Let `ℓ` be a prime invertible in `K` and `N` a closed subgroup
of `G_K`. If every element of `F` is an `ℓ`-th power in `F`, for every intermediate field `F` of
`Kˢ / K` containing the fixed field of `N`, then `cd_ℓ N = 0`. -/
theorem cohomologicalDimensionAt_eq_zero_of_forall_exists_pow_eq {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K)) {N : Subgroup (AbsoluteGaloisGroup K)}
    (hN : IsClosed (N : Set (AbsoluteGaloisGroup K)))
    (h : ∀ F : IntermediateField K (SeparableClosure K), fixedField N ≤ F →
      ∀ x : F, ∃ y : F, y ^ ℓ = x) :
    cohomologicalDimensionAt.{u} ℓ N = 0 := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  -- a Sylow pro-`ℓ` subgroup `P` of `N`, and its fixed field `F`
  obtain ⟨P, hP⟩ := exists_isProPSylow ℓ N
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  let f : P →ₜ* AbsoluteGaloisGroup K :=
    (ContinuousMonoidHom.subgroupSubtype N).comp (ContinuousMonoidHom.subgroupSubtype P)
  have hf : Topology.IsClosedEmbedding f :=
    f.continuous.isClosedEmbedding (Subtype.val_injective.comp Subtype.val_injective)
  let F : IntermediateField K (SeparableClosure K) := fixedField f.toMonoidHom.range
  have hF : F.fixingSubgroup = f.toMonoidHom.range :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨f.toMonoidHom.range, hf.isClosed_range⟩
  obtain ⟨e⟩ : Nonempty (P ≃ₜ* F.fixingSubgroup) :=
    hF ▸ ⟨f.equivRangeOfIsEmbedding hf.isEmbedding⟩
  have hfN : f.toMonoidHom.range ≤ N := by
    rintro _ ⟨x, rfl⟩
    exact x.val.property
  have hF' : IsProP ℓ F.fixingSubgroup := hP.isProP.of_equiv e
  have : CompactSpace F.fixingSubgroup := e.toHomeomorph.compactSpace
  -- by Kummer theory `H¹(Gal(Kˢ/F), μ_ℓ)` is the group of `ℓ`-th power classes of `F`
  have hpow : Subsingleton (powerClassQuotient Fˣ ℓ) :=
    subsingleton_of_forall_eq 1 <| (powerClassHom_surjective Fˣ ℓ).forall.2 fun x ↦
      x.powerClassHom_eq_one_iff_exists_pow.2 (h F (fixedField_antitone hfN) x)
  have hsub : Subsingleton (H1 F.fixingSubgroup (KummerCoeff K ℓ)) := by
    rw [← fieldRange_val (S := F)]
    exact (fixingSubgroupKummerEquiv F.val hℓ).symm.toEquiv.subsingleton
  -- `P` acts trivially on `μ_ℓ`, so the vanishing of `H¹(P, μ_ℓ)` is that of `H¹(P, 𝔽_ℓ)`
  have hFp : Subsingleton (cohomFp ℓ F.fixingSubgroup 1) :=
    (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq (KummerCoeff K ℓ)
      (natCard_kummerCoeff hℓ) (smul_kummerCoeff_eq_self_of_isProP hF') 1).1
      (explicitH1AddEquivContinuousCohomology _ _).symm.toEquiv.subsingleton
  refine le_antisymm (hP.cohomologicalDimensionAt_le.trans ?_) zero_le
  rw [cohomologicalDimensionAt_congr e]
  exact (hF'.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 0).2 hFp

end TauCeti
