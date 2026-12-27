/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.FieldTheory.GaloisCohomology.Kummer.CoeffProP
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Divisible multiplicative groups and cohomological dimension zero

Let `K` be a field with absolute Galois group `G_K`, let `Kˢ` be its separable closure, and let `ℓ`
be a prime invertible in `K`. By Hilbert 90, `H¹(Gal(Kˢ/F), μ_ℓ) = Fˣ / (Fˣ)^ℓ` for an
intermediate field `F` of `Kˢ / K`, so this group vanishes when every element of `F` is an `ℓ`-th
power. Let `N` be a closed subgroup of `G_K` such that every element of `F` is an `ℓ`-th power for
every `F` containing the fixed field of `N`. This applies to the fixed field `F` of a Sylow
pro-`ℓ` subgroup `S` of `N`. The group `S` acts trivially on `μ_ℓ`, which is therefore `𝔽_ℓ`, so
`H¹(S, 𝔽_ℓ) = 0` and `cd_ℓ N ≤ cd_ℓ S = 0`.

## Main results

* `TauCeti.subsingleton_H1_kummerCoeff_fixingSubgroup`: the vanishing of `H¹(Gal(Kˢ/F), μₙ)`.
* `TauCeti.cohomologicalDimensionAt_eq_zero_of_forall_exists_pow_eq`: `cd_ℓ N = 0`.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. II, §2.2–2.3.
-/

public section

namespace TauCeti

open ContCohomology IntermediateField

universe u

variable {K : Type u} [Field K]

/-- If every element of an intermediate field `F` of `Kˢ / K` is an `n`-th power in `F`, then
`H¹(Gal(Kˢ/F), μₙ)` vanishes. The integer `n` need not be invertible in `K`. -/
theorem subsingleton_H1_kummerCoeff_fixingSubgroup {n : ℕ}
    {F : IntermediateField K (SeparableClosure K)} (h : ∀ x : F, ∃ y : F, y ^ n = x) :
    Subsingleton (H1 F.fixingSubgroup (KummerCoeff K n)) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simpa using h 0
  have := subsingleton_H1_unitsCoeff_fixingSubgroup K F.val
  rw [fieldRange_val] at this
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H c => ?_
  have hc (g : F.fixingSubgroup) (m : KummerCoeff K n) :
      kummerCoeffIncl K n (g • m) = g • kummerCoeffIncl K n m := kummerCoeffIncl_equivariant K n g m
  -- by Hilbert 90 the cocycle is `g ↦ g b / b` for some `b ∈ (Kˢ)ˣ`
  have hz : (fun g ↦ kummerCoeffIncl K n (c.val g)) ∈ Z1 F.fixingSubgroup (UnitsCoeff K) := by
    refine mem_Z1_iff.2 ⟨continuous_of_discreteTopology.comp (mem_Z1_iff.1 c.property).1,
      fun g g' ↦ ?_⟩
    exact (congrArg _ ((mem_Z1_iff.1 c.property).2 g g')).trans (by rw [map_add, hc])
  obtain ⟨b, hb⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1
    (Subsingleton.elim ((⟨_, hz⟩ : Z1 _ _) : H1 F.fixingSubgroup (UnitsCoeff K)) 0))
  -- `b ^ n` lies in `F`, so it is `y ^ n` for some `y ∈ Fˣ`
  have hbF : ((b.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ^ n ∈ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    intro g
    have hg : unitsCoeffPow K n (g • b) = unitsCoeffPow K n b := by
      rw [← sub_eq_zero, ← map_sub, hb g]
      exact (kummerSequence_exact K n _).2 ⟨_, rfl⟩
    have hg' := congrArg (fun u : UnitsCoeff K ↦ (u.toMul : SeparableClosure K)) hg
    simp only [toMul_unitsCoeffPow, Units.val_pow_eq_pow_val] at hg'
    -- `g • b` in `(Kˢ)ˣ` is by definition the value of `g` at `b`
    exact (map_pow g.val _ n).trans hg'
  obtain ⟨y, hy⟩ := h ⟨_, hbF⟩
  have hy' : (y : SeparableClosure K) ^ n = (b.toMul : SeparableClosure K) ^ n :=
    congrArg Subtype.val hy
  have hy0 : (y : SeparableClosure K) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn] at hy'
    exact pow_ne_zero n b.toMul.ne_zero hy'.symm
  let a : UnitsCoeff K := .ofMul (Units.mk0 (y : SeparableClosure K) hy0)
  have ha (g : F.fixingSubgroup) : g • a = a :=
    Additive.toMul.injective (Units.ext (g.property y))
  -- so `b / y` is an `n`-th root of unity with the same coboundary
  obtain ⟨m, hm⟩ := (kummerSequence_exact K n (b - a)).1 <| by
    rw [map_sub, sub_eq_zero]
    exact Additive.toMul.injective (Units.ext (by simpa [a] using hy'.symm))
  refine H1pi_eq_zero_iff.2 (mem_B1_iff.2 ⟨m, fun g ↦ kummerCoeffIncl_injective K n ?_⟩)
  rw [map_sub, hc, hm, smul_sub, ha, sub_sub_sub_cancel_right]
  exact hb g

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
  have hsub := subsingleton_H1_kummerCoeff_fixingSubgroup (h F (fixedField_antitone hfN))
  -- `P` acts trivially on `μ_ℓ`, so the vanishing of `H¹(P, μ_ℓ)` is that of `H¹(P, 𝔽_ℓ)`
  have hFp : Subsingleton (cohomFp ℓ F.fixingSubgroup 1) :=
    (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq (KummerCoeff K ℓ)
      (natCard_kummerCoeff hℓ) (smul_kummerCoeff_eq_self_of_isProP hF') 1).1
      (explicitH1AddEquivContinuousCohomology _ _).symm.toEquiv.subsingleton
  refine le_antisymm (hP.cohomologicalDimensionAt_le.trans ?_) zero_le
  rw [cohomologicalDimensionAt_congr e]
  exact (hF'.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 0).2 hFp

end TauCeti
