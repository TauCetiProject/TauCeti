/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.FieldTheory.GaloisCohomology.Additive.DegreeTwo
import TauCeti.FieldTheory.GaloisCohomology.Additive.Hilbert90
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# The cohomological dimension in the characteristic of a field

The Artin–Schreier sequence `0 → 𝔽_p → Kˢ → Kˢ → 0`, with endomorphism `x ↦ x ^ p - x`,
gives `H²(G_K, 𝔽_p) = 0` by the vanishing of the first two cohomology groups of the discrete
additive group of `Kˢ`. A pro-`p` Sylow subgroup of `G_K` is itself the absolute Galois group of
its fixed field. Applying the same degree-two vanishing there gives `cd_p G_K ≤ 1`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter II, §2.2.
-/

public section

namespace TauCeti

open ContCohomology

universe u

variable {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The Artin–Schreier sequence for the discrete additive group of the separable closure. The
action on the prime field is trivial. -/
private noncomputable def artinSchreierSequence :
    letI := trivialZModAction p (AbsoluteGaloisGroup K)
    DiscreteShortExact (AbsoluteGaloisGroup K) (ZMod p) (ForcedDiscrete (SeparableClosure K))
      (ForcedDiscrete (SeparableClosure K)) := by
  letI := trivialZModAction p (AbsoluteGaloisGroup K)
  have := charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
  let e := ForcedDiscrete.addEquiv (SeparableClosure K)
  let cast := ZMod.castHom dvd_rfl (SeparableClosure K)
  let asMap := (frobenius (SeparableClosure K) p).toAddMonoidHom - AddMonoidHom.id _
  have hasMap (b : SeparableClosure K) : asMap b = b ^ p - b := rfl
  refine
    { incl := e.toAddMonoidHom.comp cast.toAddMonoidHom
      proj := e.toAddMonoidHom.comp (asMap.comp e.symm.toAddMonoidHom)
      incl_equivariant := ?_
      proj_equivariant := ?_
      incl_injective := e.injective.comp cast.injective
      proj_surjective :=
        e.surjective.comp (?_ : Function.Surjective asMap) |>.comp e.symm.surjective
      exact := ?_ }
  · intro g a
    have ha : g • a = a := rfl
    have hcast : g.toRingHom.comp cast = cast := Subsingleton.elim _ _
    simpa [ha, e, ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def] using
      congrArg (fun f : ZMod p →+* SeparableClosure K ↦ e (f a)) hcast |>.symm
  · intro g b
    obtain ⟨b, rfl⟩ := e.surjective b
    simp [e, hasMap, smul_sub, ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def]
  · intro y
    obtain ⟨x, hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
      p p (1 : SeparableClosure K) (-1) (-y) dvd_rfl
      (Fact.out : p.Prime).two_le (neg_ne_zero.mpr one_ne_zero)
    exact ⟨x, (hasMap x).trans <| sub_eq_zero.mp <| by
      simpa [sub_eq_add_neg, add_assoc] using hx⟩
  · intro b
    obtain ⟨b, rfl⟩ := e.surjective b
    -- Read the two composed additive homomorphisms through the discrete type synonym.
    change e (asMap (e.symm (e b))) = 0 ↔ ∃ a, e (cast a) = e b
    rw [← e.map_zero]
    simp only [AddEquiv.symm_apply_apply, hasMap, e.injective.eq_iff, sub_eq_zero]
    exact ⟨ArtinSchreier.exists_zmod_eq_of_pow_eq_self cast b, fun ⟨c, hc⟩ ↦ by
      rw [← hc, ← map_pow, ZMod.pow_card]⟩

/-- For a field of characteristic `p > 0`, the second continuous Galois cohomology with trivial
`𝔽_p` coefficients vanishes. -/
theorem subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP :
    Subsingleton (cohomFp p (AbsoluteGaloisGroup K) 2) := by
  let G := AbsoluteGaloisGroup K
  let := trivialZModAction p G
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have := subsingleton_H2_forcedDiscrete (K := K) (L := SeparableClosure K)
  have : Subsingleton (H2 G (ZMod p)) :=
    (artinSchreierSequence (K := K) p).explicitDelta1_bijective_of_subsingleton.2.subsingleton
  exact (cohomFpAddEquivH2 p G (fun _ _ ↦ rfl)).injective.subsingleton

/-- A field of positive characteristic `p` has `p`-cohomological dimension at most one. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP :
    cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup K) ≤ 1 := by
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv K)]
  obtain ⟨P, hP⟩ := exists_isProPSylow p (AbsoluteGaloisGroup K)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  rw [hP.cohomologicalDimensionAt_eq]
  refine (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 1).2 ?_
  let F := IntermediateField.fixedField P
  have hfix : F.val.fieldRange.fixingSubgroup = P := by
    rw [IntermediateField.fieldRange_val]
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨P, hP.isClosed⟩
  have := charP_of_injective_algebraMap (algebraMap K F).injective p
  -- Supply this scalar tower directly to avoid searching for algebras on the fixed field.
  let : Algebra F (SeparableClosure F) := (separableClosure F (AlgebraicClosure F)).algebra
  rw [← hfix]
  have hF := subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP (K := F) p
  let e : AbsoluteGaloisGroup F ≃ₜ* ↥F.val.fieldRange.fixingSubgroup :=
    absoluteGaloisGroupEquivFixingSubgroup K (↥F) F.val
  have : LocallyCompactSpace (AbsoluteGaloisGroup F) :=
    e.toHomeomorph.locallyCompactSpace_iff.mpr
      (hfix.symm ▸ (inferInstance : LocallyCompactSpace P))
  exact (cohomFpTwoLinearEquivOfContinuousMulEquiv p e).toEquiv.subsingleton_congr.mp hF

end TauCeti
