/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Congruence
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Dominant
public import TauCeti.GroupTheory.DoubleCoset.ContractingSubmonoid
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Congruence
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree

/-!
# Iwahori factorizations of the congruence subgroups of a Chevalley group

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T` and opposite maximal
unipotent subgroups `U⁺` and `U⁻`. Let `O → K` be a homomorphism of commutative rings, and `I` an
ideal of `O`. Write `Γ` for the image in `𝒢(K)` of the principal congruence subgroup `𝒢(O, I)`.

If `I` lies in the Jacobson radical of `O`, then `𝒢(O, I)` lies in the big cell, so `Γ` has an
Iwahori factorization `Γ = (Γ ∩ U⁺(K)) (Γ ∩ T(K)) (Γ ∩ U⁻(K))`. Let `π` be a unit of `K` that comes
from `O`. For a dominant cocharacter `l`, conjugation by `π^l` multiplies the parameter of the root
subgroup of a positive root `γ` by `π ^ ⟨l, γ⟩`, so it contracts `Γ ∩ U⁺(K)`, and it expands
`Γ ∩ U⁻(K)`. Hence `π^l` is positive, and it is contracting for `Γ` and `U⁺(K)`.

For `O` the valuation ring of a nonarchimedean local field `K`, this is the input on congruence
subgroups for the decomposition of their Hecke rings, in `TauCeti.NumberTheory.HeckeRing.Chevalley`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.hasIwahoriFactorization_map_congruenceSubgroup`: the Iwahori
  factorization of `Γ`.
* `TauCeti.DynkinType.ChevalleyDatum.torusPoints_zpow_mem_positiveSubmonoid`: the elements `π^l`,
  for `l` dominant, are positive. Here `I` is an arbitrary ideal.
* `TauCeti.DynkinType.ChevalleyDatum.torusPoints_zpow_mem_contractingSubmonoid`: they are
  contracting for `Γ` and `U⁺(K)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter II, §2.1.
-/

public section

open Multiplicative
open scoped Pointwise

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable {O : Type w} {K : Type v} [CommRing O] [CommRing K] [Algebra O K] {I : Ideal O}

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "φ" => GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation O)
  (D.pointsPresentation K) (algebraMap O K)

/-- The image in `𝒢(K)` of the principal congruence subgroup of level `I`. -/
local notation "Γ" => Subgroup.map φ (D.congruenceSubgroup I)

/-- **The Iwahori factorization of a congruence subgroup.** If `I` lies in the Jacobson radical of
`O`, then every element of the image in `𝒢(K)` of the principal congruence subgroup of level `I` is
a product `u t v` with `u ∈ U⁺(K)`, `t ∈ T(K)` and `v ∈ U⁻(K)` in the same subgroup, and the factors
are unique. -/
theorem hasIwahoriFactorization_map_congruenceSubgroup (hI : I ≤ Ring.jacobson O) :
    (Γ).HasIwahoriFactorization (D.positivePoints K) (D.negativePoints K) (D.torusPoints K) := by
  refine Subgroup.HasIwahoriFactorization.symm <|
    Subgroup.hasIwahoriFactorization_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨_, ⟨v, hv, _, ⟨⟨s, rfl⟩, hs⟩, rfl⟩, u, hu, rfl⟩ :=
      (D.range_bigCellMul_inter_congruenceSubgroup I).le
        ⟨D.congruenceSubgroup_subset_range_bigCellMul hI hk, hk⟩
    exact ⟨φ v, ⟨⟨v, hv.2, rfl⟩, D.map_negativePoints_le _ ⟨v, hv.1, rfl⟩⟩, _,
      ⟨_, hs, D.map_torusPoints _ s⟩, φ u,
      ⟨⟨u, hu.2, rfl⟩, D.map_positivePoints_le _ ⟨u, hu.1, rfl⟩⟩,
      by rw [map_mul, map_mul, map_torusPoints]⟩
  · rintro ⟨v, s, u⟩ ⟨hv, -, hu⟩ ⟨v', s', u'⟩ ⟨hv', -, hu'⟩ h
    obtain ⟨rfl, rfl, rfl⟩ := D.eq_of_negativePoints_mul_torusPoints_mul_positivePoints_eq
      hv.2 hv'.2 hu.2 hu'.2 h
    rfl

variable (I) in
/-- **Dominant elements are positive.** If `π` is the image of an element of `O` and `l` is a
dominant cocharacter, then conjugation by `π^l` maps the positive unipotent points in the image of
the principal congruence subgroup of level `I` into themselves, and conjugation by its inverse does
the same for the negative unipotent points. -/
theorem torusPoints_zpow_mem_positiveSubmonoid {p : O} {π : Kˣ}
    (hπ : (π : K) = algebraMap O K p) {l : Fin t.rank → ℤ} (hl : l ∈ D.dominantCocharacters) :
    (fun i ↦ π ^ l i) ∈
      (Γ).positiveSubmonoid (D.positivePoints K) (D.negativePoints K) (D.torusPoints K) := by
  refine Subgroup.mem_positiveSubmonoid_iff.mpr ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [positivePoints_def, D.map_congruenceSubgroup_inf_subsystemPoints_of_degree _
      (t.weightDegree ht) fun _ ↦ t.weightDegree_root_pos_iff ht, ← positivePoints_def,
      positivePoints_inf_congruenceSubgroup_eq_closure] at hn ⊢
    exact D.torusPoints_zpow_mul_mul_inv_mem_map_closure hπ
      (fun γ hγ ↦ D.dotProduct_coordinateRoot_nonneg_of_mem_posRoots hl hγ) hn
  · rw [negativePoints_def, D.map_congruenceSubgroup_inf_subsystemPoints_of_degree _
      (-t.weightDegree ht) fun _ ↦ t.neg_weightDegree_root_pos_iff ht, ← negativePoints_def,
      negativePoints_inf_congruenceSubgroup_eq_closure] at hn ⊢
    have h := D.torusPoints_zpow_mul_mul_inv_mem_map_closure hπ (l := -l) (fun γ hγ ↦ by
      simpa using D.dotProduct_coordinateRoot_nonpos_of_mem_negRoots hl hγ) hn
    simpa only [Pi.neg_apply, zpow_neg, ← Pi.inv_def, map_inv, inv_inv] using h

/-- **Dominant elements are contracting.** If `I` lies in the Jacobson radical of `O`, `π` is the
image of an element of `O` and `l` is a dominant cocharacter, then `π^l` is contracting for the
image of the principal congruence subgroup of level `I` and the positive unipotent points. -/
theorem torusPoints_zpow_mem_contractingSubmonoid (hI : I ≤ Ring.jacobson O) {p : O} {π : Kˣ}
    (hπ : (π : K) = algebraMap O K p) {l : Fin t.rank → ℤ} (hl : l ∈ D.dominantCocharacters) :
    D.torusPoints K (fun i ↦ π ^ l i) ∈ Subgroup.contractingSubmonoid Γ (D.positivePoints K) :=
  (D.hasIwahoriFactorization_map_congruenceSubgroup hI).mem_contractingSubmonoid
    (D.torusPoints_zpow_mem_positiveSubmonoid I hπ hl)
    (fun m hm ↦ by rwa [mul_comm _ m, inv_mul_cancel_right])
    (D.range_torusPoints_le_normalizer_positivePoints K ⟨_, rfl⟩)

end TauCeti.DynkinType.ChevalleyDatum
