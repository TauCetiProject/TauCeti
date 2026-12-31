/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Basic
public import TauCeti.Topology.Algebra.Group.ContractingLevel
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Contraction
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Topology
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.ProP
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
import TauCeti.Topology.Algebra.PointTopology.IntegralPoints
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Congruence subgroups are contracting levels

Let `G` be a smooth affine group over the valuation ring `𝒪` of a nonarchimedean local field `E`,
and `λ` a cocharacter of `G`. It defines the dynamic subgroups `U(λ)` and `U(-λ)`, which for a
reductive group are the unipotent radicals of two opposite parabolic subgroups, and their common
Levi factor `Z(λ)`. For an element `ϖ ≠ 0` of the maximal ideal, `λ(ϖ)` is central in `Z(λ)(E)`,
contracts `U(λ)(E)` and expands `U(-λ)(E)`.

The images in `G(E)` of the congruence subgroups `G(𝒪)ₘ`, `m ≠ 0`, have Iwahori factorizations for
`λ`, and they are contracting levels in the sense of `Subgroup.IsContractingLevel`. They are pro-`p`
for the residue characteristic `p` of `E`. So `U(λ)(E)` and `U(-λ)(E)` have cofinally many
contracting levels over every ring in which `p` is invertible.

## Main results

* `TauCeti.Cocharacter.isContractingLevel_map_congruenceSubgroup`: the image of `G(𝒪)ₘ` is a
  contracting level.
* `TauCeti.Cocharacter.exists_openSubgroup_eq_map_congruenceSubgroup`: these images are arbitrarily
  small compact open subgroups of invertible pro-order.
* `TauCeti.Cocharacter.hasContractingLevels_unipotent`: there are cofinally many contracting levels.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 1.4.4.
-/

public section

open Filter Topology WithConv
open scoped ValuativeRel TauCeti.PointTopology

namespace TauCeti.Cocharacter

open TauCeti.HopfAlgebra

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {H : Type*} [CommRing H] [HopfAlgebra 𝒪[E] H] [Algebra.Smooth 𝒪[E] H]
  {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]} {ϖ : 𝒪[E]} {t : Eˣ}

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra.Smooth 𝒪[E] H] in
/-- Let `x ∈ 𝒪[E]` be nonzero, equal to the unit `t` of `E`. Conjugation by `λ(t)` maps the
intersection of `U(λ)(E)` with the image of a congruence subgroup of `G(𝒪[E])` into itself. -/
theorem conj_mem_map_congruenceSubgroup_integer {I : Ideal 𝒪[E]} {x : 𝒪[E]}
    (hx : algebraMap 𝒪[E] E x = t) {n : WithConv (H →ₐ[𝒪[E]] E)}
    (hn : n ∈ ((congruenceSubgroup 𝒪[E] H I).map (AlgHom.mapValue
      (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ⊓ unipotent E l) :
    pointsHom E l t * n * (pointsHom E l t)⁻¹ ∈
      ((congruenceSubgroup 𝒪[E] H I).map (AlgHom.mapValue
        (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ⊓
          unipotent E l :=
  inf_le_inf_right _ (Subgroup.map_mono (congruenceSubgroup_mono _ _ _ Ideal.mul_le_right))
    (conj_mem_map_congruenceSubgroup_inf_unipotent (IsFractionRing.injective 𝒪[E] E) hx hn)

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra.Smooth 𝒪[E] H] in
/-- Let `x ∈ 𝒪[E]` be nonzero, equal to the unit `t` of `E`. Conjugation by `λ(t)⁻¹` maps the
intersection of `U(-λ)(E)` with the image of a congruence subgroup of `G(𝒪[E])` into itself. -/
theorem inv_conj_mem_map_congruenceSubgroup_integer {I : Ideal 𝒪[E]} {x : 𝒪[E]}
    (hx : algebraMap 𝒪[E] E x = t) {n : WithConv (H →ₐ[𝒪[E]] E)}
    (hn : n ∈ ((congruenceSubgroup 𝒪[E] H I).map (AlgHom.mapValue
      (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ⊓
        unipotent E l.oppositeCocharacter) :
    (pointsHom E l t)⁻¹ * n * pointsHom E l t ∈
      ((congruenceSubgroup 𝒪[E] H I).map (AlgHom.mapValue
        (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ⊓
        unipotent E l.oppositeCocharacter := by
  simpa using conj_mem_map_congruenceSubgroup_integer (l := l.oppositeCocharacter) hx hn

/-- **Congruence subgroups are contracting levels.** Let `λ` be a cocharacter of a smooth affine
group `G` over the valuation ring of a nonarchimedean local field `E`, and `ϖ ≠ 0` an element of the
maximal ideal. For `m ≠ 0`, the image in `G(E)` of the congruence subgroup `G(𝒪)ₘ` is a contracting
level of `λ(ϖ) ∈ Z(λ)(E)` for the pair `U(λ)(E)`, `U(-λ)(E)`. -/
theorem isContractingLevel_map_congruenceSubgroup (hϖ : ϖ ∈ 𝓂[E]) (ht : algebraMap 𝒪[E] E ϖ = t)
    {m : ℕ} (hm : m ≠ 0) :
    Subgroup.IsContractingLevel (G := WithConv (H →ₐ[𝒪[E]] E))
      ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)))
      (unipotent E l) (unipotent E l.oppositeCocharacter) (levi E l).subtype
      ⟨pointsHom E l t, pointsHom_mem_levi t⟩ where
  exists_eq_mul c hc := exists_eq_mul_mul_of_mem_map _
    (fun _ ↦ exists_mul_mul_eq_of_mem_congruenceSubgroup l
      ((Ideal.pow_le_self hm).trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)) hc
  conj_mem _ hn := conj_mem_map_congruenceSubgroup_integer ht hn
  inv_conj_mem _ hn := inv_conj_mem_map_congruenceSubgroup_integer ht hn
  exists_pow_conj_mem n hn :=
    ((tendsto_pow_conj_nhds_one hϖ ht hn).eventually
      ((isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl).mem_nhds (one_mem _))).exists.imp
      fun k hk ↦ ⟨hk, conj_mem_unipotent
        (levi_le_parabolic (pow_mem (pointsHom_mem_levi t) k)) hn⟩
  exists_inv_pow_conj_mem n hn := by
    have hK := (isOpen_map_mapValue_of_congruenceSubgroup_le
      (le_refl (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)))).mem_nhds (one_mem _)
    obtain ⟨k, hk⟩ := ((tendsto_pow_conj_nhds_one hϖ ht hn).eventually hK).exists
    have h := conj_mem_unipotent (levi_le_parabolic (pow_mem (pointsHom_mem_levi t) k)) hn
    rw [pointsHom_oppositeCocharacter, map_inv, inv_pow, inv_inv] at hk h
    exact ⟨k, hk, h⟩
  exists_forall_inv_pow_conj_mem U hU :=
    (eventually_forall_inv_pow_conj_mem hϖ ht hU).exists.imp fun _ h n hn ↦
      h n ⟨(Subgroup.map_le_range _ _) hn.1, hn.2⟩

variable {A : Type*} [Semiring A]

/-- **Congruence subgroups of invertible pro-order are cofinal.** Every neighbourhood of the
identity in `G(E)` contains the image of a congruence subgroup `G(𝒪)ₘ` with `m ≠ 0`; it is compact
and open, and it has invertible pro-order in `A` when the residue characteristic `p` is a unit in
`A`. -/
theorem exists_openSubgroup_eq_map_congruenceSubgroup (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : A))
    {U : Set (WithConv (H →ₐ[𝒪[E]] E))} (hU : U ∈ 𝓝 1) :
    ∃ (K : OpenSubgroup (WithConv (H →ₐ[𝒪[E]] E))) (m : ℕ), m ≠ 0 ∧
      K.toSubgroup = ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map (AlgHom.mapValue
        (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ∧
      IsCompact (K : Set (WithConv (H →ₐ[𝒪[E]] E))) ∧ HasUnitProOrder A K ∧ (K : Set _) ⊆ U := by
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_one_map_congruenceSubgroup E H).mem_iff.mp hU
  let C (m : ℕ) := congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)
  let ι : WithConv (H →ₐ[𝒪[E]] 𝒪[E]) →* WithConv (H →ₐ[𝒪[E]] E) :=
    AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)
  have hι : Continuous ι := PointTopology.isOpenEmbedding_mapValue_integer.continuous
  have hle : C (m + 1) ≤ C m := congruenceSubgroup_mono _ _ _ (Ideal.pow_le_pow_right m.le_succ)
  have hc : IsCompact (((C (m + 1)).map ι : Subgroup _) : Set (WithConv (H →ₐ[𝒪[E]] E))) :=
    isCompact_map_mapValue_of_congruenceSubgroup_le le_rfl
  refine ⟨⟨(C (m + 1)).map ι, isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl⟩, m + 1,
    m.succ_ne_zero, rfl, hc, ?_, (SetLike.coe_subset_coe.mpr (Subgroup.map_mono hle)).trans hm⟩
  -- The level is the image of a subgroup of the pro-`p` group `G(𝒪)₁`.
  have hC : IsProP p (C (m + 1)) :=
    (isProP_congruenceSubgroup_maximalIdeal 𝒪[E] H 𝒪[E] p).mono
      (congruenceSubgroup_mono _ _ _ (Ideal.pow_le_self m.succ_ne_zero))
  have : CompactSpace (C (m + 1)) := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <|
    Subgroup.isClosed_of_isOpen _ (isOpen_congruenceSubgroup_maximalIdeal_pow 𝒪[E] H 𝒪[E] _)
  exact (hC.hasUnitProOrder hp).of_surjective (ι.subgroupMap (C (m + 1)))
    ((hι.comp continuous_subtypeVal).subtype_mk _) (ι.subgroupMap_surjective _)

/-- **The parabolic pair of a cocharacter has contracting levels.** Let `λ` be a cocharacter of a
smooth affine group `G` over the valuation ring of a nonarchimedean local field `E`, and `ϖ ≠ 0` an
element of the maximal ideal. If the residue characteristic is a unit in `A`, then `U(λ)(E)` and
`U(-λ)(E)` have cofinally many contracting levels for `λ(ϖ) ∈ Z(λ)(E)`. -/
theorem hasContractingLevels_unipotent (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : A))
    (hϖ : ϖ ∈ 𝓂[E]) (ht : algebraMap 𝒪[E] E ϖ = t) :
    HasContractingLevels A (unipotent E l) (unipotent E l.oppositeCocharacter) (levi E l).subtype
      ⟨pointsHom E l t, pointsHom_mem_levi t⟩ :=
  hasContractingLevels_iff.2 fun _ hU ↦
    let ⟨K, _, hm, hKm, hKc, hK, hKU⟩ := exists_openSubgroup_eq_map_congruenceSubgroup p hp hU
    ⟨K, hKc, hK, hKU, hKm ▸ isContractingLevel_map_congruenceSubgroup hϖ ht hm⟩

end TauCeti.Cocharacter
