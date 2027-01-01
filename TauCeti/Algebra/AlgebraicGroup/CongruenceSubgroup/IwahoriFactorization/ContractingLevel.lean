/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Basic
public import TauCeti.Topology.Algebra.Group.ContractingLevel
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Contraction
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Topology
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Topology.Algebra.PointTopology.Dynamic.Basic
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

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
* `TauCeti.Cocharacter.hasCofinalContractingLevels_unipotent`: there are cofinally many contracting
  levels.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 1.4.4.
-/

public section

open Filter Topology WithConv
open scoped ValuativeRel TauCeti.PointTopology

namespace TauCeti.Cocharacter

open TauCeti.HopfAlgebra

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  {H : Type*} [CommRing H] [HopfAlgebra 𝒪[E] H] [Algebra.Smooth 𝒪[E] H]
  {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]} {ϖ : 𝒪[E]} {t : Eˣ}

/-- **Congruence subgroups are contracting levels.** Let `λ` be a cocharacter of a smooth affine
group `G` over the valuation ring of a discretely valued field `E`, and `ϖ ≠ 0` an element of the
maximal ideal. For `m ≠ 0`, the image in `G(E)` of the congruence subgroup `G(𝒪)ₘ` is a contracting
level of `λ(ϖ) ∈ Z(λ)(E)` for the pair `U(λ)(E)`, `U(-λ)(E)`. -/
theorem isContractingLevel_map_congruenceSubgroup [IsValuativeTopology E]
    [IsDiscreteValuationRing 𝒪[E]] (hϖ : ϖ ∈ 𝓂[E]) (ht : algebraMap 𝒪[E] E ϖ = t)
    {m : ℕ} (hm : m ≠ 0) :
    Subgroup.IsContractingLevel (G := WithConv (H →ₐ[𝒪[E]] E))
      ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)))
      (unipotent E l) (unipotent E l.oppositeCocharacter) (levi E l).subtype
      ⟨pointsHom E l t, pointsHom_mem_levi t⟩ where
  exists_eq_mul _ hc := exists_eq_mul_mul_of_mem_map _
    (fun _ ↦ exists_mul_mul_eq_of_mem_congruenceSubgroup l
      ((Ideal.pow_le_self hm).trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)) hc
  mem_positiveSubmonoid := Subgroup.mem_positiveSubmonoid_iff.2
    ⟨fun _ hn ↦ conj_mem_map_congruenceSubgroup_inf_unipotent_self
      (IsFractionRing.injective 𝒪[E] E) ht hn,
    fun _ hn ↦ inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter_self
      (IsFractionRing.injective 𝒪[E] E) ht hn⟩
  exists_pow_mul_mul_inv_mem _ hn := by
    -- The powers of `t` tend to `0`, as `ϖ ^ k` lies in the `k`-th power of the maximal ideal.
    have h₀ : Tendsto (fun k : ℕ ↦ ((t ^ k : Eˣ) : E)) atTop (𝓝 0) := by
      refine (hasBasis_nhds_zero_maximalIdeal_pow E).tendsto_right_iff.mpr fun m _ ↦ ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      exact ⟨ϖ ^ k, Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ k), by
        rw [Units.val_pow_eq_pow_val, ← ht]; rfl⟩
    have h := tendsto_pointsHom_conj_nhds_one h₀ hn
    simp only [map_pow] at h
    exact (h.eventually
      ((isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl).mem_nhds (one_mem _))).exists.imp
      fun k hk ↦ ⟨hk, conj_mem_unipotent
        (levi_le_parabolic (pow_mem (pointsHom_mem_levi t) k)) hn⟩
  exists_inv_pow_mul_mul_mem _ hU :=
    (eventually_forall_inv_pow_conj_mem hϖ ht hU).exists.imp fun _ h n hn ↦
      h n ⟨(Subgroup.map_le_range _ _) hn.1, hn.2⟩

/-- **The parabolic pair of a cocharacter has contracting levels.** Let `λ` be a cocharacter of a
smooth affine group `G` over the valuation ring of a nonarchimedean local field `E`, and `ϖ ≠ 0` an
element of the maximal ideal. If the residue characteristic is a unit in `A`, then `U(λ)(E)` and
`U(-λ)(E)` have cofinally many contracting levels for `λ(ϖ) ∈ Z(λ)(E)`. -/
theorem hasCofinalContractingLevels_unipotent [IsNonarchimedeanLocalField E] {A : Type*}
    [Semiring A] (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : A)) (hϖ : ϖ ∈ 𝓂[E])
    (ht : algebraMap 𝒪[E] E ϖ = t) :
    HasCofinalContractingLevels A (unipotent E l) (unipotent E l.oppositeCocharacter)
      (levi E l).subtype ⟨pointsHom E l t, pointsHom_mem_levi t⟩ :=
  hasCofinalContractingLevels_iff.2 fun _ hU ↦ by
    obtain ⟨K, _, hm, hKm, hKc, hK, hKU⟩ := exists_openSubgroup_eq_map_congruenceSubgroup p hU
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have : SeparatelyContinuousMul K := K.toSubgroup.toSubmonoid.separatelyContinuousMul
    exact ⟨K, hKc, hK.hasUnitProOrder hp, hKU,
      hKm ▸ isContractingLevel_map_congruenceSubgroup hϖ ht hm⟩

end TauCeti.Cocharacter
