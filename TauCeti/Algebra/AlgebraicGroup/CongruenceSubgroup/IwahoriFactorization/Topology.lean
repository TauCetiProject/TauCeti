/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Contraction
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Topology
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.PointTopology.IntegralPoints
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Iwahori factorizations over a nonarchimedean local field

Let `E` be a field with a discrete valuation, `𝒪[E]` its valuation ring with maximal ideal `𝓂[E]`,
and `G = Spec H` an affine group of finite type over `𝒪[E]`. The images in `G(E)` of the congruence
subgroups of the levels `𝓂[E] ^ m` are open and form a basis of neighbourhoods of the identity
(`TauCeti.HopfAlgebra.hasBasis_nhds_one_map_congruenceSubgroup`). They are compact when `E` is a
nonarchimedean local field.

If `G` is smooth, then every neighbourhood of the identity of `G(E)` contains a compact open
subgroup `K` with `K = (K ∩ U(λ)) (K ∩ Z(λ)) (K ∩ U(-λ))` for every cocharacter `λ` of `G` over
`𝒪[E]` at once (`TauCeti.Cocharacter.exists_isCompact_isOpen_forall_exists_eq_mul_mul`).

Let `ϖ ≠ 0` lie in `𝓂[E]`, for instance a uniformizer. Conjugation by powers of `λ(ϖ)` contracts
`U(λ)(E)` to the identity (`TauCeti.Cocharacter.tendsto_pow_conj_nhds_one`), and conjugation by
powers of `λ(ϖ)⁻¹` contracts the integral points of `U(-λ)` to the identity uniformly
(`TauCeti.Cocharacter.eventually_forall_inv_pow_conj_mem`). Together with the stability of
`K ∩ U(λ)` and `K ∩ U(-λ)` proved in
`TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Contraction`, this says that
`λ(ϖ)` is a strictly positive element. These are the hypotheses on `K` and `λ(ϖ)` in the comparison
of the `K`-invariants of a smooth representation with those of its Jacquet module; see
`TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Propositions 1.4.3 and 1.4.4.
-/

public section

open Filter Topology ValuativeRel WithConv
open scoped TauCeti.PointTopology

namespace TauCeti

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  {H : Type*} [CommRing H] [HopfAlgebra 𝒪[E] H]

namespace HopfAlgebra

section Discrete

variable [IsValuativeTopology E] [IsDiscreteValuationRing 𝒪[E]] [Algebra.FiniteType 𝒪[E] H]

/-- Let `G` be an affine group of finite type over the valuation ring `𝒪[E]` of a discretely valued
field. The image in `G(E)` of a subgroup of `G(𝒪[E])` that contains a congruence subgroup is open.
-/
theorem isOpen_map_mapValue_of_congruenceSubgroup_le {m : ℕ}
    {K : Subgroup (WithConv (H →ₐ[𝒪[E]] 𝒪[E]))} (hK : congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m) ≤ K) :
    IsOpen ((K.map (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) :
      Subgroup (WithConv (H →ₐ[𝒪[E]] E))) : Set (WithConv (H →ₐ[𝒪[E]] E))) := by
  rw [Subgroup.coe_map]
  exact PointTopology.isOpenEmbedding_mapValue_integer.isOpenMap _ (Subgroup.isOpen_mono hK
    (isOpen_congruenceSubgroup ((isAdic_maximalIdeal E).isOpen_pow m)))

variable (E H) in
/-- Let `G` be an affine group of finite type over the valuation ring `𝒪[E]` of a discretely valued
field. The images in `G(E)` of the congruence subgroups of the levels `𝓂[E] ^ m` form a basis of
neighbourhoods of the identity. -/
theorem hasBasis_nhds_one_map_congruenceSubgroup :
    (𝓝 (1 : WithConv (H →ₐ[𝒪[E]] E))).HasBasis (fun _ : ℕ ↦ True) fun m ↦
      (((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) :
          Subgroup (WithConv (H →ₐ[𝒪[E]] E))) : Set (WithConv (H →ₐ[𝒪[E]] E))) := by
  have h := (hasBasis_nhds_one_congruenceSubgroup_pow (k := 𝒪[E]) (H := H)
    (isAdic_maximalIdeal E)).map (AlgHom.mapValue (H := H) (Algebra.ofId 𝒪[E] E))
  rwa [PointTopology.isOpenEmbedding_mapValue_integer.map_nhds_eq, map_one] at h

end Discrete

/-- Let `G` be an affine group of finite type over the valuation ring `𝒪[E]` of a nonarchimedean
local field. The image in `G(E)` of a subgroup of `G(𝒪[E])` that contains a congruence subgroup is
compact. -/
theorem isCompact_map_mapValue_of_congruenceSubgroup_le [IsNonarchimedeanLocalField E]
    [Algebra.FiniteType 𝒪[E] H] {m : ℕ}
    {K : Subgroup (WithConv (H →ₐ[𝒪[E]] 𝒪[E]))} (hK : congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m) ≤ K) :
    IsCompact ((K.map (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) :
      Subgroup (WithConv (H →ₐ[𝒪[E]] E))) : Set (WithConv (H →ₐ[𝒪[E]] E))) := by
  rw [Subgroup.coe_map]
  exact (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono hK
    (isOpen_congruenceSubgroup_maximalIdeal_pow 𝒪[E] H 𝒪[E] m))).isCompact.image
      PointTopology.isClosedEmbedding_mapValue_integer.continuous

end HopfAlgebra

namespace Cocharacter

open TauCeti.HopfAlgebra

/-- **Small compact open subgroups with Iwahori factorizations.** Let `G` be a smooth affine group
over the valuation ring `𝒪[E]` of a nonarchimedean local field. Every neighbourhood of the identity
in `G(E)` contains a compact open subgroup `K` such that, for every cocharacter `λ` of `G` over
`𝒪[E]`, each element of `K` is a product of elements of `K ∩ U(λ)(E)`, `K ∩ Z(λ)(E)` and
`K ∩ U(-λ)(E)`. -/
theorem exists_isCompact_isOpen_forall_exists_eq_mul_mul [IsNonarchimedeanLocalField E]
    [Algebra.Smooth 𝒪[E] H] {U : Set (WithConv (H →ₐ[𝒪[E]] E))} (hU : U ∈ 𝓝 1) :
    ∃ K : Subgroup (WithConv (H →ₐ[𝒪[E]] E)), (K : Set _) ⊆ U ∧
      IsCompact (K : Set (WithConv (H →ₐ[𝒪[E]] E))) ∧ IsOpen (K : Set (WithConv (H →ₐ[𝒪[E]] E))) ∧
      ∀ l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E], ∀ c ∈ K, ∃ n ∈ K ⊓ unipotent E l,
        ∃ m ∈ K.comap (levi E l).subtype, ∃ n' ∈ K ⊓ unipotent E l.oppositeCocharacter,
          c = n * (levi E l).subtype m * n' := by
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_one_map_congruenceSubgroup E H).mem_iff.mp hU
  have hle : congruenceSubgroup 𝒪[E] H (𝓂[E] ^ (m + 1)) ≤ congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m) :=
    congruenceSubgroup_mono _ _ _ (Ideal.pow_le_pow_right m.le_succ)
  have hJ : 𝓂[E] ^ (m + 1) ≤ Ideal.jacobson ⊥ :=
    (Ideal.pow_le_self m.succ_ne_zero).trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  exact ⟨_, (SetLike.coe_subset_coe.mpr (Subgroup.map_mono hle)).trans hm,
    isCompact_map_mapValue_of_congruenceSubgroup_le le_rfl,
    isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl, fun l _ hc ↦ exists_eq_mul_mul_of_mem_map _
      (fun _ ↦ exists_mul_mul_eq_of_mem_congruenceSubgroup l hJ) hc⟩

variable [IsValuativeTopology E] [IsDiscreteValuationRing 𝒪[E]] [Algebra.FiniteType 𝒪[E] H]
  {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]} {ϖ : 𝒪[E]} {t : Eˣ}

/-- **Powers of `λ(ϖ)` contract `U(λ)(E)` to the identity**, for an element `ϖ ≠ 0` of the maximal
ideal of the valuation ring of a discretely valued field `E` and a cocharacter `λ` of an affine
group of finite type over `𝒪[E]`. -/
theorem tendsto_pow_conj_nhds_one (hϖ : ϖ ∈ 𝓂[E]) (ht : algebraMap 𝒪[E] E ϖ = t)
    {n : WithConv (H →ₐ[𝒪[E]] E)} (hn : n ∈ unipotent E l) :
    Tendsto (fun k : ℕ ↦ pointsHom E l t ^ k * n * (pointsHom E l t ^ k)⁻¹) atTop (𝓝 1) := by
  -- A uniformizer `π` divides `ϖ`, which divides a power of `π`, so `E = 𝒪[E][1/ϖ]`.
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact t.ne_zero (by rw [← ht, map_zero])
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.associated_pow_irreducible hϖ0 hπ
  have hπϖ : π ∣ ϖ ^ 1 := by
    rwa [pow_one, ← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
  have : IsLocalization.Away π E := hπ.isLocalizationAway_fractionRing
  have : IsLocalization.Away ϖ E := .of_dvd_pow_of_dvd_pow hr.dvd hπϖ
  refine (hasBasis_nhds_one_map_congruenceSubgroup E H).tendsto_right_iff.mpr fun m _ ↦ ?_
  filter_upwards [eventually_pow_conj_mem_map_congruenceSubgroup_inf_unipotent (A := 𝒪[E])
    (I := 𝓂[E] ^ m) (IsFractionRing.injective 𝒪[E] E) ht
    (Ideal.pow_mem_pow hϖ m) hn] with k hk
  exact hk.1

/-- **Powers of `λ(ϖ)⁻¹` contract the integral points of `U(-λ)` uniformly to the identity**, for an
element `ϖ ≠ 0` of the maximal ideal: every neighbourhood of the identity of `G(E)` contains the
conjugates by `λ(ϖ)⁻ᵏ` of all of them, for all large `k`. In particular this applies to the elements
of `K ∩ U(-λ)(E)` for the image `K` of any subgroup of `G(𝒪[E])`. -/
theorem eventually_forall_inv_pow_conj_mem (hϖ : ϖ ∈ 𝓂[E]) (ht : algebraMap 𝒪[E] E ϖ = t)
    {U : Set (WithConv (H →ₐ[𝒪[E]] E))} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)).range ⊓
      unipotent E l.oppositeCocharacter,
        (pointsHom E l t ^ k)⁻¹ * n * pointsHom E l t ^ k ∈ U := by
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_one_map_congruenceSubgroup E H).mem_iff.mp hU
  filter_upwards [eventually_ge_atTop m] with k hk n hn
  refine hm (Subgroup.map_mono (congruenceSubgroup_mono _ _ _ ?_)
    (map_pow (pointsHom E l) t k ▸
      (inv_conj_mem_map_congruenceSubgroup_inf_unipotent (A := 𝒪[E]) (I := ⊤)
        (a := ϖ ^ k) (IsFractionRing.injective 𝒪[E] E) (by simp [ht]) ?_).1))
  · rw [Ideal.mul_top, Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ k)
  · rwa [congruenceSubgroup_top, ← MonoidHom.range_eq_map]

end Cocharacter

end TauCeti
