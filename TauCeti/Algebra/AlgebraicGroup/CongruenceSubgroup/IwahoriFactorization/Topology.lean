/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Contraction
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Iwahori factorizations over a nonarchimedean local field

Let `E` be a field with a discrete valuation, `𝒪[E]` its valuation ring with maximal ideal `𝓂[E]`,
and `G = Spec H` an affine group of finite type over `𝒪[E]`. The images in `G(E)` of the congruence
subgroups of the levels `𝓂[E] ^ m` are open and form a basis of neighbourhoods of the identity; see
`TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IntegralPoints`.

If `E` is a nonarchimedean local field and `G` is smooth, then every neighbourhood of the identity
of `G(E)` contains a compact open subgroup `K` with `K = (K ∩ U(λ)) (K ∩ Z(λ)) (K ∩ U(-λ))` for
every cocharacter `λ` of `G` over `𝒪[E]` at once
(`TauCeti.Cocharacter.exists_isCompact_isOpen_forall_exists_eq_mul_mul`). The proof takes for `K`
the image of a congruence subgroup of level `𝓂[E] ^ m` with `m ≥ 1`.

Let `ϖ ≠ 0` lie in `𝓂[E]`, for instance a uniformizer. Conjugation by powers of `λ(ϖ)` contracts
`U(λ)(E)` to the identity (`TauCeti.Cocharacter.tendsto_pow_conj_nhds_one`), and conjugation by
powers of `λ(ϖ)⁻¹` contracts the integral points of `U(-λ)` to the identity uniformly
(`TauCeti.Cocharacter.eventually_forall_inv_pow_conj_mem`).

For the image `K` of a congruence subgroup, conjugation by `λ(ϖ)` maps `K ∩ U(λ)` into itself and
conjugation by `λ(ϖ)⁻¹` maps `K ∩ U(-λ)` into itself
(`TauCeti.Cocharacter.conj_mem_map_congruenceSubgroup_integer`,
`TauCeti.Cocharacter.inv_conj_mem_map_congruenceSubgroup_integer`). Factorization, stability and
contraction are among the hypotheses in the comparison of the `K`-invariants of a smooth
representation with those of its Jacquet module in
`TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction`. That comparison also has a hypothesis on
the pro-order of `K`, which is not treated here.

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

omit [TopologicalSpace E] in
/-- Let `x ∈ 𝒪[E]` be nonzero, equal to the unit `t` of `E`. Conjugation by `λ(t)` maps the
intersection of `U(λ)(E)` with the image of a congruence subgroup of `G(𝒪[E])` into itself. -/
theorem conj_mem_map_congruenceSubgroup_integer
    {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]} {t : Eˣ} {I : Ideal 𝒪[E]} {x : 𝒪[E]}
    (hx : algebraMap 𝒪[E] E x = t) {n : WithConv (H →ₐ[𝒪[E]] E)}
    (hn : n ∈ ((congruenceSubgroup 𝒪[E] H I).map (AlgHom.mapValue
      (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ⊓ unipotent E l) :
    pointsHom E l t * n * (pointsHom E l t)⁻¹ ∈
      ((congruenceSubgroup 𝒪[E] H I).map (AlgHom.mapValue
        (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ⊓
          unipotent E l :=
  inf_le_inf_right _ (Subgroup.map_mono (congruenceSubgroup_mono _ _ _ Ideal.mul_le_right))
    (conj_mem_map_congruenceSubgroup_inf_unipotent (IsFractionRing.injective 𝒪[E] E) hx hn)

omit [TopologicalSpace E] in
/-- Let `x ∈ 𝒪[E]` be nonzero, equal to the unit `t` of `E`. Conjugation by `λ(t)⁻¹` maps the
intersection of `U(-λ)(E)` with the image of a congruence subgroup of `G(𝒪[E])` into itself. -/
theorem inv_conj_mem_map_congruenceSubgroup_integer
    {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]} {t : Eˣ} {I : Ideal 𝒪[E]} {x : 𝒪[E]}
    (hx : algebraMap 𝒪[E] E x = t) {n : WithConv (H →ₐ[𝒪[E]] E)}
    (hn : n ∈ ((congruenceSubgroup 𝒪[E] H I).map (AlgHom.mapValue
      (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ⊓
        unipotent E l.oppositeCocharacter) :
    (pointsHom E l t)⁻¹ * n * pointsHom E l t ∈
      ((congruenceSubgroup 𝒪[E] H I).map (AlgHom.mapValue
        (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) ⊓
        unipotent E l.oppositeCocharacter := by
  simpa using conj_mem_map_congruenceSubgroup_integer (l := l.oppositeCocharacter) hx hn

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
  rw [MonoidHom.range_eq_map, ← congruenceSubgroup_top 𝒪[E] H 𝒪[E]] at hn
  have h := inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter (a := ϖ ^ k)
    (t := t ^ k) (IsFractionRing.injective 𝒪[E] E) (by simp [ht]) hn
  rw [map_pow] at h
  have hle : Ideal.span {ϖ ^ k} * ⊤ ≤ 𝓂[E] ^ m := by
    rw [Ideal.mul_top, Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ k)
  exact hm (Subgroup.map_mono (congruenceSubgroup_mono _ _ _ hle) h.1)

end Cocharacter

end TauCeti
