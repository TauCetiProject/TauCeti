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
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.LocalField
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Topology
import TauCeti.Topology.Algebra.PointTopology.Dynamic.Contraction

/-!
# Contracting levels for cocharacters over a local field

Let `E` be a nonarchimedean local field, `G` an affine group of finite type over a commutative ring
`R` of which `E` is an algebra, for instance `R = E`, and `λ` a cocharacter of `G`. It defines the
dynamic subgroups `U(λ)` and `U(-λ)`, which for a reductive group are the unipotent radicals of two
opposite parabolic subgroups, and their common Levi factor `Z(λ)`. For `t ∈ E` with `0 < |t| < 1`,
the element `λ(t)` is central in `Z(λ)(E)`, contracts `U(λ)(E)` and expands `U(-λ)(E)`. Over every
ring in which the pro-orders of small compact open subgroups of `G(E)` are invertible, `U(λ)(E)` and
`U(-λ)(E)` have cofinally many contracting levels in the sense of `Subgroup.IsContractingLevel`, and
the same levels can be used for all these `t`. Neither smoothness nor an integral model is needed.

If `G` is smooth over the valuation ring `𝒪` of `E`, the images in `G(E)` of the congruence
subgroups `G(𝒪)ₘ`, `m ≠ 0`, are contracting levels.

## Main results

* `TauCeti.Cocharacter.isContractingLevel_map_congruenceSubgroup`: the image of `G(𝒪)ₘ` is a
  contracting level.
* `TauCeti.Cocharacter.exists_openSubgroup_forall_isContractingLevel`: there are arbitrarily small
  compact open subgroups that are contracting levels for all `λ(t)` with `0 < |t| < 1`.
* `TauCeti.Cocharacter.hasCofinalContractingLevels_unipotent`: there are cofinally many contracting
  levels for each of these elements.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Propositions 1.4.3 and 1.4.4.
-/

public section

open Filter Topology WithConv
open scoped ValuativeRel TauCeti.PointTopology

universe u v

namespace TauCeti.Cocharacter

open TauCeti.HopfAlgebra

section Integral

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
  exists_pow_mul_mul_inv_mem _ hn :=
    ((tendsto_pow_conj_nhds_one hϖ ht hn).eventually
      ((isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl).mem_nhds (one_mem _))).exists.imp
      fun k hk ↦ ⟨hk, conj_mem_unipotent
        (levi_le_parabolic (pow_mem (pointsHom_mem_levi t) k)) hn⟩
  exists_inv_pow_mul_mul_mem _ hU :=
    (eventually_forall_inv_pow_conj_mem hϖ ht hU).exists.imp fun _ h n hn ↦
      h n ⟨(Subgroup.map_le_range _ _) hn.1, hn.2⟩

end Integral

section LocalField

variable {E : Type u} {H : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {R : Type*} [CommRing R] [Algebra R E] [CommRing H]
  [HopfAlgebra R H] [Algebra.FiniteType R H] {A : Type*} [Semiring A]

/-- **Small contracting levels for a cocharacter.** Let `λ` be a cocharacter of an affine group `G`
of finite type over a commutative ring `R`, and let `E` be a nonarchimedean local field that is an
`R`-algebra. If the compact open subgroups of `G(E)` of pro-order invertible in `A` are arbitrarily
small, which holds if the order of the residue field is a unit in `A`
(`TauCeti.HopfAlgebra.hasCofinalUnitProOrder`), then every neighbourhood of `1` in `G(E)` contains
such a subgroup that is a contracting level of `λ(t)` for the pair `U(λ)(E)`, `U(-λ)(E)`, for every
`t ≠ 0` in the maximal ideal of the valuation ring. -/
theorem exists_openSubgroup_forall_isContractingLevel
    (hA : HasCofinalUnitProOrder A (WithConv (H →ₐ[R] E))) (l : H →ₐc[R] LaurentPolynomial R)
    {U : Set (WithConv (H →ₐ[R] E))} (hU : U ∈ 𝓝 1) :
    ∃ K : OpenSubgroup (WithConv (H →ₐ[R] E)), IsCompact (K : Set (WithConv (H →ₐ[R] E))) ∧
      HasUnitProOrder A K ∧ (K : Set (WithConv (H →ₐ[R] E))) ⊆ U ∧
      ∀ (ϖ : 𝒪[E]) (t : Eˣ), ϖ ∈ 𝓂[E] → (ϖ : E) = t →
        K.toSubgroup.IsContractingLevel (unipotent E l) (unipotent E l.oppositeCocharacter)
          (levi E l).subtype ⟨pointsHom E l t, pointsHom_mem_levi t⟩ := by
  obtain ⟨K₀, hK₀c, hK₀, hK₀U⟩ := hA.exists_openSubgroup_subset hU
  obtain ⟨K, hKK₀, hKc, hKo, hf, ha⟩ :=
    l.exists_hasIwahoriFactorization_forall_isStrictlyPositive (K₀.isOpen.mem_nhds K₀.one_mem)
  exact ⟨⟨K, hKo⟩, hKc, hK₀.mono_openSubgroup hK₀c hKK₀, hKK₀.trans hK₀U, fun ϖ t hϖ ht ↦
    { ha ϖ t hϖ ht with exists_eq_mul := hf.exists_eq_mul }⟩

/-- **The parabolic pair of a cocharacter has contracting levels.** Let `λ` be a cocharacter of an
affine group `G` of finite type over a commutative ring `R`, let `E` be a nonarchimedean local field
that is an `R`-algebra, and let `ϖ ≠ 0` be an element of the maximal ideal of its valuation ring. If
the compact open subgroups of `G(E)` of pro-order invertible in `A` are arbitrarily small, then
`U(λ)(E)` and `U(-λ)(E)` have cofinally many contracting levels for `λ(ϖ) ∈ Z(λ)(E)`. -/
theorem hasCofinalContractingLevels_unipotent
    (hA : HasCofinalUnitProOrder A (WithConv (H →ₐ[R] E))) {l : H →ₐc[R] LaurentPolynomial R}
    {ϖ : 𝒪[E]} {t : Eˣ} (hϖ : ϖ ∈ 𝓂[E]) (ht : (ϖ : E) = t) :
    HasCofinalContractingLevels A (unipotent E l) (unipotent E l.oppositeCocharacter)
      (levi E l).subtype ⟨pointsHom E l t, pointsHom_mem_levi t⟩ :=
  hasCofinalContractingLevels_iff.2 fun _ hU ↦
    let ⟨K, hKc, hK, hKU, hKl⟩ := exists_openSubgroup_forall_isContractingLevel hA l hU
    ⟨K, hKc, hK, hKU, hKl ϖ t hϖ ht⟩

end LocalField

end TauCeti.Cocharacter
