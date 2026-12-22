/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Reductive.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Reductive.RankOne

/-!
# The rank-one subgroup of a root

Let `G` be a reductive group over an algebraically closed field of characteristic zero, `T` a split
maximal torus and `α` a root, that is, a nontrivial weight of `T` on the Lie algebra of `G`. Let
`G'` be the identity component of the centralizer of the scheme-theoretic kernel of `α`
(`TauCeti.SplitMaximalTorus.centralizerKerHopfIdeal`). It is a reductive group that contains `T`,
and it is not a torus because its Lie algebra contains the root space of `α`. An element of the
normalizer of `T` that centralizes `ker α` acts on the characters of `T` in at most two ways, so
`G'` is a reductive group of semisimple rank one: its Weyl group has order two and its flag variety
is the projective line.

The nontrivial element of the Weyl group of `G'` is the reflection in `α`. It sends `α` to `-α`,
so `-α` is again a root, and its root space has the dimension of the root space of `α`.

The order on Hopf ideals reverses inclusion of closed subgroups: `I ≤ T.definingIdeal` says that
the closed subgroup cut out by `I` contains `T`.

## Main results

* `TauCeti.SplitMaximalTorus.card_centralizerKerWeylGroup`: the normalizer points of `T` that
  centralize `ker α` have a Weyl image of order two.
* `TauCeti.SplitMaximalTorus.weylGroup_restrict_identityComponent_centralizerKerHopfIdeal`: this
  image is the Weyl group of `T` in `G'`.
* `TauCeti.SplitMaximalTorus.`
  `nonempty_fppfHomogeneousQuotient_identityComponent_centralizerKerHopfIdeal_iso`: for every Borel
  subgroup `B` of `G'`, the quotient `G'/B` is the projective line.
* `TauCeti.SplitMaximalTorus.exists_mem_centralizerKerWeylGroup_reflection`: every root has a
  reflection `χ ↦ χ - c χ • α` with `c α = 2` in the Weyl group.
* `TauCeti.SplitMaximalTorus.inv_mem_nontrivialAdjointWeights_iff`: the roots are closed under
  negation, written multiplicatively as `χ ↦ χ⁻¹`.
* `TauCeti.SplitMaximalTorus.finrank_adjointWeightSpace_inv`: the root spaces of a root and of its
  negative have the same dimension.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* J. S. Milne, *Algebraic Groups* (online notes, v2.00), Lemmas 21.41 and 21.42.
-/

public section

open CategoryTheory AlgebraicGeometry WithConv Multiplicative

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  (T : SplitMaximalTorus k H.obj r) (α : ULift.{u} (Fin r) →₀ ℤ)

/-- The identity component of the centralizer of the kernel of a character contains the torus. -/
theorem identityComponent_centralizerKerHopfIdeal_le_definingIdeal :
    (T.centralizerKerHopfIdeal α).identityComponent ≤ T.definingIdeal :=
  HopfIdeal.identityComponent_le_of_le (T.centralizerKerHopfIdeal_le_definingIdeal α)
    (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient).geometricallyConnected

/-- Every automorphism of the character lattice induced by a point of a closed subgroup of the
centralizer of `ker α` lies in the Weyl image of that centralizer. -/
theorem weylGroup_restrict_le_centralizerKerWeylGroup {I : HopfIdeal k H}
    (hI : I ≤ T.definingIdeal) (hle : T.centralizerKerHopfIdeal α ≤ I) :
    BialgHom.weylGroup (T.restrict I hI).coordinateMap.hom (T.restrict I hI).surjective ≤
      T.centralizerKerWeylGroup α := by
  intro w hw
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).mp hw
  let q := (CommHopfAlgCat.mkQuotient H.obj I).hom
  have hgT : T.coordinateMap.hom.toAlgHom.comp
      (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q g)⁻¹) =
      (MonoidAlgebra.domCongr k k w).toAlgHom.comp T.coordinateMap.hom.toAlgHom := by
    have hq : (T.restrict I hI).coordinateMap.hom.toAlgHom.comp q.toAlgHom =
        T.coordinateMap.hom.toAlgHom := AlgHom.ext fun x ↦ T.restrict_coordinateMap_mk I hI x
    rw [← map_inv, ← hq, AlgHom.comp_assoc, BialgHom.comp_pointConjugationAlgHom_mapDomain,
      ← AlgHom.comp_assoc, hg, AlgHom.comp_assoc]
  rw [mem_centralizerKerWeylGroup_iff]
  refine ⟨⟨_, BialgHom.mem_normalizerPoints_of_comp_eq _ T.surjective _ w hgT⟩, ?_,
    BialgHom.normalizerCharacterHom_of_comp_eq _ T.surjective _ w hgT⟩
  rw [centralizerKerNormalizerPoints, Subgroup.mem_subgroupOf]
  refine CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hle _
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦ ?_)
  exact (BialgHom.mapDomain_apply_apply q g x).trans <|
    (congrArg g.ofConv ((CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj I x).mpr hx)).trans
    (map_zero _)

variable {α} in
/-- The identity component of `Z_G(ker α)` is not a torus when `α` is a root: its Lie algebra
contains the root space of `α`, on which the maximal torus `T` acts nontrivially. -/
private theorem not_torus_quotient_identityComponent_centralizerKerHopfIdeal
    (hα : ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ¬ torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H
      (T.centralizerKerHopfIdeal α).identityComponent) := by
  intro htorus
  have hT : HopfIdeal.IsMaximalTorus k H.obj T.definingIdeal :=
    HopfIdeal.isMaximalTorus_of_baseChange _ _ (Iso.refl _)
      (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient) (HopfIdeal.map_id _)
      (T.isMaximalTorus_geometricFiber (AlgebraicClosure k))
  -- By maximality the identity component would be `T`, which centralizes `T`.
  have hle : BialgHom.centralizerHopfIdeal T.coordinateMap.hom ≤
      (T.centralizerKerHopfIdeal α).identityComponent := by
    refine le_trans ?_ (((HopfIdeal.isMaximalTorus_iff _ _ _).mp hT).2 _ htorus
      (T.identityComponent_centralizerKerHopfIdeal_le_definingIdeal α))
    rw [T.definingIdeal_def]
    exact BialgHom.centralizerHopfIdeal_le_kerOfSurjective _ T.surjective
  obtain ⟨hα1, hne⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxLie := (T.cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerHopfIdeal_iff α x).mpr
    (Submodule.mem_iSup_of_mem 1 (by rwa [one_smul]))
  rw [← HopfIdeal.lieSubalgebra_identityComponent] at hxLie
  have hx1 := (BialgHom.cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_iff _ x).mp
    (HopfIdeal.lieSubalgebra_antitone hle hxLie)
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let : DecidableEq (SplitTorus.characterGroup (ULift.{u} (Fin r))) := Classical.decEq _
  exact hx0 (Submodule.disjoint_def.mp
    ((Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep
      |>.pairwiseDisjoint hα1) x hx hx1)

variable [IsAlgClosed k] [CharZero k]

section Root

variable {α} (hH : reductiveCommHopfAlgProperty k H)
  (hα : ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
include hH hα

/-- `T`, viewed in the identity component of `Z_G(ker α)`, has a Weyl group with at least two
elements. -/
private theorem one_lt_card_weylGroup_restrict :
    1 < Nat.card (BialgHom.weylGroup (T.restrict _
      (T.identityComponent_centralizerKerHopfIdeal_le_definingIdeal α)).coordinateMap.hom
      (T.restrict _
        (T.identityComponent_centralizerKerHopfIdeal_le_definingIdeal α)).surjective) := by
  have hred := hH.identityComponent_centralizerHopfIdeal (T.kerCoordinateMap α)
  rw [← centralizerKerHopfIdeal_def] at hred
  exact Finite.one_lt_card_iff_nontrivial.mpr (hred.nontrivial_weylGroup
    (T.not_torus_quotient_identityComponent_centralizerKerHopfIdeal hα) _)

/-- **The Weyl group of the centralizer of the kernel of a root has order two.** The rational points
of the normalizer of `T` that centralize `ker α` act on the characters of `T` in exactly two
ways. -/
theorem card_centralizerKerWeylGroup : Nat.card (T.centralizerKerWeylGroup α) = 2 := by
  refine le_antisymm ?_ ((T.one_lt_card_weylGroup_restrict hH hα).trans_le
    (Subgroup.card_le_of_le (T.weylGroup_restrict_le_centralizerKerWeylGroup α _
      (T.centralizerKerHopfIdeal α).le_identityComponent)))
  have h := T.enatCard_centralizerKerWeylGroup_le_two α
  rw [ENat.card_eq_coe_natCard] at h
  exact_mod_cast h

/-- The Weyl group of `T` in the identity component `G'` of `Z_G(ker α)` is the whole image of
`Z_G(ker α)` in the Weyl group of `G`. -/
theorem weylGroup_restrict_identityComponent_centralizerKerHopfIdeal :
    BialgHom.weylGroup (T.restrict _
      (T.identityComponent_centralizerKerHopfIdeal_le_definingIdeal α)).coordinateMap.hom
      (T.restrict _
        (T.identityComponent_centralizerKerHopfIdeal_le_definingIdeal α)).surjective =
      T.centralizerKerWeylGroup α :=
  Subgroup.eq_of_le_of_card_ge (T.weylGroup_restrict_le_centralizerKerWeylGroup α _
      (T.centralizerKerHopfIdeal α).le_identityComponent)
    ((T.card_centralizerKerWeylGroup hH hα).trans_le (T.one_lt_card_weylGroup_restrict hH hα))

/-- **The flag variety of the rank-one subgroup of a root is the projective line.** Let `G'` be the
identity component of the centralizer of the kernel of a root `α`. For every Borel subgroup `B` of
`G'`, the fppf homogeneous quotient `G'/B` is represented by the projective line `ℙ(k²)`. -/
theorem nonempty_fppfHomogeneousQuotient_identityComponent_centralizerKerHopfIdeal_iso
    {B : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H
      (T.centralizerKerHopfIdeal α).identityComponent)}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient H
      (T.centralizerKerHopfIdeal α).identityComponent) B) :
    Nonempty (CommHopfAlgCat.fppfHomogeneousQuotient (FiniteTypeCommHopfAlgCat.quotient H
        (T.centralizerKerHopfIdeal α).identityComponent).obj B ≅
      CommAlgCat.pointsSheaf
        (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))))) := by
  have hred := hH.identityComponent_centralizerHopfIdeal (T.kerCoordinateMap α)
  rw [← centralizerKerHopfIdeal_def] at hred
  refine hred.nonempty_fppfHomogeneousQuotient_iso_projectiveLine
    (T.restrict _ (T.identityComponent_centralizerKerHopfIdeal_le_definingIdeal α)) ?_ hB
  rw [T.weylGroup_restrict_identityComponent_centralizerKerHopfIdeal hH hα]
  exact T.card_centralizerKerWeylGroup hH hα

/-- **Every root has a reflection.** For a root `α` there are an element `w` of the Weyl group,
given by a normalizer point that centralizes `ker α`, and an additive map `c` from the characters
of `T` to the integers with `c α = 2` and `w χ = χ - c χ • α` for every character `χ`. -/
theorem exists_mem_centralizerKerWeylGroup_reflection :
    ∃ w ∈ T.centralizerKerWeylGroup α, ∃ c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ,
      c α = 2 ∧ ∀ χ : ULift.{u} (Fin r) →₀ ℤ, (w (ofAdd χ)).toAdd = χ - c χ • α := by
  have : Nontrivial (T.centralizerKerWeylGroup α) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [T.card_centralizerKerWeylGroup hH hα]; decide)
  obtain ⟨w, hw⟩ := exists_ne (1 : T.centralizerKerWeylGroup α)
  exact ⟨w, w.property, (T.existsUnique_reflection_of_mem_centralizerKerWeylGroup α w.property
    fun h ↦ hw (Subtype.ext h)).exists⟩

end Root

variable (hH : reductiveCommHopfAlgProperty k H)
include hH

/-- An element of the Weyl group sends the root `χ` to its inverse. -/
private theorem exists_mem_weylGroup_apply_eq_inv
    {χ : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hχ : χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective, w χ = χ⁻¹ := by
  let α : ULift.{u} (Fin r) →₀ ℤ := toAdd (α := ULift.{u} (Fin r) →₀ ℤ) χ
  obtain ⟨w, hw, c, hc, h⟩ := T.exists_mem_centralizerKerWeylGroup_reflection (α := α) hH hχ
  have hneg : α - c α • α = -α := by rw [hc, two_smul, sub_add_cancel_left]
  exact ⟨w, T.centralizerKerWeylGroup_le_weylGroup α hw, toAdd.injective ((h α).trans hneg)⟩

/-- **The roots of a reductive group are closed under negation**: the inverse of a character `χ` of
the split maximal torus is a nontrivial adjoint weight exactly when `χ` is one. -/
theorem inv_mem_nontrivialAdjointWeights_iff
    {χ : SplitTorus.characterGroup (ULift.{u} (Fin r))} :
    χ⁻¹ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↔
      χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  have key {ψ : SplitTorus.characterGroup (ULift.{u} (Fin r))}
      (hψ : ψ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      ψ⁻¹ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
    obtain ⟨w, hw, hwψ⟩ := T.exists_mem_weylGroup_apply_eq_inv hH hψ
    exact hwψ ▸ (BialgHom.mem_nontrivialAdjointWeights_apply_iff_of_mem_weylGroup _ _ hw _).mpr hψ
  exact ⟨fun h ↦ inv_inv χ ▸ key h, key⟩

/-- **The weight spaces of `χ` and `χ⁻¹` on the Lie algebra of a reductive group have the same
dimension**, for every character `χ` of the split maximal torus. In additive notation for
characters, these are the weight spaces of `α` and `-α`. -/
theorem finrank_adjointWeightSpace_inv (χ : SplitTorus.characterGroup (ULift.{u} (Fin r))) :
    Module.finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom χ⁻¹) =
      Module.finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom χ) := by
  by_cases hχ : χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
  · obtain ⟨w, hw, hwχ⟩ := T.exists_mem_weylGroup_apply_eq_inv hH hχ
    exact hwχ ▸ BialgHom.finrank_adjointWeightSpace_apply_of_mem_weylGroup _ _ hw _
  · by_cases h1 : χ = 1
    · rw [h1, inv_one]
    · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h1 hχ,
        Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights
          (inv_ne_one.mpr h1) ((T.inv_mem_nontrivialAdjointWeights_iff hH).not.mpr hχ)]

end TauCeti.SplitMaximalTorus
