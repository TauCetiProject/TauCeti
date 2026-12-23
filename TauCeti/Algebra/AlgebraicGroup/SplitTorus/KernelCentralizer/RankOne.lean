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
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer.IdentityComponent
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
* `TauCeti.SplitMaximalTorus.`
  `weylGroup_restrict_identityComponent_centralizerKerHopfIdeal_eq_centralizerKerWeylGroup`: this
  image is the Weyl group of `T` in `G'`.
* `TauCeti.SplitMaximalTorus.`
  `nonempty_fppfHomogeneousQuotient_identityComponent_centralizerKerHopfIdeal_iso_projectiveLine`:
  for every Borel subgroup `B` of `G'`, the quotient `G'/B` is the projective line.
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

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ} (T : SplitMaximalTorus k H.obj r)

section Root

variable {α : ULift.{u} (Fin r) →₀ ℤ} (hH : reductiveCommHopfAlgProperty k H)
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
    (T.not_torusCommHopfAlgProperty_quotient_identityComponent_centralizerKerHopfIdeal hα) _)

/-- **The Weyl image of the centralizer of the kernel of a root has order two.** The rational points
of the normalizer of `T` that centralize `ker α` act on the characters of `T` in exactly two
ways. -/
theorem card_centralizerKerWeylGroup : Nat.card (T.centralizerKerWeylGroup α) = 2 := by
  refine le_antisymm ?_ ((T.one_lt_card_weylGroup_restrict hH hα).trans_le
    (Subgroup.card_le_of_le (T.weylGroup_restrict_le_centralizerKerWeylGroup α _
      (T.centralizerKerHopfIdeal α).le_identityComponent)))
  have h := T.enatCard_centralizerKerWeylGroup_le_two α
  rw [ENat.card_eq_coe_natCard] at h
  exact_mod_cast h

/-- The Weyl group of `T` in the identity component `G'` of `Z_G(ker α)` is the whole image of the
rational points of `N_G(T) ∩ Z_G(ker α)` in the Weyl group of `G`. -/
theorem weylGroup_restrict_identityComponent_centralizerKerHopfIdeal_eq_centralizerKerWeylGroup :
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
theorem
    nonempty_fppfHomogeneousQuotient_identityComponent_centralizerKerHopfIdeal_iso_projectiveLine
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
  rw [T.weylGroup_restrict_identityComponent_centralizerKerHopfIdeal_eq_centralizerKerWeylGroup
    hH hα]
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
