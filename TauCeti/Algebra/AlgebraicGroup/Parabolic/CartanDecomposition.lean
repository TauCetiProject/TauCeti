/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.LocalField
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Parabolic.CompactQuotient
import TauCeti.Algebra.AlgebraicGroup.Parabolic.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Parabolic.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Smooth.IdentityComponent
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Cosets
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.PointTopology.Dynamic
import TauCeti.Topology.Algebra.PointTopology.Dynamic.CartanDecomposition
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# The Cartan decomposition with compact sets over a local field

Let `G` be a smooth affine group over a nonarchimedean local field `E`, which need not be connected,
and let `λ` be a cocharacter of `G` for which both `P(λ)` and `P(-λ)` are parabolic subgroups, with
common Levi subgroup `Z(λ) = P(λ) ∩ P(-λ)`. Then there is a compact subset `C` of `G(E)` with
`G(E) = C Z(λ)(E) C`. More precisely, for a compact open subgroup `K` of `G(E)` call an element `z`
of `Z(λ)(E)` positive if conjugation by `z` maps `K ∩ U(λ)(E)` into itself and conjugation by `z⁻¹`
maps `K ∩ U(-λ)(E)` into itself. Then `G(E) = C Z⁺ C` for the monoid `Z⁺` of positive elements and a
compact set `C`, and `G(E) = S K Z⁺ K S` for a finite set `S`.

If `G` is reductive and `P(λ)` is a minimal parabolic subgroup, then `Z(λ)(E)` is compact modulo its
centre, and this is the Cartan decomposition of `G(E)` up to compact sets. The good maximal compact
subgroups of `G(E)` and the building are not used, and `G` need not be split, unramified or even
reductive. The price is that `C` is not a subgroup. Qualitative results, such as the compactness of
the matrix coefficients of cuspidal representations modulo the centre, need only the weaker form.

It is not enough that `P(λ)` is parabolic. For the group of affine transformations `x ↦ a x + b` of
the line and `λ(t) : x ↦ t x`, the subgroup `P(λ)` is the whole group and `Z(λ)` is the group of
homotheties. Every compact `C` has the property that the translations in `C Z(λ)(E) C` are bounded.
Here `P(-λ) = Z(λ)` is not parabolic.

The proof combines the compactness of `G(E) / P(λ)(E)` and `G(E) / P(-λ)(E)` with
`TauCeti.Topology.Algebra.PointTopology.Dynamic.CartanDecomposition` if `G` is connected. In general
that result is applied to the identity component `G°`, which contains `U(λ)` and `U(-λ)` and whose
rational points have finite index in `G(E)`.

For groups over the valuation ring of `E` there is the exact decomposition
`G(E) = G(𝒪) Z(λ)(E)⁺ G(𝒪)` of
`TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic`.

## Main results

* `BialgHom.exists_isCompact_mul_positiveSubmonoid_mul_eq_univ`: `G(E) = C Z⁺ C` with `C` compact.
* `BialgHom.exists_isCompact_mul_levi_mul_eq_univ`: `G(E) = C Z(λ)(E) C` with `C` compact.
* `BialgHom.exists_finite_mul_positiveSubmonoid_mul_eq_univ`: `G(E) = S K Z⁺ K S` with `S` finite.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Filter Set TauCeti TauCeti.Cocharacter Topology ValuativeRel WithConv
open scoped NNReal Pointwise TauCeti.PointTopology

universe u

namespace BialgHom

section IdentityComponent

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Let `λ` be a cocharacter of the identity component `G°` of `G`. If the subgroup `P(λ)` of `G` is
parabolic, then so is the subgroup `P(λ)` of `G°`. -/
private theorem isParabolic_parabolicDefiningHopfIdeal_of_comp_mkBialgHom [Algebra.Smooth k H]
    {l : H ⧸ (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal →ₐc[k]
      LaurentPolynomial k}
    (hl : HopfIdeal.IsParabolic k (.of k H)
      (parabolicDefiningHopfIdeal (l.comp (Bialgebra.Quotient.mkBialgHom _)))) :
    HopfIdeal.IsParabolic k (.of k _) (parabolicDefiningHopfIdeal l) := by
  have hsmooth : Algebra.Smooth k
      (H ⧸ (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal) :=
    FiniteTypeCommHopfAlgCat.smooth_identityComponent (.of k H)
  set P := parabolicDefiningHopfIdeal (l.comp (Bialgebra.Quotient.mkBialgHom _))
  have hconn := (HopfIdeal.geometricallyConnected_identityComponent (H := .of k H) P).connectedSpace
  -- `P(λ)°` is a parabolic subgroup of `G` contained in `G°`, and it is contained in `P(λ) ∩ G°`
  have hle : HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) ≤
      HopfIdeal.identityComponent (H := .of k H) P :=
    (HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker
      (CommHopfAlgCat.mkQuotient (.of k H) _).hom).trans_eq (CommHopfAlgCat.mkQuotient_ker _ _)
  refine ((HopfIdeal.IsParabolic.identityComponent (H := .of k H) hl).map_of_le hle).of_le ?_
    ((smoothCommHopfAlgProperty_iff _).2 (smooth_quotient_parabolicDefiningHopfIdeal _))
  rw [parabolicDefiningHopfIdeal_eq_map_of_surjective _
    (Bialgebra.Quotient.mkBialgHom_surjective _)]
  exact HopfIdeal.map_mono _ (HopfIdeal.le_identityComponent (H := .of k H) _)

/-- Let `λ` be a cocharacter of the identity component `G°` of `G`, and let `z ∈ G°(k)`. If
conjugation by `z` maps `K ∩ U(λ)(k)` into itself inside `G°(k)`, then it does so inside `G(k)`,
because `U(λ)` lies in `G°`. -/
private theorem forall_mem_inf_unipotent_conj_mem [Algebra.FiniteType k H]
    {l : H ⧸ (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal →ₐc[k]
      LaurentPolynomial k}
    {m : H →ₐc[k] LaurentPolynomial k} (hl : l.comp (Bialgebra.Quotient.mkBialgHom _) = m)
    {K : Subgroup (WithConv (H →ₐ[k] k))} {z : WithConv (H ⧸ _ →ₐ[k] k)}
    (hz : ∀ n ∈ K.comap (mapDomain (Bialgebra.Quotient.mkBialgHom _)) ⊓ unipotent k l,
      z * n * z⁻¹ ∈ K.comap (mapDomain (Bialgebra.Quotient.mkBialgHom _)) ⊓ unipotent k l) :
    ∀ n ∈ K ⊓ unipotent k m, mapDomain (Bialgebra.Quotient.mkBialgHom _) z * n *
      (mapDomain (Bialgebra.Quotient.mkBialgHom _) z)⁻¹ ∈ K ⊓ unipotent k m := by
  subst hl
  rw [unipotent_eq_comap_of_surjective _ (Bialgebra.Quotient.mkBialgHom_surjective _),
    ← Subgroup.comap_inf] at hz
  rintro n ⟨hnK, hn⟩
  have h := identityComponentHopfIdeal_le_unipotentDefiningHopfIdeal
    (l.comp (Bialgebra.Quotient.mkBialgHom _))
  obtain ⟨n, rfl⟩ := CommHopfAlgCat.quotientPointsSubgroup_antitone (.of k H) (.of k k) h
    ((quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := k) _).ge hn)
  have hzn := hz n ⟨hnK, hn⟩
  rw [Subgroup.mem_comap, map_mul, map_mul, map_inv] at hzn
  exact hzn

end IdentityComponent

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [Algebra.Smooth E H]

/-- If `P(λ)` is a parabolic subgroup, then `G(E) = C P(λ)(E)` for a compact set `C`. -/
private theorem exists_isCompact_mul_parabolic_eq_univ {l : H →ₐc[E] LaurentPolynomial E}
    (hl : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l)) :
    ∃ C : Set (WithConv (H →ₐ[E] E)), IsCompact C ∧ C * (parabolic E l : Set _) = univ := by
  have h := HopfIdeal.IsParabolic.compactSpace_quotient_of_isNonarchimedeanLocalField
    (G := .of E H) hl
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ.1 h

variable {l : H →ₐc[E] LaurentPolynomial E}

/-- The case of `exists_isCompact_mul_positiveSubmonoid_mul_eq_univ` in which `G` is connected. -/
private theorem exists_isCompact_mul_positiveSubmonoid_mul_eq_univ_of_connectedSpace
    [ConnectedSpace (PrimeSpectrum H)]
    (hl : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    {K : Subgroup (WithConv (H →ₐ[E] E))} (hKc : IsCompact (K : Set (WithConv (H →ₐ[E] E))))
    (hKo : IsOpen (K : Set (WithConv (H →ₐ[E] E)))) :
    ∃ D : Set (WithConv (H →ₐ[E] E)), IsCompact D ∧
      D * ((K.positiveSubmonoid (unipotent E l) (unipotent E l.oppositeCocharacter)
        (levi E l).subtype).map (levi E l).subtype : Set (WithConv (H →ₐ[E] E))) * D = univ := by
  have : IsReduced H := isReduced_of_smooth E H
  have : IsDomain H := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace E (.of E H)
  obtain ⟨f, hf⟩ := exists_isSeparatingParabolicSemiInvariant l hl.isParabolicOver
  obtain ⟨C, hC, hCP⟩ := exists_isCompact_mul_parabolic_eq_univ hl
  obtain ⟨C', hC', hCP'⟩ := exists_isCompact_mul_parabolic_eq_univ hl'
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let t : Eˣ := Units.mk0 (π : E) (by simpa using hπ.ne_zero)
  have ht : Tendsto (fun n : ℕ ↦ (t : E) ^ n) atTop (𝓝 0) := by
    simpa [t, IsTopologicallyNilpotent] using hπ.isTopologicallyNilpotent_coe
  refine hf.exists_isCompact_mul_positiveSubmonoid_mul_eq_univ
    (v := (algebraMap ℚ≥0 ℝ≥0).toMonoidWithZeroHom.comp
      (normalizedAbsoluteValue E).toMonoidWithZeroHom) (C := C ∪ C'⁻¹)
    (NNReal.isEmbedding_coe.continuous_iff.2 continuous_normalizedAbsoluteValue) (hC.union hC'.inv)
    (univ_subset_iff.1 ?_) (univ_subset_iff.1 ?_) ht
    (hKo.mem_nhds K.one_mem) (hKc.inter_right l.isClosed_unipotent)
    (hKc.inter_right l.oppositeCocharacter.isClosed_unipotent)
  · rw [← hCP]
    exact mul_subset_mul_right subset_union_left
  · rw [← inv_univ, ← hCP', mul_inv_rev, inv_coe_set]
    exact mul_subset_mul_left subset_union_right

/-- **Cartan decomposition with compact sets and positive elements.** Let `λ` be a cocharacter of a
smooth affine group `G` over a nonarchimedean local field `E` such that `P(λ)` and `P(-λ)` are
parabolic subgroups, and let `K` be a compact open subgroup of `G(E)`. There is a compact subset
`D` of `G(E)` such that every element of `G(E)` is a product `a z b` with `a, b ∈ D` and an element
`z` of `Z(λ)(E)` that is positive for `K`. -/
theorem exists_isCompact_mul_positiveSubmonoid_mul_eq_univ
    (hl : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    {K : Subgroup (WithConv (H →ₐ[E] E))} (hKc : IsCompact (K : Set (WithConv (H →ₐ[E] E))))
    (hKo : IsOpen (K : Set (WithConv (H →ₐ[E] E)))) :
    ∃ D : Set (WithConv (H →ₐ[E] E)), IsCompact D ∧
      D * ((K.positiveSubmonoid (unipotent E l) (unipotent E l.oppositeCocharacter)
        (levi E l).subtype).map (levi E l).subtype : Set (WithConv (H →ₐ[E] E))) * D = univ := by
  let I₀ := HopfAlgebra.identityComponentHopfIdeal (k := E) (H := H)
  let φ : H →ₐc[E] H ⧸ I₀.toIdeal := Bialgebra.Quotient.mkBialgHom I₀.toIdeal
  let l₀ := (HopfAlgebra.identityComponentHomEquiv H (LaurentPolynomial E)).symm l
  have hφ : Function.Surjective φ := Bialgebra.Quotient.mkBialgHom_surjective _
  have hl₀ : l₀.comp φ = l := HopfAlgebra.identityComponentHomEquiv_symm_comp_mkBialgHom l
  have hl₀' : l₀.oppositeCocharacter.comp φ = l.oppositeCocharacter := by
    rw [← oppositeCocharacter_comp, hl₀]
  have hsmooth : Algebra.Smooth E (H ⧸ I₀.toIdeal) :=
    FiniteTypeCommHopfAlgCat.smooth_identityComponent (.of E H)
  have hconn : ConnectedSpace (PrimeSpectrum (H ⧸ I₀.toIdeal)) :=
    HopfAlgebra.connectedSpace_quotient_identityComponentHopfIdeal
  let ψ : WithConv (H ⧸ I₀.toIdeal →ₐ[E] E) →* WithConv (H →ₐ[E] E) := φ.mapDomain
  have hψ : IsClosedEmbedding ψ := BialgHom.isClosedEmbedding_mapDomain_of_surjective hφ
  obtain ⟨D, hD, hDu⟩ := exists_isCompact_mul_positiveSubmonoid_mul_eq_univ_of_connectedSpace
    (isParabolic_parabolicDefiningHopfIdeal_of_comp_mkBialgHom (l := l₀) (hl₀ ▸ hl))
    (isParabolic_parabolicDefiningHopfIdeal_of_comp_mkBialgHom (hl₀' ▸ hl'))
    (K := K.comap ψ) (hψ.isCompact_preimage hKc) (hKo.preimage hψ.continuous)
  have hfin : ψ.range.FiniteIndex :=
    FiniteTypeCommHopfAlgCat.finiteIndex_identityComponentPoints (.of E H)
  have hfin' : CompactSpace (WithConv (H →ₐ[E] E) ⧸ ψ.range) := inferInstance
  obtain ⟨C, hC, hCu⟩ := QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ.1 hfin'
  refine ⟨ψ '' D ∪ C * ψ '' D, (hD.image hψ.continuous).union
    (hC.mul (hD.image hψ.continuous)), eq_univ_of_forall fun g ↦ ?_⟩
  obtain ⟨c, hc, _, ⟨g, rfl⟩, rfl⟩ := hCu.ge (mem_univ g)
  obtain ⟨_, ⟨a, ha, _, ⟨z, hz, rfl⟩, rfl⟩, b, hb, rfl⟩ := hDu.ge (mem_univ g)
  have hzl : ψ z ∈ levi E l := hl₀ ▸ mapDomain_mem_levi φ l₀ z.property
  rw [SetLike.mem_coe, Subgroup.mem_positiveSubmonoid_iff] at hz
  refine ⟨_, mul_mem_mul (.inr (mul_mem_mul hc (mem_image_of_mem ψ ha))) ⟨⟨ψ z, hzl⟩, ?_, rfl⟩, _,
    .inl (mem_image_of_mem ψ hb), by simp [mul_assoc]⟩
  refine Subgroup.mem_positiveSubmonoid_iff.2
    ⟨forall_mem_inf_unipotent_conj_mem hl₀ hz.1, ?_⟩
  simpa only [Subgroup.subtype_apply, map_inv, inv_inv] using
    forall_mem_inf_unipotent_conj_mem hl₀' (K := K) (z := (z : WithConv _)⁻¹) (by
      simpa only [Subgroup.subtype_apply, inv_inv] using hz.2)

/-- **Cartan decomposition with compact sets.** Let `λ` be a cocharacter of a smooth affine group
`G` over a nonarchimedean local field `E` such that `P(λ)` and `P(-λ)` are parabolic subgroups.
Then `G(E) = D Z(λ)(E) D` for a compact subset `D` of `G(E)`. -/
theorem exists_isCompact_mul_levi_mul_eq_univ
    (hl : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l.oppositeCocharacter)) :
    ∃ D : Set (WithConv (H →ₐ[E] E)), IsCompact D ∧ D * (levi E l : Set _) * D = univ := by
  obtain ⟨K, -, hKc, hKo, -⟩ :=
    l.exists_hasIwahoriFactorization_forall_isStrictlyPositive (E := E) univ_mem
  obtain ⟨D, hD, h⟩ := exists_isCompact_mul_positiveSubmonoid_mul_eq_univ hl hl' hKc hKo
  refine ⟨D, hD, univ_subset_iff.1 (h.ge.trans (mul_subset_mul_right (mul_subset_mul_left ?_)))⟩
  rintro _ ⟨z, -, rfl⟩
  exact z.property

/-- **Cartan decomposition up to finitely many translates.** Let `λ` be a cocharacter of a smooth
affine group `G` over a nonarchimedean local field `E` such that `P(λ)` and `P(-λ)` are parabolic
subgroups, and let `K` be a compact open subgroup of `G(E)`. There is a finite subset `S` of `G(E)`
such that every element of `G(E)` lies in a double coset `s K z K s'` with `s, s' ∈ S` and an
element `z` of `Z(λ)(E)` that is positive for `K`. -/
theorem exists_finite_mul_positiveSubmonoid_mul_eq_univ
    (hl : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolic E (.of E H) (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    {K : Subgroup (WithConv (H →ₐ[E] E))} (hKc : IsCompact (K : Set (WithConv (H →ₐ[E] E))))
    (hKo : IsOpen (K : Set (WithConv (H →ₐ[E] E)))) :
    ∃ S : Set (WithConv (H →ₐ[E] E)), S.Finite ∧
      S * ((K : Set (WithConv (H →ₐ[E] E))) * ((K.positiveSubmonoid (unipotent E l)
        (unipotent E l.oppositeCocharacter) (levi E l).subtype).map (levi E l).subtype :
          Set (WithConv (H →ₐ[E] E))) * (K : Set (WithConv (H →ₐ[E] E)))) * S = univ := by
  obtain ⟨D, hD, h⟩ := exists_isCompact_mul_positiveSubmonoid_mul_eq_univ hl hl' hKc hKo
  obtain ⟨F, hF, hDF⟩ := Subgroup.exists_finite_list_prod_subset_mul_of_isCompact hKo
    (l := [D]) (by simpa)
  obtain ⟨F', hF', hDF'⟩ := Subgroup.exists_finite_list_prod_subset_mul_of_isCompact hKo
    (l := [D⁻¹]) (by simpa using hD.inv)
  rw [List.prod_singleton] at hDF hDF'
  have hDF'' : D ⊆ F'⁻¹ * (K : Set (WithConv (H →ₐ[E] E))) := by
    simpa only [mul_inv_rev, inv_coe_set, inv_inv] using inv_subset_inv.2 hDF'
  refine ⟨F'⁻¹ ∪ F, hF'.inv.union hF, univ_subset_iff.1 (h.ge.trans ?_)⟩
  refine (mul_subset_mul (mul_subset_mul_right hDF'') hDF).trans ?_
  simp only [← mul_assoc]
  gcongr
  exacts [subset_union_left, subset_union_right]

end BialgHom
