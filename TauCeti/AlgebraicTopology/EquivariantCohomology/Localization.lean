/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Module
public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.EquivariantCohomology.Basic
public import TauCeti.Topology.Algebra.GroupAction.SubMulAction
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Topology.Algebra.GroupAction.CharacterAverage
import TauCeti.Topology.VectorBundle.Associated.Circle.Cover

/-!
# The localization theorem in equivariant cohomology

Let `G` be a compact abelian topological group, such as a torus `(S¹)^ι`, acting continuously on a
compact Hausdorff space `M`, and let `H_G^*(M; k)` be its equivariant cohomology
(`TauCeti.EquivariantCohomology`), an algebra over the even cohomology ring `⨁ i, H²ⁱ(BG; k)` of the
classifying space. A **weight** is a continuous character `χ : G → U(1)`; the group of weights is
written additively. The class of `χ` is the image in `H²(BG; k)` of the first Chern class of the
line `EG ×_χ ℂ` (`TauCeti.EquivariantCohomology.weight`), and
`TauCeti.EquivariantCohomology.nonzeroWeights` is the multiplicative set of products of classes of
nonzero weights.

This file proves the localization theorem of Atiyah–Bott and Quillen: if the fixed locus `M^G` is an
equivariant deformation retract of an invariant open neighbourhood, then the restriction

`H_G^*(M; k) → H_G^*(M^G; k)`

becomes an isomorphism once the nonzero weights are inverted
(`TauCeti.EquivariantCohomology.bijective_localizedModule_map_fixedPoints`). The target is the
cohomology ring of `BG × M^G` (`TauCeti.EquivariantCohomology.equivProdOfTrivial`). The coefficients
`k` are arbitrary, for instance `ℚ`.

The proof has three steps.

* **A finite cover.** Let `V ⊆ M` be an invariant open set containing `M^G`. The stabilizer of a
  point outside `V` is a proper closed subgroup of `G`, hence is annihilated by a nonzero weight. By
  compactness, finitely many functions `Fⱼ : M → ℂ` of nonzero weights `χⱼ` have no common zero
  outside `V` (`IsCompact.exists_finset_ne_one_smul_eq_mul_ne_zero`).
* **Comparison with `V`.** The class of `χⱼ` vanishes in the equivariant cohomology of
  `{Fⱼ ≠ 0}`, so the product of these classes kills the kernel and the cokernel of
  `H_G^*(M; k) → H_G^*(V; k)`
  (`TauCeti.EquivariantCohomology.exists_mem_nonzeroWeights_smul_eq_zero_and_exists_map_eq_smul`).
  This map is therefore bijective after localization.
* **Comparison of `V` with `M^G`.** The deformation retraction makes `H_G^*(V; k) → H_G^*(M^G; k)`
  bijective before localization.

If `M^G` is empty, the first two steps with `V = ∅` show that the localization of `H_G^*(M; k)` is
zero.

The localized modules can vanish for a reason that has nothing to do with `M`: if the class of some
nonzero weight is nilpotent in `H²(BG; k)`, then `0` is one of the products that are inverted. This
happens for a nontrivial finite group `G` and `k = ℚ`, since the class of a weight of finite order
is torsion.

## Main definitions

* `TauCeti.EquivariantCohomology.weight k`: the class of a weight, as an additive homomorphism to
  `⨁ i, H²ⁱ(BG; k)`.
* `TauCeti.EquivariantCohomology.nonzeroWeights G k`: the products of classes of nonzero weights.

## Main results

In the namespace `TauCeti.EquivariantCohomology`:

* `exists_mem_nonzeroWeights_smul_eq_zero_and_exists_map_eq_smul`: a product of nonzero weights
  kills the kernel and the cokernel of the restriction to an invariant open neighbourhood of the
  fixed locus.
* `bijective_localizedModule_map_subtype`: this restriction is bijective after localization at the
  nonzero weights.
* `bijective_localizedModule_map_fixedPoints`: the localization theorem.
* `subsingleton_localizedModule_of_forall_exists_smul_ne`: without fixed points the localization is
  zero.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, Chapter III.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap DirectSum MonoidalCategory TauCeti.AssociatedBundle

namespace TauCeti.EquivariantCohomology

/-! ### Weights -/

section Weight

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (k : Type) [CommRing k]

/-- The **class of a weight** in the cohomology of the classifying space: the homomorphism from the
group of continuous characters `χ : G → U(1)`, written additively, to the even cohomology ring of
`BG`, sending `χ` to the image in `H²(BG; k)` of the first Chern class of the line `EG ×_χ ℂ`. -/
def weight : Additive (G →ₜ* Circle) →+ EvenClassifyingCohomology G k :=
  (DirectSum.of (fun i ↦ ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) (2 * i) : Type)) 1).comp
    (((TopCat.of (MilnorClassifyingSpace G)).singularCohomologyBaseChange
      (Int.castRingHom k) 2).toAddMonoidHom.comp
      (((TopCat.of (MilnorClassifyingSpace G)).uliftIntegralCohomologyEquiv 2 : _ →+ _).comp
        (PrincipalBundle.characterFirstChernClassHom (MilnorBundleFiber G))))

/-- The class of the weight `χ` is the first Chern class of the line `EG ×_χ ℂ`, read with
coefficients in `k`, in the summand of index `1` of the even cohomology ring. -/
theorem weight_ofMul (χ : G →ₜ* Circle) :
    weight k (.ofMul χ) =
      DirectSum.of (fun i ↦ ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) (2 * i) : Type)) 1
        ((TopCat.of (MilnorClassifyingSpace G)).singularCohomologyBaseChange (Int.castRingHom k) 2
          ((TopCat.of (MilnorClassifyingSpace G)).uliftIntegralCohomologyEquiv 2
            (PrincipalBundle.characterFirstChernClass (MilnorBundleFiber G) χ))) := by
  rw [← toMul_ofMul χ, ← PrincipalBundle.characterFirstChernClassHom_apply]
  rfl

variable (G) in
/-- The multiplicative set of products of classes of nonzero weights in the even cohomology ring of
`BG`. -/
def nonzeroWeights : Submonoid (EvenClassifyingCohomology G k) :=
  Submonoid.closure (weight k '' {χ | χ ≠ 0})

variable {k} in
/-- The class of a nonzero weight is one of the inverted classes. -/
theorem weight_mem_nonzeroWeights {χ : Additive (G →ₜ* Circle)} (hχ : χ ≠ 0) :
    weight k χ ∈ nonzeroWeights G k :=
  Submonoid.subset_closure ⟨χ, hχ, rfl⟩

end Weight

/-! ### The restriction to a neighbourhood of the fixed locus -/

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
  (k : Type) [CommRing k]

/-- The class of a weight vanishes in the equivariant cohomology of a space over which the first
Chern class of its line vanishes. -/
private theorem singularCohomologyAlgHom_projHom_weight_eq_zero {U : Type} [TopologicalSpace U]
    [MulAction G U] [ContinuousSMul G U] {χ : G →ₜ* Circle}
    (h : TopCat.singularCohomologyMap (projHom G (MilnorBundleFiber G) U) 2
      (PrincipalBundle.characterFirstChernClass (MilnorBundleFiber G) χ) = 0) :
    TopCat.singularCohomologyAlgHom (projHom G (MilnorBundleFiber G) U)
      ((TopCat.of (MilnorClassifyingSpace G)).evenSingularCohomologyInclusion
        (weight k (.ofMul χ))) = 0 := by
  rw [weight_ofMul, TopCat.evenSingularCohomologyInclusion_of]
  refine (TopCat.singularCohomologyAlgHom_of _ _).trans ?_
  rw [← TopCat.singularCohomologyBaseChange_naturality,
    ← TopCat.uliftIntegralCohomologyEquiv_naturality, h, map_zero, map_zero, map_zero]

variable [CompactSpace G] [CompactSpace M] [T2Space M]

/-- **Nonzero weights kill the kernel and cokernel of the restriction to a neighbourhood of the
fixed locus.** Let a compact abelian group `G` act continuously on a compact Hausdorff space `M`,
and let `V ⊆ M` be an invariant open set containing every fixed point. Then a single product `s`
of classes of nonzero weights kills the kernel and the cokernel of the restriction
`H_G^*(M; k) → H_G^*(V; k)`. -/
theorem exists_mem_nonzeroWeights_smul_eq_zero_and_exists_map_eq_smul (V : SubMulAction G M)
    (hV : IsOpen (V : Set M)) (hfix : SubMulAction.fixedPoints G M ≤ V) :
    ∃ s ∈ nonzeroWeights G k,
      (∀ y, map k V.subtype continuous_subtypeVal y = 0 → s • y = 0) ∧
      ∀ z, ∃ y, map k V.subtype continuous_subtypeVal y = s • z := by
  -- On the compact complement of `V`, finitely many functions of nonzero weights have no common
  -- zero.
  obtain ⟨t, χ, F, hχ, hFχ, hcover⟩ :=
    hV.isClosed_compl.isCompact.exists_finset_ne_one_smul_eq_mul_ne_zero (A := G) fun x hx ↦ by
      by_contra! h
      exact hx (hfix (SubMulAction.mem_fixedPoints.2 h))
  -- The class of each weight vanishes over the open set where its function does not.
  obtain ⟨U, hUemb, hU, hzero⟩ :=
    PrincipalBundle.exists_subMulAction_singularCohomologyMap_characterFirstChernClass_eq_zero
      (MilnorBundleFiber G) χ (F := fun x ↦ F x) (l := t.toList) (fun x _ ↦ (F x).continuous)
      fun x hx ↦ hFχ x (Finset.mem_toList.1 hx)
  have hl (v : M) (hv : v ∉ Set.range V.subtype) : ∃ x ∈ t.toList, v ∈ Set.range (U x).subtype := by
    obtain ⟨x, hx, hxv⟩ := hcover v fun h ↦ hv ⟨⟨v, h⟩, rfl⟩
    exact ⟨x, Finset.mem_toList.2 hx, ⟨v, by
      rw [← SetLike.mem_coe, hU x (Finset.mem_toList.2 hx)]; exact hxv⟩, rfl⟩
  have hc (x : M) (hx : x ∈ t.toList) :=
    singularCohomologyAlgHom_projHom_weight_eq_zero k (hzero x hx)
  -- The product of the weights, included in the whole cohomology ring of `BG`.
  have hprod : (TopCat.of (MilnorClassifyingSpace G)).evenSingularCohomologyInclusion
      (t.toList.map fun x ↦ weight k (.ofMul (χ x))).prod =
      (t.toList.map fun x ↦ (TopCat.of (MilnorClassifyingSpace G)).evenSingularCohomologyInclusion
        (weight k (.ofMul (χ x)))).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  refine ⟨(t.toList.map fun x ↦ weight k (.ofMul (χ x))).prod, ?_, fun y hy ↦ ?_, fun z ↦ ?_⟩
  · refine Submonoid.list_prod_mem _ fun c hc ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    exact weight_mem_nonzeroWeights (by simpa using hχ x (Finset.mem_toList.1 hx))
  · refine (equivBorel G M k).injective ?_
    rw [Algebra.smul_def, map_mul, equivBorel_algebraMap, map_zero, hprod]
    refine singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero (fun x ↦ (U x).subtype) hUemb
      V.subtype hV.isOpenEmbedding_subtypeVal hl hc ?_
    exact (equivBorel_map V.subtype continuous_subtypeVal y).symm.trans (by rw [hy, map_zero])
  · obtain ⟨y, hy⟩ := exists_singularCohomologyAlgHom_totalSpaceMap_eq_mul
      (fun x ↦ (U x).subtype) hUemb V.subtype hV.isOpenEmbedding_subtypeVal hl hc
      (equivBorel G V k z)
    refine ⟨(equivBorel G M k).symm y, (equivBorel G V k).injective ?_⟩
    refine (equivBorel_map V.subtype continuous_subtypeVal _).trans ?_
    rw [AlgEquiv.apply_symm_apply, Algebra.smul_def, map_mul, equivBorel_algebraMap, hprod]
    exact hy

/-- **The restriction to a neighbourhood of the fixed locus is an isomorphism after inverting the
nonzero weights.** Let a compact abelian group `G` act continuously on a compact Hausdorff space
`M`, and let `V ⊆ M` be an invariant open set containing every fixed point. Then the restriction
`H_G^*(M; k) → H_G^*(V; k)` becomes bijective after localization at the nonzero weights. -/
theorem bijective_localizedModule_map_subtype (V : SubMulAction G M) (hV : IsOpen (V : Set M))
    (hfix : SubMulAction.fixedPoints G M ≤ V) :
    Function.Bijective (LocalizedModule.map (nonzeroWeights G k)
      (map k V.subtype continuous_subtypeVal).toLinearMap) := by
  obtain ⟨s, hs, hker, hcoker⟩ :=
    exists_mem_nonzeroWeights_smul_eq_zero_and_exists_map_eq_smul k V hV hfix
  refine ⟨(LinearMap.localizedMap_injective_iff_subsingleton_localized_ker _ _).2 <|
    LocalizedModule.subsingleton_iff.2 fun y ↦ ⟨s, hs, Subtype.ext (hker y y.property)⟩,
    (LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker _ _).2 <|
    LocalizedModule.subsingleton_iff.2 fun q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨s, hs, (Submodule.Quotient.mk_eq_zero _).2 (hcoker z)⟩

/-! ### The restriction to the fixed locus -/

/-- **The localization theorem.** Let a compact abelian group `G`, such as a torus, act continuously
on a compact Hausdorff space `M`, and suppose that an invariant open set `V` containing the fixed
locus `M^G` retracts onto it equivariantly: there are a continuous equivariant map `r : V → M^G`
which is the identity on `M^G`, and a homotopy through equivariant maps from `r`, as a map `V → V`,
to the identity of `V`. Then the restriction `H_G^*(M; k) → H_G^*(M^G; k)` becomes bijective after
localization at the nonzero weights. -/
theorem bijective_localizedModule_map_fixedPoints {V : SubMulAction G M} (hV : IsOpen (V : Set M))
    (hfix : SubMulAction.fixedPoints G M ≤ V)
    (r : V →[G] SubMulAction.fixedPoints G M)
    (hr : Continuous r) (hri : ∀ x, r (SubMulAction.inclusionOfLE hfix x) = x)
    (H : Homotopy ⟨SubMulAction.inclusionOfLE hfix ∘ r,
      (SubMulAction.continuous_inclusionOfLE hfix).comp hr⟩ (ContinuousMap.id V))
    (hH : ∀ (s : unitInterval) (g : G) (v : V), H (s, g • v) = g • H (s, v)) :
    Function.Bijective (LocalizedModule.map (nonzeroWeights G k)
      (map k (SubMulAction.fixedPoints G M).subtype continuous_subtypeVal).toLinearMap) := by
  have hi := SubMulAction.continuous_inclusionOfLE hfix
  -- The inclusion of `M^G` in `M` factors through `V`.
  have hsub : V.subtype.comp (SubMulAction.inclusionOfLE hfix) =
      (SubMulAction.fixedPoints G M).subtype := MulActionHom.ext fun x ↦ by simp
  have hcomp : (map k (SubMulAction.fixedPoints G M).subtype continuous_subtypeVal).toLinearMap =
      (map k (SubMulAction.inclusionOfLE hfix) hi).toLinearMap ∘ₗ
        (map k V.subtype continuous_subtypeVal).toLinearMap := by
    refine Eq.trans ?_ (congrArg AlgHom.toLinearMap
      (map_comp (k := k) (SubMulAction.inclusionOfLE hfix) V.subtype hi continuous_subtypeVal))
    simp only [hsub]
  have hbij := bijective_map_of_homotopy k _ r hi hr hri H hH
  let ℓM := LocalizedModule.mkLinearMap (nonzeroWeights G k) (EquivariantCohomology G M k)
  let ℓV := LocalizedModule.mkLinearMap (nonzeroWeights G k) (EquivariantCohomology G V k)
  let ℓF := LocalizedModule.mkLinearMap (nonzeroWeights G k)
    (EquivariantCohomology G (SubMulAction.fixedPoints G M) k)
  rw [hcomp, ← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective ℓM ℓF,
    IsLocalizedModule.map_comp' (nonzeroWeights G k) ℓM ℓV ℓF, LinearMap.coe_comp]
  exact Function.Bijective.comp
    ⟨IsLocalizedModule.map_injective _ ℓV ℓF _ hbij.1,
      IsLocalizedModule.map_surjective _ ℓV ℓF _ hbij.2⟩
    ((IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective ℓM ℓV).2
      (bijective_localizedModule_map_subtype k V hV hfix))

/-- **Without fixed points the localization is zero.** If a compact abelian group `G` acts
continuously on a compact Hausdorff space `M` without fixed points, then the localization of
`H_G^*(M; k)` at the nonzero weights is zero. -/
theorem subsingleton_localizedModule_of_forall_exists_smul_ne (hM : ∀ x : M, ∃ g : G, g • x ≠ x) :
    Subsingleton (LocalizedModule (nonzeroWeights G k) (EquivariantCohomology G M k)) := by
  obtain ⟨s, hs, hker, -⟩ := exists_mem_nonzeroWeights_smul_eq_zero_and_exists_map_eq_smul k
    (⊥ : SubMulAction G M) isOpen_empty fun x hx ↦ by
      obtain ⟨g, hg⟩ := hM x
      exact (hg (SubMulAction.mem_fixedPoints.1 hx g)).elim
  have : IsEmpty (⊥ : SubMulAction G M) := ⟨fun x ↦ x.property⟩
  exact LocalizedModule.subsingleton_iff.2 fun y ↦ ⟨s, hs, hker y (Subsingleton.elim _ _)⟩

end TauCeti.EquivariantCohomology
