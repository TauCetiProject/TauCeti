/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.DirectedUnion
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeClassFamily
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic
import TauCeti.Order.SupClosed

/-!
# The duality map of a compatible family of relative classes

Let `G` and `L` be modules over a commutative ring `Λ`, let `M` be a space, and let `μ` be a
compatible family of classes `μ_K ∈ Hₙ(M, M ∖ K; G)`, one for every compact `K ⊆ M`
(`TauCeti.RelativeClassFamily G M n`): for instance the images of a class of `Hₙ(M; G)`, or the
fundamental classes along compact sets of an oriented `n`-manifold. Capping with `μ_K` is a map
`Hᵖ(M, M ∖ K; G, L) ⟶ H_q(M; L)` for `p + q = n` (`TauCeti.RelativeClassFamily.capOn`), where
cohomology is computed from cochains with values in `L` on the singular chains with coefficients in
`G`. For compact `K ⊆ K'` the class `μ_K'` restricts to `μ_K`, so by naturality of the relative cap
product these maps are compatible with the maps `Hᵖ(M, M ∖ K; G, L) ⟶ Hᵖ(M, M ∖ K'; G, L)` of the
diagram defining cohomology with compact supports. They therefore induce the **duality map**

`D_M : Hᵖ_c(M; G, L) ⟶ H_q(M; L)`

(`TauCeti.RelativeClassFamily.dualityMap`), which Poincaré duality asserts is an isomorphism for a
manifold `M`, if `G` is free of rank one and the classes of `μ` at the points of `M` generate the
local homology. The coefficients `G`, `L` are omitted below.

For compact `M`, cohomology with compact supports is ordinary cohomology, and the duality map of the
family of a class of `Hₙ(M; G)` is the cap product with that class
(`TauCeti.RelativeClassFamily.dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv`).
Negating the family, as when an orientation is reversed, negates the duality map. Let now `M` be
Hausdorff, as pulling `μ` back along an open embedding uses excision. For an open embedding
`j : U → M`, with `U` carrying the pullback of `μ` (`TauCeti.RelativeClassFamily.comap`),
`j` carries the classes on `U` to those on `M`
(`TauCeti.RelativeClassFamily.localHomologyMap_comap`), and the duality maps commute with the
extension `j_! : Hᵖ_c(U) ⟶ Hᵖ_c(M)` and the pushforward `j_* : H_q(U) ⟶ H_q(M)`:
`D_M ∘ j_! = j_* ∘ D_U` (`TauCeti.RelativeClassFamily.compactSupportCohomologyExtend_dualityMap`).
This is the naturality along which the duality maps of open subsets are compared in the proof of
Poincaré duality. Restricted to a compact `K ⊆ U`, it says that capping along `K` followed by `j_*`
is the inverse of the excision isomorphism `Hᵖ(M, M ∖ j(K)) ≅ Hᵖ(U, U ∖ K)` followed by capping
along `j(K)` (`TauCeti.RelativeClassFamily.capOn_comap_comp_singularHomologyMap`), so when `j_*` is
bijective, capping along `K` is bijective exactly when capping along `j(K)` is
(`TauCeti.RelativeClassFamily.bijective_capOn_comap_iff`). This comparison holds for capping with
any class of `Hₙ(U, U ∖ K; G)` and its image in `Hₙ(M, M ∖ j(K); G)`
(`TauCeti.bijective_singularCapWith_compl_compacts_iff`).

Every class with compact support comes from some `Hᵖ(M, M ∖ K; L)`, on which the duality map is
capping with `μ_K`. Hence the duality map is bijective as soon as every compact set lies in a
compact `K` along which capping with `μ_K` is bijective
(`TauCeti.RelativeClassFamily.bijective_dualityMap_of_cofinal`). It is also bijective for an
empty space, where both groups vanish
(`TauCeti.RelativeClassFamily.bijective_dualityMap_of_isEmpty`).

For Hausdorff `M`, bijectivity of the duality map passes to unions of open sets in two cases that
need no comparison of connecting maps. Throughout, an open subset `U` of `M` carries the pullback of
`μ` along its inclusion, and whether its duality map is bijective depends only on `U` as a subset of
`M`, not on how it is embedded
(`TauCeti.RelativeClassFamily.bijective_dualityMap_comap_iff_of_range_eq`).

* **Disjoint unions.** If `M = U ∪ V` with `U ∩ V = ∅`, the middle maps
  `Hᵖ_c(U) ⊞ Hᵖ_c(V) ⟶ Hᵖ_c(M)` and `H_q(U) ⊞ H_q(V) ⟶ H_q(M)` of the two Mayer–Vietoris sequences
  are isomorphisms, since both theories vanish on the empty intersection, and the duality maps
  commute with them by naturality. So duality on `U` and `V` gives duality on `M`
  (`TauCeti.RelativeClassFamily.bijective_dualityMap_of_disjoint`).
* **Directed unions.** If `M` is the union of a directed family of open sets `U i`, then
  `Hᵖ_c(M)` and `H_q(M)` are the colimits of the groups of the `U i`, because compact sets lie in
  some `U i` (`TopCat.isColimitCompactSupportCohomologyOpensCocone`,
  `TauCeti.isColimitMapCoconeSingularHomology`). Through these colimits and the naturality of the
  duality maps along inclusions of open sets
  (`TauCeti.RelativeClassFamily.compactSupportCohomologyExtend_inclusion'_dualityMap_apply`,
  `TauCeti.RelativeClassFamily.compactSupportCohomologyExtend_toTopCat_map_dualityMap_apply`),
  both halves pass to `M` by compactness arguments. For surjectivity, a class of `H_q(M)` comes
  from some `H_q(U i)` (`TauCeti.exists_singularHomologyMap_inclusion'_eq_of_iSup_eq_top`), hence
  from a class of `Hᵖ_c(U i)` under `D_{U i}`, whose extension to `M` is then a preimage under `D_M`
  (`TauCeti.RelativeClassFamily.surjective_dualityMap_of_iSup_eq_top`). For injectivity, a class
  of `Hᵖ_c(M)` is extended from some `Hᵖ_c(U i)`
  (`TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top`). If `D_M` kills it, the image
  under `D_{U i}` vanishes in `H_q(M)`, hence already in some larger `H_q(U j)`
  (`TauCeti.exists_singularHomologyMap_toTopCat_map_eq_zero_of_iSup_eq_top`). That image is the
  value of `D_{U j}` on the extension of the class to `U j`, which therefore vanishes, and so does
  its extension to `M` (`TopCat.compactSupportCohomologyExtend_toTopCat_map_comp_apply`,
  `TauCeti.RelativeClassFamily.injective_dualityMap_of_iSup_eq_top`). An empty family covers
  only the empty space (`TopologicalSpace.Opens.isEmpty_of_iSup_eq_top`). So duality on every
  `U i` gives duality on `M` (`TauCeti.RelativeClassFamily.bijective_dualityMap_of_iSup_eq_top`).
  This is the step of the proof of Poincaré duality for noncompact manifolds that passes from the
  members of an increasing open cover to their union, for instance from finite unions of convex
  open subsets of a chart to an arbitrary open subset of the chart.

Combining the two over the finite partial unions, duality on pairwise disjoint open subsets `s i` of
`M` gives duality on their union
(`TauCeti.RelativeClassFamily.bijective_dualityMap_comap_iSup_of_pairwise_disjoint`). This is the
disjoint-union hypothesis of the Mayer–Vietoris induction `TauCeti.mayerVietoris_induction` for the
property of an open subset that its duality map is bijective.

## Main definitions

* `TauCeti.RelativeClassFamily.capOn`: capping with the class along
  a compact set, `Hᵖ(M, M ∖ K; L) ⟶ H_q(M; L)`.
* `TauCeti.RelativeClassFamily.dualityMap`: the duality map `Hᵖ_c(M; L) ⟶ H_q(M; L)`.

## Main results

* `TauCeti.RelativeClassFamily.compactSupportCohomologyι_dualityMap`: the duality map on a
  class supported in a compact `K` is the cap product with `μ_K`.
* `TauCeti.RelativeClassFamily.dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv`: for
  compact `M`, the duality map of the family of an absolute class is the cap product with that
  class.
* `TauCeti.RelativeClassFamily.dualityMap_neg`: negating the family negates the duality map.
* `TauCeti.RelativeClassFamily.compactSupportCohomologyExtend_dualityMap`: naturality along open
  embeddings.
* `TauCeti.RelativeClassFamily.compactSupportCohomologyExtend_inclusion'_dualityMap` and
  `TauCeti.RelativeClassFamily.compactSupportCohomologyExtend_toTopCat_map_dualityMap`: its
  instances for an open subset of `M` and for nested open subsets, with the restricted
  families.
* `TauCeti.RelativeClassFamily.compactSupportCohomologyExtend_inclusion'_dualityMap_apply` and
  `TauCeti.RelativeClassFamily.compactSupportCohomologyExtend_toTopCat_map_dualityMap_apply`:
  their elementwise forms.
* `TauCeti.RelativeClassFamily.bijective_dualityMap_of_cofinal`: the duality map is bijective
  if capping is bijective along cofinally many compact sets.
* `TauCeti.RelativeClassFamily.bijective_dualityMap_comap_iff_of_range_eq`: bijectivity of the
  duality map of an open subset depends only on the subset.
* `TauCeti.RelativeClassFamily.bijective_dualityMap_comap_comap_iff`: in particular, on an open
  subset `U ⊆ W` it is the same whether the family is restricted from `M` or from `W`.
* `TauCeti.RelativeClassFamily.bijective_dualityMap_of_disjoint`,
  `TauCeti.RelativeClassFamily.bijective_dualityMap_comap_sup_of_disjoint`: duality for the
  union of two disjoint open sets.
* `TauCeti.RelativeClassFamily.surjective_dualityMap_of_iSup_eq_top`,
  `TauCeti.RelativeClassFamily.injective_dualityMap_of_iSup_eq_top`: surjectivity and
  injectivity of the duality maps of a directed open cover pass to the union.
* `TauCeti.RelativeClassFamily.bijective_dualityMap_of_iSup_eq_top`,
  `TauCeti.RelativeClassFamily.bijective_dualityMap_comap_iSup_of_monotone`: duality for a
  directed union of open sets.
* `TauCeti.RelativeClassFamily.bijective_dualityMap_comap_iSup_of_pairwise_disjoint`: duality
  for a union of pairwise disjoint open sets.

## Implementation notes

The cap product pairs cochains and chains along the right unitors `G ⟶ G ⊗ 𝟙` and `L ⊗ 𝟙 ⟶ L`, so
that a cochain `φ` and a simplex `σ` with coefficient `g` give `φ(g • σ|[0, …, p]) • σ|[p, …, n]`.

The `Λ`-linear structure of `ModuleCat Λ` is an instance argument, required to equal Mathlib's
(`ModuleCat.IsStandardLinear`). For `Λ = ℤ` instance search finds the structure of a preadditive
category instead of Mathlib's, and both are then covered. For that structure the declaration
`CategoryTheory.MonoidalPreadditive.monoidalLinearInt` supplies the `MonoidalLinear` argument as a
local instance.

The naturality along inclusions of open sets is stated through `TopologicalSpace.Opens.inclusion'`
and `TopologicalSpace.Opens.toTopCat`, the form of the colimit descriptions over open covers, whose
spaces agree with the subtypes only by definition; hence its elementwise forms are stated
separately rather than by `@[elementwise]`. In the same way, the two halves of duality for a
directed union are stated for a family in `TopologicalSpace.Opens (TopCat.of M)`, each member
with the pullback of `μ` along `TopologicalSpace.Opens.inclusion'`, an open embedding by
`TopologicalSpace.Opens.isOpenEmbedding`; they apply by definition to the family in
`TopologicalSpace.Opens M` of `TauCeti.RelativeClassFamily.bijective_dualityMap_of_iSup_eq_top`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, the duality map `D_M : Hᵖ_c(M; R) ⟶ H_{n-p}(M; R)` defined before Theorem 3.35, and
  its naturality for inclusions of open sets used in Lemma 3.36, whose step (3) is the passage to
  increasing unions; Lemma 3.36 and the proof of Theorem 3.35: the duality map of an increasing
  union of open sets is an isomorphism if the duality maps of the members are.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §5, the Mayer–Vietoris argument and the disjoint-union step in
  the proof of Poincaré duality.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Module TopologicalSpace Topology Set

universe w

namespace TauCeti

section OpenEmbedding

variable {Λ : Type w} [CommRing Λ] [Linear Λ (ModuleCat.{w} Λ)]
  [ModuleCat.IsStandardLinear.{w} Λ] [MonoidalLinear Λ (ModuleCat.{w} Λ)] {G : ModuleCat.{w} Λ}
  {M U : Type w} [TopologicalSpace M] [T2Space M] [TopologicalSpace U] (L : ModuleCat.{w} Λ)

/-- **Capping along a compact subset of an open subset.** For an open embedding `j : U → M` into a
Hausdorff space inducing a bijection `j_*` on `H_q`, a compact `K ⊆ U` and a class
`γ ∈ Hₙ(U, U ∖ K; G)`, capping with `γ` is bijective exactly when capping with its image
`j_* γ ∈ Hₙ(M, M ∖ j(K); G)` is: by naturality of the cap product, the two maps differ by the
excision isomorphism `Hᵖ(M, M ∖ j(K)) ≅ Hᵖ(U, U ∖ K)` and by `j_*`. -/
theorem bijective_singularCapWith_compl_compacts_iff {j : C(U, M)} (hj : IsOpenEmbedding j)
    {q : ℕ} (hjq : Function.Bijective
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
        (TopCat.ofHom j)))
    (K : Compacts (TopCat.of U)) {n p : ℕ} (h : p + q = n)
    (γ : (TopPair.ofSubset ((K : Set (TopCat.of U))ᶜ)).singularHomology
      (C := ModuleCat.{w} Λ) G n) :
    Function.Bijective ((TopPair.ofSubset ((K : Set (TopCat.of U))ᶜ)).singularCapWith L γ p q h) ↔
      Function.Bijective ((TopPair.ofSubset ((K.map (TopCat.ofHom j)
        (TopCat.ofHom j).hom.continuous : Set (TopCat.of M))ᶜ)).singularCapWith
          L (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom j)
            (TopCat.mapsTo_compl_compacts_map hj.injective K)) G n γ) p q h) := by
  let f := TopPair.ofSubsetMap (TopCat.ofHom j) (TopCat.mapsTo_compl_compacts_map hj.injective K)
  have hf : Function.Bijective
      (TopPair.singularCohomologyMap (R := G) (k := Λ) (M := L) f p) := by
    have := ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyComplCompactsMapIso G Λ L
      (f := TopCat.ofHom j) hj K p).hom
    rwa [TopCat.singularCohomologyComplCompactsMapIso_hom] at this
  have hfst : Function.Bijective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ)
      q).obj L).map (TopPair.Hom.fst f)) := by
    rw [TopPair.ofSubsetMap_fst]
    exact hjq
  have hcap := TopPair.singularCohomologyMap_comp_singularCapWith f L γ p q h
  rw [← hcap, ConcreteCategory.coe_comp, Function.Bijective.of_comp_iff _ hf,
    ConcreteCategory.coe_comp, Function.Bijective.of_comp_iff' hfst]

end OpenEmbedding

namespace RelativeClassFamily

variable {Λ : Type w} [CommRing Λ] [Linear Λ (ModuleCat.{w} Λ)]
  [ModuleCat.IsStandardLinear.{w} Λ] [MonoidalLinear Λ (ModuleCat.{w} Λ)] {G : ModuleCat.{w} Λ}
  {M : Type w} [TopologicalSpace M] {n : ℕ} (μ : RelativeClassFamily G M n) (L : ModuleCat.{w} Λ)

/-- **Capping with the class along a compact set** `K` of a compatible family `μ`: the map
`Hᵖ(M, M ∖ K; G, L) ⟶ H_q(M; L)`, `α ↦ μ_K ⌢ α`, for `p + q = n`. -/
def capOn (K : Compacts (TopCat.of M)) (p q : ℕ) (h : p + q = n) :
    (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).singularCohomology G Λ L p ⟶
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).obj
        (TopCat.of M) :=
  (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).singularCapWith L (μ K) p q h

/-- Capping with the class along `K` is capping with the fixed class `μ_K`. -/
lemma capOn_def (K : Compacts (TopCat.of M)) (p q : ℕ) (h : p + q = n) :
    μ.capOn L K p q h =
      (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).singularCapWith L (μ K) p q h :=
  (rfl)

/-- Capping with the class along `K` evaluates the relative cap product at `μ_K`. -/
lemma capOn_apply (K : Compacts (TopCat.of M)) (p q : ℕ) (h : p + q = n)
    (α : (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).singularCohomology G Λ L p) :
    μ.capOn L K p q h α =
      ((TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).singularCap Λ (ρ_ _).inv
        (ρ_ L).hom p q n h α).hom (μ K) :=
  TopPair.singularCapWith_apply _ L _ p q h α

/-- The maps capping with the classes of the family are compatible with enlarging the compact set:
for compact `K ⊆ K'`, capping the restriction to `Hᵖ(M, M ∖ K'; L)` of a class with `μ_K'` is
capping the class with `μ_K`. -/
lemma singularCohomologyMap_comp_capOn {K K' : Compacts (TopCat.of M)}
    (hKK' : K ≤ K') (p q : ℕ) (h : p + q = n) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
        (TopCat.mapsTo_id_compl_compacts hKK')) p ≫
        μ.capOn L K' p q h =
      μ.capOn L K p q h := by
  rw [capOn_def, capOn_def, ← μ.localHomologyRestriction_apply hKK']
  exact singularCohomologyMap_ofSubsetMap_id_comp_singularCapWith _ L (μ K') p q h

/-- **The duality map** `D_M : Hᵖ_c(M; G, L) ⟶ H_q(M; L)` of a compatible family `μ` of relative
classes, `p + q = n`: on a class supported in a compact set `K`, the cap product with `μ_K`.
-/
def dualityMap (p q : ℕ) (h : p + q = n) :
    (TopCat.of M).compactSupportCohomology G Λ L p ⟶
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).obj
        (TopCat.of M) :=
  TopCat.compactSupportCohomologyDesc
    (fun K ↦ μ.capOn L K p q h)
    (fun _ _ hKK' ↦ μ.singularCohomologyMap_comp_capOn L hKK' p q h)

/-- **Characterization of the duality map**: on a class of `Hᵖ(M, M ∖ K; L)`, the duality map is
the cap product with the class of `μ` along `K`. -/
@[reassoc (attr := simp)]
lemma compactSupportCohomologyι_dualityMap (p q : ℕ) (h : p + q = n)
    (K : Compacts (TopCat.of M)) :
    TopCat.compactSupportCohomologyι p K ≫ μ.dualityMap L p q h =
      μ.capOn L K p q h :=
  TopCat.compactSupportCohomologyι_desc _ _ K

/-- The duality map on the image of a class `α` of `Hᵖ(M, M ∖ K; L)` is `μ_K ⌢ α`. -/
lemma dualityMap_compactSupportCohomologyι_apply (p q : ℕ) (h : p + q = n)
    (K : Compacts (TopCat.of M))
    (α : (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).singularCohomology G Λ L p) :
    μ.dualityMap L p q h (TopCat.compactSupportCohomologyι p K α) =
      ((TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).singularCap Λ (ρ_ _).inv
        (ρ_ L).hom p q n h α).hom (μ K) := by
  rw [← ConcreteCategory.comp_apply, compactSupportCohomologyι_dualityMap,
    capOn_apply]

/-- Negating the family negates the duality map. -/
@[simp]
lemma dualityMap_neg (p q : ℕ) (h : p + q = n) :
    (-μ).dualityMap L p q h = -μ.dualityMap L p q h := by
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [Preadditive.comp_neg, compactSupportCohomologyι_dualityMap,
    compactSupportCohomologyι_dualityMap]
  ext α
  rw [ModuleCat.hom_neg, LinearMap.neg_apply, capOn_apply,
    capOn_apply, neg_apply]
  exact map_neg _ _

/-- **The duality map of a compact space is the cap product with a class**: for compact `M` and
`μ₀ ∈ Hₙ(M; G)`, on `Hᵖ(M; G, L) ≅ Hᵖ_c(M; G, L)` the duality map of the family of `μ₀` is
`α ↦ μ₀ ⌢ α`. -/
lemma dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv [CompactSpace M]
    (μ₀ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj G).obj
      (TopCat.of M)) (p q : ℕ)
    (h : p + q = n)
    (α : (TopCat.of M).singularCohomology G Λ L p) :
    (ofHomology μ₀).dualityMap L p q h
        ((TopCat.compactSupportCohomologyIsoOfCompactSpace p).inv α) =
      ((TopCat.of M).singularCap Λ (ρ_ _).inv (ρ_ L).hom p q n h α).hom
        μ₀ := by
  obtain ⟨γ, hγ⟩ : ∃ γ, TopCat.compactSupportCohomologyι p ⊤ γ =
      (TopCat.compactSupportCohomologyIsoOfCompactSpace (R := G) (k := Λ)
        (M := L) (X := TopCat.of M) p).inv α :=
    have := TopCat.isIso_compactSupportCohomologyι_top
      (R := G) (k := Λ) (M := L) (X := TopCat.of M) p
    ⟨inv (TopCat.compactSupportCohomologyι p ⊤) _, by
      rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]⟩
  have hα := congrArg (TopCat.compactSupportCohomologyIsoOfCompactSpace p).hom hγ
  rw [Iso.inv_hom_id_apply, ← ConcreteCategory.comp_apply,
    TopCat.compactSupportCohomologyι_compactSupportCohomologyIsoOfCompactSpace_hom] at hα
  rw [← hγ, dualityMap_compactSupportCohomologyι_apply, ← hα]
  have := ConcreteCategory.congr_hom (TopPair.singularCap_singularCohomologyπ
    (TopPair.ofSubset (((⊤ : Compacts (TopCat.of M)) : Set (TopCat.of M))ᶜ)) Λ (ρ_ _).inv
      (ρ_ L).hom p q n h γ) μ₀
  -- `rw` cannot use `ConcreteCategory.comp_apply` here: the ambient space of the pair
  -- `(M, M ∖ ⊤)` is `M` only after unfolding `TopPair.ofSubset`.
  exact ((congrArg _ (ofHomology_top μ₀)).trans (ConcreteCategory.comp_apply _ _ _).symm).trans
    this.symm

section Criteria

variable {p q : ℕ} (h : p + q = n)

/-- The duality map is surjective if capping with the class of the family along some compact set is
surjective. -/
theorem surjective_dualityMap_of_surjective_capOn {K : Compacts (TopCat.of M)}
    (hK : Function.Surjective (μ.capOn L K p q h)) :
    Function.Surjective (μ.dualityMap L p q h) := fun z ↦ by
  obtain ⟨α, rfl⟩ := hK z
  refine ⟨TopCat.compactSupportCohomologyι p K α, ?_⟩
  rw [← ConcreteCategory.comp_apply, compactSupportCohomologyι_dualityMap]

/-- The duality map is injective if every compact set lies in a compact set `K` along which
capping with the class of the family is injective. -/
theorem injective_dualityMap_of_cofinal
    (H : ∀ K₀ : Compacts (TopCat.of M), ∃ K, K₀ ≤ K ∧
      Function.Injective (μ.capOn L K p q h)) :
    Function.Injective (μ.dualityMap L p q h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨K₀, -, α, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
  obtain ⟨K, hK₀K, hK⟩ := H K₀
  rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hK₀K] at hx ⊢
  rw [← ConcreteCategory.comp_apply, compactSupportCohomologyι_dualityMap] at hx
  rw [(injective_iff_map_eq_zero _).1 hK _ hx, map_zero]

/-- **Criterion for Poincaré duality**: the duality map of a family is bijective if every
compact set lies in a compact set `K` along which capping with the class of the family,
`Hᵖ(M, M ∖ K; L) ⟶ H_q(M; L)`, is bijective. -/
theorem bijective_dualityMap_of_cofinal
    (H : ∀ K₀ : Compacts (TopCat.of M), ∃ K, K₀ ≤ K ∧
      Function.Bijective (μ.capOn L K p q h)) :
    Function.Bijective (μ.dualityMap L p q h) :=
  ⟨μ.injective_dualityMap_of_cofinal L h fun K₀ ↦ (H K₀).imp fun _ hK ↦ ⟨hK.1, hK.2.1⟩,
    μ.surjective_dualityMap_of_surjective_capOn L h (H ⊥).choose_spec.2.2⟩

/-- The duality map of an empty space is bijective: both groups vanish. -/
theorem bijective_dualityMap_of_isEmpty [IsEmpty M] :
    Function.Bijective (μ.dualityMap L p q h) := by
  have hc : IsZero ((TopCat.of M).compactSupportCohomology G Λ L p) :=
    TopCat.isZero_compactSupportCohomology_of_isEmpty _ Λ L p
  have hh : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).obj
      (TopCat.of M)) :=
    isZero_singularHomology_of_isEmpty L _ q
  have := hc.isIso hh (μ.dualityMap L p q h)
  exact ConcreteCategory.bijective_of_isIso _

end Criteria

variable [T2Space M]

section OpenEmbedding

variable {U : Type w} [TopologicalSpace U]

omit [Linear Λ (ModuleCat.{w} Λ)] [ModuleCat.IsStandardLinear.{w} Λ]
  [MonoidalLinear Λ (ModuleCat.{w} Λ)] in
/-- An open embedding `j : U → M`, as a map of pairs `(U, U ∖ K) ⟶ (M, M ∖ j(K))`, carries the class
of the pullback of `μ` along a compact `K ⊆ U` to the class of `μ` along `j(K)`. This is
`TauCeti.RelativeClassFamily.localHomologyMap_comap` for the map of pairs used by
`TopCat.singularCohomologyComplCompactsMapIso`. -/
theorem singularHomologyMap_ofSubsetMap_comap {j : C(U, M)} (hj : IsOpenEmbedding j)
    (K : Compacts (TopCat.of U)) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom j)
        (TopCat.mapsTo_compl_compacts_map hj.injective K)) G n (μ.comap hj K) =
      μ (K.map (TopCat.ofHom j) (TopCat.ofHom j).hom.continuous) := by
  have hμ := μ.localHomologyMap_comap hj K
  -- `rw` cannot use `localHomologyMap_def` here: the compact sets of `μ.comap hj K` and of `hμ` are
  -- compact sets of `U` and of `TopCat.of U`, which agree only by definition.
  erw [localHomologyMap_def] at hμ
  exact hμ

/-- **Naturality of the duality map along open embeddings**: for an open embedding `j : U → M`,
with the pullback of the family to `U`, `D_M ∘ j_! = j_* ∘ D_U`, where
`j_! : Hᵖ_c(U; L) ⟶ Hᵖ_c(M; L)` is the extension of compactly supported classes and
`j_* : H_q(U; L) ⟶ H_q(M; L)` the pushforward. -/
theorem compactSupportCohomologyExtend_dualityMap {j : C(U, M)} (hj : IsOpenEmbedding j)
    (p q : ℕ) (h : p + q = n) :
    TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom j) hj p ≫ μ.dualityMap L p q h =
      (μ.comap hj).dualityMap L p q h ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
          (TopCat.ofHom j) := by
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [TopCat.compactSupportCohomologyι_comp_extend_assoc, compactSupportCohomologyι_dualityMap,
    compactSupportCohomologyι_dualityMap_assoc, Iso.inv_comp_eq,
    TopCat.singularCohomologyComplCompactsMapIso_hom, capOn_def, capOn_def]
  have := TopPair.singularCohomologyMap_comp_singularCapWith
    (TopPair.ofSubsetMap (TopCat.ofHom j) (TopCat.mapsTo_compl_compacts_map hj.injective K)) L
      (μ.comap hj K) p q h
  rw [TopPair.ofSubsetMap_fst, μ.singularHomologyMap_ofSubsetMap_comap hj K] at this
  exact this.symm

/-- **Naturality of the duality map for an open subset**: for an open `W ⊆ M`, with the
restriction of `μ`, extending compactly supported classes from `W` to `M` and then applying the
duality map of `M` is applying the duality map of `W` and then pushing forward along the
inclusion. -/
@[reassoc]
theorem compactSupportCohomologyExtend_inclusion'_dualityMap (W : Opens (TopCat.of M)) (p q : ℕ)
    (h : p + q = n) :
    TopCat.compactSupportCohomologyExtend W.isOpenEmbedding p ≫ μ.dualityMap L p q h =
      (μ.comap W.isOpenEmbedding).dualityMap L p q h ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
          (Opens.inclusion' W) :=
  μ.compactSupportCohomologyExtend_dualityMap L (j := (Opens.inclusion' W).hom)
    W.isOpenEmbedding p q h

/-- **Naturality of the duality map for nested open subsets**: for opens `V ⊆ W` of `M`, with
the restrictions of `μ`, extending compactly supported classes from `V` to `W` along the
inclusion `f : V ⟶ W` intertwines the duality maps of `V` and `W` with the pushforward along
`f`. -/
@[reassoc]
theorem compactSupportCohomologyExtend_toTopCat_map_dualityMap {V W : Opens (TopCat.of M)}
    (f : V ⟶ W) (p q : ℕ) (h : p + q = n) :
    TopCat.compactSupportCohomologyExtend (Opens.isOpenEmbedding_toTopCat_map f) p ≫
        (μ.comap W.isOpenEmbedding).dualityMap L p q h =
      (μ.comap V.isOpenEmbedding).dualityMap L p q h ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
          ((Opens.toTopCat (TopCat.of M)).map f) := by
  have := (μ.comap W.isOpenEmbedding).compactSupportCohomologyExtend_dualityMap L
    (j := ((Opens.toTopCat (TopCat.of M)).map f).hom)
    (Opens.isOpenEmbedding_toTopCat_map f) p q h
  rwa [comap_comap_toTopCat_map] at this

-- `@[elementwise]` cannot produce this from `compactSupportCohomologyExtend_inclusion'_dualityMap`:
-- the space `(Opens.toTopCat _).obj W` of the extension and the space of the duality map of `W`
-- agree only by definition, so the composite cannot be split by rewriting.
/-- Elementwise form of `compactSupportCohomologyExtend_inclusion'_dualityMap`:
`D_M (ι_! x) = ι_* (D_W x)` for the inclusion `ι` of an open `W ⊆ M`. -/
theorem compactSupportCohomologyExtend_inclusion'_dualityMap_apply (W : Opens (TopCat.of M))
    {p q : ℕ} (h : p + q = n)
    (x : ((Opens.toTopCat (TopCat.of M)).obj W).compactSupportCohomology
      G Λ L p) :
    μ.dualityMap L p q h (TopCat.compactSupportCohomologyExtend W.isOpenEmbedding p x) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
        (Opens.inclusion' W) ((μ.comap W.isOpenEmbedding).dualityMap L p q h x) :=
  ConcreteCategory.congr_hom (μ.compactSupportCohomologyExtend_inclusion'_dualityMap L W p q h) x

/-- Elementwise form of `compactSupportCohomologyExtend_toTopCat_map_dualityMap`:
`D_W (ι_! x) = ι_* (D_V x)` for the inclusion `ι : V ⟶ W` of nested opens of `M`. -/
theorem compactSupportCohomologyExtend_toTopCat_map_dualityMap_apply {V W : Opens (TopCat.of M)}
    (f : V ⟶ W) {p q : ℕ} (h : p + q = n)
    (x : ((Opens.toTopCat (TopCat.of M)).obj V).compactSupportCohomology
      G Λ L p) :
    (μ.comap W.isOpenEmbedding).dualityMap L p q h
        (TopCat.compactSupportCohomologyExtend (Opens.isOpenEmbedding_toTopCat_map f) p x) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
        ((Opens.toTopCat (TopCat.of M)).map f)
        ((μ.comap V.isOpenEmbedding).dualityMap L p q h x) :=
  ConcreteCategory.congr_hom
    (μ.compactSupportCohomologyExtend_toTopCat_map_dualityMap L f p q h) x

variable {j : C(U, M)} (hj : IsOpenEmbedding j) {p q : ℕ} (h : p + q = n)

/-- **Capping along a compact subset of an open subset**: for an open embedding `j : U → M` and a
compact `K ⊆ U`, capping with the class of the pullback of `μ` along `K`,
followed by `j_* : H_q(U; L) ⟶ H_q(M; L)`, is the inverse of the excision isomorphism
`Hᵖ(M, M ∖ j(K); L) ≅ Hᵖ(U, U ∖ K; L)` followed by capping with the class of `μ` along
`j(K)`. -/
@[reassoc]
lemma capOn_comap_comp_singularHomologyMap (K : Compacts (TopCat.of U)) :
    (μ.comap hj).capOn L K p q h ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
          (TopCat.ofHom j) =
      (TopCat.singularCohomologyComplCompactsMapIso G Λ L
          (f := TopCat.ofHom j) hj K p).inv ≫
        μ.capOn L
          (K.map (TopCat.ofHom j) (TopCat.ofHom j).hom.continuous) p q h := by
  have := TopCat.compactSupportCohomologyι p K ≫=
    μ.compactSupportCohomologyExtend_dualityMap L hj p q h
  rw [TopCat.compactSupportCohomologyι_comp_extend_assoc, compactSupportCohomologyι_dualityMap,
    compactSupportCohomologyι_dualityMap_assoc] at this
  exact this.symm

/-- For an open embedding `j : U → M` inducing a bijection `j_*` on `H_q`, capping with the
class of the pullback of `μ` along a compact `K ⊆ U` is bijective exactly when capping with the
class of `μ` along `j(K)` is. -/
theorem bijective_capOn_comap_iff
    (hjq : Function.Bijective
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
        (TopCat.ofHom j)))
    (K : Compacts (TopCat.of U)) :
    Function.Bijective ((μ.comap hj).capOn L K p q h) ↔
      Function.Bijective (μ.capOn L
        (K.map (TopCat.ofHom j) (TopCat.ofHom j).hom.continuous) p q h) := by
  rw [capOn_def, capOn_def, ← μ.singularHomologyMap_ofSubsetMap_comap hj K]
  exact bijective_singularCapWith_compl_compacts_iff L hj hjq K h (μ.comap hj K)

end OpenEmbedding

section Union

/-! ### Disjoint and directed unions of open sets -/

variable {p q : ℕ} (h : p + q = n)

/-- **The duality map of an open subset depends only on the subset.** For open embeddings
`j : U → M` and `j' : U' → M` with the same image, the duality map of the pullback of `μ` along `j`
is bijective exactly when that of the pullback of `μ` along `j'` is. -/
theorem bijective_dualityMap_comap_iff_of_range_eq {U U' : Type w} [TopologicalSpace U]
    [TopologicalSpace U'] {j : U → M} {j' : U' → M} (hj : IsOpenEmbedding j)
    (hj' : IsOpenEmbedding j') (hjj' : range j = range j') :
    Function.Bijective ((μ.comap hj).dualityMap L p q h) ↔
      Function.Bijective ((μ.comap hj').dualityMap L p q h) := by
  have := hj.isEmbedding.t2Space
  have := hj'.isEmbedding.t2Space
  -- The homeomorphism `e : U ≃ₜ U'` over `M`, along which the two pullbacks correspond.
  let e : U ≃ₜ U' := hj.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hjj').trans hj'.isEmbedding.toHomeomorph.symm)
  have he : j' ∘ e = j := funext fun x ↦ by
    rw [Function.comp_apply, ← hj'.isEmbedding.toHomeomorph_apply_coe]
    simp [e, Homeomorph.setCongr]
  let f : C(U, U') := ⟨e, e.continuous⟩
  have hf : e.toContinuousMap = f := rfl
  have key := (μ.comap hj').compactSupportCohomologyExtend_dualityMap L (j := f)
    e.isOpenEmbedding p q h
  rw [μ.comap_comap_of_comp_eq hj' e.isOpenEmbedding hj he] at key
  have hext := ConcreteCategory.bijective_of_isIso
    (TopCat.compactSupportCohomologyIsoOfHomeomorph G Λ L
      (U := TopCat.of U) (X := TopCat.of U') e p).hom
  have hmap := ConcreteCategory.bijective_of_isIso
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of U') e)).hom
  refine (Function.Bijective.of_comp_iff' hmap _).symm.trans ?_
  rw [← Function.Bijective.of_comp_iff _ hext]
  refine iff_of_eq (congrArg _ (funext fun x ↦ ?_))
  simpa only [ConcreteCategory.comp_apply, Function.comp_apply,
    TopCat.compactSupportCohomologyIsoOfHomeomorph_hom, Functor.mapIso_hom,
    TopCat.isoOfHomeo_hom, hf] using (ConcreteCategory.congr_hom key x).symm

/-- **Poincaré duality for a disjoint union of two open sets.** If `M` is the union of two
disjoint open sets `U` and `V` whose duality maps, for the pullbacks of `μ`, are bijective,
then the duality map `Hᵖ_c(M; L) ⟶ H_q(M; L)` is bijective. -/
theorem bijective_dualityMap_of_disjoint {U V : Opens M} (hUV : U ⊔ V = ⊤) (hd : Disjoint U V)
    (hU : Function.Bijective ((μ.comap U.isOpenEmbedding').dualityMap L p q h))
    (hV : Function.Bijective ((μ.comap V.isOpenEmbedding').dualityMap L p q h)) :
    Function.Bijective (μ.dualityMap L p q h) := by
  -- The middle maps of the two Mayer–Vietoris sequences, which are isomorphisms.
  let Fc := biprod.desc
    (TopCat.compactSupportCohomologyExtend (R := G) (k := Λ) (M := L)
      (f := TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))) U.isOpenEmbedding' p)
    (TopCat.compactSupportCohomologyExtend (R := G) (k := Λ) (M := L)
      (f := TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))) V.isOpenEmbedding' p)
  let Fh := biprod.desc
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))))
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))))
  have hFc : IsIso Fc := TopCat.isIso_biprodDesc_compactSupportCohomologyExtend_of_disjoint
    G Λ L (X := TopCat.of M) U V hUV hd p
  have hFh : IsIso Fh := TopCat.isIso_biprodDesc_singularHomologyFunctor_map_of_disjoint
    (X := TopCat.of M) L U.isOpen V.isOpen (by rw [← Opens.coe_sup, hUV, Opens.coe_top])
    (Opens.coe_disjoint.2 hd) q
  have := (ConcreteCategory.isIso_iff_bijective _).2
    ((Concrete.biprod_map_bijective_iff _ _).2 ⟨hU, hV⟩)
  -- The duality maps commute with them, by naturality along the inclusions.
  have hsq : Fc ≫ μ.dualityMap L p q h =
      biprod.map ((μ.comap U.isOpenEmbedding').dualityMap L p q h)
        ((μ.comap V.isOpenEmbedding').dualityMap L p q h) ≫ Fh := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
      exact μ.compactSupportCohomologyExtend_dualityMap L
        (j := (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))) U.isOpenEmbedding' p q h
    · rw [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc]
      exact μ.compactSupportCohomologyExtend_dualityMap L
        (j := (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))) V.isOpenEmbedding' p q h
  have : IsIso (Fc ≫ μ.dualityMap L p q h) := by
    rw [hsq]
    infer_instance
  have := IsIso.of_isIso_comp_left Fc (μ.dualityMap L p q h)
  exact ConcreteCategory.bijective_of_isIso _

section DirectedUnion

variable {J : Type w} [Preorder J] [IsDirected J (· ≤ ·)] {U : J → Opens (TopCat.of M)}
  (hU : Monotone U) (hcover : ⨆ j, U j = ⊤)

include hU hcover

/-- **Surjectivity of the duality map passes to directed unions**: if `M` is covered by a directed
family of open sets `U j`, with the pullbacks of `μ`, whose duality maps
`Hᵖ_c(U j; L) ⟶ H_q(U j; L)` are surjective, then the duality map of `M` is surjective. -/
theorem surjective_dualityMap_of_iSup_eq_top
    (hD : ∀ j, Function.Surjective ((μ.comap (U j).isOpenEmbedding).dualityMap L p q h)) :
    Function.Surjective (μ.dualityMap L p q h) := fun x ↦ by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have : IsEmpty M := Opens.isEmpty_of_iSup_eq_top hcover
    exact (μ.bijective_dualityMap_of_isEmpty L h).2 x
  obtain ⟨j, y, rfl⟩ := exists_singularHomologyMap_inclusion'_eq_of_iSup_eq_top L q hU hcover x
  obtain ⟨z, rfl⟩ := hD j y
  exact ⟨_, μ.compactSupportCohomologyExtend_inclusion'_dualityMap_apply L (U j) h z⟩

/-- **Injectivity of the duality map passes to directed unions**: if `M` is covered by a directed
family of open sets `U j`, with the pullbacks of `μ`, whose duality maps
`Hᵖ_c(U j; L) ⟶ H_q(U j; L)` are injective, then the duality map of `M` is injective. -/
theorem injective_dualityMap_of_iSup_eq_top
    (hD : ∀ j, Function.Injective ((μ.comap (U j).isOpenEmbedding).dualityMap L p q h)) :
    Function.Injective (μ.dualityMap L p q h) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have : IsEmpty M := Opens.isEmpty_of_iSup_eq_top hcover
    exact (μ.bijective_dualityMap_of_isEmpty L h).1
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨i, z, rfl⟩ :=
    TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top hU hcover x
  -- `D_M` on the extension of `z` is the pushforward of `D_{U i} z`, which therefore vanishes in
  -- `H_q(M)`, hence in some `H_q(U j)`.
  rw [compactSupportCohomologyExtend_inclusion'_dualityMap_apply] at hx
  obtain ⟨j, hij, hj⟩ :=
    exists_singularHomologyMap_toTopCat_map_eq_zero_of_iSup_eq_top L q hU hcover _ hx
  -- `D_{U j}` kills the extension of `z` to `U j`, which therefore vanishes.
  have hz : TopCat.compactSupportCohomologyExtend
      (Opens.isOpenEmbedding_toTopCat_map (homOfLE (hU hij))) p z = 0 :=
    (injective_iff_map_eq_zero _).1 (hD j) _
      ((μ.compactSupportCohomologyExtend_toTopCat_map_dualityMap_apply L (homOfLE (hU hij)) h
        z).trans hj)
  -- So does its extension to `M`, which is the extension of `z`.
  rw [← TopCat.compactSupportCohomologyExtend_toTopCat_map_comp_apply (homOfLE (hU hij)), hz,
    map_zero]

end DirectedUnion

/-- **Poincaré duality for a directed union of open sets.** If `M` is the union of a directed
family of open sets `U i` whose duality maps, for the pullbacks of `μ`, are bijective,
then the duality map `Hᵖ_c(M; L) ⟶ H_q(M; L)` is bijective. -/
theorem bijective_dualityMap_of_iSup_eq_top {ι : Type w} [Preorder ι] [IsDirected ι (· ≤ ·)]
    {U : ι → Opens M} (hU : Monotone U) (hcover : ⨆ i, U i = ⊤)
    (hD : ∀ i, Function.Bijective ((μ.comap (U i).isOpenEmbedding').dualityMap L p q h)) :
    Function.Bijective (μ.dualityMap L p q h) :=
  -- `Opens M` is `Opens (TopCat.of M)`, and `Opens.inclusion' (U i)` unfolds to `Subtype.val`,
  -- so `hD` has the hypothesis form of the two halves by definition.
  ⟨μ.injective_dualityMap_of_iSup_eq_top L h (U := U) hU hcover fun i ↦ (hD i).1,
    μ.surjective_dualityMap_of_iSup_eq_top L h (U := U) hU hcover fun i ↦ (hD i).2⟩

/-- The duality map of an open subset `U ≤ W` of `M`, with the pullback of `μ` from `M`,
is bijective exactly when that of `U`, read as an open subset of `W`, with the family pulled
back from `W`, is. -/
theorem bijective_dualityMap_comap_comap_iff {U W : Opens M} (hUW : U ≤ W) :
    Function.Bijective (((μ.comap W.isOpenEmbedding').comap
        (Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ U :
          Opens W).isOpenEmbedding').dualityMap L p q h) ↔
      Function.Bijective ((μ.comap U.isOpenEmbedding').dualityMap L p q h) := by
  rw [comap_comap]
  refine μ.bijective_dualityMap_comap_iff_of_range_eq L h _ _ ?_
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.val.val, y.property⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨⟨y.val, hUW y.property⟩, y.property⟩, rfl⟩

/-- **Poincaré duality for the union of two disjoint open subsets.** If the duality maps of two
disjoint open subsets `U` and `V` of `M` are bijective, then so is that of `U ⊔ V`, for the
pullbacks of `μ`. -/
theorem bijective_dualityMap_comap_sup_of_disjoint {U V : Opens M} (hd : Disjoint U V)
    (hU : Function.Bijective ((μ.comap U.isOpenEmbedding').dualityMap L p q h))
    (hV : Function.Bijective ((μ.comap V.isOpenEmbedding').dualityMap L p q h)) :
    Function.Bijective ((μ.comap (U ⊔ V).isOpenEmbedding').dualityMap L p q h) := by
  let i : C(↥(U ⊔ V), M) := ⟨Subtype.val, continuous_subtypeVal⟩
  refine (μ.comap (U ⊔ V).isOpenEmbedding').bijective_dualityMap_of_disjoint L h
    (U := Opens.comap i U) (V := Opens.comap i V) ?_ ?_
    ((μ.bijective_dualityMap_comap_comap_iff L h le_sup_left).2 hU)
    ((μ.bijective_dualityMap_comap_comap_iff L h le_sup_right).2 hV)
  · rw [← map_sup, eq_top_iff]
    exact fun x _ ↦ x.property
  · rw [disjoint_iff, ← map_inf, disjoint_iff.1 hd, map_bot]

/-- **Poincaré duality for a directed union of open subsets.** If the duality maps of the members
of a directed family of open subsets `U i` of `M` are bijective, then so is that of their union,
for the pullbacks of `μ`. -/
theorem bijective_dualityMap_comap_iSup_of_monotone {ι : Type w} [Preorder ι]
    [IsDirected ι (· ≤ ·)] {U : ι → Opens M} (hU : Monotone U)
    (hD : ∀ i, Function.Bijective ((μ.comap (U i).isOpenEmbedding').dualityMap L p q h)) :
    Function.Bijective ((μ.comap (⨆ i, U i).isOpenEmbedding').dualityMap L p q h) := by
  let i : C(↥(⨆ i, U i), M) := ⟨Subtype.val, continuous_subtypeVal⟩
  refine (μ.comap (⨆ i, U i).isOpenEmbedding').bijective_dualityMap_of_iSup_eq_top L h
    (U := fun j ↦ Opens.comap i (U j)) (fun _ _ hjk ↦ Opens.comap_mono i (hU hjk)) ?_
    fun j ↦ (μ.bijective_dualityMap_comap_comap_iff L h (le_iSup U j)).2 (hD j)
  rw [eq_top_iff]
  rintro x -
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 x.property
  exact Opens.mem_iSup.2 ⟨j, hj⟩

/-- **Poincaré duality for a union of pairwise disjoint open subsets.** If the duality maps of
pairwise disjoint open subsets `s i` of `M` are bijective, then so is that of their union, for the
pullbacks of `μ`. This is the disjoint-union step of the Mayer–Vietoris induction
for Poincaré duality (`TauCeti.mayerVietoris_induction`). -/
theorem bijective_dualityMap_comap_iSup_of_pairwise_disjoint {ι : Type w} {s : ι → Opens M}
    (hs : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (hD : ∀ i, Function.Bijective ((μ.comap (s i).isOpenEmbedding').dualityMap L p q h)) :
    Function.Bijective ((μ.comap (⨆ i, s i).isOpenEmbedding').dualityMap L p q h) := by
  refine TauCeti.iSup_of_pairwise_disjoint
    (fun W ↦ Function.Bijective ((μ.comap W.isOpenEmbedding').dualityMap L p q h)) ?_
    (fun _ _ hd ↦ μ.bijective_dualityMap_comap_sup_of_disjoint L h hd)
    (fun _ ht ↦ μ.bijective_dualityMap_comap_iSup_of_monotone L h ht) hs hD
  have : IsEmpty ↥(⊥ : Opens M) := ⟨fun x ↦ x.property⟩
  exact (μ.comap _).bijective_dualityMap_of_isEmpty L h

end Union

end RelativeClassFamily

end TauCeti
