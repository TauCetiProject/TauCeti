/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.CollaredTop
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Dense
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass

/-!
# Generators of local cubical homology

The local homology of a manifold is computed by singular chains, while relative cycles such as the
fundamental chains of compactified trajectory spaces are cubical. This file reads facts about
generators and local classes of local singular homology, and the injectivity of top homology into
homology relative to a collared boundary, through the comparison isomorphisms between relative
cubical and relative singular homology (`TopPair.singularCubicalHomologyIso`). The same
comparison carries the relative fundamental class `[X, ∂X]` of an oriented manifold with collared
boundary to integral relative cubical homology, where fundamental chains live. It also defines
fundamental classes relative to a subspace `B` of a space `X`: classes of the relative cubical
homology `Hₙ(X, B; k)` generating the local homology at every point outside `B`.

## Main definitions

* `TauCeti.IsFundamentalClassRel`: a class of `Hₙ(X, B; k)` is a fundamental class relative to
  `B` when its image generates the local homology `Hₙ(X, X ∖ {r}; k)` at every point `r ∉ B`.
* `TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`: the relative fundamental class
  `[X, ∂X]` of an oriented manifold with collared boundary, in integral relative cubical homology.

## Main results

* `TauCeti.span_homologyMap_cubicalHomologyδ_eq_top`: the boundary of a relative class generating
  at the interior points generates the local cubical homology of a collared boundary, the cubical
  form of `TauCeti.isFundamentalClass_singularHomologyδ_of_forall_span_eq_top`.
* `TauCeti.span_homologyMap_cubicalChainComplexMap_eq_top`: a class generating at an interior
  point, carried along a map that is an open embedding on the interior and sends the boundary off
  the image of that point, generates the local cubical homology there.
* `TauCeti.eq_of_span_cubicalHomology_eq_top`: the local cubical homology of a manifold in top
  degree has a single generator when `1` is the only unit of the coefficients, the cubical form of
  `TauCeti.eq_of_span_localHomology_eq_top`.
* `TauCeti.homologyMap_cubicalChainComplexMap_eq_zero_of_isPreconnected`: the local classes of a
  relative cubical class along an open set vanish on a preconnected subset as soon as they vanish
  at one of its points, the cubical form of
  `TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected`.
* `TauCeti.homologyMap_cubicalChainComplexMap_ofSubsetMap_eq_of_isPreconnected`: the local classes
  of a relative class carried along a map that sends its subspace off an open set agree with
  those of an absolute class on a whole preconnected subset of the open set as soon as they agree
  at one of its points.
* `TauCeti.isCubicalRepresentative_ofCube_point`: the point cube represents the class of the point
  in relative cubical homology.
* `TauCeti.injective_homologyMap_cokernel_π_of_isCollared`: for a manifold interior whose
  complement `∂X` is compact and collared, the map `Hₙ(X) → Hₙ(X, ∂X)` on top-degree normalized
  cubical homology is injective, the cubical form of
  `TauCeti.injective_singularHomologyπ_of_isCollared`.
* `TauCeti.cubicalHomology_compl_range_ext_of_isCollared`: for a compact space with collared
  boundary, a relative class of top degree `n`, the dimension of the interior, is determined by its
  images in the local homology at the interior points.
* `TauCeti.IsFundamentalClassRel.exists_units_smul_eq`: with coefficients in a Dedekind-finite ring,
  such as a commutative ring, two fundamental classes relative to a collared boundary differ by a
  unit when the interior is connected.
* `TauCeti.isFundamentalClassRel_iff_span_homologyMap_eq_top`: fundamental classes relative to a
  subspace, read in local cubical homology.
* `TauCeti.isFundamentalClassRel_smul_iff`: unit multiples of fundamental classes relative to a
  subspace are fundamental classes.
* `TauCeti.isFundamentalClassRel_compl_range_iff`: a fundamental class relative to the complement
  of a range `j(N)` is a class whose local homology restrictions generate at every point `j q`.
* `TauCeti.IsFundamentalClassRel.map_homeomorph`: a homeomorphism of pairs carries fundamental
  classes relative to a subspace to fundamental classes relative to its image.
* `TauCeti.existsUnique_isFundamentalClassRel`: exactly one class of `Hₙ(X, B; k)` is a fundamental
  class relative to a collared subspace `B` of a compact `T₁` space whose complement is an
  `n`-manifold, when `1` is the only unit of `k`.
* `TauCeti.IsFundamentalClass.exists_isFundamentalClassRel`: a fundamental class of `Hₙ(M; k)`
  gives a fundamental class relative to every subspace, over every ring.
* `TauCeti.HomologicalOrientation.isFundamentalClassRel_cubicalFundamentalClassRel`: the cubical
  relative fundamental class of an orientation is a fundamental class relative to the boundary.
* `TauCeti.HomologicalOrientation.cubicalFundamentalClassRel_congr`: it does not depend on the
  collared map presenting the boundary.
* `TauCeti.HomologicalOrientation.homologyMap_ofSubsetMap_id_cubicalFundamentalClassRel`: nor is
  it changed by the identity map of pairs.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology TopPair HomologicalComplex

universe u

namespace TauCeti

variable {k : Type u} [Ring k]

/-- **The boundary of a class generating at the interior points generates the local homology of
the boundary.** Let `j : N → X` have collared complement `∂X = X ∖ j(N)` in a Hausdorff space `X`,
and let `μ` be a class of the relative cubical homology `Hₙ(X, ∂X; k)` whose image in the local
homology `Hₙ(X, X ∖ {j q}; k)` generates it at every point `q` of `N`. Then for `m + 1 = n` the
image of the boundary `∂ μ ∈ Hₘ(∂X; k)` in the local cubical homology `Hₘ(∂X, ∂X ∖ {a}; k)`
generates it at every point `a` of `∂X`. This is the cubical form of
`TauCeti.isFundamentalClass_singularHomologyδ_of_forall_span_eq_top`. -/
theorem span_homologyMap_cubicalHomologyδ_eq_top {X : TopCat.{u}} [T2Space X] {N : Type u}
    {j : N → X} (hcol : IsCollared (Subtype.val : ↥(range j)ᶜ → X))
    {n m : ℕ} (hnm : m + 1 = n)
    (μ : ((TopPair.ofSubset (range j)ᶜ).cubicalChainComplex k).homology n)
    (hμ : ∀ q : N, (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self q)) n
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j)ᶜ) n).inv.hom μ)) = ⊤)
    (a : ↥(range j)ᶜ) :
    (k ∙ (HomologicalComplex.homologyMap (cokernel.π
      ((normalizedCubicalChainComplex k).map (TopPair.ofSubset ({a}ᶜ : Set ↥(range j)ᶜ)).map))
        m).hom (((TopPair.ofSubset (range j)ᶜ).cubicalHomologyδ k n m hnm).hom μ)) = ⊤ := by
  subst hnm
  have hδ := isFundamentalClass_singularHomologyδ_of_forall_span_eq_top (ModuleCat.of k k)
    (S := range j) hcol (n := m)
    (γ := (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j)ᶜ) (m + 1)).inv.hom μ)
    (by rintro _ ⟨q, rfl⟩; exact hμ q)
  -- Read through the cubical–singular comparisons, the image of `∂ μ` at `a` is the image at `a`
  -- of the singular boundary, a fundamental class of `∂X`.
  refine (ModuleCat.span_singleton_apply_eq_top_iff (TopPair.singularCubicalHomologyIso k
    (TopPair.ofSubset (X := TopCat.of ↥(range j)ᶜ) {a}ᶜ) m).inv).1 ?_
  have e₁ : HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset (X := TopCat.of ↥(range j)ᶜ) {a}ᶜ).map)) m ≫
        (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (X := TopCat.of ↥(range j)ᶜ) {a}ᶜ)
          m).inv = (singularCubicalHomologyIso k (TopCat.of ↥(range j)ᶜ) m).inv ≫
        (TopPair.ofSubset (X := TopCat.of ↥(range j)ᶜ) {a}ᶜ).singularHomologyπ
          (ModuleCat.of k k) m :=
      TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv k _ m
  have e₂ : (TopPair.ofSubset (range j)ᶜ).cubicalHomologyδ k (m + 1) m rfl ≫
        (singularCubicalHomologyIso k (TopCat.of ↥(range j)ᶜ) m).inv =
        (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j)ᶜ) (m + 1)).inv ≫
          (TopPair.ofSubset (range j)ᶜ).singularHomologyδ (ModuleCat.of k k) (m + 1) m rfl :=
      (TopPair.singularCubicalHomologyIso_inv_singularHomologyδ k _ (m + 1) m rfl).symm
  have h₁ := congr(($e₁).hom
    (((TopPair.ofSubset (range j)ᶜ).cubicalHomologyδ k (m + 1) m rfl).hom μ))
  have h₂ := congr(($e₂).hom μ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂
  -- The two images of `∂ μ` agree only up to unfolding the ambient spaces of the pairs, so they
  -- are identified by a term rather than by `rw`.
  refine (congrArg (k ∙ ·) ?_).trans ((isFundamentalClass_iff _).1 hδ a)
  exact h₁.trans ((congrArg _ h₂).trans
    (singularHomologyToLocalHomology_eq_singularHomologyπ _ a _).symm)

/-- **A class generating at an interior point, carried along a map that is an open embedding
there, generates.** Let `j : N → X` be an open embedding into a `T₁` space and let `μ` be a class
of the relative cubical homology `Hₙ(X, X ∖ j(N); k)` whose image in the local homology
`Hₙ(X, X ∖ {j r}; k)` generates it. Let `g : X → Y` be a map into a `T₁` space such that `g ∘ j`
is an open embedding and `g` sends `X ∖ j(N)` off `g (j r)`. Then the image of `μ` under `g` in
the local cubical homology `Hₙ(Y, Y ∖ {g (j r)}; k)` generates it. -/
theorem span_homologyMap_cubicalChainComplexMap_eq_top {X : TopCat.{u}} [T1Space X] {N : Type u}
    [TopologicalSpace N] {j : N → X} (hj : IsOpenEmbedding j) {Y : Type u} [TopologicalSpace Y]
    [T1Space Y] {n : ℕ} (μ : ((TopPair.ofSubset (range j)ᶜ).cubicalChainComplex k).homology n)
    (g : C(X, Y)) (hg : IsOpenEmbedding (g ∘ j)) (r : N)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) n
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j)ᶜ) n).inv.hom μ)) = ⊤)
    (h : MapsTo (TopCat.ofHom (X := X) g) (range j)ᶜ {g (j r)}ᶜ) :
    (k ∙ (HomologicalComplex.homologyMap (cubicalChainComplexMap k (ofSubsetMap _ h)) n).hom μ) =
      ⊤ := by
  -- `g` sends every point other than `j r` off `g (j r)`: the points off the image of `j` by `h`,
  -- the other points of the image by injectivity of `g ∘ j`.
  have h' : g ⁻¹' {g (j r)} ⊆ {j r} := by
    intro x hx
    by_cases hxj : x ∈ range j
    · obtain ⟨s, rfl⟩ := hxj
      exact congrArg j (hg.injective hx)
    · exact (h hxj hx).elim
  -- The local homology of `X` at `j r` maps isomorphically to that of `Y` at `g (j r)`.
  have hiso := isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp (ModuleCat.of k k)
    (j := ⟨j, hj.continuous⟩) hj g hg r h' n
  rw [localHomologyMap_def] at hiso
  have hx : MapsTo (𝟙 X) (range j)ᶜ ({j r}ᶜ : Set X) :=
    compl_subset_compl.2 (singleton_subset_iff.2 (mem_range_self r))
  -- The map of pairs induced by `g` factors through the local pair of `X` at `j r`.
  have hfac : ofSubsetMap (TopCat.ofHom (X := X) g) h = ofSubsetMap (𝟙 X) hx ≫
      ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y) (B := ({j r} : Set X)ᶜ)
        (B' := ({g (j r)} : Set Y)ᶜ) (TopCat.ofHom g)
        ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h')) :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ h (Category.id_comp _)).symm
  refine (ModuleCat.span_singleton_apply_eq_top_iff (TopPair.singularCubicalHomologyIso k
    (TopPair.ofSubset (X := TopCat.of Y) {g (j r)}ᶜ) n).inv).1 ?_
  rw [← ModuleCat.comp_apply, TopPair.singularCubicalHomologyIso_inv_naturality, hfac,
    TopPair.singularHomologyMap_comp, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.span_singleton_apply_eq_top_iff]
  rw [localHomologyRestriction_def] at hμ
  exact hμ

/-- **The local cubical homology of a manifold has a single generator when `1` is the only unit
of the coefficients.** On a manifold `Y` of dimension `m`, with coefficients in a ring `k` whose
only unit is `1` and in which one-sided inverses are inverses, two generators of the local cubical
homology `Hₘ(Y, Y ∖ {a}; k) ≅ k` are equal. This is the cubical form of
`TauCeti.eq_of_span_localHomology_eq_top`. -/
theorem eq_of_span_cubicalHomology_eq_top [IsDedekindFiniteMonoid k] [Subsingleton kˣ] {Y : Type u}
    [TopologicalSpace Y]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Y] {m : ℕ} (hm : finrank ℝ E = m) (a : Y)
    {v w : ((TopPair.ofSubset (X := TopCat.of Y) {a}ᶜ).cubicalChainComplex k).homology m}
    (hv : k ∙ v = ⊤) (hw : k ∙ w = ⊤) : v = w := by
  have hinj := (ModuleCat.mono_iff_injective
    (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (X := TopCat.of Y) {a}ᶜ) m).inv).1
      inferInstance
  exact hinj (eq_of_span_localHomology_eq_top k hm
    ((ModuleCat.span_singleton_apply_eq_top_iff _).2 hv)
    ((ModuleCat.span_singleton_apply_eq_top_iff _).2 hw))

/-- **The local classes of a cubical class along an open set vanish on whole preconnected sets.**
Let `Y` be a manifold, `U ⊆ Y` open, `θ` a class of the relative cubical homology
`Hₘ(Y, Y ∖ U; k)`, and `S ⊆ U` preconnected. If the image of `θ` in the local cubical homology
`Hₘ(Y, Y ∖ {x}; k)` vanishes at one point `x` of `S`, it vanishes at every point of `S`. This is the
cubical form of `TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected`. -/
theorem homologyMap_cubicalChainComplexMap_eq_zero_of_isPreconnected {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E Y] {U S : Set Y} (hU : IsOpen U)
    (hS : IsPreconnected S) (hSU : S ⊆ U) {m : ℕ}
    {θ : ((TopPair.ofSubset (X := TopCat.of Y) Uᶜ).cubicalChainComplex k).homology m}
    {x y : Y} (hx : x ∈ S) (hy : y ∈ S)
    (hθ : (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
      (TopPair.ofSubsetMap (𝟙 (TopCat.of Y))
        (compl_subset_compl.2 (singleton_subset_iff.2 (hSU hx))))) m).hom θ = 0) :
    (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
      (TopPair.ofSubsetMap (𝟙 (TopCat.of Y))
        (compl_subset_compl.2 (singleton_subset_iff.2 (hSU hy))))) m).hom θ = 0 := by
  -- Through the comparison with singular homology, the cubical local classes of `θ` are the
  -- singular local classes of its singular counterpart.
  have key (z : Y) (hz : z ∈ U) :
      (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (X := TopCat.of Y) {z}ᶜ) m).inv.hom
        ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
          (TopPair.ofSubsetMap (𝟙 (TopCat.of Y))
            (compl_subset_compl.2 (singleton_subset_iff.2 hz)))) m).hom θ) =
      localHomologyRestriction (ModuleCat.of k k) (singleton_subset_iff.2 hz) m
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (X := TopCat.of Y) Uᶜ) m).inv.hom
          θ) := by
    rw [localHomologyRestriction_def]
    exact congr(($(TopPair.singularCubicalHomologyIso_inv_naturality k
      (TopPair.ofSubsetMap (𝟙 (TopCat.of Y))
        (compl_subset_compl.2 (singleton_subset_iff.2 hz))) m)).hom θ)
  apply (ModuleCat.mono_iff_injective (TopPair.singularCubicalHomologyIso k
    (TopPair.ofSubset (X := TopCat.of Y) {y}ᶜ) m).inv).1 inferInstance
  refine ((key y (hSU hy)).trans ?_).trans (map_zero _).symm
  refine localHomologyRestriction_eq_zero_of_isPreconnected (E := E) _ hU hS hSU hx hy ?_
  rw [← key x (hSU hx), hθ, map_zero]

/-- **An equality of local classes spreads along preconnected sets.** Let `Y` be a manifold,
`U ⊆ Y` open, `g : X → Y` a map sending a subspace `B` of `X` into `Y ∖ U`, `v` a class of the
relative cubical homology `Hₘ(X, B; k)`, `w` a class of the cubical homology `Hₘ(Y; k)`, and
`S ⊆ U` preconnected. If the images of `v` (along `g`) and of `w` in the local cubical homology
`Hₘ(Y, Y ∖ {x}; k)` agree at one point `x` of `S`, they agree at every point of `S`.

For the face condition of representing chain systems, `v` is the class of a face, a cross product
carried along a composition map, and `w` is a signed boundary of a relative fundamental class; the
condition then needs to be checked at one point of each connected component of the face
interior. -/
theorem homologyMap_cubicalChainComplexMap_ofSubsetMap_eq_of_isPreconnected {X : TopCat.{u}}
    {B : Set X} {Y : Type u} [TopologicalSpace Y] [T2Space Y] {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y] {U S : Set Y} (hU : IsOpen U)
    (hS : IsPreconnected S) (hSU : S ⊆ U) {g : X ⟶ TopCat.of Y} (hg : MapsTo g B Uᶜ) {m : ℕ}
    (v : ((TopPair.ofSubset B).cubicalChainComplex k).homology m)
    (w : ((normalizedCubicalChainComplex k).obj (TopCat.of Y)).homology m)
    {x y : Y} (hx : x ∈ S) (hy : y ∈ S)
    (hvw : (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
        (TopPair.ofSubsetMap g
          (hg.mono_right (compl_subset_compl.2 (singleton_subset_iff.2 (hSU hx)))))) m).hom v =
      (HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset (X := TopCat.of Y) {x}ᶜ).map)) m).hom w) :
    (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
        (TopPair.ofSubsetMap g
          (hg.mono_right (compl_subset_compl.2 (singleton_subset_iff.2 (hSU hy)))))) m).hom v =
      (HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset (X := TopCat.of Y) {y}ᶜ).map)) m).hom w := by
  -- The restriction from the local homology along `U` to the local homology at a point of `U`.
  let ρ (z : Y) (hz : z ∈ U) :
      TopPair.ofSubset (X := TopCat.of Y) Uᶜ ⟶ TopPair.ofSubset (X := TopCat.of Y) {z}ᶜ :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (compl_subset_compl.2 (singleton_subset_iff.2 hz))
  -- Both sides at a point `z` of `U` factor through the local homology along `U`.
  have hv (z : Y) (hz : z ∈ U) :
      (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap g
          (hg.mono_right (compl_subset_compl.2 (singleton_subset_iff.2 hz))))) m).hom v =
        (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k (ρ z hz)) m).hom
          ((HomologicalComplex.homologyMap
            (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap g hg)) m).hom v) :=
    (TopPair.homologyMap_cubicalChainComplexMap_ofSubsetMap_apply_of_comp_eq _ _ _
      (Category.comp_id _) m v).symm
  have hw (z : Y) (hz : z ∈ U) :
      (HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
          (TopPair.ofSubset (X := TopCat.of Y) {z}ᶜ).map)) m).hom w =
        (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k (ρ z hz)) m).hom
          ((HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
            (TopPair.ofSubset (X := TopCat.of Y) Uᶜ).map)) m).hom w) := by
    have e := congr((HomologicalComplex.homologyMap
      $(TopPair.π_cubicalChainComplexMap_ofSubsetMap_id k (X := TopCat.of Y) (B := Uᶜ)
        (B' := {z}ᶜ) (compl_subset_compl.2 (singleton_subset_iff.2 hz))) m).hom w)
    simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp] at e
    exact e.symm
  -- So the equality at `z` is the vanishing at `z` of the local class of one class along `U`.
  rw [hv x (hSU hx), hw x (hSU hx), ← sub_eq_zero, ← map_sub] at hvw
  rw [hv y (hSU hy), hw y (hSU hy), ← sub_eq_zero, ← map_sub]
  exact homologyMap_cubicalChainComplexMap_eq_zero_of_isPreconnected (E := E) hU hS hSU hx hy hvw

/-- **The top cubical homology of a space with compact collared boundary embeds in its relative
homology.** Let `X` be a Hausdorff space and `j : N → X` an open embedding of a manifold `N` of
dimension `n` without boundary, whose complement `∂X = X ∖ j(N)` is compact and collared. Then
`Hₙ(X; k) → Hₙ(X, ∂X; k)` is injective on normalized cubical homology. This is the cubical form of
`TauCeti.injective_singularHomologyπ_of_isCollared`. -/
theorem injective_homologyMap_cokernel_π_of_isCollared {X : TopCat.{u}} [T2Space X]
    {N : Type u} [TopologicalSpace N] {j : N → X} (hj : IsOpenEmbedding j)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E N] {n : ℕ} (hn : finrank ℝ E = n) (hA : IsCompact (range j)ᶜ)
    (hcol : IsCollared (Subtype.val : ↥(range j)ᶜ → X)) :
    Function.Injective (HomologicalComplex.homologyMap (cokernel.π
      ((normalizedCubicalChainComplex k).map (TopPair.ofSubset (range j)ᶜ).map)) n).hom := by
  have := isCompact_iff_compactSpace.1 hA
  have hs := injective_singularHomologyπ_of_isCollared (ModuleCat.of k k) hn hj
    (by rw [Subtype.range_coe, compl_compl]) hcol
  -- Read through the cubical–singular comparisons, the map is the singular one.
  have e := TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv k
    (TopPair.ofSubset (range j)ᶜ) n
  intro a b hab
  refine (ConcreteCategory.bijective_of_isIso
    (TauCeti.singularCubicalHomologyIso k (TopPair.ofSubset (range j)ᶜ).fst n).inv).1 (hs ?_)
  exact (ConcreteCategory.congr_hom e a).symm.trans
    ((congrArg (TopPair.singularCubicalHomologyIso k _ n).inv.hom hab).trans
      (ConcreteCategory.congr_hom e b))

variable (k) in
/-- **The point cube represents the class of the point.** In the relative cubical homology
`H₀(X, X ∖ S; k)`, the point cube at `x` represents the class corresponding, under the
cubical–singular comparison, to the class of `x` in the singular homology `H₀(X, X ∖ S; k)`. -/
theorem isCubicalRepresentative_ofCube_point {X : Type u} [TopologicalSpace X] (S : Set X)
    (x : X) :
    (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).IsCubicalRepresentative k
      (NormalizedCubicalChain.ofCube (TopCat.of X) k (SingularCube.point x))
      ((TopPair.singularCubicalHomologyIso k _ 0).hom
        (localHomologyPointClass (ModuleCat.of k k) S (x : TopCat.of X) 1)) := by
  obtain ⟨ν, hν⟩ := TopPair.exists_isCubicalRepresentative_of_dim_zero
    (P := TopPair.ofSubset (Sᶜ : Set (TopCat.of X)))
    (NormalizedCubicalChain.ofCube (TopCat.of X) k (SingularCube.point x))
  -- The point cube is the cycle `cubicalCycleOfPoint`, whose relative class is `ν`.
  have hνz := TopPair.homologyMap_homologyπ_eq_of_isCubicalRepresentative k _
    (cubicalCycleOfPoint k (X := TopCat.of X) x) hν (by
      -- The ambient space of the pair is `X` only up to unfolding, so `rw` does not apply.
      erw [iCycles_cubicalCycleOfPoint, LinearEquiv.apply_symm_apply, sub_self]
      exact zero_mem _)
  -- Read in singular homology, the relative class of the point cycle is the class of the point.
  have h := TopPair.singularHomologyπ_eq_singularCubicalHomologyIso_inv_homologyMap_apply k
    (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))) 0
    ((singularHomology₀Section (ModuleCat.of k k) (x : TopCat.of X)).hom 1)
  -- The ambient space of the pair is `X` only up to unfolding, so `rw` does not apply.
  erw [singularCubicalHomologyIso_hom_singularHomology₀Section, hνz] at h
  have hp : localHomologyPointClass (ModuleCat.of k k) S (x : TopCat.of X) 1 =
      (TopPair.singularCubicalHomologyIso k _ 0).inv ν := by
    rw [← h, localHomologyPointClass_def]
    -- The goal is `(f ≫ g) 1 = g (f 1)`, which holds by the definition of composition in
    -- `ModuleCat`. The composite is well typed only after unfolding the singular homology of the
    -- pair's ambient space to that of `X`, so `ConcreteCategory.comp_apply` does not rewrite it.
    rfl
  rwa [hp, Iso.inv_hom_id_apply]

/-! ### Fundamental classes relative to a subspace -/

/-- A class `ν` of the relative cubical homology `Hₙ(X, B; k)` is a **fundamental class relative
to `B`** when its image in the local homology `Hₙ(X, X ∖ {r}; k)` generates it at every point `r`
outside `B`. When `X` is a compact `T₁` space and `B` is a collared subspace with an `n`-manifold
as its complement, there is exactly one if `1` is the only unit of `k`
(`TauCeti.existsUnique_isFundamentalClassRel`). This is the relative analogue of
`TauCeti.IsFundamentalClass`, read in cubical homology. -/
def IsFundamentalClassRel {X : TopCat.{u}} {B : Set X} {n : ℕ}
    (ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n) : Prop :=
  ∀ r (hr : r ∉ B), (k ∙ (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (𝟙 X) (subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) n).hom
      ((TopPair.singularCubicalHomologyIso k _ n).inv.hom ν)) = ⊤

/-- Unfolding `TauCeti.IsFundamentalClassRel`: the image of `ν` generates the local homology at
every point outside `B`. -/
theorem isFundamentalClassRel_iff {X : TopCat.{u}} {B : Set X} {n : ℕ}
    (ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n) :
    IsFundamentalClassRel ν ↔ ∀ r (hr : r ∉ B), (k ∙ (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 X) (subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) n).hom
        ((TopPair.singularCubicalHomologyIso k _ n).inv.hom ν)) = ⊤ :=
  Iff.rfl

/-- **Fundamental classes in local cubical homology.** A class `ν` of `Hₙ(X, B; k)` is a
fundamental class relative to `B` exactly when its image in the local cubical homology
`Hₙ(X, X ∖ {r}; k)` generates it at every point `r ∉ B`. -/
theorem isFundamentalClassRel_iff_span_homologyMap_eq_top {X : TopCat.{u}} {B : Set X} {n : ℕ}
    (ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n) :
    IsFundamentalClassRel ν ↔ ∀ r (hr : r ∉ B), (k ∙ (HomologicalComplex.homologyMap
      (TopPair.cubicalChainComplexMap k
        (TopPair.ofSubsetMap (𝟙 X) (subset_compl_singleton_iff.2 hr))) n).hom ν) = ⊤ := by
  rw [isFundamentalClassRel_iff]
  refine forall₂_congr fun r hr ↦ ?_
  -- The comparison isomorphism carries the cubical restriction to the singular one.
  have e := congr(($(TopPair.singularCubicalHomologyIso_inv_naturality k
    (TopPair.ofSubsetMap (𝟙 X) (subset_compl_singleton_iff.2 hr)) n)).hom ν)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [← ModuleCat.span_singleton_apply_eq_top_iff
    (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset ({r}ᶜ : Set X)) n).inv, e]

/-- **Unit multiples of fundamental classes.** A unit multiple `a • ν` of a class `ν` of
`Hₙ(X, B; k)` is a fundamental class relative to `B` exactly when `ν` is, since `a • ν` and `ν`
generate the same submodule of the local homology at every point. With integral coefficients this
says that `-ν` is a fundamental class with `ν`, as the fundamental class of the reversed
orientation. -/
theorem isFundamentalClassRel_smul_iff {X : TopCat.{u}} {B : Set X} {n : ℕ} {a : k}
    (ha : IsUnit a) (ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n) :
    IsFundamentalClassRel (a • ν) ↔ IsFundamentalClassRel ν := by
  simp only [isFundamentalClassRel_iff, map_smul, Submodule.span_singleton_smul_eq ha]

/-- **Fundamental classes relative to the complement of a range**, read through the local homology
restrictions: a class of `Hₙ(X, X ∖ j(N); k)` is a fundamental class relative to `X ∖ j(N)` exactly
when its image in the local homology generates it at every point `j q`. -/
theorem isFundamentalClassRel_compl_range_iff {X : TopCat.{u}} {N : Type*} {j : N → X} {n : ℕ}
    (ν : ((TopPair.ofSubset (range j)ᶜ).cubicalChainComplex k).homology n) :
    IsFundamentalClassRel ν ↔ ∀ q : N, (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self q)) n
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j)ᶜ) n).inv.hom ν)) =
      ⊤ := by
  refine ⟨fun hν q ↦ ?_, fun hν r hr ↦ ?_⟩
  · rw [localHomologyRestriction_def]
    exact hν _ (not_not.2 (mem_range_self q))
  · obtain ⟨q, rfl⟩ := not_not.1 hr
    have := hν q
    rwa [localHomologyRestriction_def] at this

/-- **Fundamental classes relative to a subspace are natural under homeomorphisms of pairs.** A
homeomorphism `e : X ≃ₜ Y` carrying `B` onto `B'` carries a fundamental class relative to `B` to a
fundamental class relative to `B'`. This is the cubical form of
`TauCeti.span_singularHomologyMap_ofSubsetIso_hom_eq_top`. -/
theorem IsFundamentalClassRel.map_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {B : Set (TopCat.of X)} {B' : Set (TopCat.of Y)} (e : X ≃ₜ Y)
    (h : ∀ x, x ∈ B ↔ e x ∈ B') {n : ℕ}
    {ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n} (hν : IsFundamentalClassRel ν) :
    IsFundamentalClassRel ((homologyMap (cubicalChainComplexMap k
      (TopPair.ofSubsetMap (TopCat.ofHom e.toContinuousMap) fun x ↦ (h x).1)) n).hom ν) := by
  intro r hr
  -- Through the cubical–singular comparison, the class is the singular push-forward along `e`.
  convert span_singularHomologyMap_ofSubsetIso_hom_eq_top e h hν r hr using 4
  rw [TopPair.ofSubsetIso_hom]
  exact congrArg (fun φ ↦ φ.hom ν) (singularCubicalHomologyIso_inv_naturality (k := k)
    (TopPair.ofSubsetMap (TopCat.ofHom e.toContinuousMap) fun x ↦ (h x).1) n)

variable (k) in
/-- **The fundamental class relative to a collared subspace when `1` is the only unit of the
coefficients.** Let `X` be a compact `T₁` space and `B ⊆ X` a collared subspace whose complement
is the range of an open embedding `ι : M → X` of an `n`-manifold `M` without boundary, as for a
compact topological manifold with boundary `B`. With coefficients in a ring `k` whose only unit is
`1`, such as `ZMod 2`, exactly one class of the relative cubical homology `Hₙ(X, B; k)` is a
fundamental class relative to `B`. This is the cubical form of
`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`. -/
theorem existsUnique_isFundamentalClassRel [IsDedekindFiniteMonoid k] [Subsingleton kˣ]
    {X : TopCat.{u}} [T1Space X] [CompactSpace X] {M : Type u} [TopologicalSpace M] [T2Space M]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n) {ι : M → X} (hι : IsOpenEmbedding ι)
    {B : Set X} (hιB : range ι = Bᶜ) (hB : IsCollared (Subtype.val : B → X)) :
    ∃! ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n, IsFundamentalClassRel ν := by
  obtain rfl : B = (range ι)ᶜ := by rw [hιB, compl_compl]
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_span_localHomologyRestriction_range_eq_top hn hι
    (by rw [Subtype.range_coe, compl_compl]) k hB
  refine ⟨(TopPair.singularCubicalHomologyIso k _ n).hom.hom γ,
    (isFundamentalClassRel_compl_range_iff _).2 fun q ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [ModuleCat.inv_hom_apply]
    exact hγ q
  · rw [← huniq _ ((isFundamentalClassRel_compl_range_iff ν).1 hν), ModuleCat.hom_inv_apply]

/-- **Relative cubical classes are determined by their interior local classes.** Let `ι : M → X` be
an open embedding of an `n`-manifold `M` without boundary into a compact `T₁` space `X`, whose
complement is collared. Two classes of the relative cubical homology `Hₙ(X, X ∖ ι(M); k)` with the
same image in the local homology `Hₙ(X, X ∖ {ι q}; k)` at every interior point `ι q` are equal. This
is the cubical form of `TauCeti.localHomology_range_ext_of_isCollared`. -/
theorem cubicalHomology_compl_range_ext_of_isCollared {X : TopCat.{u}} [T1Space X] [CompactSpace X]
    {M : Type u} [TopologicalSpace M] [T2Space M] {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n)
    {ι : M → X} (hι : IsOpenEmbedding ι)
    (hcol : IsCollared (Subtype.val : ↥(range ι)ᶜ → X))
    {μ μ' : ((TopPair.ofSubset (range ι)ᶜ).cubicalChainComplex k).homology n}
    (h : ∀ q : M, localHomologyRestriction (ModuleCat.of k k)
        (singleton_subset_iff.2 (mem_range_self q)) n
          ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range ι)ᶜ) n).inv.hom μ) =
      localHomologyRestriction (ModuleCat.of k k) (singleton_subset_iff.2 (mem_range_self q)) n
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range ι)ᶜ) n).inv.hom μ')) :
    μ = μ' :=
  (ModuleCat.mono_iff_injective
    (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range ι)ᶜ) n).inv).1 inferInstance
      (localHomology_range_ext_of_isCollared _ hn hι (by rw [Subtype.range_coe, compl_compl]) hcol
        h)

/-- **Relative fundamental classes over a connected interior differ by a unit.** Let `X` be a
compact Hausdorff space and `B ⊆ X` a collared subspace whose complement is the range of an open
embedding `ι : M → X` of a connected `n`-manifold `M` without boundary. With coefficients in a ring
`k` in which one-sided inverses are inverses, such as a commutative ring, two fundamental classes of
`Hₙ(X, B; k)` relative to `B` are unit multiples of one another; over `ℤ` they agree up to sign.
When `1` is the only unit of `k` they are equal, whether or not `M` is connected
(`TauCeti.existsUnique_isFundamentalClassRel`). -/
theorem IsFundamentalClassRel.exists_units_smul_eq [IsDedekindFiniteMonoid k] {X : TopCat.{u}}
    [T2Space X] [CompactSpace X] {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n) {ι : M → X} (hι : IsOpenEmbedding ι)
    {B : Set X} (hιB : range ι = Bᶜ) (hB : IsCollared (Subtype.val : B → X))
    {ν ν' : ((TopPair.ofSubset B).cubicalChainComplex k).homology n}
    (hν : IsFundamentalClassRel ν) (hν' : IsFundamentalClassRel ν') :
    ∃ u : kˣ, ν' = (u : k) • ν := by
  obtain rfl : B = (range ι)ᶜ := by rw [hιB, compl_compl]
  have : T2Space M := hι.isEmbedding.t2Space
  obtain ⟨u, hu⟩ := exists_units_smul_eq_of_forall_span_eq_top hn hι
    (by rw [Subtype.range_coe, compl_compl]) k hB
    ((isFundamentalClassRel_compl_range_iff ν).1 hν)
    ((isFundamentalClassRel_compl_range_iff ν').1 hν')
  refine ⟨u, (ModuleCat.mono_iff_injective
    (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range ι)ᶜ) n).inv).1 inferInstance ?_⟩
  exact hu.trans (map_smul _ _ _).symm

/-- **A fundamental class is a fundamental class relative to every subspace.** If `μ` is a
fundamental class of `Hₙ(M; k)` (`TauCeti.IsFundamentalClass`), with coefficients in any ring `k`,
then for every subspace `B` the relative cubical homology `Hₙ(M, B; k)` has a fundamental class
relative to `B`: the image of `μ` under the quotient map to `Hₙ(M, B; k)`, carried to cubical
homology, whose local image at each point outside `B` is that of `μ`. This is how a fundamental
class of a closed manifold, such as a sphere, enters the statements on relative fundamental
classes of compact manifolds with empty boundary. -/
theorem IsFundamentalClass.exists_isFundamentalClassRel {M : Type u} [TopologicalSpace M] {n : ℕ}
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) n : ModuleCat.{u} k)}
    (hμ : IsFundamentalClass μ) {B : Set (TopCat.of M)} :
    ∃ ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n, IsFundamentalClassRel ν := by
  refine ⟨(TopPair.singularCubicalHomologyIso k _ n).hom.hom
    (((TopPair.ofSubset B).singularHomologyπ (ModuleCat.of k k) n).hom μ), fun r hr ↦ ?_⟩
  rw [ModuleCat.inv_hom_apply]
  -- Restricting the quotient map to `Hₙ(M, B)` to the point `r ∉ B` is the quotient map to
  -- `Hₙ(M, M ∖ {r})`, which sends `μ` to its local image.
  have h := (isFundamentalClass_iff μ).1 hμ r
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ,
    ← TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id (ModuleCat.of k k)
      (subset_compl_singleton_iff.2 hr) n] at h
  exact h

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M] {n : ℕ}
  (o : HomologicalOrientation M F n) (hn : finrank ℝ F = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

/-- **The relative fundamental class in relative cubical homology.** The relative fundamental class
`[X, ∂X]` of `TauCeti.HomologicalOrientation.fundamentalClassRel`, read with coefficients `ℤ` and
carried to the normalized cubical homology `Hₙ(X, ∂X; ℤ)` by the cubical–singular comparison. -/
def cubicalFundamentalClassRel :
    ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalChainComplex ℤ).homology n :=
  (TopPair.singularCubicalHomologyIso ℤ _ n).hom
    ((TopPair.uliftIntSingularHomologyIso _ n).hom (o.fundamentalClassRel hn hι hιf hf))

/-- Read in singular homology through the cubical–singular comparison, the cubical relative
fundamental class is the relative fundamental class with coefficients `ℤ`. -/
theorem singularCubicalHomologyIso_inv_cubicalFundamentalClassRel :
    (TopPair.singularCubicalHomologyIso ℤ _ n).inv.hom
        (o.cubicalFundamentalClassRel hn hι hιf hf) =
      (TopPair.uliftIntSingularHomologyIso _ n).hom (o.fundamentalClassRel hn hι hιf hf) := by
  rw [cubicalFundamentalClassRel, Iso.hom_inv_id_apply]

/-- The cubical relative fundamental class does not depend on the collared map `f` presenting the
boundary `∂X = X ∖ ι(M)`, only on the boundary itself. -/
theorem cubicalFundamentalClassRel_congr {N' : Type*} [TopologicalSpace N'] {f' : N' → X}
    (hιf' : range ι = (range f')ᶜ) (hf' : IsCollared f') :
    o.cubicalFundamentalClassRel hn hι hιf' hf' = o.cubicalFundamentalClassRel hn hι hιf hf := by
  rw [cubicalFundamentalClassRel, cubicalFundamentalClassRel,
    o.fundamentalClassRel_congr hn hι hιf hf hιf' hf']

/-- Carried along the identity of `X`, as a map from the pair `(X, ∂X)` to itself, the cubical
relative fundamental class is unchanged, whichever collared maps `f` and `f'` present the boundary.
This identifies the classes of the two presentations before a change of coefficients. -/
theorem homologyMap_ofSubsetMap_id_cubicalFundamentalClassRel {N' : Type*} [TopologicalSpace N']
    {f' : N' → X} (hιf' : range ι = (range f')ᶜ) (hf' : IsCollared f')
    (h : MapsTo (𝟙 (TopCat.of X)) ((range ι)ᶜ : Set (TopCat.of X)) (range ι)ᶜ) :
    (homologyMap (cubicalChainComplexMap ℤ (ofSubsetMap (𝟙 (TopCat.of X)) h)) n).hom
        (o.cubicalFundamentalClassRel hn hι hιf' hf') =
      o.cubicalFundamentalClassRel hn hι hιf hf := by
  rw [ofSubsetMap_id, cubicalChainComplexMap_id, homologyMap_id, ModuleCat.id_apply,
    o.cubicalFundamentalClassRel_congr hn hι hιf hf hιf' hf']

/-- **The cubical relative fundamental class is a fundamental class relative to the boundary**: its
image generates the integral local homology at every interior point, since the relative
fundamental class restricts to a local orientation there. -/
theorem isFundamentalClassRel_cubicalFundamentalClassRel :
    IsFundamentalClassRel (o.cubicalFundamentalClassRel hn hι hιf hf) :=
  (isFundamentalClassRel_compl_range_iff _).2 fun q ↦ by
    rw [singularCubicalHomologyIso_inv_cubicalFundamentalClassRel]
    exact (o.isLocalOrientation_localHomologyRestriction_fundamentalClassRel hn hι hιf hf
      (mem_range_self q)).span_localHomologyRestriction_uliftIntSingularHomologyIso_hom_eq_top
        (mem_range_self q)

/-- Reversing the orientation negates the cubical relative fundamental class. -/
@[simp]
theorem cubicalFundamentalClassRel_neg :
    (-o).cubicalFundamentalClassRel hn hι hιf hf = -o.cubicalFundamentalClassRel hn hι hιf hf := by
  rw [cubicalFundamentalClassRel, cubicalFundamentalClassRel, fundamentalClassRel_neg, map_neg,
    map_neg]

end HomologicalOrientation

end TauCeti
