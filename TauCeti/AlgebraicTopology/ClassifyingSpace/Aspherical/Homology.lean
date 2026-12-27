/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The homology of a CW `K(G, 1)` with trivial coefficients

Let `X` be an aspherical Hausdorff CW complex, based at an arbitrary point `x`, with fundamental
group identified with `G` by `Ψ : π₁(X, x) ≃* G`. This file defines the comparison
`Hₙ(X; k) ≅ Hₙ(G, k)` of the singular homology of `X` with Mathlib's group homology of the trivial
representation `k`, for every commutative ring `k` and every degree `n`
(`TauCeti.IsAspherical.singularHomologyIsoGroupHomology`). It is the map induced on homology by the
pointed comparison `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv` with Milnor's classifying
space, followed by `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`.

Some isomorphism of this kind follows from the homotopy invariance of singular homology alone,
since `X` is homotopy equivalent to `classifyingSpace G`. The point of this file is that the
comparison is a definite function of `(X, x, Ψ)`: the homology of a `K(G, 1)` is written `Hₙ(G)`
(Hatcher, Section 2.2), and this is the identification that justifies the notation, functorially.

* It is computed by any pointed map `X → classifyingSpace G` inducing `Ψ`, since such maps are
  homotopic relative to the base point
  (`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_eq`). More generally it is computed
  by any map inducing `Ψ` after a change of base point along a path, since such a map is homotopic
  to the pointed ones (`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_eq_of_path`).
* On Milnor's model with its own identification of the fundamental group it is the isomorphism
  `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology` on the nose
  (`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_classifyingSpace`).
* It is natural along pointed maps compatible with a homomorphism of groups
  (`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_naturality`).
* Changing `Ψ` by an isomorphism `α` of groups changes it by `groupHomology.map α`
  (`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_trans_hom`). So it depends on `Ψ`, and
  not only on `X`, whenever an automorphism of `G` acts nontrivially on `Hₙ(G, k)`.

## Main definitions and results

* `TauCeti.IsAspherical.singularHomologyIsoGroupHomology`: `Hₙ(X; k) ≅ Hₙ(G, k)` for an
  aspherical Hausdorff CW complex `X` with `π₁(X, x)` identified with `G`.
* `TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_naturality`: its naturality in
  `(X, Ψ)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.B and Section 2.2.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter II, Section 4.
-/

public section

open CategoryTheory FundamentalGroup

universe u

namespace TauCeti.IsAspherical

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] {x : X} (hX : IsAspherical X x)
  (Ψ : FundamentalGroup X x ≃* G) (k : Type u) [CommRing k] (n : ℕ)

/-- **The homology of a CW `K(G, 1)` is the group homology of `G`.** For an aspherical Hausdorff
CW complex `X` whose fundamental group at `x` is identified with `G` by `Ψ`, the singular homology
`Hₙ(X; k)` is Mathlib's group homology `Hₙ(G, k)` of the trivial representation: the map induced
by the pointed comparison `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`, followed by
`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. It depends only on `(X, x, Ψ)`
(`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_eq`). -/
noncomputable def singularHomologyIsoGroupHomology :
    ((singularChains k).obj (TopCat.of X)).homology n ≅ groupHomology (Rep.trivial k G k) n :=
  (hX.classifyingSpaceHomotopyEquiv Ψ).singularHomologyIso (ModuleCat.of k k) n ≪≫
    classifyingSpaceSingularHomologyIsoGroupHomology k G n

/-- The comparison is computed by any map homotopic to the pointed comparison. -/
private theorem singularHomologyIsoGroupHomology_hom_eq_of_homotopic
    {c : C(X, classifyingSpace G)} (hc : (hX.classifyingSpaceHomotopyEquiv Ψ).toFun.Homotopic c) :
    (hX.singularHomologyIsoGroupHomology Ψ k n).hom =
      HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom c)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom :=
  -- `Iso.trans_hom` does not rewrite here: the two isomorphisms are composed along the
  -- definitional equality `TauCeti.singularHomologyFunctor_obj_obj`.
  congrArg (· ≫ (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom)
    ((((hX.classifyingSpaceHomotopyEquiv Ψ).singularHomologyIso_hom (ModuleCat.of k k) n).trans
      (singularHomologyFunctor_obj_map_eq_homologyMap (ModuleCat.of k k) n _)).trans
      (ContinuousMap.Homotopic.homologyMap_singularChains_map_eq k n hc))

/-- **The comparison is computed by any pointed map inducing `Ψ`.** If `c : X → classifyingSpace G`
sends `x` to the base point and induces `Ψ` on fundamental groups, then
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` is the map `c` induces on homology,
followed by `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
theorem singularHomologyIsoGroupHomology_hom_eq {c : C(X, classifyingSpace G)}
    (hc : c x = classifyingSpaceBasepoint G)
    (hcΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c hc a) = Ψ a) :
    (hX.singularHomologyIsoGroupHomology Ψ k n).hom =
      HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom c)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom :=
  hX.singularHomologyIsoGroupHomology_hom_eq_of_homotopic Ψ k n
    (hX.homotopicRel_classifyingSpaceHomotopyEquiv Ψ hc hcΨ).homotopic

/-- **The comparison is computed by any map inducing `Ψ` after a change of base point.** If
`c : X → classifyingSpace G` is a map, not necessarily pointed, and `γ` is a path from `c x` to the
base point such that `c` followed by the change of base point along `γ` induces `Ψ`, then
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` is the map `c` induces on homology,
followed by `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
theorem singularHomologyIsoGroupHomology_hom_eq_of_path {c : C(X, classifyingSpace G)}
    (γ : Path (c x) (classifyingSpaceBasepoint G))
    (hcΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G
      (fundamentalGroupMulEquivOfPath γ (map c x a)) = Ψ a) :
    (hX.singularHomologyIsoGroupHomology Ψ k n).hom =
      HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom c)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom :=
  hX.singularHomologyIsoGroupHomology_hom_eq_of_homotopic Ψ k n
    (hX.homotopic_classifyingSpaceHomotopyEquiv Ψ γ hcΨ)

/-- **On Milnor's model the comparison is the pinned isomorphism.** For
`X = classifyingSpace G`, based at its base point, with the identification
`classifyingSpaceFundamentalGroupMulEquiv G`,
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` is
`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
@[simp]
theorem singularHomologyIsoGroupHomology_classifyingSpace
    (h : IsAspherical (classifyingSpace G) (classifyingSpaceBasepoint G)) :
    h.singularHomologyIsoGroupHomology (classifyingSpaceFundamentalGroupMulEquiv G) k n =
      classifyingSpaceSingularHomologyIsoGroupHomology k G n := by
  ext1
  rw [h.singularHomologyIsoGroupHomology_hom_eq _ k n (c := .id _) (ContinuousMap.id_apply _)
    fun a ↦ by rw [mapOfEq_id], TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]

/-- **Naturality of the comparison.** Let `X` and `Y` be aspherical Hausdorff CW complexes with
fundamental groups identified with `G` and `H` by `Ψ` and `Ψ'`, `f : X → Y` a pointed map and
`φ : G →* H` a homomorphism with `Ψ' ∘ π₁(f) = φ ∘ Ψ`. Then the comparisons
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` carry the map `f` induces on singular
homology to the change-of-group map `groupHomology.map φ`, with the identity on the trivial
coefficients `k`. -/
@[reassoc]
theorem singularHomologyIsoGroupHomology_hom_naturality {H : Type u} [Group H] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)] {y : Y}
    (hY : IsAspherical Y y) (Ψ' : FundamentalGroup Y y ≃* H) {f : C(X, Y)} (hf : f x = y)
    {φ : G →* H} (hφ : ∀ a, Ψ' (mapOfEq f hf a) = φ (Ψ a)) :
    HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) n ≫
        (hY.singularHomologyIsoGroupHomology Ψ' k n).hom =
      (hX.singularHomologyIsoGroupHomology Ψ k n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n := by
  -- Both `cY ∘ f` and `Bφ ∘ cX` are pointed maps `X → BH` inducing `φ ∘ Ψ`, so `cY ∘ f` computes
  -- the comparison for `X` followed by `groupHomology.map φ`, through the naturality of the
  -- comparison for Milnor's model.
  have hhomotopic :=
    (hX.homotopicRel_classifyingSpaceMap_comp_classifyingSpaceHomotopyEquiv Ψ hY Ψ' hf hφ).homotopic
  set cX := (hX.classifyingSpaceHomotopyEquiv Ψ).toFun
  set cY := (hY.classifyingSpaceHomotopyEquiv Ψ').toFun
  have hcX := hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ
  have hcY := hY.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ'
  rw [hY.singularHomologyIsoGroupHomology_hom_eq Ψ' k n hcY
      (classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hY Ψ'),
    hX.singularHomologyIsoGroupHomology_hom_eq Ψ k n hcX
      (classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hX Ψ),
    Category.assoc, ← MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality]
  simp only [← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
    ← TopCat.ofHom_comp, hhomotopic.homologyMap_singularChains_map_eq k n]

/-- The inverse comparisons `TauCeti.IsAspherical.singularHomologyIsoGroupHomology` carry the
change-of-group map `groupHomology.map φ` to the map induced on singular homology by a pointed map
`f` with `Ψ' ∘ π₁(f) = φ ∘ Ψ`. -/
@[reassoc]
theorem singularHomologyIsoGroupHomology_inv_naturality {H : Type u} [Group H] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)] {y : Y}
    (hY : IsAspherical Y y) (Ψ' : FundamentalGroup Y y ≃* H) {f : C(X, Y)} (hf : f x = y)
    {φ : G →* H} (hφ : ∀ a, Ψ' (mapOfEq f hf a) = φ (Ψ a)) :
    groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n ≫ (hY.singularHomologyIsoGroupHomology Ψ' k n).inv =
      (hX.singularHomologyIsoGroupHomology Ψ k n).inv ≫
        HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) n := by
  rw [Iso.comp_inv_eq, Category.assoc,
    hX.singularHomologyIsoGroupHomology_hom_naturality Ψ k n hY Ψ' hf hφ, Iso.inv_hom_id_assoc]

/-- **Changing the identification of the fundamental group.** Composing `Ψ` with an isomorphism
of groups `α : G ≃* H` composes the comparison
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` with the change-of-group map
`groupHomology.map α`. -/
theorem singularHomologyIsoGroupHomology_trans_hom {H : Type u} [Group H] (α : G ≃* H) :
    (hX.singularHomologyIsoGroupHomology (Ψ.trans α) k n).hom =
      (hX.singularHomologyIsoGroupHomology Ψ k n).hom ≫
        groupHomology.map α.toMonoidHom (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n := by
  rw [← hX.singularHomologyIsoGroupHomology_hom_naturality Ψ k n hX (Ψ.trans α)
    (ContinuousMap.id_apply x)
      fun a ↦ by rw [mapOfEq_id, MulEquiv.trans_apply, MulEquiv.coe_toMonoidHom],
    TopCat.ofHom_id, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    Category.id_comp]

end TauCeti.IsAspherical
