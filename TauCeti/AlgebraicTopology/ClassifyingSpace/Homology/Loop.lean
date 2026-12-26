/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.LiftedLoop
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FirstHomology

/-!
# Lifted representatives of loop classes in group homology

The comparison from singular homology of a quotient to group homology can be evaluated
on a loop using any lift of its chain. For Milnor's classifying space the endpoint of
the lifted loop records the inverse of the fundamental group label. This determines
the boundary to use when comparing the singular resolution with the bar resolution.

So the comparison sends the class of a loop to the class of the `1`-cycle at the inverse of its
label, with coefficient `1`.

## Main results

* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology_loopClass_eq_H1π`: the value of the
  comparison on a loop at the base point of `classifyingSpace G`.
* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology_homologyMap_loopClass`: its value on
  the image of a loop under a pointed map to `classifyingSpace G`.
* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology_int_one_eq_neg`: the two isomorphisms
  `H₁(BG; ℤ) ≅ H₁(G, ℤ)`, from the comparison and from the Hurewicz theorem, differ by a sign.

The group, the coefficient ring `k`, which is commutative, and the source of the pointed map are in
the same universe. The last statement is for `G : Type`, since the singular chains with coefficients
in `ℤ` are defined for spaces in the lowest universe.
-/

public section

open CategoryTheory TauCeti TauCeti.HurewiczOne

universe u
namespace TauCeti

/-- The image of a based loop in the group homology of a discrete group is represented
in the singular resolution by a chain with boundary the translate of the base vertex
by the inverse loop label minus the base vertex. This chain projects to the chain of the loop. -/
theorem classifyingSpaceSingularHomologyIsoGroupHomology_loopClass
    (k : Type u) [CommRing k] (G : Type u) [Group G]
    (γ : Path (classifyingSpaceBasepoint G) (classifyingSpaceBasepoint G)) :
    let E := TopCat.of (universalGSpace G)
    let B := TopCat.of (classifyingSpace G)
    let P := singularChainsResolution k E G
    let A := Rep.trivial k G k
    let g := classifyingSpaceFundamentalGroupMulEquiv G (FundamentalGroup.fromPath (.mk γ))
    ∃ (c : ((singularChains k).obj E).X 1) (z : (P.complex.coinvariantsTensorObj A).cycles 1),
      ((singularChains k).map (TopCat.ofHom ⟨classifyingSpaceProj G,
        continuous_classifyingSpaceProj G⟩)).f 1 c = pathChain k γ.toContinuousMap ∧
      ((singularChains k).obj E).d 1 0 c =
        pointChain k (g⁻¹ • universalGSpaceBasepoint G) -
          pointChain k (universalGSpaceBasepoint G) ∧
      (P.complex.coinvariantsTensorObj A).iCycles 1 z =
        Rep.coinvariantsTensorMk A (Rep.of (singularChainsRepresentation k E G 1)) 1 c ∧
      (classifyingSpaceSingularHomologyIsoGroupHomology k G 1).hom
          (H₁AddEquivHomology k B (loopClass k γ)) =
        (groupHomologyIso A 1 P).inv ((P.complex.coinvariantsTensorObj A).homologyπ 1 z) := by
  let p : TopCat.of (universalGSpace G) ⟶ TopCat.of (classifyingSpace G) :=
    TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  have hp := (isQuotientCoveringMap_classifyingSpaceProj G).isCoveringMap
  let e := universalGSpaceBasepoint G
  have he := classifyingSpaceProj_universalGSpaceBasepoint G
  let Γ := hp.liftPath γ.toContinuousMap e (γ.source.trans he.symm)
  have hΓ : ((singularChains k).map p).f 1 (pathChain k Γ) =
      pathChain k γ.toContinuousMap := by
    rw [singularChains_map_f_pathChain]
    exact congrArg (pathChain k) (ContinuousMap.ext (congrFun (hp.liftPath_lifts ..)))
  obtain ⟨z, hz, hz'⟩ := IsQuotientCoveringMap.singularHomologyIsoGroupHomology_loopClass
    (p := p) (isQuotientCoveringMap_classifyingSpaceProj G) k γ _ hΓ
  refine ⟨pathChain k Γ, z, hΓ, ?_, hz, ?_⟩
  · have h := (classifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff
      (γ := FundamentalGroup.fromPath (.mk γ))).mp rfl
    have hend := hp.coe_monodromy_mk γ ⟨e, he⟩
    rw [singularChains_d_pathChain, smul_universalGSpaceBasepoint]
    exact congrArg₂ (fun a b ↦ pointChain k a - pointChain k b)
      (hend.symm.trans h) (hp.liftPath_zero ..)
  · rw [classifyingSpaceSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology]
    exact hz'

/-- **The comparison sends a loop to the inverse of its label.** The comparison
`classifyingSpaceSingularHomologyIsoGroupHomology` of the singular homology of
`classifyingSpace G` with the group homology of `G` sends the class of a loop `γ` at the base
point to the class of the `1`-cycle `g⁻¹` with coefficient `1`, where `g` is the label of `γ`
under `classifyingSpaceFundamentalGroupMulEquiv`. -/
theorem classifyingSpaceSingularHomologyIsoGroupHomology_loopClass_eq_H1π
    (k : Type u) [CommRing k] (G : Type u) [Group G]
    (γ : Path (classifyingSpaceBasepoint G) (classifyingSpaceBasepoint G)) :
    (classifyingSpaceSingularHomologyIsoGroupHomology k G 1).hom
        (H₁AddEquivHomology k (TopCat.of (classifyingSpace G)) (loopClass k γ)) =
      groupHomology.H1π (Rep.trivial k G k)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial k G k)).inv
          (Finsupp.single (classifyingSpaceFundamentalGroupMulEquiv G
            (FundamentalGroup.fromPath (.mk γ)))⁻¹ 1)) := by
  obtain ⟨c, _, hc, hd, -⟩ := classifyingSpaceSingularHomologyIsoGroupHomology_loopClass k G γ
  rw [classifyingSpaceSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology]
  exact IsQuotientCoveringMap.singularHomologyIsoGroupHomology_loopClass_eq_H1π
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k γ hc hd

/-- For a map `c` from a space `X` to `classifyingSpace G` that sends `x` to the base point, the map
induced by `c` on homology followed by the comparison with group homology sends the class of a loop
`γ` at `x` to the class of the `1`-cycle `g⁻¹` with coefficient `1`, where `g` is the label of the
loop `c ∘ γ`. -/
theorem classifyingSpaceSingularHomologyIsoGroupHomology_homologyMap_loopClass
    (k : Type u) [CommRing k] {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] {x : X}
    (c : C(X, classifyingSpace G)) (hc : c x = classifyingSpaceBasepoint G) (γ : Path x x) :
    (classifyingSpaceSingularHomologyIsoGroupHomology k G 1).hom
        ((HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom c)) 1).hom
          (H₁AddEquivHomology k (TopCat.of X) (loopClass k γ))) =
      groupHomology.H1π (Rep.trivial k G k)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial k G k)).inv
          (Finsupp.single (classifyingSpaceFundamentalGroupMulEquiv G
            (FundamentalGroup.mapOfEq c hc (FundamentalGroup.fromPath (.mk γ))))⁻¹ 1)) := by
  rw [c.mapOfEq_fromPath_mk,
    ← classifyingSpaceSingularHomologyIsoGroupHomology_loopClass_eq_H1π,
    homologyMap_H₁AddEquivHomology_loopClass]
  simp only [TopCat.hom_ofHom]
  rw [loopClass_eq_of_apply_eq _ _
    (congrFun (Path.cast_coe (γ.map c.continuous) hc.symm hc.symm).symm)]

/-- **The two identifications of `H₁(BG; ℤ)` differ by a sign.** The comparison
`classifyingSpaceSingularHomologyIsoGroupHomology`, given by the singular chains of the universal
cover, is the negative of `classifyingSpaceFirstHomologyAddEquivGroupHomology`, given by the
Hurewicz theorem. -/
theorem classifyingSpaceSingularHomologyIsoGroupHomology_int_one_eq_neg {G : Type} [Group G]
    (y : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).homology 1) :
    (classifyingSpaceSingularHomologyIsoGroupHomology ℤ G 1).hom y =
      -classifyingSpaceFirstHomologyAddEquivGroupHomology G y := by
  suffices h : (classifyingSpaceSingularHomologyIsoGroupHomology ℤ G 1).hom.hom.toAddMonoidHom =
      -(classifyingSpaceFirstHomologyAddEquivGroupHomology G).toAddMonoidHom by
    simpa only [neg_apply, AddEquiv.coe_toAddMonoidHom,
      LinearMap.toAddMonoidHom_coe] using DFunLike.congr_fun h y
  refine homology_one_addMonoidHom_ext_of_fundamentalGroup (X := TopCat.of (classifyingSpace G))
    (classifyingSpaceBasepoint G) (.refl ℤ) fun p ↦ ?_
  obtain ⟨γ, rfl⟩ : ∃ γ : Path (classifyingSpaceBasepoint G) (classifyingSpaceBasepoint G),
      FundamentalGroup.fromPath (.mk γ) = p := ⟨_, FundamentalGroup.fromPath_mk_out p⟩
  have h₁ := (classifyingSpaceSingularHomologyIsoGroupHomology_loopClass_eq_H1π ℤ G γ).trans
    (TauCeti.groupHomology.H1π_cycles₁IsoOfIsTrivial_inv_single_inv
      (A := Rep.trivial ℤ G ℤ) _ _)
  have h₂ := classifyingSpaceFirstHomologyAddEquivGroupHomology_loopClass γ
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of (classifyingSpace G)) (.refl ℤ) γ]
    at h₁ h₂
  rw [neg_apply, AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe, h₂]
  exact h₁

end TauCeti
