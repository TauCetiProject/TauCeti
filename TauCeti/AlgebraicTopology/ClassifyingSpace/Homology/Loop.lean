/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.LiftedLoop

/-!
# Lifted representatives of loop classes in group homology

The comparison from singular homology of a quotient to group homology can be evaluated
on a loop using any lift of its chain. For Milnor's classifying space the endpoint of
the lifted loop records the inverse of the fundamental group label. This determines
the boundary to use when comparing the singular resolution with the bar resolution.
-/

public section

open CategoryTheory TauCeti TauCeti.HurewiczOne

universe u
namespace TauCeti

/-- The image of a based loop in the group homology of a discrete group is represented
in the singular resolution by a chain with boundary the translate of the base vertex
by the inverse loop label minus the base vertex. -/
theorem classifyingSpaceSingularHomologyIsoGroupHomology_loopClass
    (k : Type u) [CommRing k] (G : Type u) [Group G]
    (γ : Path (classifyingSpaceBasepoint G) (classifyingSpaceBasepoint G)) :
    let E := TopCat.of (universalGSpace G)
    let B := TopCat.of (classifyingSpace G)
    let P := singularChainsResolution k E G
    let A := Rep.trivial k G k
    let g := classifyingSpaceFundamentalGroupMulEquiv G (FundamentalGroup.fromPath (.mk γ))
    ∃ (c : ((singularChains k).obj E).X 1) (z : (P.complex.coinvariantsTensorObj A).cycles 1),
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
  refine ⟨pathChain k Γ, z, ?_, hz, ?_⟩
  · have h := (classifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff
      (γ := FundamentalGroup.fromPath (.mk γ))).mp rfl
    have hend := hp.coe_monodromy_mk γ ⟨e, he⟩
    rw [singularChains_d_pathChain, smul_universalGSpaceBasepoint]
    exact congrArg₂ (fun a b ↦ pointChain k a - pointChain k b)
      (hend.symm.trans h) (hp.liftPath_zero ..)
  · rw [classifyingSpaceSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology]
    exact hz'

end TauCeti
