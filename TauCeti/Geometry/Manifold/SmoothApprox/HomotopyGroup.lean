/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.SmoothApprox.Cube
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Homotopy groups of regular map spaces at constant maps

Let the source and target be compact Hausdorff finite-dimensional smooth real manifolds.
Assume the target is boundaryless and is given a smooth embedding into a finite-dimensional
real vector space. Forgetting the regularity of a family then gives a bijection of cubical
homotopy classes at a constant map and an equivalence of homotopy groups in positive dimensions.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 18.16.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold Topology Topology.Homotopy TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H M F G N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- The forgetful map from the weak Whitney topology is bijective on cubical homotopy
classes based at a constant map. -/
theorem bijective_homotopyGroup_map_forgetManifoldWeakWhitney {ι : Type*} [Finite ι]
    (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ N V) (n : ℕ∞) (x : N) :
    Function.Bijective (HomotopyGroup.map (N := ι) ContMDiffMap.forgetManifoldWeakWhitney
      (ContMDiffMap.forgetManifoldWeakWhitney_const (I := I) (J := J) (n := n) (M := M) x)) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro f g hfg
    simp only [HomotopyGroup.map_mk] at hfg
    have h := Quotient.exact hfg
    -- Expose the homotopy relation used by the generalized loop setoid.
    change GenLoop.Homotopic _ _ at h
    rw [GenLoop.Homotopic, GenLoop.coe_map, GenLoop.coe_map] at h
    exact Quotient.sound (homotopicRel_of_forgetManifoldWeakWhitney_comp_homotopicRel
      e n x f.val g.val (GenLoop.boundary f) (GenLoop.boundary g) h)
  · intro a
    refine Quotient.inductionOn a ?_
    intro f
    obtain ⟨g, hg, h⟩ := exists_contMDiffMap_cube_representative (I := I) (J := J)
      n x f.val (GenLoop.boundary f)
    refine ⟨⟦⟨g, hg⟩⟧, ?_⟩
    rw [HomotopyGroup.map_mk]
    apply Quotient.sound
    -- The relation on representatives is homotopy relative to the cube boundary.
    change GenLoop.Homotopic _ _
    rw [GenLoop.Homotopic, GenLoop.coe_map]
    exact h.symm

/-- At a constant map, the forgetful map from the weak Whitney topology induces an
equivalence of homotopy groups in every positive dimension. -/
def homotopyGroupMulEquivForgetManifoldWeakWhitney {ι : Type*}
    [Finite ι] [DecidableEq ι] [Nonempty ι]
    (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ N V) (n : ℕ∞) (x : N) :
    HomotopyGroup ι C^n⟮I, M; J, N⟯ (ContMDiffMap.const x) ≃*
      HomotopyGroup ι C(M, N) (ContinuousMap.const M x) :=
  MulEquiv.ofBijective
    (HomotopyGroup.mapHom ContMDiffMap.forgetManifoldWeakWhitney
      (ContMDiffMap.forgetManifoldWeakWhitney_const x)) (by
    rw [HomotopyGroup.coe_mapHom]
    exact bijective_homotopyGroup_map_forgetManifoldWeakWhitney e n x)

/-- The equivalence on homotopy groups sends a class to its image under the forgetful map. -/
@[simp]
theorem homotopyGroupMulEquivForgetManifoldWeakWhitney_apply {ι : Type*}
    [Finite ι] [DecidableEq ι] [Nonempty ι]
    (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ N V) (n : ℕ∞) (x : N)
    (a : HomotopyGroup ι C^n⟮I, M; J, N⟯ (ContMDiffMap.const x)) :
    homotopyGroupMulEquivForgetManifoldWeakWhitney e n x a =
      HomotopyGroup.map ContMDiffMap.forgetManifoldWeakWhitney
        (ContMDiffMap.forgetManifoldWeakWhitney_const x) a := by
  rw [homotopyGroupMulEquivForgetManifoldWeakWhitney, MulEquiv.ofBijective_apply,
    HomotopyGroup.mapHom_apply]

end TauCeti

end
