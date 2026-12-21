/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Level.Cylindrical.Band.Basic
import TauCeti.Topology.Connected.Level.Band

/-!
# Coordinate changes between cylindrical bands

Two level-preserving product parametrizations on open subsets of a Hausdorff ambient space,
over the same connected set of values, with compact connected cross-sections and a common
point, admit a change of coordinates between the full model products that preserves the
value coordinate and the ambient point. The
construction uses the identification of the bands with a connected component of their union.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 46.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace Diffeomorph

variable {E H P E' H' Q F G M L H'' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {J : ModelWithCorners ℝ F G} [TopologicalSpace P] [ChartedSpace H P]
  [TopologicalSpace Q] [ChartedSpace H' Q] [TopologicalSpace M] [ChartedSpace G M]
  {K : ModelWithCorners ℝ L H''} [TopologicalSpace X] [ChartedSpace H'' X]
  {n : ℕ∞ω} {U W : Opens M} {V : Opens X} {f : M → X}

/-- For two level-preserving product coordinates on open subsets of a Hausdorff `M` over a
connected `V`, with compact connected cross-sections and a common point, there is a `C^n`
diffeomorphism `T` from `P × V` to `Q × V` preserving the value coordinate and satisfying
`e'.symm (T z) = e.symm z` in `M` for every `z`. -/
theorem exists_transition_of_levelBand [CompactSpace P] [PreconnectedSpace P] [CompactSpace Q]
    [PreconnectedSpace Q] [PreconnectedSpace V] [T2Space M]
    (e : U ≃ₘ^n⟮J, I.prod K⟯ P × V) (e' : W ≃ₘ^n⟮J, I'.prod K⟯ Q × V)
    (he : ∀ x : U, ((e x).2 : X) = f x) (he' : ∀ x : W, ((e' x).2 : X) = f x)
    {x : M} (hx : x ∈ U) (hx' : x ∈ W) :
    ∃ T : (P × V) ≃ₘ^n⟮I.prod K, I'.prod K⟯ Q × V,
      ∀ z, (T z).2 = z.2 ∧ (e'.symm (T z) : M) = (e.symm z : M) := by
  have hU := e.toHomeomorph.domain_subset_preimage_of_levelBand he
  have hW := e'.toHomeomorph.domain_subset_preimage_of_levelBand he'
  have hUcont := e.toHomeomorph.continuousOn_of_levelBand he
  have hWcont := e'.toHomeomorph.continuousOn_of_levelBand he'
  have hcont : ContinuousOn f ((U : Set M) ∪ W) :=
    hUcont.union_of_isOpen hWcont U.isOpen W.isOpen
  have hS := union_subset hU hW
  have hUW : U = W := SetLike.coe_injective
    ((e.toHomeomorph.coe_domain_eq_connectedComponentIn_of_levelBand he
      subset_union_left hS hcont hx).trans
      (e'.toHomeomorph.coe_domain_eq_connectedComponentIn_of_levelBand he'
        subset_union_right hS hcont hx').symm)
  subst W
  refine ⟨e.symm.trans e', fun z ↦ ⟨Subtype.ext ?_, ?_⟩⟩
  · rw [Diffeomorph.coe_trans, comp_apply, he']
    simpa only [e.apply_symm_apply] using (he (e.symm z)).symm
  · rw [Diffeomorph.coe_trans, comp_apply, e'.symm_apply_apply]

end Diffeomorph
