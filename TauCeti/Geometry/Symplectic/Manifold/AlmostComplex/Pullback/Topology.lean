/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Section.Endomorphism

/-!
# Pulling back almost complex structures is continuous

A `Cʳ` diffeomorphism `h : M → N` pulls a `Cⁿ` almost complex structure `J` on `N` back to the
structure `(h^* J)_x = (dh_x)⁻¹ ∘ J_(h x) ∘ dh_x` on `M` when `n + 1 ≤ r`
(`TauCeti.ContMDiffAlmostComplexStructure.pullback`). This file proves that the pullback depends
continuously on `J` for the `Cⁿ` topologies of compact convergence of all derivatives up to
order `n` (`TauCeti.ContMDiffAlmostComplexStructure.frameTopology`), in a covering frame system
of `End(TN)` and any frame system of `End(TM)`, on manifolds with locally compact (in particular
finite-dimensional) models. For smooth structures and a smooth diffeomorphism this is the `C^∞`
topology, and pulling back along `h` is then a homeomorphism, with inverse the pullback along
`h⁻¹`. So the group of diffeomorphisms of `M` acts on the space of smooth almost complex structures
by homeomorphisms; this is the continuity of the action `J ↦ φ^* J` of symplectomorphisms on
compatible almost complex structures used to build the seam-compatible structures of a mapping
torus.

The statement is one about sections of the endomorphism bundles: conjugating `Cⁿ` sections of
`End(TN)` by the differential of `h` is continuous
(`ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp`), and this is
applied to the endomorphisms underlying the almost complex structures.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.continuous_pullback_frameTopology`: pulling back `Cⁿ`
  almost complex structures along a `Cⁿ⁺¹` diffeomorphism is continuous.
* `TauCeti.SmoothAlmostComplexStructure.continuous_pullback_frameTopology`,
  `TauCeti.SmoothAlmostComplexStructure.isHomeomorph_pullback_frameTopology`: pulling back smooth
  almost complex structures along a smooth diffeomorphism is a homeomorphism.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the action of diffeomorphisms on spaces of
  almost complex structures).
* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1 (continuity of composition in the
  compact-open `Cⁿ` topologies).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {n r : ℕ∞} {ι κ : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (e' : κ → Trivialization (E' →L[ℝ] E')
    (π (E' →L[ℝ] E') (fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → Opens N) (hU' : ∀ j, (U' j : Set N) ⊆ (e' j).baseSet)

namespace TauCeti

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

namespace ContMDiffAlmostComplexStructure

/-- **Pulling back `Cⁿ` almost complex structures is continuous.** For a `Cʳ` diffeomorphism
`h : M → N` with `n + 1 ≤ r`, the map `J ↦ h^* J` from the `Cⁿ` almost complex structures on `N`
to those on `M` is continuous for the `Cⁿ` topologies of a covering frame system of `End(TN)` and
any frame system of `End(TM)`. -/
theorem continuous_pullback_frameTopology (hcover' : ∀ y, ∃ j, y ∈ U' j)
    (h : M ≃ₘ^r⟮I, I'⟯ N) (hnr : n + 1 ≤ r) :
    let _ := frameTopology (n := n) e' U' hU'
    let _ := frameTopology (n := n) e U hU
    Continuous fun J : ContMDiffAlmostComplexStructure I' n N ↦ pullback h J hnr := by
  let _ := ContMDiffSection.frameTopology (I := I') (n := n) e' U' hU'
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  intro _ _
  refine (continuous_frameTopology_iff e U hU).2 <|
    ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp e U hU e' U' hU'
      hcover' h hnr (s := toEndomorphism) (fun J x ↦ ?_)
      (isEmbedding_toEndomorphism_frameTopology e' U' hU').continuous
  ext v
  exact pullback_apply h J hnr x v

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

/-- **Pulling back smooth almost complex structures is continuous.** For a smooth diffeomorphism
`h : M → N`, the map `J ↦ h^* J` from the smooth almost complex structures on `N` to those on `M`
is continuous for the `C^∞` topologies of a covering frame system of `End(TN)` and any frame system
of `End(TM)`. -/
theorem continuous_pullback_frameTopology (hcover' : ∀ y, ∃ j, y ∈ U' j)
    (h : M ≃ₘ⟮I, I'⟯ N) :
    let _ := frameTopology e' U' hU'
    let _ := frameTopology e U hU
    Continuous fun J : SmoothAlmostComplexStructure I' N ↦ J.pullback h := by
  let _ := ContMDiffSection.frameTopology (I := I') (n := ∞) e' U' hU'
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  intro _ _
  refine (continuous_frameTopology_iff e U hU).2 <|
    ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp (n := ⊤) (r := ⊤)
      e U hU e' U' hU' hcover' h (by simp) (s := toEndomorphism) (fun J x ↦ ?_)
      (isEmbedding_toEndomorphism_frameTopology e' U' hU').continuous
  ext v
  exact pullback_apply h J x v

/-- **Pulling back smooth almost complex structures is a homeomorphism.** For a smooth
diffeomorphism `h : M → N`, the map `J ↦ h^* J` is a homeomorphism from the smooth almost complex
structures on `N` to those on `M`, for the `C^∞` topologies of covering frame systems, with
inverse the pullback along `h⁻¹`. -/
theorem isHomeomorph_pullback_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (hcover' : ∀ y, ∃ j, y ∈ U' j) (h : M ≃ₘ⟮I, I'⟯ N) :
    let _ := frameTopology e' U' hU'
    let _ := frameTopology e U hU
    IsHomeomorph fun J : SmoothAlmostComplexStructure I' N ↦ J.pullback h := by
  intro _ _
  exact (Homeomorph.mk (Equiv.mk (fun J : SmoothAlmostComplexStructure I' N ↦ J.pullback h)
      (fun J : SmoothAlmostComplexStructure I M ↦ J.pullback h.symm)
      (pullback_symm_pullback h) (pullback_pullback_symm h))
    (continuous_pullback_frameTopology e U hU e' U' hU' hcover' h)
    (continuous_pullback_frameTopology e' U' hU' e U hU hcover h.symm)).isHomeomorph

end SmoothAlmostComplexStructure

end TauCeti
