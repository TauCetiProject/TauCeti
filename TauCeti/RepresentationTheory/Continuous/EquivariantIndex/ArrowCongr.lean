/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.GraphSpace.ArrowCongr

/-!
# The equivariant index of a transported operator

Let `f : E →ₗ.[𝕜] F` be an unbounded operator commuting with strongly continuous representations
`π` and `ρ` of a monoid `G`, and let `a : π ≃ π'` and `c : ρ ≃ ρ'` be equivalences of
representations. The equivalence `a × c` between the graph spaces of `f` and its transport
`c f a⁻¹` (`LinearPMap.arrowCongr`) is one of representations
(`LinearPMap.graphSpaceRepresentationArrowCongr`), so, when `f` is Fredholm on its graph space,
`c f a⁻¹` has the same equivariant index
(`LinearPMap.equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr`). This is how the index of
an operator between `L²` spaces of sections is read in other models of these spaces, for instance
between the `L²` sections of an orthogonal direct sum of bundles instead of pairs of `L²` sections
of the summands.

## Main declarations

* `LinearPMap.equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr`: `f` and `c f a⁻¹` have the
  same equivariant index.
-/

public section

namespace LinearPMap

variable {𝕜 G E F E' F' : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F']
  [NormedSpace 𝕜 F'] {f : E →ₗ.[𝕜] F} {f' : E' →ₗ.[𝕜] F'} {π : ContRepresentation 𝕜 G E}
  {ρ : ContRepresentation 𝕜 G F} {π' : ContRepresentation 𝕜 G E'} {ρ' : ContRepresentation 𝕜 G F'}

/-- **Transport along equivalences of representations keeps the equivariant index.** Let `f`
commute with strongly continuous representations `π` and `ρ` of `G` and be Fredholm on its graph
space, and let `a : π ≃ π'` and `c : ρ ≃ ρ'` be equivalences of representations. An operator `f'`
equal to the transport `c f a⁻¹` has, on its graph space, the equivariant index of `f`. The
equivariance `hf'` and the Fredholm property `hF'` of `f'` follow from those of `f`, by
`LinearPMap.IsEquivariant.arrowCongr` and `LinearPMap.isFredholm_graphSnd_arrowCongr_iff`; they are
hypotheses so that a caller passes its own proofs. -/
theorem equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr (a : π.Equiv π') (c : ρ.Equiv ρ')
    (h : f' = f.arrowCongr (a.toContinuousLinearEquiv : E ≃ₗ[𝕜] E')
      (c.toContinuousLinearEquiv : F ≃ₗ[𝕜] F'))
    (hf : f.IsEquivariant π ρ) (hF : (graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm)
    (hf' : f'.IsEquivariant π' ρ')
    (hF' : (graphSndIntertwiningMap hf').toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (hπ' : ∀ v, Continuous fun g ↦ π' g v) (hρ' : ∀ w, Continuous fun g ↦ ρ' g w) :
    (graphSndIntertwiningMap hf').equivariantIndex hF'
        (continuous_graphSpaceRepresentation_apply hf' hπ' hρ') hρ' =
      (graphSndIntertwiningMap hf).equivariantIndex hF
        (continuous_graphSpaceRepresentation_apply hf hπ hρ) hρ := by
  subst h
  let e := graphSpaceRepresentationArrowCongr hf a c
  -- Both composites are `(x, f x) ↦ c (f x)`.
  have he : (graphSndIntertwiningMap hf').comp e.toContIntertwiningMap =
      c.toContIntertwiningMap.comp (graphSndIntertwiningMap hf) := by
    ext z
    refine (graphSndIntertwiningMap_apply hf' _).trans (.trans ?_ (congrArg c
      (graphSndIntertwiningMap_apply hf z)).symm)
    exact congrArg WithLp.snd (coe_graphSpaceRepresentationArrowCongr_apply hf a c z)
  rw [← ContIntertwiningMap.equivariantIndex_comp_equiv _ e hF'
      (continuous_graphSpaceRepresentation_apply hf hπ hρ)
      (continuous_graphSpaceRepresentation_apply hf' hπ' hρ') hρ',
    ← ContIntertwiningMap.equivariantIndex_equiv_comp (graphSndIntertwiningMap hf) c hF
      (continuous_graphSpaceRepresentation_apply hf hπ hρ) hρ hρ']
  exact ContIntertwiningMap.equivariantIndex_congr he _ _ _ _

end LinearPMap
