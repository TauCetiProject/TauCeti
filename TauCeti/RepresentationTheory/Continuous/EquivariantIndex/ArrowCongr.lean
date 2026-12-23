/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.ArrowCongr
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.GraphSpace

/-!
# The equivariant index of a transported operator

Let `f : E →ₗ.[𝕜] F` be an unbounded operator commuting with representations `π` and `ρ` of a
group `G`, and let `a : π ≃ π'` and `c : ρ ≃ ρ'` be equivalences of representations. The transport
`c f a⁻¹` (`LinearPMap.arrowCongr`) commutes with `π'` and `ρ'`
(`LinearPMap.IsEquivariant.arrowCongr`), the equivalence `a × c` between the graph spaces of `f` and
`c f a⁻¹` is one of representations (`LinearPMap.graphSpaceRepresentationArrowCongr`), and, when `f`
is Fredholm on its graph space, `c f a⁻¹` has the same equivariant index
(`LinearPMap.equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr`). This is how the index of
an operator between `L²` spaces of sections is read in other models of these spaces, for instance
between the `L²` sections of an orthogonal direct sum of bundles instead of pairs of `L²` sections
of the summands.

## Main declarations

* `LinearPMap.IsEquivariant.arrowCongr`: the transport of an equivariant operator is equivariant.
* `LinearPMap.graphSpaceRepresentationArrowCongr`: the graph space representations of `f` and
  `c f a⁻¹` are equivalent.
* `LinearPMap.equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr`: `f` and `c f a⁻¹` have the
  same equivariant index.
-/

public section

open scoped ContRepresentation

namespace LinearPMap

section Equivariant

variable {R G E F E' F' : Type*} [Ring R] [Monoid G] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module R E] [AddCommGroup F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [Module R F] [AddCommGroup E'] [TopologicalSpace E']
  [IsTopologicalAddGroup E'] [Module R E'] [AddCommGroup F'] [TopologicalSpace F']
  [IsTopologicalAddGroup F'] [Module R F'] {f : E →ₗ.[R] F} {π : ContRepresentation R G E}
  {ρ : ContRepresentation R G F} {π' : ContRepresentation R G E'} {ρ' : ContRepresentation R G F'}

/-- **The transport of an equivariant operator is equivariant.** If `f` commutes with `π` and `ρ`,
then `c f a⁻¹` commutes with `π'` and `ρ'`, for equivalences of representations `a : π ≃ π'` and
`c : ρ ≃ ρ'`. -/
theorem IsEquivariant.arrowCongr (hf : f.IsEquivariant π ρ) (a : π.Equiv π') (c : ρ.Equiv ρ') :
    (f.arrowCongr (a.toContinuousLinearEquiv : E ≃ₗ[R] E')
      (c.toContinuousLinearEquiv : F ≃ₗ[R] F')).IsEquivariant π' ρ' := by
  rw [isEquivariant_iff]
  intro g x y hxy
  rw [mem_graph_arrowCongr_iff] at hxy ⊢
  have h := isEquivariant_iff.1 hf g _ _ hxy
  convert h using 2
  · exact a.symm.toContIntertwiningMap.isIntertwining g x
  · exact c.symm.toContIntertwiningMap.isIntertwining g y

end Equivariant

section Index

variable {𝕜 G E F E' F' : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {f : E →ₗ.[𝕜] F}
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} {π' : ContRepresentation 𝕜 G E'}
  {ρ' : ContRepresentation 𝕜 G F'}

/-- **Transport carries graph space representations to equivalent ones**: the equivalence
`(x, f x) ↦ (a x, c (f x))` between the graph spaces of `f` and `c f a⁻¹`
(`LinearPMap.graphSpaceArrowCongr`) intertwines the representations on them. -/
noncomputable def graphSpaceRepresentationArrowCongr (hf : f.IsEquivariant π ρ) (a : π.Equiv π')
    (c : ρ.Equiv ρ') :
    (f.graphSpaceRepresentation π ρ hf).Equiv
      (graphSpaceRepresentation _ π' ρ' (hf.arrowCongr a c)) :=
  .mk (f.graphSpaceArrowCongr a.toContinuousLinearEquiv c.toContinuousLinearEquiv) fun g ↦ by
    ext1 z
    refine graphFst_injective _ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, graphFst_apply,
      coe_graphSpaceArrowCongr_apply, coe_graphSpaceRepresentation_apply, WithLp.toLp_fst]
    exact a.toContIntertwiningMap.isIntertwining g _

@[simp]
theorem coe_graphSpaceRepresentationArrowCongr_apply (hf : f.IsEquivariant π ρ) (a : π.Equiv π')
    (c : ρ.Equiv ρ') (z : f.graphSpace) :
    (graphSpaceRepresentationArrowCongr hf a c z : WithLp 2 (E' × F')) =
      WithLp.toLp 2 (a (z : WithLp 2 (E × F)).fst, c (z : WithLp 2 (E × F)).snd) :=
  coe_graphSpaceArrowCongr_apply f a.toContinuousLinearEquiv c.toContinuousLinearEquiv z

end Index

/-- **Transport along equivalences of representations keeps the equivariant index.** Let `f`
commute with strongly continuous representations `π` and `ρ` of `G` and be Fredholm on its graph
space, and let `a : π ≃ π'` and `c : ρ ≃ ρ'` be equivalences of representations. An operator `f'`
equal to the transport `c f a⁻¹` has, on its graph space, the equivariant index of `f`. The
equivariance `hf'` and the Fredholm property `hF'` of `f'` follow from those of `f`, by
`LinearPMap.IsEquivariant.arrowCongr` and `LinearPMap.isFredholm_graphSnd_arrowCongr_iff`; they are
hypotheses so that a caller passes its own proofs. -/
theorem equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr {𝕜 G E F E' F' : Type*}
    [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {f : E →ₗ.[𝕜] F} {f' : E' →ₗ.[𝕜] F'}
    {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} {π' : ContRepresentation 𝕜 G E'}
    {ρ' : ContRepresentation 𝕜 G F'} (a : π.Equiv π') (c : ρ.Equiv ρ')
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
