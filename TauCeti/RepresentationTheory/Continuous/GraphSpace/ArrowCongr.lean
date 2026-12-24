/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.ArrowCongr
public import TauCeti.RepresentationTheory.Continuous.GraphSpace

/-!
# The graph space representation of a transported operator

Let `f : E →ₗ.[𝕜] F` be an unbounded operator commuting with representations `π` and `ρ` of a
monoid `G`, and let `a : π ≃ π'` and `c : ρ ≃ ρ'` be equivalences of representations. The transport
`c f a⁻¹` (`LinearPMap.arrowCongr`) commutes with `π'` and `ρ'`
(`LinearPMap.IsEquivariant.arrowCongr`), and the equivalence `a × c` between the graph spaces of `f`
and `c f a⁻¹` (`LinearPMap.graphSpaceArrowCongr`) is one of representations
(`LinearPMap.graphSpaceRepresentationArrowCongr`).

## Main declarations

* `LinearPMap.IsEquivariant.arrowCongr`: the transport of an equivariant operator is equivariant.
* `LinearPMap.graphSpaceRepresentationArrowCongr`: the graph space representations of `f` and
  `c f a⁻¹` are equivalent.
-/

public section

namespace LinearPMap

section Equivariant

variable {R G E F E' F' : Type*} [Ring R] [Monoid G] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module R E] [AddCommGroup F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [Module R F] [AddCommGroup E'] [TopologicalSpace E']
  [IsTopologicalAddGroup E'] [Module R E'] [AddCommGroup F'] [TopologicalSpace F']
  [IsTopologicalAddGroup F'] [Module R F'] {f : E →ₗ.[R] F} {π : ContRepresentation R G E}
  {ρ : ContRepresentation R G F} {π' : ContRepresentation R G E'} {ρ' : ContRepresentation R G F'}

/-- The inverse of the underlying continuous linear equivalence of an equivalence of
representations is its inverse as an equivalence of representations. -/
private theorem toContinuousLinearEquiv_symm_apply (a : π.Equiv π') (x : E') :
    a.toContinuousLinearEquiv.symm x = a.symm x :=
  a.toContinuousLinearEquiv.injective <| by
    rw [ContinuousLinearEquiv.apply_symm_apply,
      ContRepresentation.Equiv.toContinuousLinearEquiv_apply,
      ContRepresentation.Equiv.coe_toContIntertwiningMap,
      ContRepresentation.Equiv.apply_symm_apply]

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
  · rw [ContinuousLinearEquiv.coe_symm_toLinearEquiv, toContinuousLinearEquiv_symm_apply,
      toContinuousLinearEquiv_symm_apply]
    exact a.symm.toContIntertwiningMap.isIntertwining g x
  · rw [ContinuousLinearEquiv.coe_symm_toLinearEquiv, toContinuousLinearEquiv_symm_apply,
      toContinuousLinearEquiv_symm_apply]
    exact c.symm.toContIntertwiningMap.isIntertwining g y

end Equivariant

section GraphSpace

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
    rw [ContRepresentation.Equiv.toContinuousLinearEquiv_apply,
      ContRepresentation.Equiv.toContinuousLinearEquiv_apply]
    exact a.toContIntertwiningMap.isIntertwining g _

@[simp]
theorem coe_graphSpaceRepresentationArrowCongr_apply (hf : f.IsEquivariant π ρ) (a : π.Equiv π')
    (c : ρ.Equiv ρ') (z : f.graphSpace) :
    (graphSpaceRepresentationArrowCongr hf a c z : WithLp 2 (E' × F')) =
      WithLp.toLp 2 (a (z : WithLp 2 (E × F)).fst, c (z : WithLp 2 (E × F)).snd) :=
  coe_graphSpaceArrowCongr_apply f a.toContinuousLinearEquiv c.toContinuousLinearEquiv z

/-- The inverse of `LinearPMap.graphSpaceRepresentationArrowCongr` is `a⁻¹ × c⁻¹`. -/
@[simp]
theorem coe_graphSpaceRepresentationArrowCongr_symm_apply (hf : f.IsEquivariant π ρ)
    (a : π.Equiv π') (c : ρ.Equiv ρ')
    (z : (f.arrowCongr (a.toContinuousLinearEquiv : E ≃ₗ[𝕜] E')
      (c.toContinuousLinearEquiv : F ≃ₗ[𝕜] F')).graphSpace) :
    ((graphSpaceRepresentationArrowCongr hf a c).symm z : WithLp 2 (E × F)) =
      WithLp.toLp 2 (a.symm (z : WithLp 2 (E' × F')).fst, c.symm (z : WithLp 2 (E' × F')).snd) := by
  rw [graphSpaceRepresentationArrowCongr, ContRepresentation.Equiv.mk_symm,
    ContRepresentation.Equiv.mk_apply, coe_graphSpaceArrowCongr_symm_apply,
    toContinuousLinearEquiv_symm_apply, toContinuousLinearEquiv_symm_apply]

end GraphSpace

end LinearPMap
