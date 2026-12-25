/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.Analysis.Normed.Lp.ProdLp.Congr
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
public import TauCeti.Topology.Algebra.Module.LinearPMap.ArrowCongr

/-!
# The graph space of a transported operator

For a partial linear map `f : E →ₗ.[𝕜] F` between normed spaces and continuous linear equivalences
`a : E ≃L[𝕜] E'` and `c : F ≃L[𝕜] F'`, the graph of the transport `c f a⁻¹`
(`LinearPMap.arrowCongr`) is the image of the graph of `f` under `a × c`. So `a × c` restricts to a
continuous linear equivalence between the graph spaces (`LinearPMap.graphSpaceArrowCongr`), which
carries the bounded realization of `f` on its graph space to that of `c f a⁻¹`:

`(c f a⁻¹).graphSnd ∘ (a × c) = c ∘ f.graphSnd`

(`LinearPMap.graphSnd_comp_graphSpaceArrowCongr`). In particular `c f a⁻¹` is Fredholm on its graph
space exactly when `f` is (`LinearPMap.isFredholm_graphSnd_arrowCongr_iff`).

## Main declarations

* `LinearPMap.graphSpaceArrowCongr`: the equivalence between the graph spaces of `f` and
  `c f a⁻¹`.
* `LinearPMap.graphFst_comp_graphSpaceArrowCongr` and
  `LinearPMap.graphSnd_comp_graphSpaceArrowCongr`: it intertwines the inclusions of the domains and
  the bounded realizations.
* `LinearPMap.isFredholm_graphSnd_arrowCongr_iff`: the Fredholm property passes through transport.
-/

public section

namespace LinearPMap

variable {𝕜 E F E' F' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  (f : E →ₗ.[𝕜] F) (a : E ≃L[𝕜] E') (c : F ≃L[𝕜] F')

/-- The graph space of `c f a⁻¹` is the image of the graph space of `f` under `a × c`. -/
theorem map_graphSpace_withLpProdCongr :
    f.graphSpace.map ((a.withLpProdCongr 2 c).toLinearEquiv : WithLp 2 (E × F) →ₗ[𝕜] _) =
      (f.arrowCongr (a : E ≃ₗ[𝕜] E') (c : F ≃ₗ[𝕜] F')).graphSpace := by
  ext z
  rw [Submodule.mem_map_equiv, mem_graphSpace_iff, mem_graphSpace_iff, mem_graph_arrowCongr_iff,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv, ContinuousLinearEquiv.withLpProdCongr_symm,
    ContinuousLinearEquiv.withLpProdCongr_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, ContinuousLinearEquiv.coe_symm_toLinearEquiv]

/-- The equivalence `(x, f x) ↦ (a x, c (f x))` from the graph space of `f` onto the graph space of
its transport `c f a⁻¹`. -/
noncomputable def graphSpaceArrowCongr :
    f.graphSpace ≃L[𝕜] (f.arrowCongr (a : E ≃ₗ[𝕜] E') (c : F ≃ₗ[𝕜] F')).graphSpace :=
  ContinuousLinearEquiv.ofSubmodules (a.withLpProdCongr 2 c) _ _
    (f.map_graphSpace_withLpProdCongr a c)

@[simp]
theorem coe_graphSpaceArrowCongr_apply (z : f.graphSpace) :
    (f.graphSpaceArrowCongr a c z : WithLp 2 (E' × F')) =
      WithLp.toLp 2 (a (z : WithLp 2 (E × F)).fst, c (z : WithLp 2 (E × F)).snd) :=
  (ContinuousLinearEquiv.ofSubmodules_apply _ _ z).trans
    (ContinuousLinearEquiv.withLpProdCongr_apply a c _)

/-- The inverse of `LinearPMap.graphSpaceArrowCongr` is `a⁻¹ × c⁻¹`. -/
@[simp]
theorem coe_graphSpaceArrowCongr_symm_apply
    (z : (f.arrowCongr (a : E ≃ₗ[𝕜] E') (c : F ≃ₗ[𝕜] F')).graphSpace) :
    ((f.graphSpaceArrowCongr a c).symm z : WithLp 2 (E × F)) =
      WithLp.toLp 2 (a.symm (z : WithLp 2 (E' × F')).fst, c.symm (z : WithLp 2 (E' × F')).snd) := by
  rw [graphSpaceArrowCongr, ContinuousLinearEquiv.ofSubmodules_symm_apply,
    ContinuousLinearEquiv.withLpProdCongr_symm, ContinuousLinearEquiv.withLpProdCongr_apply]

/-- Read through `LinearPMap.graphSpaceArrowCongr`, the inclusion of the graph space of `c f a⁻¹`
into `E'` is `a` after that of `f`. -/
@[simp]
theorem graphFst_comp_graphSpaceArrowCongr :
    (f.arrowCongr (a : E ≃ₗ[𝕜] E') (c : F ≃ₗ[𝕜] F')).graphFst ∘L
        (f.graphSpaceArrowCongr a c : f.graphSpace →L[𝕜] _) =
      (a : E →L[𝕜] E') ∘L f.graphFst := by
  ext z
  simp

/-- Read through `LinearPMap.graphSpaceArrowCongr`, the bounded realization of `c f a⁻¹` on its
graph space is `c` after that of `f`. -/
@[simp]
theorem graphSnd_comp_graphSpaceArrowCongr :
    (f.arrowCongr (a : E ≃ₗ[𝕜] E') (c : F ≃ₗ[𝕜] F')).graphSnd ∘L
        (f.graphSpaceArrowCongr a c : f.graphSpace →L[𝕜] _) =
      (c : F →L[𝕜] F') ∘L f.graphSnd := by
  ext z
  simp

/-- Transport along continuous linear equivalences preserves and reflects the Fredholm property on
the graph space. -/
@[simp]
theorem isFredholm_graphSnd_arrowCongr_iff [CompleteSpace 𝕜] :
    (f.arrowCongr (a : E ≃ₗ[𝕜] E') (c : F ≃ₗ[𝕜] F')).graphSnd.IsFredholm ↔
      f.graphSnd.IsFredholm := by
  rw [← ContinuousLinearMap.isFredholm_comp_equiv (f := f.graphSpaceArrowCongr a c),
    graphSnd_comp_graphSpaceArrowCongr, ContinuousLinearMap.isFredholm_equiv_comp]

end LinearPMap
