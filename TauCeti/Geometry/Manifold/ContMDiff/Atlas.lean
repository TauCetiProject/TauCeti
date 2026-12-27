/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Charts of the model vector space read through a preferred chart

On a manifold with a boundaryless model `I`, the extended chart at a point identifies a
neighbourhood of that point with an open subset of the model vector space `E`. A chart `c` of the
`C^n` maximal atlas of `E` itself can therefore be read through it: the composite
`I.symm ∘ c ∘ extChartAt I x` is a chart of the manifold, and it lies in the `C^n` maximal atlas.
This carries normal forms found in the model vector space, such as those produced by an inverse
function theorem in coordinates, back to the manifold.

A chart `φ` of the maximal atlas of a manifold modelled on `E`, times the identity of a normed
space `F`, is smooth on its source as a map `M × F → E × F`, and so is its inverse on its target;
here `E × F` carries the model `𝓘(𝕜, E × F)` of the vector space rather than the product model.

Similarly, a maximal-atlas chart `c` transported to another normed space `F` by a homeomorphism
`Ψ : E ≃ₜ F` via `OpenPartialHomeomorph.extendTrans` is `C^n` on its source when `Ψ` is `C^n` on
the target of `c.extend I`, and its inverse is `C^n` on the target of `c.extendTrans I Ψ` when
`Ψ.symm` is `C^n` on that target.

## Main results

* `TauCeti.conj_mem_maximalAtlas`, `TauCeti.conj_chartAt_mem_maximalAtlas`: a chart of the model
  vector space, read through a chart of the manifold's maximal atlas (or the preferred chart at a
  point), is a chart of the manifold's maximal atlas.
* `TauCeti.contMDiffAt_prodMap_id_of_mem_maximalAtlas`,
  `TauCeti.contMDiffAt_prodMap_symm_id_of_mem_maximalAtlas`: a chart times the identity, and its
  inverse, are smooth.
* `ContMDiffOn.contDiffOn_comp_symm_of_mem_maximalAtlas`,
  `ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas`: a `C^n` map into a normed space, read
  through the inverse of a chart of the maximal atlas, is `C^n`.
* `OpenPartialHomeomorph.toDiffeomorphSourceTarget`: a maximal-atlas chart as a native C^n
  diffeomorphism between its intrinsic open source and target, including models with corners.
* `TauCeti.extChartAtDiffeomorph`: on a boundaryless model, the extended chart at a point as a
  native `C^n` diffeomorphism from `TauCeti.chartSourceOpens` onto `TauCeti.extChartTargetOpens`,
  the open target of the chart in the model vector space.
* `TauCeti.contDiffOn_extChartAt_comp_symm`,
  `TauCeti.isCompact_inter_preimage_extChartAt_comp_symm`: on a boundaryless model, the transition
  map between two preferred charts is `C^n` and proper between open sets of the model vector space
  corresponding to the same subset of the manifold.
* `TauCeti.isOpenEmbedding_extChartAt_symm`: on a boundaryless model, the inverse extended chart is
  an open embedding of `TauCeti.extChartTargetOpens` into the manifold.
* `TauCeti.extChartAtRestrictDiffeomorph`: the extended chart at a point, restricted to the
  preimage of an open subset `C` of its target, as a native `C^n` diffeomorphism onto `C`; no
  boundarylessness is needed.
* `OpenPartialHomeomorph.contMDiffOn_extendTrans`, `OpenPartialHomeomorph.contMDiffAt_extendTrans`
  and `OpenPartialHomeomorph.contMDiffOn_extendTrans_symm`,
  `OpenPartialHomeomorph.contMDiffAt_extendTrans_symm`: `C^n` regularity of a maximal-atlas chart
  transported by `OpenPartialHomeomorph.extendTrans` and of its inverse.
* `OpenPartialHomeomorph.contDiffOn_comp_symm_of_contMDiffOn`: the transition map between two
  charts with values in a normed space that are `C^n` with `C^n` inverses is `C^n`.
* `OpenPartialHomeomorph.contMDiffAt_extend_symm`: the inverse of an extended chart `e.extend I`
  of the maximal atlas is `C^n` at every point of the interior of its target.
* `ContMDiffAt.contDiffAt_comp_prodMap_extend_symm`: a `C^n` family of maps on `P × M`, depending
  on a parameter in a normed space `P`, read in a chart of the maximal atlas, is `C^n`.
* `OpenPartialHomeomorph.exists_mem_maximalAtlas_source_subset`: any open neighbourhood `U` of a
  point `x` contains the source of a chart of the maximal atlas at `x`, the preferred chart at `x`
  restricted to `U`; translating it gives a chart of the maximal atlas centred at `x`, with
  `e x = 0` (`OpenPartialHomeomorph.exists_mem_maximalAtlas_apply_eq_zero`).
* `ContMDiffAt.contDiffAt_extChartAt_comp`: a `C^n` map from a normed space into a manifold is
  `C^n` when read in an extended chart whose source contains its value.
* `Homeomorph.contMDiffOn_liftCodTransition` and `Homeomorph.liftCodTransition_mem_maximalAtlas`:
  `Homeomorph.liftCodTransition` preserves `C^n` regularity and maximal-atlas membership when
  `L` and `L.symm` are `C^n` on the relevant sets.
-/

public section

open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A chart of the model vector space, read through any chart `c₀` of the maximal atlas of a
manifold with a boundaryless model, is a chart of the manifold's maximal atlas. -/
theorem conj_mem_maximalAtlas [I.Boundaryless] [IsManifold I n M]
    {c₀ : OpenPartialHomeomorph M H} (hc₀ : c₀ ∈ IsManifold.maximalAtlas I n M)
    {c : OpenPartialHomeomorph E E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E) :
    ((c₀.transHomeomorph I.toHomeomorph).trans c).transHomeomorph
      I.toHomeomorph.symm ∈ IsManifold.maximalAtlas I n M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have h1 : ContMDiffOn I 𝓘(𝕜, E) n (I ∘ c₀)
        (((c₀.transHomeomorph I.toHomeomorph).trans c).transHomeomorph
          I.toHomeomorph.symm).source :=
      (I.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc₀)).mono fun y hy => by
        simp only [mfld_simps] at hy
        exact hy.1
    have h2 := (contMDiffOn_of_mem_maximalAtlas hc).comp h1 fun y hy => by
      simp only [mfld_simps] at hy
      exact hy.2
    refine (I.contMDiffOn_symm.comp h2 fun y _ => by simp [I.range_eq_univ]).congr ?_
    intro y _
    simp [mfld_simps, ModelWithCorners.toHomeomorph_apply, ModelWithCorners.toHomeomorph_symm_apply]
  · have hmem : ∀ y ∈ (((c₀.transHomeomorph I.toHomeomorph).trans c).transHomeomorph
        I.toHomeomorph.symm).target,
        I y ∈ c.target ∧ I.symm (c.symm (I y)) ∈ c₀.target := fun y hy => by
      simpa [ModelWithCorners.toHomeomorph_apply, ModelWithCorners.toHomeomorph_symm_apply] using hy
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hc).comp I.contMDiff.contMDiffOn
      fun y hy => (hmem y hy).1
    have h2 := I.contMDiffOn_symm.comp h1 fun y _ => by simp [I.range_eq_univ]
    refine ((contMDiffOn_symm_of_mem_maximalAtlas hc₀).comp h2 fun y hy =>
      (hmem y hy).2).congr ?_
    intro y _
    simp [mfld_simps, ModelWithCorners.toHomeomorph_apply, ModelWithCorners.toHomeomorph_symm_apply]

/-- A chart of the model vector space, read through the preferred chart at `x` of a manifold with
a boundaryless model, is a chart of the manifold's maximal atlas. -/
theorem conj_chartAt_mem_maximalAtlas [I.Boundaryless] [IsManifold I n M] (x : M)
    {c : OpenPartialHomeomorph E E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E) :
    (((chartAt H x).transHomeomorph I.toHomeomorph).trans c).transHomeomorph
      I.toHomeomorph.symm ∈ IsManifold.maximalAtlas I n M :=
  conj_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hc

section ProdMap

variable {F M' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M']
  [ChartedSpace E M'] {φ : OpenPartialHomeomorph M' E}

/-- A chart of the maximal atlas times the identity of a normed space `F` is smooth on its source,
as a map into the vector space `E × F`. -/
theorem contMDiffAt_prodMap_id_of_mem_maximalAtlas
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M') {y : M' × F} (hy : y.1 ∈ φ.source) :
    ContMDiffAt (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, E × F) n (Prod.map φ id) y :=
  ((contMDiffAt_of_mem_maximalAtlas hφ hy).comp y contMDiffAt_fst).prodMk_space contMDiffAt_snd

/-- The inverse of a chart of the maximal atlas, times the identity of a normed space `F`, is
smooth on its target, as a map out of the vector space `E × F`. -/
theorem contMDiffAt_prodMap_symm_id_of_mem_maximalAtlas
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M') {y : E × F} (hy : y.1 ∈ φ.target) :
    ContMDiffAt 𝓘(𝕜, E × F) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n (Prod.map φ.symm id) y :=
  ((contMDiffAt_symm_of_mem_maximalAtlas hφ hy).comp y
    contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt

end ProdMap

section CompSymm

variable {F M' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M']
  [ChartedSpace E M'] {φ : OpenPartialHomeomorph M' E}

/-- A map `f` that is `C^n` on a set `S`, read through the inverse of a chart `φ` of the maximal
atlas, is `C^n` on the set of points of the target of `φ` that `φ.symm` sends into `S`. -/
theorem _root_.ContMDiffOn.contDiffOn_comp_symm_of_mem_maximalAtlas {f : M' → F} {S : Set M'}
    (hf : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) n f S) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M') :
    ContDiffOn 𝕜 n (f ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' S) :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono Set.inter_subset_left) Set.inter_subset_right)

/-- A map `f` that is `C^n` at a point `z` of the source of a chart `φ` of the maximal atlas, read
through the inverse of `φ`, is `C^n` at `φ z`. -/
theorem _root_.ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas {f : M' → F} {z : M'}
    (hf : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) n f z) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M')
    (hz : z ∈ φ.source) : ContDiffAt 𝕜 n (f ∘ φ.symm) (φ z) :=
  contMDiffAt_iff_contDiffAt.1 (hf.comp_of_eq
    (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hz)) (φ.left_inv hz))

end CompSymm

end TauCeti

namespace Homeomorph

section LiftCodTransitionSmooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Lifting a partial homeomorphism `σ` that is `C^n` on its source along a homeomorphism
`L : E ≃ₜ E'' × F` gives a partial homeomorphism that is `C^n` on its source, provided `L` is
`C^n` on that source and `L.symm` is `C^n` on `σ.target ×ˢ Set.univ`. -/
theorem contMDiffOn_liftCodTransition (L : E ≃ₜ E'' × F) {n : ℕ∞ω}
    {σ : OpenPartialHomeomorph E'' E''}
    (hσ : ContMDiffOn 𝓘(𝕜, E'') 𝓘(𝕜, E'') n σ σ.source)
    (hL : ContDiffOn 𝕜 n L (L.liftCodTransition σ).source)
    (hL' : ContDiffOn 𝕜 n L.symm (σ.target ×ˢ (_root_.Set.univ : Set F))) :
    ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, E) n (L.liftCodTransition σ)
      (L.liftCodTransition σ).source := by
  have hcomp : ContDiffOn 𝕜 n (fun u ↦ L.symm (σ (L u).1, (L u).2))
      (L.liftCodTransition σ).source :=
    hL'.comp
      (((hσ.contDiffOn.comp (contDiff_fst.contDiffOn (s := σ.source ×ˢ _root_.Set.univ))
          fun _ hp ↦ hp.1).prodMk contDiff_snd.contDiffOn).comp hL
        fun _ hu ↦ ⟨(L.mem_liftCodTransition_source_iff σ _).mp hu, trivial⟩)
      fun _ hu ↦ ⟨σ.map_source ((L.mem_liftCodTransition_source_iff σ _).mp hu), trivial⟩
  exact hcomp.contMDiffOn.congr fun u _ ↦ L.liftCodTransition_apply σ u

/-- Lifting a chart `σ` of the maximal `C^n` atlas of `E''` along a homeomorphism
`L : E ≃ₜ E'' × F` gives a chart of the maximal `C^n` atlas of `E`, provided `L` is `C^n` on
the union of the source and target and `L.symm` is `C^n` on `(σ.source ∪ σ.target) ×ˢ Set.univ`. -/
theorem liftCodTransition_mem_maximalAtlas (L : E ≃ₜ E'' × F) {n : ℕ∞ω}
    {σ : OpenPartialHomeomorph E'' E''} (hσ : σ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E'') n E'')
    (hL : ContDiffOn 𝕜 n L ((L.liftCodTransition σ).source ∪ (L.liftCodTransition σ).target))
    (hL' : ContDiffOn 𝕜 n L.symm ((σ.source ∪ σ.target) ×ˢ (_root_.Set.univ : Set F))) :
    L.liftCodTransition σ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E := by
  refine (L.liftCodTransition σ).mem_maximalAtlas_of_contMDiffOn
    (L.contMDiffOn_liftCodTransition (contMDiffOn_of_mem_maximalAtlas hσ)
      (hL.mono Set.subset_union_left)
      (hL'.mono (Set.prod_mono Set.subset_union_right Set.Subset.rfl))) ?_
  rw [← OpenPartialHomeomorph.symm_source, liftCodTransition_symm]
  exact L.contMDiffOn_liftCodTransition (contMDiffOn_symm_of_mem_maximalAtlas hσ)
    (by simpa only [← liftCodTransition_symm, OpenPartialHomeomorph.symm_source] using
      hL.mono Set.subset_union_right)
    (hL'.mono (Set.prod_mono Set.subset_union_left Set.Subset.rfl))

end LiftCodTransitionSmooth

end Homeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] {e : OpenPartialHomeomorph M H}

/-- The inverse of an extended chart of the maximal `C^n` atlas is `C^n` at every point `y` of the
model vector space of which the target of the extended chart is a neighbourhood, that is, at every
point of the interior of that target. -/
theorem contMDiffAt_extend_symm [ChartedSpace H M] {n : ℕ∞ω}
    (he : e ∈ IsManifold.maximalAtlas I n M) {y : E} (hy : (e.extend I).target ∈ 𝓝 y) :
    ContMDiffAt 𝓘(𝕜, E) I n (e.extend I).symm y :=
  (contMDiffOn_extend_symm he).contMDiffAt (e.extend_target' (I := I) ▸ hy)

end OpenPartialHomeomorph

section Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {P F : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {n : ℕ∞ω} {e : OpenPartialHomeomorph M H} {f : P × M → F} {p : P} {x : M}

/-- **A family of maps read in a chart.** On a manifold with a boundaryless model, let
`f : P × M → F` be `C^n` at `(p, x)` and `e` a chart of the `C^n` maximal atlas whose source
contains `x`. Then the family `(q, y) ↦ f (q, e⁻¹ y)`, read in the extended chart `e`, is `C^n` at
`(p, e x)`. -/
theorem ContMDiffAt.contDiffAt_comp_prodMap_extend_symm
    (hf : ContMDiffAt (𝓘(𝕜, P).prod I) 𝓘(𝕜, F) n f (p, x))
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source) :
    ContDiffAt 𝕜 n (fun q : P × E ↦ f (q.1, (e.extend I).symm q.2)) (p, e.extend I x) := by
  have hmem : e.extend I x ∈ (e.extend I).target :=
    (e.extend I).map_source (by rwa [e.extend_source])
  have hinv : ContMDiffAt 𝓘(𝕜, E) I n (e.extend I).symm (e.extend I x) :=
    e.contMDiffAt_extend_symm he (e.isOpen_extend_target.mem_nhds hmem)
  have hcomp := hf.comp_of_eq (contDiffAt_fst.contMDiffAt.prodMk
    (hinv.comp (p, e.extend I x) contDiffAt_snd.contMDiffAt)) (by simp [e.left_inv hx])
  exact contMDiffAt_iff_contDiffAt.mp hcomp

end Family

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The transition map between two charts of `M` with values in a normed space `F` that are `C^n`,
with `C^n` inverses, is `C^n`. -/
theorem contDiffOn_comp_symm_of_contMDiffOn {e₁ e₂ : OpenPartialHomeomorph M F}
    (h₁ : ContMDiffOn 𝓘(𝕜, F) I n e₁.symm e₁.target) (h₂ : ContMDiffOn I 𝓘(𝕜, F) n e₂ e₂.source) :
    ContDiffOn 𝕜 n (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source := by
  rw [trans_source, symm_source]
  exact contMDiffOn_iff_contDiffOn.1 (h₂.comp (h₁.mono Set.inter_subset_left) fun _ hv ↦ hv.2)

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω}

/-- A chart `c` of the maximal `C^n` atlas, read in `E` and moved to `F` by a homeomorphism `Ψ`
that is `C^n` on the target of `c.extend I`, is `C^n` on its source. -/
theorem contMDiffOn_extendTrans (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) {Ψ : E ≃ₜ F}
    (hΨ : ContDiffOn 𝕜 n Ψ (c.extend I).target) :
    ContMDiffOn I 𝓘(𝕜, F) n (c.extendTrans I Ψ) (c.extendTrans I Ψ).source := by
  rw [c.extendTrans_source, c.coe_extendTrans]
  exact hΨ.contMDiffOn.comp (c.contMDiffOn_extend hc) fun _ hx ↦
    (c.extend I).map_source (by rwa [c.extend_source])

/-- The inverse of `c.extendTrans I Ψ`, for `c` in the maximal `C^n` atlas and `Ψ.symm` of class
`C^n` on the target of `c.extendTrans I Ψ`, is `C^n` on that target. -/
theorem contMDiffOn_extendTrans_symm (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) {Ψ : E ≃ₜ F}
    (hΨ : ContDiffOn 𝕜 n Ψ.symm (c.extendTrans I Ψ).target) :
    ContMDiffOn 𝓘(𝕜, F) I n (c.extendTrans I Ψ).symm (c.extendTrans I Ψ).target := by
  rw [c.extendTrans_target'] at hΨ ⊢
  rw [c.coe_extendTrans_symm]
  exact (contMDiffOn_extend_symm hc).comp hΨ.contMDiffOn
    (c.extend_target' (I := I) ▸ Set.mapsTo_preimage _ _)

/-- A chart `c` of the maximal `C^n` atlas, read in `E` and moved to `F` by a homeomorphism `Ψ`
that is `C^n` at `I (c x)`, is `C^n` at the point `x` of the source of `c`. -/
theorem contMDiffAt_extendTrans (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) {Ψ : E ≃ₜ F} {x : M}
    (hΨ : ContDiffAt 𝕜 n Ψ (I (c x))) (hx : x ∈ c.source) :
    ContMDiffAt I 𝓘(𝕜, F) n (c.extendTrans I Ψ) x := by
  rw [c.coe_extendTrans]
  exact hΨ.contMDiffAt.comp_of_eq (c.contMDiffAt_extend hc hx)
    (by simp only [c.extend_coe, Function.comp_apply])

/-- The inverse of `c.extendTrans I Ψ`, for `c` in the maximal `C^n` atlas and `Ψ.symm` of class
`C^n` at a point `v` of the target of `c.extendTrans I Ψ`, is `C^n` at `v`. -/
theorem contMDiffAt_extendTrans_symm (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) {Ψ : E ≃ₜ F} {v : F}
    (hΨ : ContDiffAt 𝕜 n Ψ.symm v) (hv : v ∈ (c.extendTrans I Ψ).target) :
    ContMDiffAt 𝓘(𝕜, F) I n (c.extendTrans I Ψ).symm v := by
  rw [c.extendTrans_target'] at hv
  rw [c.coe_extendTrans_symm]
  exact (contMDiffAt_extend_symm hc (c.isOpen_extend_target.mem_nhds hv)).comp v hΨ.contMDiffAt

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

/-- A chart of the maximal atlas at `x` whose source lies in a given open neighbourhood `U` of `x`:
the preferred chart at `x`, restricted to `U`. -/
theorem exists_mem_maximalAtlas_source_subset {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} [IsManifold I n M] {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ c : OpenPartialHomeomorph M H,
      c ∈ IsManifold.maximalAtlas I n M ∧ x ∈ c.source ∧ c.source ⊆ U := by
  refine ⟨_, restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hU, ?_⟩
  rw [restr_source' _ _ hU]
  exact ⟨⟨mem_chart_source H x, hx⟩, fun _ hy ↦ hy.2⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω}
  [IsManifold 𝓘(𝕜, E) n M]

/-- **Centred charts.** Every point `x` is the centre of a chart `e` of the maximal atlas, with
`e x = 0` and source inside any prescribed neighbourhood of `x`: a chart of the maximal atlas with
source in that neighbourhood, translated by `-e x`. -/
theorem exists_mem_maximalAtlas_apply_eq_zero (x : M) {W : Set M} (hW : W ∈ nhds x) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M, x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ W := by
  obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.1 hW
  obtain ⟨c, hc, hxc, hcU⟩ :=
    exists_mem_maximalAtlas_source_subset (I := 𝓘(𝕜, E)) (n := n) hU hxU
  -- Translating `c` by `-c x` keeps its source, and reads as `c - c x` with inverse
  -- `t ↦ c⁻¹(t + c x)` on the translated target.
  set e := c.transHomeomorph (Homeomorph.addRight (-c x))
  have hsrc : e.source = c.source := transHomeomorph_source _ _
  have he : ⇑e = fun y ↦ c y + -c x := transHomeomorph_apply _ _
  have hesymm : ⇑e.symm = c.symm ∘ (· + c x) := by
    rw [transHomeomorph_symm_apply, Homeomorph.addRight_symm, neg_neg]
    rfl
  have htgt : e.target = (· + c x) ⁻¹' c.target := by
    rw [transHomeomorph_target, Homeomorph.addRight_symm, neg_neg]
    rfl
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn ?_ ?_, hsrc ▸ hxc,
    by rw [he]; exact add_neg_cancel _, hsrc ▸ hcU.trans hUW⟩
  · rw [he, hsrc]
    exact (contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas hc)
  · rw [hesymm, htgt]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun _ ht ↦ ht

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A chart in the maximal atlas is a native diffeomorphism between its intrinsic open source
and open target. The target is open in H; no boundaryless hypothesis is needed. -/
def toDiffeomorphSourceTarget (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) :
    (⟨c.source, c.open_source⟩ : TopologicalSpace.Opens M) ≃ₘ^n⟮I, I⟯
      (⟨c.target, c.open_target⟩ : TopologicalSpace.Opens H) where
  toEquiv := c.toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    intro x
    exact ((contMDiffOn_of_mem_maximalAtlas hc x.val x.property).contMDiffAt
      (c.open_source.mem_nhds x.property)).comp x contMDiff_subtypeVal.contMDiffAt
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    intro x
    exact ((contMDiffOn_symm_of_mem_maximalAtlas hc x.val x.property).contMDiffAt
      (c.open_target.mem_nhds x.property)).comp x contMDiff_subtypeVal.contMDiffAt

@[simp]
theorem toDiffeomorphSourceTarget_apply_coe (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M)
    (x : (⟨c.source, c.open_source⟩ : TopologicalSpace.Opens M)) :
    (c.toDiffeomorphSourceTarget hc x : H) = c x := by
  unfold toDiffeomorphSourceTarget
  rfl

@[simp]
theorem toDiffeomorphSourceTarget_symm_apply_coe (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M)
    (x : (⟨c.target, c.open_target⟩ : TopologicalSpace.Opens H)) :
    ((c.toDiffeomorphSourceTarget hc).symm x : M) = c.symm x := by
  unfold toDiffeomorphSourceTarget
  rfl

end OpenPartialHomeomorph

namespace TauCeti

open TopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

variable (H) in
/-- The domain of the preferred chart at `x`, as an open subset of the manifold. -/
def chartSourceOpens (x : M) : Opens M :=
  ⟨(chartAt H x).source, (chartAt H x).open_source⟩

@[simp]
theorem coe_chartSourceOpens (x : M) : (chartSourceOpens H x : Set M) = (chartAt H x).source :=
  (rfl)

@[simp]
theorem mem_chartSourceOpens {x y : M} : y ∈ chartSourceOpens H x ↔ y ∈ (chartAt H x).source :=
  Iff.rfl

variable (I) in
/-- On a boundaryless model, the target of the extended chart at `x`, as an open subset of the
model vector space. -/
def extChartTargetOpens [I.Boundaryless] (x : M) : Opens E :=
  ⟨(extChartAt I x).target, isOpen_extChartAt_target x⟩

@[simp]
theorem coe_extChartTargetOpens [I.Boundaryless] (x : M) :
    (extChartTargetOpens I x : Set E) = (extChartAt I x).target :=
  (rfl)

@[simp]
theorem mem_extChartTargetOpens [I.Boundaryless] {x : M} {z : E} :
    z ∈ extChartTargetOpens I x ↔ z ∈ (extChartAt I x).target :=
  Iff.rfl

/-- On an open subset of the model space the target of every preferred chart is the open subset. -/
theorem extChartTargetOpens_opens_model_space (Ω : Opens E) (x : Ω) :
    extChartTargetOpens 𝓘(𝕜, E) x = Ω :=
  Opens.ext ((coe_extChartTargetOpens x).trans (Opens.extChartAt_opens_target Ω x))

variable (n) in
/-- On a boundaryless model, the extended chart at `x` is a native `C^n` diffeomorphism from the
domain of the chart onto its open target in the model vector space. -/
def extChartAtDiffeomorph [I.Boundaryless] [IsManifold I n M] (x : M) :
    chartSourceOpens H x ≃ₘ^n⟮I, 𝓘(𝕜, E)⟯ extChartTargetOpens I x where
  toFun p := ⟨extChartAt I x p, (extChartAt I x).map_source (by
    rw [extChartAt_source]
    exact p.property)⟩
  invFun z := ⟨(extChartAt I x).symm z, by
    have h := (extChartAt I x).map_target z.property
    rw [extChartAt_source] at h
    exact h⟩
  left_inv p := Subtype.ext <| (extChartAt I x).left_inv (by
    rw [extChartAt_source]
    exact p.property)
  right_inv z := Subtype.ext <| (extChartAt I x).right_inv z.property
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (extChartTargetOpens I x) _).mp
    ((contMDiffOn_extChartAt (x := x)).comp_contMDiff contMDiff_subtypeVal fun p ↦ p.property)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (chartSourceOpens H x) _).mp
    ((contMDiffOn_extChartAt_symm x).comp_contMDiff contMDiff_subtypeVal fun z ↦ z.property)

@[simp]
theorem coe_extChartAtDiffeomorph_apply [I.Boundaryless] [IsManifold I n M] (x : M)
    (p : chartSourceOpens H x) :
    (extChartAtDiffeomorph (I := I) n x p : E) = extChartAt I x p :=
  (rfl)

@[simp]
theorem coe_extChartAtDiffeomorph_symm_apply [I.Boundaryless] [IsManifold I n M] (x : M)
    (z : extChartTargetOpens I x) :
    ((extChartAtDiffeomorph (I := I) n x).symm z : M) = (extChartAt I x).symm z :=
  (rfl)

/-- On a boundaryless model, the inverse of the extended chart at `x` embeds its open target as
an open subset of the manifold. -/
theorem isOpenEmbedding_extChartAt_symm [I.Boundaryless] (x : M) :
    Topology.IsOpenEmbedding (fun z : extChartTargetOpens I x ↦ (extChartAt I x).symm z) :=
  (chartSourceOpens H x).isOpenEmbedding'.comp
    (extChartAtDiffeomorph (I := I) 0 x).symm.toHomeomorph.isOpenEmbedding

variable (n) in
/-- The extended chart at `x` restricts to a native `C^n` diffeomorphism from the open subset
`U = (chartAt H x).source ∩ (extChartAt I x)⁻¹' C` of the manifold onto an open subset `C` of the
model vector space contained in the target of the chart. No boundarylessness is needed, since `C`
lies in the target. -/
def extChartAtRestrictDiffeomorph [IsManifold I n M] (x : M) {U : Opens M} {C : Opens E}
    (hC : (C : Set E) ⊆ (extChartAt I x).target)
    (hU : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) :
    U ≃ₘ^n⟮I, 𝓘(𝕜, E)⟯ C where
  toFun p := ⟨extChartAt I x p, by
    have h : (p : M) ∈ (U : Set M) := p.property
    rw [hU] at h
    exact h.2⟩
  invFun z := ⟨(extChartAt I x).symm z, by
    have h := (extChartAt I x).map_target (hC z.property)
    rw [extChartAt_source] at h
    rw [← SetLike.mem_coe, hU]
    refine ⟨h, ?_⟩
    rw [Set.mem_preimage, (extChartAt I x).right_inv (hC z.property)]
    exact z.property⟩
  left_inv p := Subtype.ext <| (extChartAt I x).left_inv (by
    have h : (p : M) ∈ (U : Set M) := p.property
    rw [hU] at h
    rw [extChartAt_source]
    exact h.1)
  right_inv z := Subtype.ext <| (extChartAt I x).right_inv (hC z.property)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff C _).mp
    ((contMDiffOn_extChartAt (x := x)).comp_contMDiff contMDiff_subtypeVal fun p ↦ by
      have h : (p : M) ∈ (U : Set M) := p.property
      rw [hU] at h
      exact h.1)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).mp
    ((contMDiffOn_extChartAt_symm x).comp_contMDiff contMDiff_subtypeVal fun z ↦ hC z.property)

@[simp]
theorem coe_extChartAtRestrictDiffeomorph_apply [IsManifold I n M] (x : M) {U : Opens M}
    {C : Opens E} (hC : (C : Set E) ⊆ (extChartAt I x).target)
    (hU : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) (p : U) :
    (extChartAtRestrictDiffeomorph n x hC hU p : E) = extChartAt I x p :=
  (rfl)

@[simp]
theorem coe_extChartAtRestrictDiffeomorph_symm_apply [IsManifold I n M] (x : M) {U : Opens M}
    {C : Opens E} (hC : (C : Set E) ⊆ (extChartAt I x).target)
    (hU : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) (z : C) :
    ((extChartAtRestrictDiffeomorph n x hC hU).symm z : M) = (extChartAt I x).symm z :=
  (rfl)

open Set Filter
open scoped Topology

section Transition

variable [I.Boundaryless] {x y : M} {Ω₁ Ω₂ : Opens E}

/-- If `Ω₁` and `Ω₂` correspond to the same subset of the manifold in the charts at `x` and `y`,
then `Ω₁` lies in the domain of the transition map. -/
theorem subset_extChartAt_symm_trans_source (h₁ : Ω₁ ≤ extChartTargetOpens I x)
    (h₂ : Ω₂ ≤ extChartTargetOpens I y)
    (h : (extChartAt I x).symm '' Ω₁ = (extChartAt I y).symm '' Ω₂) :
    (Ω₁ : Set E) ⊆ ((extChartAt I x).symm ≫ extChartAt I y).source := fun z hz ↦ by
  obtain ⟨w, hw, hwz⟩ := h.subset (mem_image_of_mem _ hz)
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact ⟨mem_extChartTargetOpens.1 (h₁ hz),
    mem_preimage.2 (hwz ▸ (extChartAt I y).map_target (mem_extChartTargetOpens.1 (h₂ hw)))⟩

/-- The transition map between two preferred charts is `C^n` on every open set in its domain. -/
theorem contDiffOn_extChartAt_comp_symm [IsManifold I n M]
    (h₁ : Ω₁ ≤ extChartTargetOpens I x) (h₂ : Ω₂ ≤ extChartTargetOpens I y)
    (h : (extChartAt I x).symm '' Ω₁ = (extChartAt I y).symm '' Ω₂) :
    ContDiffOn 𝕜 n (extChartAt I y ∘ (extChartAt I x).symm) Ω₁ :=
  (contDiffOn_ext_coord_change y x).mono (subset_extChartAt_symm_trans_source h₁ h₂ h)

/-- The transition map is proper between open sets corresponding to the same subset of the
manifold. -/
theorem isCompact_inter_preimage_extChartAt_comp_symm
    (h₁ : Ω₁ ≤ extChartTargetOpens I x) (h₂ : Ω₂ ≤ extChartTargetOpens I y)
    (h : (extChartAt I x).symm '' Ω₁ = (extChartAt I y).symm '' Ω₂) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω₂) :
    IsCompact ((Ω₁ : Set E) ∩ (extChartAt I y ∘ (extChartAt I x).symm) ⁻¹' K) := by
  -- It is the image of `K` under the inverse transition map.
  have hsub := subset_extChartAt_symm_trans_source h₂ h₁ h.symm
  replace h₁ (z : E) (hz : z ∈ Ω₁) : z ∈ (extChartAt I x).target :=
    mem_extChartTargetOpens.1 (h₁ hz)
  replace h₂ (z : E) (hz : z ∈ Ω₂) : z ∈ (extChartAt I y).target :=
    mem_extChartTargetOpens.1 (h₂ hz)
  suffices heq : (Ω₁ : Set E) ∩ (extChartAt I y ∘ (extChartAt I x).symm) ⁻¹' K =
      (extChartAt I x ∘ (extChartAt I y).symm) '' K by
    rw [heq]
    refine hK.image_of_continuousOn ((continuousOn_extChartAt x).comp
      ((continuousOn_extChartAt_symm y).mono fun z hz ↦ h₂ z (hKΩ hz)) fun z hz ↦ ?_)
    have := hsub (hKΩ hz)
    rw [PartialEquiv.trans_source] at this
    exact this.2
  ext z
  constructor
  · rintro ⟨hz, hzK⟩
    obtain ⟨w, hw, hwz⟩ := h.subset (mem_image_of_mem _ hz)
    refine ⟨_, hzK, ?_⟩
    simp only [Function.comp_apply]
    rw [← hwz, (extChartAt I y).right_inv (h₂ w hw), hwz, (extChartAt I x).right_inv (h₁ z hz)]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hzw⟩ := h.superset (mem_image_of_mem _ (hKΩ hw))
    simp only [Function.comp_apply, ← hzw, (extChartAt I x).right_inv (h₁ z hz)]
    refine ⟨hz, ?_⟩
    rwa [mem_preimage, Function.comp_apply, hzw, (extChartAt I y).right_inv (h₂ w (hKΩ hw))]

end Transition

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A `C^n` map into the model space composes with the inverse extended chart at a point
where its value lies in the chart target, provided nearby values lie in the model range. -/
theorem _root_.ContMDiffAt.extChartAt_symm_comp_of_eventually_mem_range
    [IsManifold I n M] {P : N → E} {x : N} {a : M}
    (hP : ContMDiffAt J 𝓘(𝕜, E) n P x) (hrange : ∀ᶠ z in 𝓝 x, P z ∈ range I)
    (htarget : P x ∈ (extChartAt I a).target) :
    ContMDiffAt J I n ((extChartAt I a).symm ∘ P) x := by
  have hwithin : ContMDiffWithinAt J I n
      ((extChartAt I a).symm ∘ P) (univ ∩ P ⁻¹' range I) x :=
    (contMDiffWithinAt_extChartAt_symm_range a htarget).comp' x
      hP.contMDiffWithinAt
  apply hwithin.contMDiffAt
  apply inter_mem univ_mem
  exact Filter.eventually_mem_set.mp hrange

/-- A map from a normed space into a `C^n` manifold which is `C^n` at `t` is `C^n` at `t` when read
in any extended chart whose source contains its value at `t`. -/
theorem _root_.ContMDiffAt.contDiffAt_extChartAt_comp [IsManifold I n M] {f : E' → M} {t : E'}
    {a : M} (hf : ContMDiffAt 𝓘(𝕜, E') I n f t) (hsrc : f t ∈ (extChartAt I a).source) :
    ContDiffAt 𝕜 n (extChartAt I a ∘ f) t :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp t hf)

end TauCeti
