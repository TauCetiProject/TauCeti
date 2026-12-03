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
public import TauCeti.Geometry.Manifold.ExtChartAt.ModelCoordinate
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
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

Similarly, a maximal-atlas chart `c` transported to another normed space `F` by a `C^n`
homeomorphism `Ψ : E ≃ₜ F` via `OpenPartialHomeomorph.extendTrans` is `C^n` on its source, and its
inverse is `C^n` on its target when `Ψ.symm` is `C^n`.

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
* `TauCeti.conj_chartAt_source` and `TauCeti.comp_conj_chartAt`: the domain of that chart is
  where the extended chart lands in the domain of `c`, and in the model vector space it reads as
  `c ∘ extChartAt I x`.

* `OpenPartialHomeomorph.toDiffeomorphSourceTarget`: a maximal-atlas chart as a native C^n
  diffeomorphism between its intrinsic open source and target, including models with corners.
* `TauCeti.extChartAtDiffeomorph`: on a boundaryless model, the extended chart at a point as a
  native `C^n` diffeomorphism from `TauCeti.chartSourceOpens` onto `TauCeti.extChartTargetOpens`,
  the open target of the chart in the model vector space.
* `OpenPartialHomeomorph.contMDiffOn_extendTrans`, `OpenPartialHomeomorph.contMDiffAt_extendTrans`
  and `OpenPartialHomeomorph.contMDiffOn_extendTrans_symm`,
  `OpenPartialHomeomorph.contMDiffAt_extendTrans_symm`: `C^n` regularity of a maximal-atlas chart
  transported by `OpenPartialHomeomorph.extendTrans` and of its inverse.
* `OpenPartialHomeomorph.contDiffOn_comp_symm_of_contMDiffOn`: the transition map between two
  charts with values in a normed space that are `C^n` with `C^n` inverses is `C^n`.
* `OpenPartialHomeomorph.contMDiffAt_extend_symm`: the inverse of an extended chart `e.extend I`
  of the maximal atlas is `C^n` at the model coordinate `I (e x)` of a point of its source.
* `OpenPartialHomeomorph.exists_mem_maximalAtlas_source_subset`: any open neighbourhood `U` of a
  point `x` contains the source of a chart of the maximal atlas at `x`, the preferred chart at `x`
  restricted to `U`; translating it gives a chart of the maximal atlas centred at `x`, with
  `e x = 0` (`OpenPartialHomeomorph.exists_mem_maximalAtlas_apply_eq_zero`).
* `ContinuousLinearEquiv.liftCodTransition`, `ContinuousLinearEquiv.contMDiffOn_liftCodTransition`,
  and `ContinuousLinearEquiv.liftCodTransition_mem_maximalAtlas`: lifting a partial homeomorphism
  of `E''` along `L : E ≃L[𝕜] E'' × F` by the identity on `F`, and preserving maximal-atlas
  membership.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- On a boundaryless model, the domain of a chart `c` of the model vector space read through the
preferred chart at `x` is the set of points of the domain of `extChartAt I x` that it sends into
the domain of `c`. -/
theorem conj_chartAt_source [I.Boundaryless] (x : M) (c : OpenPartialHomeomorph E E) :
    ((((chartAt H x).transHomeomorph I.toHomeomorph).trans c).transHomeomorph
      I.toHomeomorph.symm).source = (extChartAt I x).source ∩ extChartAt I x ⁻¹' c.source := by
  ext y
  simp [extChartAt]

/-- On a boundaryless model, a chart `c` of the model vector space read through the preferred
chart at `x` is `c ∘ extChartAt I x` in the model vector space. -/
theorem comp_conj_chartAt [I.Boundaryless] (x : M) (c : OpenPartialHomeomorph E E) :
    I ∘ ((((chartAt H x).transHomeomorph I.toHomeomorph).trans c).transHomeomorph
      I.toHomeomorph.symm) = c ∘ extChartAt I x := by
  ext y
  simp [extChartAt, I.right_inv (I.range_eq_univ ▸ Set.mem_univ _)]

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

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Lift a partial homeomorphism `σ` of `E''` along `L : E ≃L[𝕜] E'' × F` by acting as the
identity on `F`. -/
def liftCodTransition (L : E ≃L[𝕜] E'' × F) (σ : OpenPartialHomeomorph E'' E'') :
    OpenPartialHomeomorph E E :=
  (L.toHomeomorph.transOpenPartialHomeomorph
    (σ.prod (OpenPartialHomeomorph.refl F))).transHomeomorph L.symm.toHomeomorph

/-- A point `u` lies in `(L.liftCodTransition σ).source` if and only if `(L u).1` lies in
`σ.source`. -/
@[simp]
theorem mem_liftCodTransition_source_iff (L : E ≃L[𝕜] E'' × F)
    (σ : OpenPartialHomeomorph E'' E'') (u : E) :
    u ∈ (L.liftCodTransition σ).source ↔ (L u).1 ∈ σ.source := by
  simp [liftCodTransition]

/-- A point `u` lies in `(L.liftCodTransition σ).target` if and only if `(L u).1` lies in
`σ.target`. -/
@[simp]
theorem mem_liftCodTransition_target_iff (L : E ≃L[𝕜] E'' × F)
    (σ : OpenPartialHomeomorph E'' E'') (u : E) :
    u ∈ (L.liftCodTransition σ).target ↔ (L u).1 ∈ σ.target := by
  simp [liftCodTransition]

/-- The inverse of `L.liftCodTransition σ` is `L.liftCodTransition σ.symm`. -/
@[simp]
theorem liftCodTransition_symm (L : E ≃L[𝕜] E'' × F) (σ : OpenPartialHomeomorph E'' E'') :
    (L.liftCodTransition σ).symm = L.liftCodTransition σ.symm := by
  refine OpenPartialHomeomorph.ext _ _ (fun _ ↦ by simp [liftCodTransition])
    (fun _ ↦ by simp [liftCodTransition]) ?_
  ext u
  simp [mem_liftCodTransition_source_iff, mem_liftCodTransition_target_iff]

/-- Application formula for `L.liftCodTransition` in terms of `L`, `σ`, and `L.symm`. -/
@[simp]
theorem liftCodTransition_apply (L : E ≃L[𝕜] E'' × F) (σ : OpenPartialHomeomorph E'' E'')
    (u : E) :
    L.liftCodTransition σ u = L.symm (σ (L u).1, (L u).2) := by
  simp [liftCodTransition]

/-- Applying `L` to `L.liftCodTransition σ u` gives `σ (L u).1` in the first component. -/
theorem liftCodTransition_apply_fst (L : E ≃L[𝕜] E'' × F) (σ : OpenPartialHomeomorph E'' E'')
    (u : E) :
    (L (L.liftCodTransition σ u)).1 = σ (L u).1 := by
  simp

/-- Lifting a partial homeomorphism `σ` that is `C^n` on its source along `L : E ≃L[𝕜] E'' × F`
gives a partial homeomorphism that is `C^n` on its source. -/
theorem contMDiffOn_liftCodTransition (L : E ≃L[𝕜] E'' × F) {n : ℕ∞ω}
    {σ : OpenPartialHomeomorph E'' E''}
    (hσ : ContMDiffOn 𝓘(𝕜, E'') 𝓘(𝕜, E'') n σ σ.source) :
    ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, E) n (L.liftCodTransition σ)
      (L.liftCodTransition σ).source :=
  L.symm.contDiff.contMDiff.comp_contMDiffOn <|
    ((hσ.comp ((ContinuousLinearMap.fst 𝕜 E'' F).contMDiff.contMDiffOn
        (s := (σ.prod (OpenPartialHomeomorph.refl F)).source))
      fun _ hp ↦ hp.1).prodMk_space
      (ContinuousLinearMap.snd 𝕜 E'' F).contMDiff.contMDiffOn).comp
      L.contDiff.contMDiff.contMDiffOn fun _ hu ↦ hu

/-- Lifting a chart `σ` of the maximal `C^n` atlas of `E''` along `L : E ≃L[𝕜] E'' × F` gives a
chart of the maximal `C^n` atlas of `E`. -/
theorem liftCodTransition_mem_maximalAtlas (L : E ≃L[𝕜] E'' × F) {n : ℕ∞ω}
    {σ : OpenPartialHomeomorph E'' E''} (hσ : σ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E'') n E'') :
    L.liftCodTransition σ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E :=
  (L.liftCodTransition σ).mem_maximalAtlas_of_contMDiffOn
    (L.contMDiffOn_liftCodTransition (contMDiffOn_of_mem_maximalAtlas hσ))
    ((L.liftCodTransition_symm σ).symm ▸
      L.contMDiffOn_liftCodTransition (contMDiffOn_symm_of_mem_maximalAtlas hσ))

end ContinuousLinearEquiv

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω}

/-- A chart `c` of the maximal `C^n` atlas, read in `E` and moved to `F` by a `C^n` homeomorphism
`Ψ`, is `C^n` on its source. -/
theorem contMDiffOn_extendTrans (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) {Ψ : E ≃ₜ F} (hΨ : ContDiff 𝕜 n Ψ) :
    ContMDiffOn I 𝓘(𝕜, F) n (c.extendTrans I Ψ) (c.extendTrans I Ψ).source := by
  rw [c.extendTrans_source]
  exact ((hΨ.contMDiff.comp I.contMDiff).comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas hc)).congr fun _ _ ↦ by simp

/-- The inverse of `c.extendTrans I Ψ`, for `c` in the maximal `C^n` atlas and `Ψ.symm` of class
`C^n`, is `C^n` on its target. -/
theorem contMDiffOn_extendTrans_symm (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) {Ψ : E ≃ₜ F} (hΨ : ContDiff 𝕜 n Ψ.symm) :
    ContMDiffOn 𝓘(𝕜, F) I n (c.extendTrans I Ψ).symm (c.extendTrans I Ψ).target := by
  have h1 : ContMDiffOn 𝓘(𝕜, F) I n (I.symm ∘ Ψ.symm) (c.extendTrans I Ψ).target :=
    I.contMDiffOn_symm.comp hΨ.contMDiff.contMDiffOn fun _ _ ↦ by simp [I.range_eq_univ]
  exact ((contMDiffOn_symm_of_mem_maximalAtlas hc).comp h1 fun _ hv ↦ by
    simpa [extendTrans_target] using hv).congr fun _ _ ↦ by simp

/-- A chart `c` of the maximal `C^n` atlas, read in `E` and moved to `F` by a `C^n` homeomorphism
`Ψ`, is `C^n` at each point of the source of `c`. -/
theorem contMDiffAt_extendTrans (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) {Ψ : E ≃ₜ F} (hΨ : ContDiff 𝕜 n Ψ) {x : M}
    (hx : x ∈ c.source) : ContMDiffAt I 𝓘(𝕜, F) n (c.extendTrans I Ψ) x :=
  (c.contMDiffOn_extendTrans hc hΨ).contMDiffAt
    ((c.extendTrans I Ψ).open_source.mem_nhds (by rwa [extendTrans_source]))

/-- The inverse of `c.extendTrans I Ψ`, for `c` in the maximal `C^n` atlas and `Ψ.symm` of class
`C^n`, is `C^n` at each point of its target. -/
theorem contMDiffAt_extendTrans_symm (c : OpenPartialHomeomorph M H)
    (hc : c ∈ IsManifold.maximalAtlas I n M) {Ψ : E ≃ₜ F} (hΨ : ContDiff 𝕜 n Ψ.symm) {v : F}
    (hv : v ∈ (c.extendTrans I Ψ).target) : ContMDiffAt 𝓘(𝕜, F) I n (c.extendTrans I Ψ).symm v :=
  (c.contMDiffOn_extendTrans_symm hc hΨ).contMDiffAt
    ((c.extendTrans I Ψ).open_target.mem_nhds hv)

end OpenPartialHomeomorph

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
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] {e : OpenPartialHomeomorph M H} {x : M}

/-- For a boundaryless model, the inverse of an extended chart of the maximal `C^n` atlas is
`C^n` at the model coordinate `I (e x)` of any point of the source of `e`. -/
theorem contMDiffAt_extend_symm [ChartedSpace H M] [I.Boundaryless] {n : ℕ∞ω}
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source) :
    ContMDiffAt 𝓘(𝕜, E) I n (e.extend I).symm (I (e x)) :=
  (contMDiffOn_extend_symm he).contMDiffAt
    (e.extend_target' (I := I) ▸ e.extend_target_mem_nhds hx)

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

open Set Filter
open scoped Topology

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

end TauCeti
