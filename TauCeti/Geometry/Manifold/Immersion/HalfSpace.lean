/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Boundary.TranslatedChart
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Immersions of a manifold with boundary into the interior of another

Let `g : M → P` be an immersion of a manifold with boundary, modelled on the half-space
`𝓡∂ (m + 1)`, into a manifold `P` modelled on a vector space `E'`, and let `j : P → Q` be a local
diffeomorphism into a manifold with another model `J` on `E'`, for instance one with boundary. Then
`j ∘ g` is an immersion as soon as `m ≠ 0`.

The lemma `TauCeti.isImmersionAt_isLocalDiffeomorphAt_comp` does not apply, because it requires `P`
and `Q` to have the same model, and `j` changes the model of the target. An immersion normal form
reads the map as `u ↦ L (u, 0)` in charts of the models, so the target chart of `j ∘ g` must take
its values in the interior of the range of `J`. An affine change of the target chart arranges this,
and it keeps the normal form linear provided that the source chart does not send the point to `0`.
For a half-space of dimension at least two, a translation along the boundary moves the point away
from `0`.

The hypothesis `m ≠ 0` cannot be dropped. The inclusion of `[0, 1)` into `(-1, 1)` is an immersion,
but it is not an immersion at `0` once `(-1, 1)` carries charts in the half-line `[0, ∞)`: a chart
of `[0, 1)` sends its boundary point to `0`, and a linear normal form would send it to the boundary
of the half-line, although `(-1, 1)` has no boundary.

## Main results

* `TauCeti.isImmersionAt_isLocalDiffeomorphAt_comp_of_halfSpace`: an immersion of a manifold with
  boundary of dimension at least two, followed by a local diffeomorphism changing the model of the
  target, is an immersion.
-/

public section

noncomputable section

open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {m : ℕ} {k : ℕ∞ω} {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace G] {J : ModelWithCorners ℝ E' G}
  {M P Q : Type*} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q]

variable [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [ChartedSpace E' P] [ChartedSpace G Q]
  [IsManifold (𝓡∂ (m + 1)) k M] [IsManifold J k Q]

/-- **An immersion of a manifold with boundary, followed by a local diffeomorphism which changes the
model of the target.** Let `M` have boundary and dimension `m + 1 ≥ 2`, let `g : M → P` be an
immersion at `x` into a manifold modelled on the vector space `E'`, and let `j : P → Q` be a local
diffeomorphism at `g x` into a manifold with any model on `E'`. Then `j ∘ g` is an immersion at
`x`. This fails for `m = 0`; see the module documentation. -/
theorem isImmersionAt_isLocalDiffeomorphAt_comp_of_halfSpace (hm : m ≠ 0) {g : M → P}
    {j : P → Q} {x : M}
    (hj : IsLocalDiffeomorphAt 𝓘(ℝ, E') J k j (g x))
    (hg : IsImmersionAt (𝓡∂ (m + 1)) 𝓘(ℝ, E') k g x) :
    IsImmersionAt (𝓡∂ (m + 1)) J k (j ∘ g) x := by
  obtain ⟨Φ, hxΦ, -, hΦ⟩ := hj.exists_partialDiffeomorph_eqOn Filter.univ_mem
  have h := hg.isImmersionAtOfComplement_complement
  obtain ⟨σ, hσ, w, -, hσs, hσw, hσx⟩ :=
    h.domChart.exists_mem_maximalAtlas_translate_apply_ne_zero h.domChart_mem_maximalAtlas hm x
  -- Recentre the normal form of `g`, with values in the interior of the range of `J`.
  obtain ⟨ρ, hρ, L, O₁, hO₁, hxO₁, hO₁σ, hO₁g⟩ := h.exists_codChart_of_translate_domChart hσs
    (fun y _ ↦ hσw y) hσx isOpen_interior J.nonempty_interior
  obtain ⟨V, hVΦ, hV, hxV⟩ := mem_nhds_iff.1 <|
    hg.contMDiffAt.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ)
  -- The target chart, read through `Φ` and the interior chart of `J`, is a chart of `Q`.
  let e := Φ.toOpenPartialHomeomorph.symm.trans ρ
  have he : ContMDiffOn J 𝓘(ℝ, E') k e e.source := (contMDiffOn_of_mem_maximalAtlas hρ).comp
    (Φ.symm.contMDiffOn.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2
  have he' : ContMDiffOn 𝓘(ℝ, E') J k e.symm e.target := Φ.contMDiffOn.comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hρ).mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2
  let c := e.trans J.interiorChart.symm
  have key {y : M} (hy : y ∈ V ∩ O₁) :
      j (g y) ∈ c.source ∧ J (c (j (g y))) = L ((𝓡∂ (m + 1)) (σ y), 0) := by
    obtain ⟨hyρ, hyL, hyJ⟩ := hO₁g y hy.2
    have hΦy : Φ.toOpenPartialHomeomorph.symm (Φ (g y)) = g y := Φ.left_inv (hVΦ hy.1)
    have hey : e (Φ (g y)) = L ((𝓡∂ (m + 1)) (σ y), 0) := by
      rw [OpenPartialHomeomorph.coe_trans, comp_apply, hΦy, hyL]
    have hes : Φ (g y) ∈ e.source := by
      rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hΦy]
      exact ⟨Φ.map_source (hVΦ hy.1), hyρ⟩
    rw [hΦ (hVΦ hy.1)]
    refine ⟨⟨hes, ?_⟩, ?_⟩
    · rwa [mem_preimage, OpenPartialHomeomorph.symm_symm, hey, OpenPartialHomeomorph.symm_source,
        ModelWithCorners.interiorChart_target]
    · rw [OpenPartialHomeomorph.coe_trans, comp_apply, hey,
        ModelWithCorners.interiorChart_coe_symm, J.right_inv (interior_subset hyJ)]
  have hO := hV.inter hO₁
  have hσO : (σ.restr (V ∩ O₁)).source = σ.source ∩ (V ∩ O₁) := σ.restr_source' _ hO
  refine IsImmersionAt.mk_of_charts L (σ.restr (V ∩ O₁)) c
    (hσO ▸ ⟨hO₁σ hxO₁, hxV, hxO₁⟩) (key ⟨hxV, hxO₁⟩).1 (restr_mem_maximalAtlas _ hσ hO)
    (OpenPartialHomeomorph.trans_interiorChart_symm_mem_maximalAtlas he he')
    (fun y hy ↦ (key (hσO ▸ hy).2).1) fun u hu ↦ ?_
  have hy := ((σ.restr (V ∩ O₁)).extend (𝓡∂ (m + 1))).map_target hu
  rw [OpenPartialHomeomorph.extend_source, hσO] at hy
  have hu' := ((σ.restr (V ∩ O₁)).extend (𝓡∂ (m + 1))).right_inv hu
  exact (key hy.2).2.trans (congrArg (fun v ↦ L (v, 0)) hu')

end TauCeti
