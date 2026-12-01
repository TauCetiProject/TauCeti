/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The reading of a smooth map in a pair of charts

Let `f : X → Y` be a `C^n` map of manifolds, and let `c : X → E` and `c' : Y → E'` be open partial
homeomorphisms into the model spaces, for instance charts. The reading of `f` in `c` and `c'` is
the map `c' ∘ f ∘ c⁻¹` between the model spaces (`ContMDiffMap.chartReadingMap`). It is defined on
the open set of the points `z` of the target of `c` whose point `c⁻¹ z` is mapped by `f` into the
source of `c'` (`ContMDiffMap.chartReadingDomain`), which it maps into the target of `c'`
(`ContMDiffMap.mapsTo_chartReadingMap`). Changing either chart composes the reading with the
transition between the two charts (`ContMDiffMap.eqOn_chartReadingMap_trans_left`,
`ContMDiffMap.eqOn_chartReadingMap_trans_right`). When `c⁻¹` and `c'` are `C^n` on the target of
`c` and on the source of `c'`, the reading is `C^n` on this set
(`ContMDiffMap.contDiffOn_chartReadingMap`).
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace X] [ChartedSpace H X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  {n : WithTop ℕ∞} (f : C^n⟮I, X; J, Y⟯) (c : OpenPartialHomeomorph X E)
  (c' : OpenPartialHomeomorph Y E')

/-- The open set of the points `z` of the target of `c` whose point `c⁻¹ z` is mapped by `f` into
the source of `c'`: the domain of the reading `c' ∘ f ∘ c⁻¹` of `f` in `c` and `c'`
(`ContMDiffMap.chartReadingMap`). -/
def chartReadingDomain : Opens E :=
  ⟨c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source),
    c.isOpen_inter_preimage_symm (c'.open_source.preimage f.contMDiff.continuous)⟩

/-- The **reading of `f` in `c` and `c'`**, the map `c' ∘ f ∘ c⁻¹` between the model spaces,
defined on `ContMDiffMap.chartReadingDomain`. -/
def chartReadingMap : E → E' :=
  c' ∘ f ∘ c.symm

@[simp]
theorem mem_chartReadingDomain {z : E} :
    z ∈ f.chartReadingDomain c c' ↔ z ∈ c.target ∧ f (c.symm z) ∈ c'.source :=
  Iff.rfl

/-- The reading of `f` in `c` and `c'` is `c' ∘ f ∘ c⁻¹`. -/
theorem chartReadingMap_eq : f.chartReadingMap c c' = c' ∘ f ∘ c.symm :=
  (rfl)

theorem chartReadingMap_apply (z : E) : f.chartReadingMap c c' z = c' (f (c.symm z)) :=
  (rfl)

theorem chartReadingDomain_le : f.chartReadingDomain c c' ≤ ⟨c.target, c.open_target⟩ :=
  fun _ hz ↦ hz.1

/-- The reading of `f` maps its domain into the target of `c'`. -/
theorem mapsTo_chartReadingMap :
    MapsTo (f.chartReadingMap c c') (f.chartReadingDomain c c')
      (⟨c'.target, c'.open_target⟩ : Opens E') :=
  fun _ hz ↦ c'.map_source hz.2

/-- **Changing the target chart.** On the domain of the reading of `f` in `c` and `c'₁`, the
reading in `c` and `c'₂` is the reading in `c` and `c'₁` followed by the transition
`c'₂ ∘ c'₁⁻¹`. -/
theorem eqOn_chartReadingMap_trans_left (c'₁ c'₂ : OpenPartialHomeomorph Y E') :
    EqOn (f.chartReadingMap c c'₂) (c'₁.symm.trans c'₂ ∘ f.chartReadingMap c c'₁)
      (f.chartReadingDomain c c'₁) := fun z hz ↦ by
  rw [Function.comp_apply, OpenPartialHomeomorph.trans_apply, chartReadingMap_apply,
    chartReadingMap_apply, c'₁.left_inv ((f.mem_chartReadingDomain c c'₁).1 hz).2]

/-- **Changing the source chart.** On the source of the transition `c₂ ∘ c₁⁻¹`, the reading of `f`
in `c₁` and `c'` is the transition followed by the reading in `c₂` and `c'`. -/
theorem eqOn_chartReadingMap_trans_right (c₁ c₂ : OpenPartialHomeomorph X E) :
    EqOn (f.chartReadingMap c₁ c') (f.chartReadingMap c₂ c' ∘ c₁.symm.trans c₂)
      (c₁.symm.trans c₂).source := fun z hz ↦ by
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hz
  rw [Function.comp_apply, OpenPartialHomeomorph.trans_apply, chartReadingMap_apply,
    chartReadingMap_apply, c₂.left_inv hz.2]

variable {c c'} in
/-- The reading of `f` in `c` and `c'` is `C^n` on its domain when `c⁻¹` is `C^n` on the target of
`c` and `c'` is `C^n` on its source. -/
theorem contDiffOn_chartReadingMap (hcs : ContMDiffOn 𝓘(𝕜, E) I n c.symm c.target)
    (hc' : ContMDiffOn J 𝓘(𝕜, E') n c' c'.source) :
    ContDiffOn 𝕜 n (f.chartReadingMap c c') (f.chartReadingDomain c c') := by
  rw [← contMDiffOn_iff_contDiffOn, chartReadingMap_eq]
  exact hc'.comp (f.contMDiff.comp_contMDiffOn (hcs.mono fun _ hz ↦ hz.1)) fun _ hz ↦ hz.2

end ContMDiffMap
