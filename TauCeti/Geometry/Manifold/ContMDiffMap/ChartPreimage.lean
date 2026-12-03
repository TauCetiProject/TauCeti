/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The domain of a smooth map read in two charts

Let `f : X → Y` be a `C^n` map of manifolds, and let `c : X → E` and `c' : Y → E'` be open
partial homeomorphisms into the model spaces, such as charts. The coordinate expression
`c' ∘ f ∘ c⁻¹` of `f` is defined on the open set `ContMDiffMap.chartPreimage f c c'` of the points
`z` of the target of `c` such that `f (c⁻¹ z)` lies in the source of `c'`. When `c⁻¹` and `c'` are
`C^n`, so is the coordinate expression on this set (`ContMDiffMap.contDiffOn_chartPreimage`).
For a second map `g : Y → Z` and a chart `c''` of `Z`, the coordinate expression of `g ∘ f` is the
composite of those of `f` and `g` where they are defined (`ContMDiffMap.eqOn_comp_chartPreimage`,
`ContMDiffMap.mapsTo_chartPreimage_inf_chartPreimage_comp`).
Operations on distributions along `f`, such as pushforward and pullback, are read in charts
through it.
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] {n : ℕ∞ω}

/-- The open set of the points of the target of `c` that `f ∘ c⁻¹` maps into the source of `c'`:
the domain of the coordinate expression `c' ∘ f ∘ c⁻¹` of `f`. -/
def chartPreimage (f : C^n⟮I, X; J, Y⟯) (c : OpenPartialHomeomorph X E)
    (c' : OpenPartialHomeomorph Y E') : Opens E :=
  ⟨c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source),
    c.isOpen_inter_preimage_symm (c'.open_source.preimage f.contMDiff.continuous)⟩

variable (f : C^n⟮I, X; J, Y⟯) {c : OpenPartialHomeomorph X E} {c' : OpenPartialHomeomorph Y E'}

@[simp]
theorem mem_chartPreimage {z : E} :
    z ∈ f.chartPreimage c c' ↔ z ∈ c.target ∧ f (c.symm z) ∈ c'.source :=
  Iff.rfl

theorem chartPreimage_le : f.chartPreimage c c' ≤ ⟨c.target, c.open_target⟩ :=
  fun _ hz ↦ hz.1

/-- A point `x` of the source of `c` with `f x` in the source of `c'` is read in `c` as a point of
`f.chartPreimage c c'`. -/
theorem map_mem_chartPreimage {x : X} (hx : x ∈ c.source) (hfx : f x ∈ c'.source) :
    c x ∈ f.chartPreimage c c' :=
  ⟨c.map_source hx, by rwa [mem_preimage, mem_preimage, c.left_inv hx]⟩

/-- The coordinate expression `c' ∘ f ∘ c⁻¹` maps `f.chartPreimage c c'` into the target of
`c'`. -/
theorem mapsTo_chartPreimage :
    MapsTo (c' ∘ f ∘ c.symm) (f.chartPreimage c c') (⟨c'.target, c'.open_target⟩ : Opens E') :=
  fun _ hz ↦ c'.map_source hz.2

/-- The coordinate expression `c' ∘ f ∘ c⁻¹` of `f` is `C^n` on `f.chartPreimage c c'` when `c⁻¹`
and `c'` are. -/
theorem contDiffOn_chartPreimage (hcs : ContMDiffOn 𝓘(ℝ, E) I n c.symm c.target)
    (hc' : ContMDiffOn J 𝓘(ℝ, E') n c' c'.source) :
    ContDiffOn ℝ n (c' ∘ f ∘ c.symm) (f.chartPreimage c c') := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hc'.comp (f.contMDiff.comp_contMDiffOn (hcs.mono fun _ hz ↦ hz.1)) fun _ hz ↦ hz.2

section ChangeOfCharts

variable {c₁ : OpenPartialHomeomorph X E} {c₁' : OpenPartialHomeomorph Y E'} {B : Set E}

/-- **Coordinate expressions under changes of charts.** On a set `B` of points of the source of the
transition `σ = c ∘ c₁⁻¹` where `κ₁ = c₁' ∘ f ∘ c₁⁻¹` is defined, the coordinate expression
`κ = c' ∘ f ∘ c⁻¹` satisfies `κ ∘ σ = τ ∘ κ₁` for the transition `τ = c' ∘ c₁'⁻¹`. -/
theorem eqOn_comp_symm_trans (hB : B ⊆ (c₁.symm.trans c).source)
    (hBW : B ⊆ f.chartPreimage c₁ c₁') :
    EqOn ((c' ∘ f ∘ c.symm) ∘ (c₁.symm.trans c)) ((c₁'.symm.trans c') ∘ (c₁' ∘ f ∘ c₁.symm)) B :=
  fun z hz ↦ by
    simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      c.left_inv ((OpenPartialHomeomorph.trans_source _ _).subset (hB hz)).2,
      c₁'.left_inv ((f.mem_chartPreimage).1 (hBW hz)).2]

/-- If moreover `σ = c ∘ c₁⁻¹` maps `B` into the domain of `κ = c' ∘ f ∘ c⁻¹`, then
`κ₁ = c₁' ∘ f ∘ c₁⁻¹` maps `B` into the source of the transition `τ = c' ∘ c₁'⁻¹`. -/
theorem mapsTo_symm_trans_source (hB : B ⊆ (c₁.symm.trans c).source)
    (hBW : B ⊆ f.chartPreimage c₁ c₁') (hBσ : MapsTo (c₁.symm.trans c) B (f.chartPreimage c c')) :
    MapsTo (c₁' ∘ f ∘ c₁.symm) B (c₁'.symm.trans c').source := fun z hz ↦ by
  have hzc := ((OpenPartialHomeomorph.trans_source _ _).subset (hB hz)).2
  have hfz := ((f.mem_chartPreimage).1 (hBσ hz)).2
  have hfz₁ := ((f.mem_chartPreimage).1 (hBW hz)).2
  rw [OpenPartialHomeomorph.trans_apply, c.left_inv hzc] at hfz
  refine (OpenPartialHomeomorph.trans_source _ _).symm.subset ⟨c₁'.map_source hfz₁, ?_⟩
  simpa [c₁'.left_inv hfz₁] using hfz

end ChangeOfCharts

section Comp

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  (g : C^n⟮J, Y; K, Z⟯) {c'' : OpenPartialHomeomorph Z E''}

/-- **Coordinate expressions of a composite.** On the domain of `κ_f = c' ∘ f ∘ c⁻¹`, the coordinate
expression `c'' ∘ (g ∘ f) ∘ c⁻¹` of `g ∘ f` is the composite of `κ_f` and the coordinate expression
`κ_g = c'' ∘ g ∘ c'⁻¹` of `g`. -/
theorem eqOn_comp_chartPreimage :
    EqOn ((c'' ∘ g ∘ c'.symm) ∘ (c' ∘ f ∘ c.symm)) (c'' ∘ g.comp f ∘ c.symm)
      (f.chartPreimage c c') :=
  fun z hz ↦ by simp [c'.left_inv ((f.mem_chartPreimage).1 hz).2]

/-- Where the coordinate expressions of `f` and of `g ∘ f` are both defined, the coordinate
expression `c' ∘ f ∘ c⁻¹` of `f` takes values in the domain of the coordinate expression
`c'' ∘ g ∘ c'⁻¹` of `g`. -/
theorem mapsTo_chartPreimage_inf_chartPreimage_comp :
    MapsTo (c' ∘ f ∘ c.symm) (f.chartPreimage c c' ⊓ (g.comp f).chartPreimage c c'')
      (g.chartPreimage c' c'') := by
  rintro z ⟨hzf, hzgf⟩
  have hfz := ((f.mem_chartPreimage).1 hzf).2
  refine (g.mem_chartPreimage).2 ⟨c'.map_source hfz, ?_⟩
  simpa [c'.left_inv hfz] using (((g.comp f).mem_chartPreimage).1 hzgf).2

end Comp

end ContMDiffMap
