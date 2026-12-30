/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Path.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The constant path in the space of Sobolev paths

Let `N` be a manifold without boundary modelled on a normed space `E`, and let `x ∈ N`. The product
`(s, v) ↦ (s, φ⁻¹ v)` of the identity of `ℝ` with the inverse of the preferred chart `φ` at `x`,
translated so that `φ x = 0`, is a tube from `x` to `x`, the **product tube** at `x`. Its core is
the constant path at `x`, which is therefore an element `TauCeti.SobolevPathSpace.const` of the
space `P^{1,p}(x, x)` of Sobolev paths from `x` to `x`, `1 ≤ p < ∞`.

## Main definitions

* `TauCeti.centeredChartAt`: the preferred chart at `x`, translated so that it sends `x` to `0`, as
  a partial diffeomorphism.
* `TauCeti.constPathTube`: the product tube at `x`.
* `TauCeti.SobolevPathSpace.const`: the constant path, as an element of `P^{1,p}(x, x)`.

## Main results

* `TauCeti.isPathTube_constPathTube`: the product tube at `x` is a tube from `x` to `x`.
* `TauCeti.SobolevPathSpace.eq_const_iff`: a Sobolev path is the constant path exactly when all its
  values are `x`.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1.
-/

public section

noncomputable section

open Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

/-! ### The product tube around a constant path -/

section Tube

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] (x : N)

/-- The preferred chart at `x`, translated so that it sends `x` to `0`, as a partial
diffeomorphism. -/
def centeredChartAt : PartialDiffeomorph J 𝓘(ℝ, E) N E ∞ :=
  (chartAt H x).centeredPartialDiffeomorph (IsManifold.chart_mem_maximalAtlas x) x

/-- The point `x` lies in the domain of the centred chart at `x`. -/
theorem mem_centeredChartAt_source : x ∈ (centeredChartAt J x).source := by
  simp [centeredChartAt]

/-- The centred chart at `x` sends `x` to `0`. -/
theorem centeredChartAt_self : centeredChartAt J x x = 0 :=
  (chartAt H x).centeredPartialDiffeomorph_self _ x

/-- The origin lies in the image of the centred chart at `x`. -/
theorem zero_mem_centeredChartAt_target : (0 : E) ∈ (centeredChartAt J x).target :=
  centeredChartAt_self J x ▸ (centeredChartAt J x).map_source (mem_centeredChartAt_source J x)

/-- The inverse of the centred chart at `x` sends `0` to `x`. -/
theorem centeredChartAt_symm_zero : (centeredChartAt J x).symm 0 = x := by
  have h := (centeredChartAt J x).symm_apply_apply (mem_centeredChartAt_source J x)
  rwa [centeredChartAt_self] at h

/-- The **product tube** around the constant path at `x`: the map `(s, v) ↦ (s, φ⁻¹ v)`, for the
centred chart `φ` at `x`. -/
def constPathTube : OpenPartialHomeomorph (ℝ × E) (ℝ × N) :=
  (OpenPartialHomeomorph.refl ℝ).prod (centeredChartAt J x).toOpenPartialHomeomorph.symm

/-- The product tube at `x` is the identity in time and the inverse of the centred chart in
space. -/
theorem coe_constPathTube :
    ⇑(constPathTube J x) = Prod.map id (centeredChartAt J x).symm := by
  ext z <;> simp [constPathTube]

/-- The domain of the product tube at `x` is the product of `ℝ` with the image of the centred
chart. -/
theorem mem_constPathTube_source {z : ℝ × E} :
    z ∈ (constPathTube J x).source ↔ z.2 ∈ (centeredChartAt J x).target := by
  simp [constPathTube]

/-- The core of the product tube at `x` is the constant path at `x`. -/
theorem constPathTube_mk_zero (s : ℝ) : constPathTube J x (s, 0) = (s, x) := by
  rw [coe_constPathTube]
  exact congrArg (Prod.mk s) (centeredChartAt_symm_zero J x)

/-- The product tube at `x` is a tube from `x` to `x`. -/
theorem isPathTube_constPathTube : IsPathTube J x x (constPathTube J x) := by
  have hmem (s : ℝ) : (s, (0 : E)) ∈ (constPathTube J x).source :=
    (mem_constPathTube_source J x).2 (zero_mem_centeredChartAt_target J x)
  refine ⟨fun _ ↦ by simp [coe_constPathTube], ?_, ?_, hmem, 0, 0, ⟨le_rfl, fun s v ↦ ?_,
    fun _ ↦ ?_, hmem 0, hmem 0⟩, congrArg Prod.snd (constPathTube_mk_zero J x 0),
    congrArg Prod.snd (constPathTube_mk_zero J x 0)⟩
  · rw [coe_constPathTube]
    exact contMDiffOn_fst.prodMk ((centeredChartAt J x).symm.contMDiffOn.comp contMDiffOn_snd
      fun _ hz ↦ (mem_constPathTube_source J x).1 hz)
  · refine (contMDiffOn_fst.prodMk ((centeredChartAt J x).contMDiffOn.comp contMDiffOn_snd
      fun z hz ↦ ?_)).congr fun z _ ↦ ?_
    · simpa [constPathTube, PartialDiffeomorph.toOpenPartialHomeomorph_source] using hz
    · simp [constPathTube]
  · simp only [mem_constPathTube_source]
  · rw [coe_constPathTube]
    rfl

end Tube

/-! ### The constant path -/

namespace SobolevPathSpace

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞)) (x : N)

/-- The **constant path** at `x`, as a Sobolev path from `x` to `x`. -/
def const : SobolevPathSpace J hp x x :=
  (isPathTube_constPathTube J x).core hp

/-- The constant path at `x` is the core of the product tube at `x`. -/
theorem core_constPathTube : (isPathTube_constPathTube J x).core hp = const J hp x :=
  (rfl)

/-- The constant path at `x`, as a function, has the value `x` at every time. -/
@[simp]
theorem coe_const : ⇑(const J hp x) = fun _ ↦ x := by
  ext s
  simp [const, constPathTube_mk_zero]

/-- A Sobolev path is the constant path exactly when all its values are `x`. -/
theorem eq_const_iff {β : SobolevPathSpace J hp x x} : β = const J hp x ↔ ∀ s, β s = x :=
  ⟨fun h s ↦ by rw [h, coe_const], fun h ↦ ext fun s ↦ by rw [h, coe_const]⟩

end SobolevPathSpace

end TauCeti
