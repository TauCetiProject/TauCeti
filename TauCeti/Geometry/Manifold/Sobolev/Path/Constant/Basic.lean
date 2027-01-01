/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Path.Chart

/-!
# The constant path in the space of Sobolev paths

Let `N` be a manifold without boundary modelled on a normed space `E`, and let `x ∈ N`. The product
`(s, v) ↦ (s, φ⁻¹ v)` of the identity of `ℝ` with the inverse of the preferred chart `φ` at `x`,
translated so that `φ x = 0` (`TauCeti.centeredChartAt`), is a tube from `x` to `x`, the
**product tube** at `x`. Its core is the constant path at `x`, which is therefore an element
`TauCeti.SobolevPathSpace.const` of the space `P^{1,p}(x, x)` of Sobolev paths from `x` to `x`,
`1 ≤ p < ∞`.

## Main definitions

* `TauCeti.constPathTube`: the product tube at `x`.
* `TauCeti.SobolevPathSpace.const`: the constant path, as an element of `P^{1,p}(x, x)`.

## Main results

* `TauCeti.isPathTube_constPathTube`: the product tube at `x` is a tube from `x` to `x`.
* `TauCeti.SobolevPathSpace.eq_const_iff`: a Sobolev path is the constant path exactly when all its
  values are `x`.
* `TauCeti.SobolevPathSpace.sobolevChart_constPathTube_const`: the chart given by the product tube
  at `x` sends the constant path to `0`.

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

/-- The **product tube** around the constant path at `x`: the map `(s, v) ↦ (s, φ⁻¹ v)`, for the
centred chart `φ` at `x`. -/
def constPathTube : OpenPartialHomeomorph (ℝ × E) (ℝ × N) :=
  (OpenPartialHomeomorph.refl ℝ).prod (centeredChartAt J ∞ x).toOpenPartialHomeomorph.symm

/-- The product tube at `x` is the identity in time and the inverse of the centred chart in
space. -/
theorem coe_constPathTube :
    ⇑(constPathTube J x) = Prod.map id (centeredChartAt J ∞ x).symm := by
  ext z <;> simp [constPathTube]

/-- The inverse of the product tube at `x` is the identity in time and the centred chart in
space. -/
@[simp]
theorem coe_constPathTube_symm :
    ⇑(constPathTube J x).symm = Prod.map id (centeredChartAt J ∞ x) := by
  ext z <;> simp [constPathTube]

/-- The domain of the product tube at `x` is the product of `ℝ` with the image of the centred
chart. -/
@[simp]
theorem mem_constPathTube_source {z : ℝ × E} :
    z ∈ (constPathTube J x).source ↔ z.2 ∈ (centeredChartAt J ∞ x).target := by
  simp [constPathTube]

/-- The image of the product tube at `x` is the product of `ℝ` with the domain of the centred
chart. -/
@[simp]
theorem mem_constPathTube_target {z : ℝ × N} :
    z ∈ (constPathTube J x).target ↔ z.2 ∈ (centeredChartAt J ∞ x).source := by
  simp [constPathTube]

/-- The core of the product tube at `x` is the constant path at `x`. -/
@[simp]
theorem constPathTube_mk_zero (s : ℝ) : constPathTube J x (s, 0) = (s, x) := by
  rw [coe_constPathTube]
  exact congrArg (Prod.mk s) (centeredChartAt_symm_zero J ∞ x)

/-- The product tube at `x` is a tube from `x` to `x`. -/
theorem isPathTube_constPathTube : IsPathTube J x x (constPathTube J x) := by
  have hmem (s : ℝ) : (s, (0 : E)) ∈ (constPathTube J x).source :=
    (mem_constPathTube_source J x).2 (zero_mem_centeredChartAt_target J ∞ x)
  refine ⟨fun _ ↦ by simp [coe_constPathTube], ?_, ?_, hmem, 0, 0, ⟨le_rfl, fun s v ↦ ?_,
    fun _ ↦ ?_, hmem 0, hmem 0⟩, congrArg Prod.snd (constPathTube_mk_zero J x 0),
    congrArg Prod.snd (constPathTube_mk_zero J x 0)⟩
  · rw [coe_constPathTube]
    exact contMDiffOn_fst.prodMk ((centeredChartAt J ∞ x).symm.contMDiffOn.comp contMDiffOn_snd
      fun _ hz ↦ (mem_constPathTube_source J x).1 hz)
  · rw [coe_constPathTube_symm]
    exact contMDiffOn_fst.prodMk ((centeredChartAt J ∞ x).contMDiffOn.comp contMDiffOn_snd
      fun _ hz ↦ (mem_constPathTube_target J x).1 hz)
  · simp only [mem_constPathTube_source]
  · rw [coe_constPathTube]
    rfl

end Tube

/-! ### The constant path -/

namespace SobolevPathSpace

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞)) (x : N)

section CompleteSpace

variable [CompleteSpace E]

/-- The **constant path** at `x`, as a Sobolev path from `x` to `x`. -/
def const : SobolevPathSpace J hp x x :=
  (isPathTube_constPathTube J x).core hp

/-- The constant path at `x` is the core of the product tube at `x`. -/
@[simp]
theorem core_constPathTube : (isPathTube_constPathTube J x).core hp = const J hp x :=
  (rfl)

/-- The constant path at `x`, as a function, has the value `x` at every time. -/
@[simp]
theorem coe_const : ⇑(const J hp x) = fun _ ↦ x := by
  ext s
  simp only [const, IsPathTube.core_apply, constPathTube_mk_zero]

/-- A Sobolev path is the constant path exactly when all its values are `x`. -/
theorem eq_const_iff {β : SobolevPathSpace J hp x x} : β = const J hp x ↔ ∀ s, β s = x :=
  ⟨fun h s ↦ by rw [h, coe_const], fun h ↦ ext fun s ↦ by rw [h, coe_const]⟩

end CompleteSpace

section ProperSpace

-- The chart of a tube needs `E` to be proper, which implies that `E` is complete.
variable [ProperSpace E]

/-- The constant path at `x` lies in the domain of the chart given by the product tube at `x`. -/
theorem const_mem_sobolevChart_constPathTube_source :
    const J hp x ∈ ((isPathTube_constPathTube J x).sobolevChart hp).source :=
  core_constPathTube J hp x ▸ (isPathTube_constPathTube J x).core_mem_sobolevChart_source

/-- The chart given by the product tube at `x` sends the constant path at `x` to `0`. -/
@[simp]
theorem sobolevChart_constPathTube_const :
    (isPathTube_constPathTube J x).sobolevChart hp (const J hp x) = 0 := by
  rw [← core_constPathTube, IsPathTube.sobolevChart_core]

end ProperSpace

end SobolevPathSpace

end TauCeti
