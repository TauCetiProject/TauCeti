/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ChainMap
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Direction
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Broken
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The orientation near the broken ends of a one-dimensional Y-slice, read through crossing times

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them, forming a Morse–Smale triple, with orientation
data `𝔬₀`, `𝔬₁` and `𝔬₂`, and `p`, `q`, `r` critical points of `f₀`, `f₁`, `f₂` with
`ind p = ind q + ind r + 1`. The Y-slice `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` is
one-dimensional, oriented at each point by `TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`,
and its compactification, built from records in `M × M × M × M`
(`TauCeti.IsAdaptedPseudoGradient.yRecord`), has the records of the Y-flow lines broken at the root,
at the first leaf and at the second leaf as endpoints. This file turns the sign criteria of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Direction` into orders along `S` near these
endpoints, through the times at which the orbits cross the levels of the records. It is the Y-slice
analogue of `TauCeti.Geometry.Manifold.Morse.Boundary.Pair.CrossingTime`.

* **At the root.** Near the record of a Y-flow line `(a, z, y)` broken at the root, the vertices
  `w` of the records lie below the level `c₀` of the record, and their `X₀`-orbits cross it at
  times `σ(w) → -∞` (`IsMorseSmaleTriple.tendsto_of_mem_morseRootBrokenDiagonalSet`). At such `w`,
  some positive vector of the tangent line of `S` is one along which `ε f₀ ∘ Φ_{σ(w)}` increases,
  `ε` being the sign of the broken Y-flow line. Since `f₀ ∘ Φ_{σ(w)}` exceeds its value `c₀` at `w`
  exactly at the points crossing the level later than `w` (`Flow.lt_levelCrossingTime_iff`,
  `Flow.levelCrossingTime_lt_iff`), near `w` the function `ε σ` orders `S` as any function
  increasing along the orientation does
  (`IsMorseSmaleTriple.eventually_eventually_mul_lt_iff_of_mem_morseRootBrokenDiagonalSet`).
* **At the first leaf.** Near the record of a Y-flow line broken at the first leaf, the `X₁`-orbits
  cross the level `c₁` at times `τ(w) → ∞`
  (`IsMorseSmaleTriple.tendsto_of_mem_morseFirstLeafBrokenDiagonalSet`), and `ε τ` orders `S` near
  `w` as the orientation does
  (`IsMorseSmaleTriple.eventually_eventually_mul_lt_iff_of_mem_morseFirstLeafBrokenDiagonalSet`).
* **At the second leaf.** The same holds for the `X₂`-orbits and the level `c₂`, with the Koszul
  sign `(-1) ^ ind q` in front of the sign of the broken Y-flow line
  (`IsMorseSmaleTriple.tendsto_of_mem_morseSecondLeafBrokenDiagonalSet`,
  `IsMorseSmaleTriple.eventually_eventually_mul_lt_iff_of_mem_morseSecondLeafBrokenDiagonalSet`).

The positive tangent vectors come from vectors of the kernels of the comparison maps converging to
the limiting kernel, of which the orientation is computed in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.RootBroken` and
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.LeafBroken`, through
`TauCeti.eventually_exists_basis_orientation_eq_and_pos`. These orders are the input of the oriented
count of the endpoints of the compactified Y-slice, which makes the signed counts of broken Y-flow
lines in `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_eq_iff`
vanish.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`:

* `morseRootBrokenDiagonalSign_eq_one_or_eq_neg_one`,
  `morseFirstLeafBrokenDiagonalSign_eq_one_or_eq_neg_one`,
  `morseSecondLeafBrokenDiagonalSign_eq_one_or_eq_neg_one`: every broken Y-flow line has sign
  `±1`.
* `tendsto_of_mem_morseRootBrokenDiagonalSet`, `tendsto_of_mem_morseFirstLeafBrokenDiagonalSet`,
  `tendsto_of_mem_morseSecondLeafBrokenDiagonalSet`: the crossing times tend to `-∞`, respectively
  `+∞`, at the records of broken Y-flow lines.
* `eventually_eventually_mul_lt_iff_of_mem_morseRootBrokenDiagonalSet`,
  `eventually_eventually_mul_lt_iff_of_mem_morseFirstLeafBrokenDiagonalSet`,
  `eventually_eventually_mul_lt_iff_of_mem_morseSecondLeafBrokenDiagonalSet`: near these records,
  the signed crossing time orders the Y-slice as its orientation does.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (Y-flow lines, the
  boundary of their one-dimensional moduli spaces and its orientation).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces at their broken ends).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}

namespace IsMorseSmaleTriple

/-! ### Signs of broken Y-flow lines -/

section Sign

variable (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hf₂ : IsMorse 𝓘(ℝ, E) f₂) {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
  {𝔬₂ : MorseOrientation f₂ X₂} {p : criticalPoints 𝓘(ℝ, E) f₀}
  {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}

include h h₀ hf₀ in
/-- **Every Y-flow line broken at the root has sign `±1`.** -/
theorem morseRootBrokenDiagonalSign_eq_one_or_eq_neg_one {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M}
    (hx : x ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r) :
    hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = 1 ∨
      hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = -1 := by
  obtain ⟨hpa, hpqr, hz, hy⟩ := (mem_morseRootBrokenDiagonalSet hX₀).1 hx
  rw [mem_morseTrajectorySlice] at hz
  rw [morseRootBrokenDiagonalSign_of_morseIndex_eq hpa hpqr]
  rcases trajectorySign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
      (𝔬₀.coord_mfderiv_chart x.1) h₀ hf₀ (op := 𝔬₀.orientation p) (oq := 𝔬₀.orientation x.1)
      (hpq := hpa) ⟨hz.1, hz.2.1⟩ with hs₁ | hs₁ <;>
    rcases h.morseYSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart x.1)
      (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) hf₀ (o₀ := 𝔬₀.orientation x.1)
      (o₁ := 𝔬₁.orientation q) (o₂ := 𝔬₂.orientation r) (hpqr := hpqr) hy with hs₂ | hs₂ <;>
    simp [hs₁, hs₂]

include h h₁ hf₀ hf₁ in
/-- **Every Y-flow line broken at the first leaf has sign `±1`.** -/
theorem morseFirstLeafBrokenDiagonalSign_eq_one_or_eq_neg_one
    {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M}
    (hx : x ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r) :
    hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = 1 ∨
      hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = -1 := by
  obtain ⟨hpbr, hbq, hy, hz⟩ := (mem_morseFirstLeafBrokenDiagonalSet hX₁).1 hx
  rw [mem_morseTrajectorySlice] at hz
  rw [morseFirstLeafBrokenDiagonalSign_of_morseIndex_eq hpbr hbq]
  rcases h.morseYSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
      (𝔬₁.coord_mfderiv_chart x.1) (𝔬₂.coord_mfderiv_chart r) hf₀ (o₀ := 𝔬₀.orientation p)
      (o₁ := 𝔬₁.orientation x.1) (o₂ := 𝔬₂.orientation r) (hpqr := hpbr) hy with hs₁ | hs₁ <;>
    rcases trajectorySign_eq_one_or_eq_neg_one (𝔬₁.coord_mfderiv_chart x.1)
      (𝔬₁.coord_mfderiv_chart q) h₁ hf₁ (op := 𝔬₁.orientation x.1) (oq := 𝔬₁.orientation q)
      (hpq := hbq) ⟨hz.1, hz.2.1⟩ with hs₂ | hs₂ <;>
    simp [hs₁, hs₂]

include h h₂ hf₀ hf₂ in
/-- **Every Y-flow line broken at the second leaf has sign `±1`.** -/
theorem morseSecondLeafBrokenDiagonalSign_eq_one_or_eq_neg_one
    {x : criticalPoints 𝓘(ℝ, E) f₂ × M × M}
    (hx : x ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r) :
    hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = 1 ∨
      hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = -1 := by
  obtain ⟨hpqc, hcr, hy, hz⟩ := (mem_morseSecondLeafBrokenDiagonalSet hX₂).1 hx
  rw [mem_morseTrajectorySlice] at hz
  rw [morseSecondLeafBrokenDiagonalSign_of_morseIndex_eq hpqc hcr]
  rcases h.morseYSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
      (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart x.1) hf₀ (o₀ := 𝔬₀.orientation p)
      (o₁ := 𝔬₁.orientation q) (o₂ := 𝔬₂.orientation x.1) (hpqr := hpqc) hy with hs₁ | hs₁ <;>
    rcases trajectorySign_eq_one_or_eq_neg_one (𝔬₂.coord_mfderiv_chart x.1)
      (𝔬₂.coord_mfderiv_chart r) h₂ hf₂ (op := 𝔬₂.orientation x.1) (oq := 𝔬₂.orientation r)
      (hpq := hcr) ⟨hz.1, hz.2.1⟩ with hs₂ | hs₂ <;>
    simp [hs₁, hs₂]

end Sign

/-! ### The orientation near the broken Y-flow lines, read through crossing times -/

section Ends

variable (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (𝔬₂ : MorseOrientation f₂ X₂) {p : criticalPoints 𝓘(ℝ, E) f₀}
  {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
    manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
  {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ < f₀ p)
  (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
  (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)

/-- **The crossing time orders the Y-slice near a point.** Let `g` be increasing along the
orientation of the Y-slice `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, `z` a point of `S`, and
`σ` the time at which the orbits of a pseudo-gradient `Y` adapted to `f` cross a level `c`. If near
`z` in `S` these orbits cross `c` with `f` strictly decreasing along them, and `ε f ∘ Ψ_{σ z}`
increases along a positive vector of the tangent line of `S` at `z`, `ε = ± 1`, then near `z` the
function `ε σ` orders `S` as `g z` does. -/
private theorem eventually_mul_levelCrossingTime_lt_iff {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) hf₀ (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (hind.trans (add_comm _ _)) g)
    {z : M} (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r) {f : M → ℝ}
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY : IsAdaptedPseudoGradient f Y) {c : ℝ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (hex : ∀ᶠ y in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] z,
      StrictAnti (fun t ↦ f (hY.flow t y)) ∧ ∃ t, f (hY.flow t y) = c)
    (hb : ∃ b : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseYComparison hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r) z).toLinearMap),
      b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
          (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (hind.trans (add_comm _ _)) z
          (surjective_morseYComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
            (𝔬₂.coord_mfderiv_chart r) h hf₀ hz) ∧
        0 < (ε : ℝ) * mvfderiv 𝓘(ℝ, E) (f ∘ hY.flow (Flow.levelCrossingTime hY.flow f c z)) z
          (hX₀.unstableFrame (𝔬₀.chart p) z (b 0))) :
    ∀ᶠ w' in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] z,
      ((ε : ℝ) * Flow.levelCrossingTime hY.flow f c z <
          ε * Flow.levelCrossingTime hY.flow f c w' ↔ g z z < g z w') ∧
        ((ε : ℝ) * Flow.levelCrossingTime hY.flow f c w' <
          ε * Flow.levelCrossingTime hY.flow f c z ↔ g z w' < g z z) := by
  obtain ⟨b, hb, hpos⟩ := hb
  have hGz : (f ∘ hY.flow (Flow.levelCrossingTime hY.flow f c z)) z = c :=
    Flow.apply_flow_levelCrossingTime (hex.self_of_nhdsWithin hz).2
  refine eventually_mul_lt_iff_and_of_mvfderiv_pos (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) h hf₀ (hind.trans (add_comm _ _)) hz
    (hY.mdifferentiable.mdifferentiableAt.comp _
      ((hY.contMDiff_flow_apply _).mdifferentiableAt (by simp))) (hg.mdifferentiableAt hz)
    (b 0).property hε hpos (hg.mvfderiv_pos hz b hb) ?_
  -- `f ∘ Ψ_{σ z}` exceeds its value `c` at `z` exactly at the points crossing `c` later than `z`.
  filter_upwards [hex] with w' ⟨hanti', hcross'⟩
  rw [hGz, Function.comp_apply]
  exact ⟨Flow.lt_levelCrossingTime_iff hanti' hcross', Flow.levelCrossingTime_lt_iff hanti' hcross'⟩

/-! #### At the root -/

include hc₀ hgap₀ in
/-- At a Y-flow line `(a, z, y)` broken at the root, `p ≠ a`, `a` lies below the level `c₀`, and the
level point of `z` on `c₀` lies in `W^u_{X₀}(p) ∩ W^s_{X₀}(a) ∩ {f₀ = c₀}`. -/
private theorem levelPoint_mem_of_mem_morseRootBrokenDiagonalSet
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M}
    (hx : x ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r) :
    (p : M) ≠ x.1 ∧ f₀ x.1 < c₀ ∧ hX₀.levelPoint c₀ x.2.1 ∈
      hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet x.1 ∩ {z | f₀ z = c₀} := by
  obtain ⟨hpa, -, hz, -⟩ := (mem_morseRootBrokenDiagonalSet hX₀).1 hx
  obtain ⟨hz₁, hz₂, -⟩ := (hX₀.mem_morseTrajectorySlice).1 hz
  obtain ⟨hpa', hac⟩ := hX₀.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap₀ hpa ⟨hz₁, hz₂⟩
  exact ⟨hpa', hac, hX₀.mapsTo_levelPoint hpa' hac hc₀ ⟨hz₁, hz₂⟩⟩

include hc₀ hgap₀ in
/-- **Crossing times near a Y-flow line broken at the root.** At the records `w` of points of the
Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` tending to the record of a Y-flow line
`(a, z, y)` broken at the root, the vertex `w.2.1` lies below the level `c₀`, its `X₀`-orbit crosses
`c₀` at a time `σ → -∞`, and the crossing point tends to the point of the trajectory through `z` on
the level `c₀`. -/
theorem tendsto_of_mem_morseRootBrokenDiagonalSet {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M}
    (hx : x ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r) :
    Tendsto (fun w : M × M × M × M ↦ Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1)
        (𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2,
            hX₂.lowerLevelPoint c₂ x.2.2)) atBot ∧
      Tendsto (fun w : M × M × M × M ↦
          hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1) w.2.1)
        (𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2,
            hX₂.lowerLevelPoint c₂ x.2.2))
        (𝓝 (hX₀.levelPoint c₀ x.2.1)) ∧
      ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2,
            hX₂.lowerLevelPoint c₂ x.2.2),
        w.2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r ∧ f₀ w.2.1 < c₀ := by
  obtain ⟨-, hac, ha₁, ha₁c⟩ := levelPoint_mem_of_mem_morseRootBrokenDiagonalSet hc₀ hgap₀ hx
  obtain ⟨a, z, y⟩ := x
  obtain ⟨-, -, -, hy⟩ := (mem_morseRootBrokenDiagonalSet hX₀).1 hx
  dsimp only at hac ha₁ ha₁c hy ⊢
  have hcont₀ : Continuous f₀ := hX₀.mdifferentiable.continuous
  have hya' := ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).1
  have hya : f₀ y < c₀ := (Flow.le_of_mem_unstableSet_of_antitone hya' hcont₀.continuousAt
    (hX₀.antitone_flow y)).trans_lt hac
  set σ := Flow.levelCrossingTime hX₀.flow f₀ c₀
  set l := 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
    (hX₀.levelPoint c₀ z, y, hX₁.lowerLevelPoint c₁ y, hX₂.lowerLevelPoint c₂ y)
  have hw : Tendsto (fun w : M × M × M × M ↦ w.2.1) l (𝓝 y) :=
    continuous_snd.fst.continuousWithinAt.tendsto
  have hev : ∀ᶠ w in l, (w.2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r ∧ f₀ w.2.1 < c₀) ∧
      hX₀.flow (σ w.2.1) w.2.1 = w.1 := by
    filter_upwards [self_mem_nhdsWithin, ((hcont₀.tendsto y).comp hw).eventually (gt_mem_nhds hya)]
      with w ⟨x', hx', hw⟩ hwc
    rw [← hw, yRecord_apply] at hwc ⊢
    exact ⟨⟨hx', hwc⟩, by rw [hX₀.upperLevelPoint_of_lt hwc, levelPoint_def]⟩
  -- Near the record, the first component is the point of the `X₀`-orbit on the level `c₀`.
  have hy₀ : Tendsto (fun w : M × M × M × M ↦ hX₀.flow (σ w.2.1) w.2.1) l
      (𝓝 (hX₀.levelPoint c₀ z)) :=
    ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.2.symm)
  refine ⟨tendsto_neg_atTop_iff.1 (hX₀.tendsto_atTop_of_tendsto_flow_of_mem_stableSet ha₁.2 hya'
    (by rw [ha₁c]; exact hya) hy₀ ?_), hy₀, hev.mono fun _ h ↦ h.1⟩
  simpa only [Flow.map_neg_apply_map] using hw

include h h₀ hf₀ hind hc₀ hgap₀ in
/-- **The orientation near a Y-flow line broken at the root, read through the crossing time.** Let
`x = (a, z, y)` be a Y-flow line broken at the root. At the records `w` of points of the Y-slice
near its record, the `X₀`-orbit of `w.2.1` crosses the level `c₀` at a time `σ`, and some positive
vector of the kernel of the comparison map at `w.2.1` is one along which `ε f₀ ∘ Φ_σ` increases, `ε`
being the sign of the broken Y-flow line. -/
private theorem eventually_exists_basis_of_mem_morseRootBrokenDiagonalSet
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M}
    (hx : x ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r) :
    ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
        (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2,
          hX₂.lowerLevelPoint c₂ x.2.2),
      ∀ hw : Surjective
          (hX₀.morseYComparison hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r) w.2.1),
        ∃ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.morseYComparison hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
              w.2.1).toLinearMap),
          b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q)
            (𝔬₂.chart r) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
            (hind.trans (add_comm _ _)) w.2.1 hw ∧
          0 < (hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℝ) *
            mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1))
              w.2.1 (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 (b 0)) := by
  obtain ⟨hσ, hy₀, hev⟩ := tendsto_of_mem_morseRootBrokenDiagonalSet (c₁ := c₁) (c₂ := c₂) hc₀
    hgap₀ hx
  obtain ⟨hpa', -, ha₁, -⟩ := levelPoint_mem_of_mem_morseRootBrokenDiagonalSet hc₀ hgap₀ hx
  obtain ⟨a, z, y⟩ := x
  obtain ⟨hpa, hpqr, hz, hy⟩ := (mem_morseRootBrokenDiagonalSet hX₀).1 hx
  dsimp only at hpa hpqr hz hy hσ hy₀ hev hpa' ha₁ ⊢
  obtain ⟨hz₁, hz₂, -⟩ := (hX₀.mem_morseTrajectorySlice).1 hz
  have hφp := 𝔬₀.coord_mfderiv_chart p
  have hφa := 𝔬₀.coord_mfderiv_chart a
  have hφq := 𝔬₁.coord_mfderiv_chart q
  have hφr := 𝔬₂.coord_mfderiv_chart r
  have hT := tendsto_neg_atBot_atTop.comp hσ
  have hL := surjective_morseYComparison_comp_snd_trajectoryComparison hφp hφa hφq hφr h₀ h hf₀
    hpa' ha₁ hy
  -- The sign of the limit is that of the broken Y-flow line.
  have hε : (hX₀.trajectorySign (𝔬₀.chart p) (𝔬₀.chart a) (𝔬₀.orientation p) (𝔬₀.orientation a)
        hpa (hX₀.levelPoint c₀ z) * hX₀.morseYSign hX₁ hX₂ (𝔬₀.chart a) (𝔬₁.chart q)
          (𝔬₂.chart r) (𝔬₀.orientation a) (𝔬₁.orientation q) (𝔬₂.orientation r) hpqr y : ℤ) =
      hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r (a, z, y) := by
    rw [morseRootBrokenDiagonalSign_of_morseIndex_eq hpa hpqr, levelPoint_def,
      trajectorySign_flow hφp hφa h₀ hf₀ ⟨hz₁, hz₂⟩]
  -- The vertices `w.2.1` tend to `y`; the `by exact` terms below are elaborated once the record
  -- filter is known from the other arguments.
  have := eventually_exists_basis_orientation_eq_and_pos
    (tendsto_morseYComparison_of_rootBroken hφp hφa hφq hφr hf₀ ha₁ hy
      (by exact continuous_snd.fst.continuousWithinAt.tendsto)
      (hev.mono fun _ h ↦ h.1) hT (by simpa only [comp_apply, neg_neg] using hy₀)) hL
    (finrank_ker_of_surjective_prod hL (k := 1) (by omega))
    (fun w hC ↦ hX₀.morseYSliceOrientation hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
      (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (hind.trans (add_comm _ _))
      w.2.1 hC)
    (fun w v ↦ ((hX₀.trajectorySign (𝔬₀.chart p) (𝔬₀.chart a) (𝔬₀.orientation p)
      (𝔬₀.orientation a) hpa (hX₀.levelPoint c₀ z) : ℝ) * (hX₀.morseYSign hX₁ hX₂ (𝔬₀.chart a)
        (𝔬₁.chart q) (𝔬₂.chart r) (𝔬₀.orientation a) (𝔬₁.orientation q) (𝔬₂.orientation r)
          hpqr y : ℝ)) *
      mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-(-Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1))) w.2.1
        (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 v))
    fun b₀ v hv ↦
      eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_neg_of_rootBroken hφp hφa hφq
        hφr h₀ h hf₀ hpa hpqr ha₁ hy (𝔬₀.orientation p) (𝔬₀.orientation a) (𝔬₁.orientation q)
        (𝔬₂.orientation r) b₀ (by exact continuous_snd.fst.continuousWithinAt.tendsto)
        (hev.mono fun _ h ↦ h.1) hT
        (by simpa only [comp_apply, neg_neg] using hy₀) hv
  simpa only [← Int.cast_mul, hε, neg_neg] using this

include h h₀ hf₀ hind hc₀ hgap₀ in
/-- **Near a Y-flow line broken at the root, the crossing time orders the arcs.** Let `g z` be
functions increasing along the orientation of the Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` at each of its points `z`. At the records `w` near the
record of a Y-flow line broken at the root, of sign `ε`, the function `ε σ`, `σ` the time at which
the `X₀`-orbit crosses the level `c₀`, orders the Y-slice near `w.2.1` as `g w.2.1` does. -/
theorem eventually_eventually_mul_lt_iff_of_mem_morseRootBrokenDiagonalSet {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) hf₀ (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (hind.trans (add_comm _ _)) g)
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M}
    (hx : x ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r) :
    ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
        (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2,
          hX₂.lowerLevelPoint c₂ x.2.2),
      ∀ᶠ w' in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] w.2.1,
        ((hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℝ) *
            Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1 <
            hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x *
              Flow.levelCrossingTime hX₀.flow f₀ c₀ w' ↔
          g w.2.1 w.2.1 < g w.2.1 w') ∧
        ((hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℝ) *
            Flow.levelCrossingTime hX₀.flow f₀ c₀ w' <
            hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x *
              Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1 ↔
          g w.2.1 w' < g w.2.1 w.2.1) := by
  have hcont₀ : Continuous f₀ := hX₀.mdifferentiable.continuous
  filter_upwards [eventually_exists_basis_of_mem_morseRootBrokenDiagonalSet h h₀ hf₀ 𝔬₀ 𝔬₁ 𝔬₂
    hind hc₀ hgap₀ hx, (tendsto_of_mem_morseRootBrokenDiagonalSet hc₀ hgap₀ hx).2.2]
    with w hA ⟨hwS, hwc⟩
  refine eventually_mul_levelCrossingTime_lt_iff h hf₀ 𝔬₀ 𝔬₁ 𝔬₂ hind hg hwS hX₀
    (h.morseRootBrokenDiagonalSign_eq_one_or_eq_neg_one h₀ hf₀ (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
      (𝔬₂ := 𝔬₂) hx) ?_
    (hA (surjective_morseYComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) h hf₀ hwS))
  -- Along the orbits below the level `c₀` in `W^u_{X₀}(p)`, `f₀` decreases and crosses `c₀`.
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((hcont₀.tendsto w.2.1).eventually (gt_mem_nhds hwc))] with y hyS hyc
  exact hX₀.strictAnti_flow_and_exists_flow_eq_of_mem_unstableSet
    ((hX₀.mem_morseYSlice hX₁ hX₂).1 hyS).1 hc₀ hyc

/-! #### At the first leaf -/

include hc₁ hgap₁ in
/-- At a Y-flow line `(b, y, z)` broken at the first leaf, `b ≠ q`, `b` lies above the level `c₁`,
and the level point of `z` on `c₁` lies in `W^u_{X₁}(b) ∩ W^s_{X₁}(q) ∩ {f₁ = c₁}`. -/
private theorem levelPoint_mem_of_mem_morseFirstLeafBrokenDiagonalSet
    {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M}
    (hx : x ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r) :
    (x.1 : M) ≠ q ∧ c₁ < f₁ x.1 ∧ hX₁.levelPoint c₁ x.2.2 ∈
      hX₁.flow.unstableSet x.1 ∩ hX₁.flow.stableSet q ∩ {z | f₁ z = c₁} := by
  obtain ⟨-, hbq, -, hz⟩ := (mem_morseFirstLeafBrokenDiagonalSet hX₁).1 hx
  obtain ⟨hz₁, hz₂, -⟩ := (hX₁.mem_morseTrajectorySlice).1 hz
  obtain ⟨hbq', hcb⟩ := hX₁.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₁ hbq ⟨hz₁, hz₂⟩
  exact ⟨hbq', hcb, hX₁.mapsTo_levelPoint hbq' hc₁ hcb ⟨hz₁, hz₂⟩⟩

include hc₁ hgap₁ in
/-- **Crossing times near a Y-flow line broken at the first leaf.** At the records `w` of points of
the Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` tending to the record of a Y-flow line
`(b, y, z)` broken at the first leaf, the vertex `w.2.1` lies above the level `c₁`, its `X₁`-orbit
crosses `c₁` at a time `τ → ∞`, and the crossing point tends to the point of the trajectory through
`z` on the level `c₁`. -/
theorem tendsto_of_mem_morseFirstLeafBrokenDiagonalSet {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M}
    (hx : x ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r) :
    Tendsto (fun w : M × M × M × M ↦ Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1)
        (𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2,
            hX₂.lowerLevelPoint c₂ x.2.1)) atTop ∧
      Tendsto (fun w : M × M × M × M ↦
          hX₁.flow (Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1) w.2.1)
        (𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2,
            hX₂.lowerLevelPoint c₂ x.2.1))
        (𝓝 (hX₁.levelPoint c₁ x.2.2)) ∧
      ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2,
            hX₂.lowerLevelPoint c₂ x.2.1),
        w.2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r ∧ c₁ < f₁ w.2.1 := by
  obtain ⟨-, hcb, ha₂, ha₂c⟩ := levelPoint_mem_of_mem_morseFirstLeafBrokenDiagonalSet hc₁ hgap₁ hx
  obtain ⟨b, y, z⟩ := x
  obtain ⟨-, -, hy, -⟩ := (mem_morseFirstLeafBrokenDiagonalSet hX₁).1 hx
  dsimp only at hcb ha₂ ha₂c hy ⊢
  have hcont₁ : Continuous f₁ := hX₁.mdifferentiable.continuous
  have hyb' := ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).2.1
  have hyb : c₁ < f₁ y := hcb.trans_le (Flow.le_of_mem_stableSet_of_antitone hyb'
    hcont₁.continuousAt (hX₁.antitone_flow y))
  set τ := Flow.levelCrossingTime hX₁.flow f₁ c₁
  set l := 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
    (hX₀.upperLevelPoint c₀ y, y, hX₁.levelPoint c₁ z, hX₂.lowerLevelPoint c₂ y)
  have hw : Tendsto (fun w : M × M × M × M ↦ w.2.1) l (𝓝 y) :=
    continuous_snd.fst.continuousWithinAt.tendsto
  have hev : ∀ᶠ w in l, (w.2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r ∧ c₁ < f₁ w.2.1) ∧
      hX₁.flow (τ w.2.1) w.2.1 = w.2.2.1 := by
    filter_upwards [self_mem_nhdsWithin, ((hcont₁.tendsto y).comp hw).eventually (lt_mem_nhds hyb)]
      with w ⟨x', hx', hw⟩ hwc
    rw [← hw, yRecord_apply] at hwc ⊢
    exact ⟨⟨hx', hwc⟩, by rw [hX₁.lowerLevelPoint_of_lt hwc, levelPoint_def]⟩
  -- Near the record, the third component is the point of the `X₁`-orbit on the level `c₁`.
  have hz₀ : Tendsto (fun w : M × M × M × M ↦ hX₁.flow (τ w.2.1) w.2.1) l
      (𝓝 (hX₁.levelPoint c₁ z)) :=
    (((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).mono_left
      nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.2.symm)
  exact ⟨hX₁.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hyb' ha₂.1 (by rw [ha₂c]; exact hyb)
    hw hz₀, hz₀, hev.mono fun _ h ↦ h.1⟩

include h h₁ hf₀ hf₁ hind hc₁ hgap₁ in
/-- **The orientation near a Y-flow line broken at the first leaf, read through the crossing
time.** Let `x = (b, y, z)` be a Y-flow line broken at the first leaf. At the records `w` of points
of the Y-slice near its record, the `X₁`-orbit of `w.2.1` crosses the level `c₁` at a time `τ`, and
some positive vector of the kernel of the comparison map at `w.2.1` is one along which
`ε f₁ ∘ Ψ_τ` increases, `ε` being the sign of the broken Y-flow line. -/
private theorem eventually_exists_basis_of_mem_morseFirstLeafBrokenDiagonalSet
    {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M}
    (hx : x ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r) :
    ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
        (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2,
          hX₂.lowerLevelPoint c₂ x.2.1),
      ∀ hw : Surjective
          (hX₀.morseYComparison hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r) w.2.1),
        ∃ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.morseYComparison hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
              w.2.1).toLinearMap),
          b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q)
            (𝔬₂.chart r) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
            (hind.trans (add_comm _ _)) w.2.1 hw ∧
          0 < (hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℝ) *
            mvfderiv 𝓘(ℝ, E) (f₁ ∘ hX₁.flow (Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1))
              w.2.1 (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 (b 0)) := by
  obtain ⟨hT, hz₀, hev⟩ := tendsto_of_mem_morseFirstLeafBrokenDiagonalSet (c₀ := c₀) (c₂ := c₂)
    hc₁ hgap₁ hx
  obtain ⟨hbq', -, ha₂, -⟩ := levelPoint_mem_of_mem_morseFirstLeafBrokenDiagonalSet hc₁ hgap₁ hx
  obtain ⟨b, y, z⟩ := x
  obtain ⟨hpbr, hbq, hy, hz⟩ := (mem_morseFirstLeafBrokenDiagonalSet hX₁).1 hx
  dsimp only at hpbr hbq hy hz hT hz₀ hev hbq' ha₂ ⊢
  obtain ⟨hz₁, hz₂, -⟩ := (hX₁.mem_morseTrajectorySlice).1 hz
  have hφp := 𝔬₀.coord_mfderiv_chart p
  have hφb := 𝔬₁.coord_mfderiv_chart b
  have hφq := 𝔬₁.coord_mfderiv_chart q
  have hφr := 𝔬₂.coord_mfderiv_chart r
  have hL := surjective_snd_comp_trajectoryComparison_comp_pairComparison_prod_pairComparison hφp
    hφb hφq hφr h₁ h hf₀ hf₁ hbq' hy ha₂
  -- The sign of the limit is that of the broken Y-flow line.
  have hε : (hX₀.morseYSign hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart b) (𝔬₂.chart r) (𝔬₀.orientation p)
        (𝔬₁.orientation b) (𝔬₂.orientation r) hpbr y * hX₁.trajectorySign (𝔬₁.chart b)
          (𝔬₁.chart q) (𝔬₁.orientation b) (𝔬₁.orientation q) hbq (hX₁.levelPoint c₁ z) : ℤ) =
      hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r (b, y, z) := by
    rw [morseFirstLeafBrokenDiagonalSign_of_morseIndex_eq hpbr hbq, levelPoint_def,
      trajectorySign_flow hφb hφq h₁ hf₁ ⟨hz₁, hz₂⟩]
  -- The vertices `w.2.1` tend to `y`; the `by exact` terms below are elaborated once the record
  -- filter is known from the other arguments.
  have := eventually_exists_basis_orientation_eq_and_pos
    (tendsto_morseYComparison_of_firstLeafBroken hφp hφb hφq hφr hf₀ hf₁ hy ha₂
      (by exact continuous_snd.fst.continuousWithinAt.tendsto)
      (hev.mono fun _ h ↦ h.1) hT hz₀) hL (finrank_ker_of_surjective_prod hL (k := 1) (by omega))
    (fun w hC ↦ hX₀.morseYSliceOrientation hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
      (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (hind.trans (add_comm _ _))
      w.2.1 hC)
    (fun w v ↦ ((hX₀.morseYSign hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart b) (𝔬₂.chart r)
      (𝔬₀.orientation p) (𝔬₁.orientation b) (𝔬₂.orientation r) hpbr y : ℝ) *
        (hX₁.trajectorySign (𝔬₁.chart b) (𝔬₁.chart q) (𝔬₁.orientation b) (𝔬₁.orientation q)
          hbq (hX₁.levelPoint c₁ z) : ℝ)) *
      mvfderiv 𝓘(ℝ, E) (f₁ ∘ hX₁.flow (Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1)) w.2.1
        (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 v))
    fun e₀ v hv ↦
      eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_firstLeafBroken hφp hφb hφq
        hφr h₁ h hf₀ hf₁ hpbr hbq hy ha₂ (𝔬₀.orientation p) (𝔬₁.orientation b)
        (𝔬₁.orientation q) (𝔬₂.orientation r) e₀
        (by exact continuous_snd.fst.continuousWithinAt.tendsto)
        (hev.mono fun _ h ↦ h.1) hT hz₀ hv
  simpa only [← Int.cast_mul, hε] using this

include h h₁ hf₀ hf₁ hind hc₁ hgap₁ in
/-- **Near a Y-flow line broken at the first leaf, the crossing time orders the arcs.** Let `g z`
be functions increasing along the orientation of the Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` at each of its points `z`. At the records `w` near the
record of a Y-flow line broken at the first leaf, of sign `ε`, the function `ε τ`, `τ` the time at
which the `X₁`-orbit crosses the level `c₁`, orders the Y-slice near `w.2.1` as `g w.2.1` does. -/
theorem eventually_eventually_mul_lt_iff_of_mem_morseFirstLeafBrokenDiagonalSet {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) hf₀ (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (hind.trans (add_comm _ _)) g)
    {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M}
    (hx : x ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r) :
    ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
        (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2,
          hX₂.lowerLevelPoint c₂ x.2.1),
      ∀ᶠ w' in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] w.2.1,
        ((hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℝ) *
            Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1 <
            hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x *
              Flow.levelCrossingTime hX₁.flow f₁ c₁ w' ↔
          g w.2.1 w.2.1 < g w.2.1 w') ∧
        ((hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℝ) *
            Flow.levelCrossingTime hX₁.flow f₁ c₁ w' <
            hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x *
              Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1 ↔
          g w.2.1 w' < g w.2.1 w.2.1) := by
  have hcont₁ : Continuous f₁ := hX₁.mdifferentiable.continuous
  filter_upwards [eventually_exists_basis_of_mem_morseFirstLeafBrokenDiagonalSet h h₁ hf₀ hf₁ 𝔬₀
    𝔬₁ 𝔬₂ hind hc₁ hgap₁ hx, (tendsto_of_mem_morseFirstLeafBrokenDiagonalSet (c₀ := c₀)
      (c₂ := c₂) hc₁ hgap₁ hx).2.2] with w hA ⟨hwS, hwc⟩
  refine eventually_mul_levelCrossingTime_lt_iff h hf₀ 𝔬₀ 𝔬₁ 𝔬₂ hind hg hwS hX₁
    (h.morseFirstLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ (𝔬₀ := 𝔬₀)
      (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) hx) ?_
    (hA (surjective_morseYComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) h hf₀ hwS))
  -- Along the orbits above the level `c₁` in `W^s_{X₁}(q)`, `f₁` decreases and crosses `c₁`.
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((hcont₁.tendsto w.2.1).eventually (lt_mem_nhds hwc))] with y hyS hyc
  exact hX₁.strictAnti_flow_and_exists_flow_eq_of_mem_stableSet
    ((hX₀.mem_morseYSlice hX₁ hX₂).1 hyS).2.1 hc₁ hyc

/-! #### At the second leaf -/

include hc₂ hgap₂ in
/-- At a Y-flow line `(c, y, z)` broken at the second leaf, `c ≠ r`, `c` lies above the level `c₂`,
and the level point of `z` on `c₂` lies in `W^u_{X₂}(c) ∩ W^s_{X₂}(r) ∩ {f₂ = c₂}`. -/
private theorem levelPoint_mem_of_mem_morseSecondLeafBrokenDiagonalSet
    {x : criticalPoints 𝓘(ℝ, E) f₂ × M × M}
    (hx : x ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r) :
    (x.1 : M) ≠ r ∧ c₂ < f₂ x.1 ∧ hX₂.levelPoint c₂ x.2.2 ∈
      hX₂.flow.unstableSet x.1 ∩ hX₂.flow.stableSet r ∩ {z | f₂ z = c₂} := by
  obtain ⟨-, hcr, -, hz⟩ := (mem_morseSecondLeafBrokenDiagonalSet hX₂).1 hx
  obtain ⟨hz₁, hz₂, -⟩ := (hX₂.mem_morseTrajectorySlice).1 hz
  obtain ⟨hcr', hcc⟩ := hX₂.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₂ hcr ⟨hz₁, hz₂⟩
  exact ⟨hcr', hcc, hX₂.mapsTo_levelPoint hcr' hc₂ hcc ⟨hz₁, hz₂⟩⟩

include hc₂ hgap₂ in
/-- **Crossing times near a Y-flow line broken at the second leaf.** At the records `w` of points of
the Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` tending to the record of a Y-flow line
`(c, y, z)` broken at the second leaf, the vertex `w.2.1` lies above the level `c₂`, its `X₂`-orbit
crosses `c₂` at a time `τ → ∞`, and the crossing point tends to the point of the trajectory through
`z` on the level `c₂`. -/
theorem tendsto_of_mem_morseSecondLeafBrokenDiagonalSet {x : criticalPoints 𝓘(ℝ, E) f₂ × M × M}
    (hx : x ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r) :
    Tendsto (fun w : M × M × M × M ↦ Flow.levelCrossingTime hX₂.flow f₂ c₂ w.2.1)
        (𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.lowerLevelPoint c₁ x.2.1,
            hX₂.levelPoint c₂ x.2.2)) atTop ∧
      Tendsto (fun w : M × M × M × M ↦
          hX₂.flow (Flow.levelCrossingTime hX₂.flow f₂ c₂ w.2.1) w.2.1)
        (𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.lowerLevelPoint c₁ x.2.1,
            hX₂.levelPoint c₂ x.2.2))
        (𝓝 (hX₂.levelPoint c₂ x.2.2)) ∧
      ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.lowerLevelPoint c₁ x.2.1,
            hX₂.levelPoint c₂ x.2.2),
        w.2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r ∧ c₂ < f₂ w.2.1 := by
  obtain ⟨-, hcc, ha₃, ha₃c⟩ :=
    levelPoint_mem_of_mem_morseSecondLeafBrokenDiagonalSet hc₂ hgap₂ hx
  obtain ⟨c, y, z⟩ := x
  obtain ⟨-, -, hy, -⟩ := (mem_morseSecondLeafBrokenDiagonalSet hX₂).1 hx
  dsimp only at hcc ha₃ ha₃c hy ⊢
  have hcont₂ : Continuous f₂ := hX₂.mdifferentiable.continuous
  have hyc' := ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).2.2
  have hyc : c₂ < f₂ y := hcc.trans_le (Flow.le_of_mem_stableSet_of_antitone hyc'
    hcont₂.continuousAt (hX₂.antitone_flow y))
  set τ := Flow.levelCrossingTime hX₂.flow f₂ c₂
  set l := 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
    (hX₀.upperLevelPoint c₀ y, y, hX₁.lowerLevelPoint c₁ y, hX₂.levelPoint c₂ z)
  have hw : Tendsto (fun w : M × M × M × M ↦ w.2.1) l (𝓝 y) :=
    continuous_snd.fst.continuousWithinAt.tendsto
  have hev : ∀ᶠ w in l, (w.2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r ∧ c₂ < f₂ w.2.1) ∧
      hX₂.flow (τ w.2.1) w.2.1 = w.2.2.2 := by
    filter_upwards [self_mem_nhdsWithin, ((hcont₂.tendsto y).comp hw).eventually (lt_mem_nhds hyc)]
      with w ⟨x', hx', hw⟩ hwc
    rw [← hw, yRecord_apply] at hwc ⊢
    exact ⟨⟨hx', hwc⟩, by rw [hX₂.lowerLevelPoint_of_lt hwc, levelPoint_def]⟩
  -- Near the record, the fourth component is the point of the `X₂`-orbit on the level `c₂`.
  have hz₀ : Tendsto (fun w : M × M × M × M ↦ hX₂.flow (τ w.2.1) w.2.1) l
      (𝓝 (hX₂.levelPoint c₂ z)) :=
    (((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).mono_left
      nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.2.symm)
  exact ⟨hX₂.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hyc' ha₃.1 (by rw [ha₃c]; exact hyc)
    hw hz₀, hz₀, hev.mono fun _ h ↦ h.1⟩

include h h₂ hf₀ hf₂ hind hc₂ hgap₂ in
/-- **The orientation near a Y-flow line broken at the second leaf, read through the crossing
time.** Let `x = (c, y, z)` be a Y-flow line broken at the second leaf. At the records `w` of points
of the Y-slice near its record, the `X₂`-orbit of `w.2.1` crosses the level `c₂` at a time `τ`, and
some positive vector of the kernel of the comparison map at `w.2.1` is one along which
`(-1) ^ ind q ε f₂ ∘ Ψ_τ` increases, `ε` being the sign of the broken Y-flow line. -/
private theorem eventually_exists_basis_of_mem_morseSecondLeafBrokenDiagonalSet
    {x : criticalPoints 𝓘(ℝ, E) f₂ × M × M}
    (hx : x ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r) :
    ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
        (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.lowerLevelPoint c₁ x.2.1,
          hX₂.levelPoint c₂ x.2.2),
      ∀ hw : Surjective
          (hX₀.morseYComparison hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r) w.2.1),
        ∃ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.morseYComparison hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
              w.2.1).toLinearMap),
          b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q)
            (𝔬₂.chart r) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
            (hind.trans (add_comm _ _)) w.2.1 hw ∧
          0 < (((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
              hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℤ) : ℝ) *
            mvfderiv 𝓘(ℝ, E) (f₂ ∘ hX₂.flow (Flow.levelCrossingTime hX₂.flow f₂ c₂ w.2.1))
              w.2.1 (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 (b 0)) := by
  obtain ⟨hT, hz₀, hev⟩ := tendsto_of_mem_morseSecondLeafBrokenDiagonalSet (c₀ := c₀) (c₁ := c₁)
    hc₂ hgap₂ hx
  obtain ⟨hcr', -, ha₃, -⟩ := levelPoint_mem_of_mem_morseSecondLeafBrokenDiagonalSet hc₂ hgap₂ hx
  obtain ⟨c, y, z⟩ := x
  obtain ⟨hpqc, hcr, hy, hz⟩ := (mem_morseSecondLeafBrokenDiagonalSet hX₂).1 hx
  dsimp only at hpqc hcr hy hz hT hz₀ hev hcr' ha₃ ⊢
  obtain ⟨hz₁, hz₂, -⟩ := (hX₂.mem_morseTrajectorySlice).1 hz
  have hφp := 𝔬₀.coord_mfderiv_chart p
  have hφq := 𝔬₁.coord_mfderiv_chart q
  have hφc := 𝔬₂.coord_mfderiv_chart c
  have hφr := 𝔬₂.coord_mfderiv_chart r
  have hL := surjective_pairComparison_prod_snd_comp_trajectoryComparison_comp_pairComparison hφp
    hφq hφc hφr h₂ h hf₀ hf₂ hcr' hy ha₃
  -- The sign of the limit is that of the broken Y-flow line, with the Koszul sign in front.
  have hε : ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseYSign hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart c) (𝔬₀.orientation p)
          (𝔬₁.orientation q) (𝔬₂.orientation c) hpqc y *
        hX₂.trajectorySign (𝔬₂.chart c) (𝔬₂.chart r) (𝔬₂.orientation c) (𝔬₂.orientation r) hcr
          (hX₂.levelPoint c₂ z) : ℝ) =
      (((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r (c, y, z) : ℤ) : ℝ) := by
    rw [morseSecondLeafBrokenDiagonalSign_of_morseIndex_eq hpqc hcr, levelPoint_def,
      trajectorySign_flow hφc hφr h₂ hf₂ ⟨hz₁, hz₂⟩]
    push_cast
    ring
  -- The vertices `w.2.1` tend to `y`; the `by exact` terms below are elaborated once the record
  -- filter is known from the other arguments.
  have := eventually_exists_basis_orientation_eq_and_pos
    (tendsto_morseYComparison_of_secondLeafBroken hφp hφq hφc hφr hf₀ hf₂ hy ha₃
      (by exact continuous_snd.fst.continuousWithinAt.tendsto)
      (hev.mono fun _ h ↦ h.1) hT hz₀) hL (finrank_ker_of_surjective_prod hL (k := 1) (by omega))
    (fun w hC ↦ hX₀.morseYSliceOrientation hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
      (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (hind.trans (add_comm _ _))
      w.2.1 hC)
    (fun w v ↦ ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseYSign hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart c) (𝔬₀.orientation p)
          (𝔬₁.orientation q) (𝔬₂.orientation c) hpqc y *
        hX₂.trajectorySign (𝔬₂.chart c) (𝔬₂.chart r) (𝔬₂.orientation c) (𝔬₂.orientation r) hcr
          (hX₂.levelPoint c₂ z) : ℝ) *
      mvfderiv 𝓘(ℝ, E) (f₂ ∘ hX₂.flow (Flow.levelCrossingTime hX₂.flow f₂ c₂ w.2.1)) w.2.1
        (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 v))
    fun e₀ v hv ↦
      eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_secondLeafBroken hφp hφq hφc
        hφr h₂ h hf₀ hf₂ hpqc hcr hy ha₃ (𝔬₀.orientation p) (𝔬₁.orientation q)
        (𝔬₂.orientation c) (𝔬₂.orientation r) e₀
        (by exact continuous_snd.fst.continuousWithinAt.tendsto)
        (hev.mono fun _ h ↦ h.1) hT hz₀ hv
  simpa only [hε] using this

include h h₂ hf₀ hf₂ hind hc₂ hgap₂ in
/-- **Near a Y-flow line broken at the second leaf, the crossing time orders the arcs.** Let `g z`
be functions increasing along the orientation of the Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` at each of its points `z`. At the records `w` near the
record of a Y-flow line broken at the second leaf, of sign `ε`, the function `(-1) ^ ind q ε τ`, `τ`
the time at which the `X₂`-orbit crosses the level `c₂`, orders the Y-slice near `w.2.1` as
`g w.2.1` does. -/
theorem eventually_eventually_mul_lt_iff_of_mem_morseSecondLeafBrokenDiagonalSet {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) hf₀ (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (hind.trans (add_comm _ _)) g)
    {x : criticalPoints 𝓘(ℝ, E) f₂ × M × M}
    (hx : x ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r) :
    ∀ᶠ w in 𝓝[hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r]
        (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.lowerLevelPoint c₁ x.2.1,
          hX₂.levelPoint c₂ x.2.2),
      ∀ᶠ w' in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] w.2.1,
        ((((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
              hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℤ) : ℝ) *
            Flow.levelCrossingTime hX₂.flow f₂ c₂ w.2.1 <
            (((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
              hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℤ) : ℝ) *
              Flow.levelCrossingTime hX₂.flow f₂ c₂ w' ↔
          g w.2.1 w.2.1 < g w.2.1 w') ∧
        ((((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
              hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℤ) : ℝ) *
            Flow.levelCrossingTime hX₂.flow f₂ c₂ w' <
            (((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
              hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x : ℤ) : ℝ) *
              Flow.levelCrossingTime hX₂.flow f₂ c₂ w.2.1 ↔
          g w.2.1 w' < g w.2.1 w.2.1) := by
  have hcont₂ : Continuous f₂ := hX₂.mdifferentiable.continuous
  -- The Koszul sign times the sign of the broken Y-flow line is `±1`.
  have hε : (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = 1 ∨
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = -1 := by
    rcases h.morseSecondLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h₂ hf₀ hf₂ (𝔬₀ := 𝔬₀)
        (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) hx with hs | hs <;>
      rcases neg_one_pow_eq_or ℤ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q) with hk | hk <;>
      simp [hs, hk]
  filter_upwards [eventually_exists_basis_of_mem_morseSecondLeafBrokenDiagonalSet h h₂ hf₀ hf₂ 𝔬₀
    𝔬₁ 𝔬₂ hind hc₂ hgap₂ hx, (tendsto_of_mem_morseSecondLeafBrokenDiagonalSet (c₀ := c₀)
      (c₁ := c₁) hc₂ hgap₂ hx).2.2] with w hA ⟨hwS, hwc⟩
  refine eventually_mul_levelCrossingTime_lt_iff h hf₀ 𝔬₀ 𝔬₁ 𝔬₂ hind hg hwS hX₂ hε ?_
    (hA (surjective_morseYComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) h hf₀ hwS))
  -- Along the orbits above the level `c₂` in `W^s_{X₂}(r)`, `f₂` decreases and crosses `c₂`.
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((hcont₂.tendsto w.2.1).eventually (lt_mem_nhds hwc))] with y hyS hyc
  exact hX₂.strictAnti_flow_and_exists_flow_eq_of_mem_stableSet
    ((hX₀.mem_morseYSlice hX₁ hX₂).1 hyS).2.2 hc₂ hyc

end Ends

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

end TauCeti
