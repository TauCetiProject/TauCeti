/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.StableDepth
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The depth of a frame vector is positive, finite and measurable

In the setting of `TauCeti.stableDepth`, let `A` be a topological ring and let `C` be an open set of
close pairs. Suppose that the vector `e_a` has a dual `ζ`: a vector orthogonal to the `e_b`,
`b < a`, with `⟨e_a, ζ⟩ = 1`. Then the set `𝔡_a(x, y)` of stable products depends on the points `x`
and `x y` in an open way. If moreover `(0, 0)` is a close pair and `C` has compact closure, then
`𝔡_a(x, y)` has positive finite volume, so the depth is positive and finite.

## Main results

* `TauCeti.isOpen_setOf_mem_stableProducts`: the `(x, y, c)` with `c ∈ 𝔡_a(x, y)` form an open set.
* `TauCeti.stableDepth_ne_zero`, `TauCeti.stableDepth_ne_top`: the depth is positive and finite.
* `TauCeti.measurable_stableDepth`: the depth is a measurable function of the two points.

## Provenance

These statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Frames/Depth.lean`
(`New.Floors.PlaceData.isOpen_setOf_mem_stableProducts`,
`New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top`,
`New.Floors.PlaceData.depth_ne_zero`, `New.Floors.PlaceData.depth_ne_top` and
`New.Floors.PlaceData.measurable_depth`). There `e_a` is a frame vector of a split form; here the
form and the vectors are arbitrary and the dual of `e_a` is a hypothesis.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A] [TopologicalSpace A]
  [IsTopologicalRing A] {J : Matrix ι ι A} {e : ℕ → ι → A} {C : Set ((ι → A) × (ι → A))} {a : ℕ}

/-- **The stable products form an open family.** If the set of close pairs is open and `e_a` has a
dual, then the `((x, y), c)` with `c ∈ 𝔡_a(x, y)` form an open set. -/
theorem isOpen_setOf_mem_stableProducts (hC : IsOpen C)
    (hdual : ∃ ζ, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1) :
    IsOpen {p : (GL ι A × GL ι A) × A | p.2 ∈ stableProducts J e C a p.1.1 p.1.2} := by
  obtain ⟨ζ, hζ, hζ1⟩ := hdual
  refine isOpen_iff_mem_nhds.2 fun ⟨⟨x, y⟩, c⟩ hp ↦ ?_
  obtain ⟨ω, hω, hc⟩ := mem_stableProducts_iff.1 hp
  obtain ⟨hort, ω', hωω', hmem⟩ := isStableBelow_iff.1 hω
  -- add `(c' - c) ζ` to both vectors, to get the product `c'`
  have hinv : Continuous fun g : GL ι A ↦ ((g⁻¹ : GL ι A) : Matrix ι ι A) :=
    Units.continuous_val.comp continuous_inv
  let f (p : (GL ι A × GL ι A) × A) : (ι → A) × (ι → A) :=
    (((p.1.1⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ (ω + (p.2 - c) • ζ),
      (((p.1.1 * p.1.2)⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ (ω' + (p.2 - c) • ζ))
  have hf : Continuous f :=
    ((hinv.comp (by fun_prop)).matrix_mulVec (by fun_prop)).prodMk
      ((hinv.comp (by fun_prop)).matrix_mulVec (by fun_prop))
  have hf0 : f ((x, y), c) ∈ C := by simpa [f] using hmem
  filter_upwards [(hC.preimage hf).mem_nhds hf0] with p hp
  refine mem_stableProducts_iff.2 ⟨ω + (p.2 - c) • ζ,
    isStableBelow_iff.2 ⟨fun b hb ↦ ?_, ω' + (p.2 - c) • ζ, ?_, hp⟩, ?_⟩
  · rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hort b hb, hζ b hb, smul_zero,
      add_zero]
  · rwa [add_sub_add_right_eq_sub]
  · rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hc, hζ1, smul_eq_mul, mul_one,
      add_sub_cancel]

variable [MeasurableSpace A] {μ : Measure A}

/-- The depth is positive when the close pairs have compact closure and `μ` is finite on compact
sets. -/
theorem stableDepth_ne_zero [IsFiniteMeasureOnCompacts μ] (hC : IsCompact (closure C))
    (x y : GL ι A) : stableDepth J e C μ a x y ≠ 0 := by
  rw [stableDepth_def, ENNReal.inv_ne_zero]
  -- `𝔡_a(x, y)` lies in the image of the closure of `C` under `(ω₁, ω₂) ↦ ⟨e_a, x ω₁⟩`
  let f (w : (ι → A) × (ι → A)) : A := star (e a) ⬝ᵥ J *ᵥ ((x : Matrix ι ι A) *ᵥ w.1)
  have hf : Continuous f := by fun_prop
  refine measure_ne_top_of_subset ?_ (hC.image hf).measure_ne_top
  intro c hc
  obtain ⟨ω, hω, rfl⟩ := mem_stableProducts_iff.1 hc
  obtain ⟨-, ω', -, hmem⟩ := isStableBelow_iff.1 hω
  exact ⟨_, subset_closure hmem, by simp [f, mulVec_mulVec]⟩

/-- The depth is finite when the close pairs are an open set containing `(0, 0)`, `e_a` has a dual
and `μ` is positive on nonempty open sets. -/
theorem stableDepth_ne_top [μ.IsOpenPosMeasure] (hC : IsOpen C)
    (h0 : ((0 : ι → A), (0 : ι → A)) ∈ C)
    (hdual : ∃ ζ, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1)
    (x y : GL ι A) : stableDepth J e C μ a x y ≠ ∞ := by
  rw [stableDepth_def, ENNReal.inv_ne_top]
  have h := (isOpen_setOf_mem_stableProducts (J := J) hC hdual).preimage
    (Continuous.prodMk_right (X := GL ι A × GL ι A) (Y := A) (x, y))
  exact h.measure_ne_zero μ ⟨0, zero_mem_stableProducts h0 a x y⟩

/-- **The depth is measurable** in the two points, when the close pairs are an open set and `e_a`
has a dual. The points are continuous functions of a parameter, such as a pair of elements of the
unitary group of a form. -/
theorem measurable_stableDepth [BorelSpace A] [SFinite μ]
    (hC : IsOpen C)
    (hdual : ∃ ζ, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x y : X → GL ι A} (hx : Continuous x) (hy : Continuous y) :
    Measurable fun t ↦ stableDepth J e C μ a (x t) (y t) := by
  have h := (isOpen_setOf_mem_stableProducts (J := J) hC hdual).preimage
    (((hx.comp continuous_fst).prodMk (hy.comp continuous_fst)).prodMk
      (continuous_snd (X := X) (Y := A)))
  simp only [stableDepth_def]
  exact (measurable_measure_prodMk_left h.measurableSet).inv

end TauCeti
