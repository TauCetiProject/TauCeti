/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Curve

/-!
# The smooth loop around a rectangle

Let `c : ℝ → ℝ → X` be a map of the plane. This file defines the path along two edges of the
rectangle with corners `(0, 0)` and `(s, t)`, and the loop around that rectangle, read through `c`:

* `TauCeti.twoEdgePath c s t` runs from `c 0 0` along `u ↦ c u 0` to `c s 0`, and then along
  `u ↦ c s u` to `c s t`;
* `TauCeti.rectangleLoop c s t` runs out along these two edges, and back to `c 0 0` along the two
  other ones, first along `u ↦ c u t` to `c 0 t` and then along `u ↦ c 0 u`.

Both are parametrized by `[0, 1]` and rest at the corners: every edge is run with
`Real.smoothTransition`, and the edges are joined by `TauCeti.curveConcat`. So they are as smooth
as `c` (`ContMDiff.twoEdgePath`, `ContMDiff.rectangleLoop`), although the boundary of the rectangle
has corners. The numbers `s` and `t` may have any sign.

These are the loops around which the holonomy of a connection is compared with its curvature.

## Main definitions

* `TauCeti.twoEdgePath`: the path along two edges of a rectangle.
* `TauCeti.rectangleLoop`: the loop around a rectangle.

## Main results

* `ContMDiff.twoEdgePath`, `ContMDiff.rectangleLoop`: these curves are `C^n` when `c` is.
* `TauCeti.twoEdgePath_of_nonpos`, `TauCeti.twoEdgePath_of_one_le`,
  `TauCeti.rectangleLoop_of_nonpos`, `TauCeti.rectangleLoop_of_one_le`: they are constant before
  time `0` and after time `1`, so that they can be concatenated.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

section Defs

variable {X : Type*} (c : ℝ → ℝ → X) (s t : ℝ)

/-- The path from `c 0 0` along `u ↦ c u 0` to `c s 0` and then along `u ↦ c s u` to `c s t`. Each
of the two edges is run with a smooth transition, so that the path rests at the three corners. -/
def twoEdgePath : ℝ → X :=
  curveConcat (fun τ ↦ c (Real.smoothTransition τ * s) 0)
    fun τ ↦ c s (Real.smoothTransition τ * t)

/-- The loop at `c 0 0` around the rectangle with corners `(0, 0)` and `(s, t)`, read through `c`:
it runs through the corners `c 0 0`, `c s 0`, `c s t`, `c 0 t`, `c 0 0`, in this order, and rests
at each of them. -/
def rectangleLoop : ℝ → X :=
  curveConcat (twoEdgePath c s t) fun τ ↦ twoEdgePath (fun b a ↦ c a b) t s (1 - τ)

theorem twoEdgePath_def : twoEdgePath c s t =
    curveConcat (fun τ ↦ c (Real.smoothTransition τ * s) 0)
      fun τ ↦ c s (Real.smoothTransition τ * t) :=
  (rfl)

theorem rectangleLoop_def : rectangleLoop c s t =
    curveConcat (twoEdgePath c s t) fun τ ↦ twoEdgePath (fun b a ↦ c a b) t s (1 - τ) :=
  (rfl)

/-- The path along two edges rests at its starting point up to time `0`. -/
theorem twoEdgePath_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : twoEdgePath c s t τ = c 0 0 := by
  rw [twoEdgePath_def]
  exact curveConcat_eq_of_nonpos (y := c 0 0)
    (fun u hu ↦ by simp only [Real.smoothTransition.zero_of_nonpos hu, zero_mul]) hτ

/-- The path along two edges rests at its end point from time `1` on. -/
theorem twoEdgePath_of_one_le {τ : ℝ} (hτ : 1 ≤ τ) : twoEdgePath c s t τ = c s t := by
  rw [twoEdgePath_def]
  exact curveConcat_eq_of_one_le (y := c s t)
    (fun u hu ↦ by simp only [Real.smoothTransition.one_of_one_le hu, one_mul]) hτ

@[simp]
theorem twoEdgePath_zero : twoEdgePath c s t 0 = c 0 0 :=
  twoEdgePath_of_nonpos c s t le_rfl

@[simp]
theorem twoEdgePath_one : twoEdgePath c s t 1 = c s t :=
  twoEdgePath_of_one_le c s t le_rfl

/-- The loop around a rectangle rests at its base point up to time `0`. -/
theorem rectangleLoop_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : rectangleLoop c s t τ = c 0 0 := by
  rw [rectangleLoop_def]
  exact curveConcat_eq_of_nonpos (fun _ hu ↦ twoEdgePath_of_nonpos c s t hu) hτ

/-- The loop around a rectangle rests at its base point from time `1` on. -/
theorem rectangleLoop_of_one_le {τ : ℝ} (hτ : 1 ≤ τ) : rectangleLoop c s t τ = c 0 0 := by
  rw [rectangleLoop_def]
  exact curveConcat_eq_of_one_le
    (fun _ hu ↦ twoEdgePath_of_nonpos (fun b a ↦ c a b) t s (sub_nonpos.2 hu)) hτ

@[simp]
theorem rectangleLoop_zero : rectangleLoop c s t 0 = c 0 0 :=
  rectangleLoop_of_nonpos c s t le_rfl

@[simp]
theorem rectangleLoop_one : rectangleLoop c s t 1 = c 0 0 :=
  rectangleLoop_of_one_le c s t le_rfl

end Defs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞}
  {c : ℝ → ℝ → M}

/-- The path along two edges of a rectangle, read through a `C^n` map of the plane, is `C^n`. -/
theorem _root_.ContMDiff.twoEdgePath
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n fun z : ℝ × ℝ ↦ c z.1 z.2) (s t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) I n (TauCeti.twoEdgePath c s t) := by
  have hρ : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  have h₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) n
      fun τ : ℝ ↦ (Real.smoothTransition τ * s, (0 : ℝ)) :=
    ((hρ.mul contDiff_const).prodMk contDiff_const).contMDiff
  have h₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) n fun τ : ℝ ↦ (s, Real.smoothTransition τ * t) :=
    (contDiff_const.prodMk (hρ.mul contDiff_const)).contMDiff
  rw [twoEdgePath_def]
  exact ContMDiff.curveConcat (y := c s 0) (hc.comp h₁) (hc.comp h₂)
    (fun u hu ↦ by simp only [Real.smoothTransition.one_of_one_le hu, one_mul])
    (fun u hu ↦ by simp only [Real.smoothTransition.zero_of_nonpos hu, zero_mul])

/-- The loop around a rectangle, read through a `C^n` map of the plane, is `C^n`. -/
theorem _root_.ContMDiff.rectangleLoop
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n fun z : ℝ × ℝ ↦ c z.1 z.2) (s t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) I n (TauCeti.rectangleLoop c s t) := by
  have hswap : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n fun z : ℝ × ℝ ↦ (z.2, z.1) :=
    (contDiff_snd.prodMk contDiff_fst).contMDiff
  have hc' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n fun z : ℝ × ℝ ↦ (fun b a ↦ c a b) z.1 z.2 :=
    hc.comp hswap
  rw [rectangleLoop_def]
  exact (hc.twoEdgePath s t).curveConcat_reverse
    (ContMDiff.twoEdgePath (c := fun b a ↦ c a b) hc' t s)
    (fun _ hτ ↦ twoEdgePath_of_one_le c s t hτ)
    fun _ hτ ↦ twoEdgePath_of_one_le (fun b a ↦ c a b) t s hτ

end TauCeti
