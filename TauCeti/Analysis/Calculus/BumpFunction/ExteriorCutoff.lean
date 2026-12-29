/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth cut-offs supported away from the origin

An *exterior cut-off* on a real normed space is a smooth function that vanishes near the origin and
is `1` outside a compact set. Multiplication by it extends a function that is smooth away from the
origin to a smooth function on the whole space, without changing it near infinity.

## Main declarations

* `TauCeti.IsExteriorCutoff`: the predicate.
* `TauCeti.exists_isExteriorCutoff`: existence in finite dimension.
* `TauCeti.IsExteriorCutoff.contDiff_smul`: products with maps that are smooth away from the origin.
* `TauCeti.IsExteriorCutoff.hasCompactSupport_sub`: two of them differ by a function with compact
  support.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {η η' : E → ℝ} {f : E → F}

/-- A smooth function that vanishes near the origin and is equal to `1` outside a compact set. -/
structure IsExteriorCutoff (η : E → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ η
  /-- The function vanishes near the origin. -/
  eventually_eq_zero : ∀ᶠ x in 𝓝 0, η x = 0
  /-- The function is `1` outside a compact set. -/
  hasCompactSupport_one_sub : HasCompactSupport fun x ↦ 1 - η x

/-- Exterior cut-offs exist. -/
theorem exists_isExteriorCutoff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E] : ∃ η : E → ℝ, IsExteriorCutoff η := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x ↦ 1 - f x, (contDiff_const (c := (1 : ℝ))).sub f.contDiff, ?_, ?_⟩
  · filter_upwards [f.eventuallyEq_one] with x hx
    simp only [hx, Pi.one_apply, sub_self]
  · simpa only [sub_sub_cancel] using f.hasCompactSupport

namespace IsExteriorCutoff

/-- The product of an exterior cut-off with a map that is `C^k` away from the origin is `C^k`. -/
theorem contDiff_smul {k : ℕ∞} (hη : IsExteriorCutoff η) (hf : ContDiffOn ℝ k f {0}ᶜ) :
    ContDiff ℝ k (fun x ↦ η x • f x) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hη.eventually_eq_zero] with y hy
    rw [hy, zero_smul]
  · exact (hη.contDiff.of_le (mod_cast le_top)).contDiffAt.smul
      (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hx))

/-- The difference of two exterior cut-offs has compact support. -/
theorem hasCompactSupport_sub (hη : IsExteriorCutoff η) (hη' : IsExteriorCutoff η') :
    HasCompactSupport fun x ↦ η' x - η x := by
  have h := hη.hasCompactSupport_one_sub.comp₂_left (m := fun a b : ℝ ↦ a - b)
    hη'.hasCompactSupport_one_sub (sub_zero 0)
  simpa only [sub_sub_sub_cancel_left] using h

end IsExteriorCutoff

end TauCeti
