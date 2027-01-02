/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth cut-offs supported away from the origin

An *exterior cut-off* on a real normed space is a smooth function that vanishes near the origin and
is `1` outside a compact set. The product of a function that is smooth away from the origin with an
exterior cut-off is smooth on the whole space, and equal to the function outside a compact set.

## Main declarations

* `TauCeti.IsExteriorCutoff`: the predicate.
* `TauCeti.exists_isExteriorCutoff`: existence in finite dimension.
* `TauCeti.IsExteriorCutoff.contDiff_smul`: products with maps that are smooth away from the origin.
* `TauCeti.IsExteriorCutoff.exists_forall_eq_one`: the cut-off is `1` outside a ball.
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

/-- Exterior cut-offs exist on every finite-dimensional space. -/
theorem exists_isExteriorCutoff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ η : E → ℝ, IsExteriorCutoff η := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x ↦ 1 - f x, (contDiff_const (c := (1 : ℝ))).sub f.contDiff, ?_, ?_⟩
  · filter_upwards [f.eventuallyEq_one] with x hx
    simp only [hx, Pi.one_apply, sub_self]
  · simpa only [sub_sub_cancel] using f.hasCompactSupport

namespace IsExteriorCutoff

/-- The product of an exterior cut-off with a map that is `C^k` away from the origin is `C^k`. -/
theorem contDiff_smul {k : ℕ∞} (hη : IsExteriorCutoff η) (hf : ContDiffOn ℝ k f {0}ᶜ) :
    ContDiff ℝ k (fun x ↦ η x • f x) :=
  hf.contDiff_smul_of_tsupport_subset isOpen_compl_singleton
    (hη.contDiff.of_le (mod_cast le_top)).contDiffOn <|
      subset_compl_singleton_iff.2 <| notMem_tsupport_iff_eventuallyEq.2 hη.eventually_eq_zero

/-- An exterior cut-off is equal to `1` outside a ball about the origin. -/
theorem exists_forall_eq_one (hη : IsExteriorCutoff η) :
    ∃ r > 0, ∀ x, r ≤ ‖x‖ → η x = 1 := by
  obtain ⟨r, hr, h⟩ := hη.hasCompactSupport_one_sub.exists_pos_le_norm
  exact ⟨r, hr, fun x hx ↦ (sub_eq_zero.1 (h x hx)).symm⟩

/-- The difference of two exterior cut-offs has compact support. -/
theorem hasCompactSupport_sub (hη : IsExteriorCutoff η) (hη' : IsExteriorCutoff η') :
    HasCompactSupport fun x ↦ η' x - η x := by
  simpa only [Pi.sub_def, sub_sub_sub_cancel_left] using
    hη.hasCompactSupport_one_sub.sub hη'.hasCompactSupport_one_sub

end IsExteriorCutoff

end TauCeti
