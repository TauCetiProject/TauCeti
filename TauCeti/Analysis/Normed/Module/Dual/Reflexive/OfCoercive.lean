/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Variational.QuadraticEnergy

/-!
# Reflexivity from a coercive bilinear form

A real Banach space admitting a continuous coercive bilinear form is reflexive.
The symmetric part of the form is onto by the quadratic energy minimization principle.

## References

Adapted from `NASC/Galerkin/VariationalAndMixed.lean` of the project
https://github.com/bjbraams/lean-NASC.
-/

public section

open Function NormedSpace

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Coercive forms force reflexivity.** A real Banach space carrying a bounded form with
`α ‖v‖ ^ 2 ≤ B v v` and `α > 0` is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_coercive [CompleteSpace V]
    (B : V →L[ℝ] StrongDual ℝ V) {α : ℝ} (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) :
    Surjective (inclusionInDoubleDual ℝ V) := by
  -- The symmetric part is onto by the Dirichlet principle. Every bidual functional `Φ`
  -- is then evaluation at the solution of `C x = Φ ∘ C`.
  let C := (1 / 2 : ℝ) • (B + B.flip)
  have hC (x y : V) : C x y = (B x y + B y x) / 2 := by
    simp only [C, smul_apply, add_apply, flip_apply, smul_eq_mul]
    ring
  have hCs (x y : V) : C x y = C y x := by simp only [hC]; ring
  have hCc (v : V) : α * ‖v‖ ^ 2 ≤ C v v := by simpa only [hC, add_self_div_two] using hB v
  have hsur : Surjective C := fun f ↦ by
    obtain ⟨u, hu, -⟩ := C.existsUnique_isMinOn_quadraticEnergy_univ_of_coercive hα
      (fun v ↦ by simpa only [RCLike.re_to_real] using hCc v) f
    exact ⟨u, (C.isMinOn_quadraticEnergy_iff f
      (fun x y ↦ by simpa only [star_trivial] using hCs x y)
      (fun v ↦ (mul_nonneg hα.le (sq_nonneg _)).trans (hCc v))).1 hu⟩
  intro Φ
  obtain ⟨x, hx⟩ := hsur (Φ.comp C)
  refine ⟨x, ContinuousLinearMap.ext fun l ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hsur l
  simpa only [dual_def, hCs y x, comp_apply] using congr($hx y)

end ContinuousLinearMap
