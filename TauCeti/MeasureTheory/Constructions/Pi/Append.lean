/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Concatenating tuples preserves product measures

For σ-finite measures `μ i` on `T`, `i : Fin (m + k)`, concatenation of tuples
`(s, u) ↦ Fin.append s u` carries the product of `Measure.pi` over the first `m` factors and
`Measure.pi` over the last `k` factors to `Measure.pi μ` on `Fin (m + k) → T`. It lets an integral
over `Fin (m + k) → T` be computed by Fubini's theorem over the first `m` and the last `k`
coordinates.
-/

public section

namespace MeasureTheory.Measure

variable {T : Type*} [MeasurableSpace T]

/-- Concatenation of tuples carries the product of the product measures over the first `m` and
the last `k` coordinates to the product measure over all `m + k` coordinates. -/
theorem measurePreserving_finAppend {m k : ℕ} (μ : Fin (m + k) → Measure T)
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2)
      ((Measure.pi fun i ↦ μ (Fin.castAdd k i)).prod (Measure.pi fun j ↦ μ (Fin.natAdd m j)))
      (Measure.pi μ) := by
  have hmeas : Measurable fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2 := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ s (Fin.castAdd k i)) ×ˢ Set.univ.pi (fun j ↦ s (Fin.natAdd m j)) := by
    ext z
    simp [Set.mem_pi, Fin.forall_fin_add]
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

end MeasureTheory.Measure
