/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# The Haar scaling factor of an inner automorphism

Let `G` be a locally compact group. Conjugation `x ↦ g * x * g⁻¹` is a left translation followed by
the right translation by `g⁻¹`, so it scales regular left Haar measures by the value of the modular
character at `g` (`MeasureTheory.mulEquivHaarChar_conj`).
-/

public section

open Set MeasureTheory Measure

open scoped Pointwise ENNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The Haar scaling factor of an inner automorphism** is the modular character:
`μ (g • X • g⁻¹) = modularCharacter g * μ X` for a regular left Haar measure `μ`. -/
@[simp]
theorem mulEquivHaarChar_conj (g : G) :
    mulEquivHaarChar (TauCeti.ContinuousAut.conj g) = modularCharacter g := by
  obtain ⟨X, hXc, hX⟩ := exists_compact_mem_nhds (1 : G)
  have himage : TauCeti.ContinuousAut.conj g '' X = g • ((· * g) ⁻¹' X) := by
    ext y
    simp only [mem_image, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_preimage,
      TauCeti.ContinuousAut.conj_apply]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [mul_assoc] using hx,
      fun h ↦ ⟨_, h, by simp [mul_assoc]⟩⟩
  have h := measure_image_eq_mulEquivHaarChar_mul (haar : Measure G)
    (TauCeti.ContinuousAut.conj g) X
  rw [himage, measure_smul,
    measure_preimage_mul_right_eq_modularCharacter_mul_of_regular] at h
  exact_mod_cast ((ENNReal.mul_left_inj (measure_pos_of_mem_nhds _ hX).ne'
    hXc.measure_lt_top.ne).1 h).symm

end MeasureTheory
