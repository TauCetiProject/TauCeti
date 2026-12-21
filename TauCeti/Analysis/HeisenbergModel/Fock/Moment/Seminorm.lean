/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Moment

/-!
# Moment seminorms on Fock vectors

On the subspace of vectors with all moments finite, each moment is a real-valued
seminorm dominating the ambient Fock norm. In particular each has trivial kernel.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-- The subspace of Fock vectors whose moments of every order are finite. -/
def finiteMomentsSubmodule : Submodule ℂ (FockSpace ε) where
  carrier := {v | HasFiniteMoments v}
  zero_mem' := by
    change HasFiniteMoments (0 : FockSpace ε)
    have h := hasFiniteMoments_vacuum (ε := ε)
    simpa only [sub_self] using h.sub h
  add_mem' := fun hv hw ↦ HasFiniteMoments.add hv hw
  smul_mem' := fun c _ hv ↦ HasFiniteMoments.smul hv c

/-- The real-valued moment of order `N` on the finite-moment subspace. -/
def momentSeminorm (N : ℕ) : Seminorm ℂ (finiteMomentsSubmodule ε) :=
  Seminorm.of (fun v ↦ (moment N (v : FockSpace ε)).toReal)
    (by
      intro v w
      have hv : HasFiniteMoments (v : FockSpace ε) := v.property
      have hw : HasFiniteMoments (w : FockSpace ε) := w.property
      change (moment N ((v : FockSpace ε) + (w : FockSpace ε))).toReal ≤ _
      rw [← ENNReal.toReal_add (hv.moment_ne_top N) (hw.moment_ne_top N)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hv.moment_ne_top N, hw.moment_ne_top N⟩)
        (moment_add_le N _ _))
    (by
      intro c v
      change (moment N (c • (v : FockSpace ε))).toReal = _
      rw [moment_smul, ENNReal.toReal_mul, toReal_eNorm])

@[simp] theorem momentSeminorm_apply (N : ℕ) (v : finiteMomentsSubmodule ε) :
    momentSeminorm ε N v = (moment N (v : FockSpace ε)).toReal := by rfl

/-- Every moment seminorm dominates the ambient Fock norm. -/
theorem norm_le_momentSeminorm (N : ℕ) (v : finiteMomentsSubmodule ε) :
    ‖v‖ ≤ momentSeminorm ε N v := by
  have hv : HasFiniteMoments (v : FockSpace ε) := v.property
  exact norm_le_toReal_moment (hv.moment_ne_top N)

/-- Each moment separately detects the zero vector. -/
theorem momentSeminorm_eq_zero_iff (N : ℕ) (v : finiteMomentsSubmodule ε) :
    momentSeminorm ε N v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact norm_le_zero_iff.mp ((norm_le_momentSeminorm ε N v).trans_eq h)
  · rintro rfl
    exact map_zero _

/-- The moment seminorms increase with the exponent, so each finite family is bounded
by a single member of the family. -/
theorem monotone_momentSeminorm : Monotone (momentSeminorm ε) := by
  intro m n h v
  have hv : HasFiniteMoments (v : FockSpace ε) := v.property
  apply ENNReal.toReal_mono (hv.moment_ne_top n)
  rw [moment_eq_lintegral_ofReal, moment_eq_lintegral_ofReal]
  exact MeasureTheory.lintegral_mono fun y ↦ by gcongr; simp

end TauCeti.Fock
