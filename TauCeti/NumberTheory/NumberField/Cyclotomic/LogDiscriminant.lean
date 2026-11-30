/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Logarithmic discriminant bounds in cyclotomic fields

For `N > 0`, monotonicity of the root discriminant bounds it by `N` on every subfield of
an `N`-th cyclotomic field. The logarithmic absolute discriminant bound uses the subfield's
degree rather than the degree of the full cyclotomic field.
-/

public section

open NumberField

namespace IsCyclotomicExtension.Rat

/-- A number field in a cyclotomic extension of level `N` has log absolute discriminant at most
its degree times `log N`. The level need not be the conductor of the subfield. At level zero
the extension is trivial and both sides vanish. -/
theorem log_abs_discr_le (K L : Type*) [Field K] [NumberField K] [Field L] [CharZero L]
    [Algebra K L] (N : ℕ) [IsCyclotomicExtension {N} ℚ L] :
    Real.log |(NumberField.discr K : ℝ)| ≤ (Module.finrank ℚ K : ℝ) * Real.log N := by
  let : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {N} ℚ L
  let : NumberField L := NumberField.of_module_finite ℚ L
  rcases eq_or_ne N 0 with rfl | hN
  · have hsurj : Function.Surjective (algebraMap ℚ L) :=
      IsCyclotomicExtension.isCyclotomicExtension_zero_iff.mp inferInstance
    let e := RingEquiv.ofBijective (algebraMap ℚ K)
      ⟨(algebraMap ℚ K).injective, fun x ↦ by
        obtain ⟨q, hq⟩ := hsurj (algebraMap K L x)
        rw [IsScalarTower.algebraMap_apply ℚ K L] at hq
        exact ⟨q, (algebraMap K L).injective hq⟩⟩
    rw [← discr_eq_discr_of_ringEquiv ℚ e]
    simp
  let : NeZero N := ⟨hN⟩
  have hpos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hlog := Real.log_le_log (x := rootDiscr K) (y := (N : ℝ))
    (by rw [rootDiscr_def, Int.cast_abs]; exact Real.rpow_pos_of_pos hpos _)
    ((TauCeti.NumberField.rootDiscr_le_of_extension K L).trans (rootDiscr_le N L))
  rw [rootDiscr_def, Int.cast_abs, Real.log_rpow hpos, ← div_eq_inv_mul] at hlog
  simpa only [mul_comm] using (div_le_iff₀ hdeg).mp hlog

end IsCyclotomicExtension.Rat
