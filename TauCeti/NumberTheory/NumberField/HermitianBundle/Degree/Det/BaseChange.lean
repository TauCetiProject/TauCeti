/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange.ExteriorPower
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic

/-!
# The degree of a hermitian vector bundle under base change

Let `L/K` be a finite extension of number fields and `Ē` a hermitian vector bundle over
`Spec 𝓞 K`. The Arakelov degree of `Ē` is the degree of its determinant line
(`TauCeti.HermitianBundle.degree`). The determinant commutes isometrically with base change
(`TauCeti.HermitianBundle.isometryEquivDetBaseChange`), and the degree of a line is multiplied by
`[L : K]` under base change (`TauCeti.HermitianMetric.lineDegree_baseChange`), so
`deg^(Ē_{𝓞 L}) = [L : K] deg^(Ē)` (`TauCeti.HermitianBundle.degree_baseChange`). Since
`[L : ℚ] = [K : ℚ] [L : K]` and the rank is unchanged, the normalized degree
`deg^(Ē) / [K : ℚ]` is invariant under base change, and the slope is multiplied by `[L : K]`.

## Main results

* `TauCeti.HermitianBundle.degree_baseChange`: `deg^(Ē_{𝓞 L}) = [L : K] deg^(Ē)`.
* `TauCeti.HermitianBundle.normalizedDegree_baseChange`: the normalized degree is invariant under
  base change.
* `TauCeti.HermitianBundle.slope_baseChange`: `μ^(Ē_{𝓞 L}) = [L : K] μ^(Ē)` in positive rank.

## References

* P. Deligne, *Preuves des conjectures de Tate et de Shafarevitch*, Séminaire Bourbaki 616,
  §1.2 (Remarque), p. 27.
* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. 73,
  §3, p. 354.
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u u' v

variable {K : Type u} {L : Type u'} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (Ē : HermitianBundle.{u, v} K)

/-- **The degree under base change**: `deg^(Ē_{𝓞 L}) = [L : K] deg^(Ē)`. -/
@[simp]
theorem degree_baseChange : (Ē.baseChange (L := L)).degree = Module.finrank K L * Ē.degree := by
  rw [(Ē.baseChange (L := L)).degree_eq_lineDegree_of_isometryEquiv
    Ē.isometryEquivDetBaseChange.symm, degree_def]
  -- The bundle `Ē.det.baseChange` stores the carrier `𝓞 L ⊗[𝓞 K] det Ē`, its module instances
  -- and the metric `Ē.det.metric.baseChange`; these are by definition the data used by
  -- `lineDegree_baseChange`. Rewriting the metric alone leaves the carrier instances unmatched.
  exact Ē.det.metric.lineDegree_baseChange

/-- **The normalized degree is invariant under base change**:
`deg^(Ē_{𝓞 L}) / [L : ℚ] = deg^(Ē) / [K : ℚ]`. -/
@[simp]
theorem normalizedDegree_baseChange :
    (Ē.baseChange (L := L)).normalizedDegree = Ē.normalizedDegree := by
  have hK : (Module.finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [normalizedDegree_def, normalizedDegree_def, degree_baseChange,
    ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (Module.finrank ℚ K : ℝ),
    mul_div_mul_left _ _ hK]

/-- **The slope under base change**: in positive rank, `μ^(Ē_{𝓞 L}) = [L : K] μ^(Ē)`. -/
@[simp]
theorem slope_baseChange (hĒ : Ē.rank ≠ 0) :
    (Ē.baseChange (L := L)).slope (Ē.rank_baseChange.trans_ne hĒ) =
      Module.finrank K L * Ē.slope hĒ := by
  rw [slope_def, slope_def, degree_baseChange, rank_baseChange, mul_div_assoc]

end TauCeti.HermitianBundle
