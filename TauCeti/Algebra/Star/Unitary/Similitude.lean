/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Basic.Real.Star
public import Mathlib.Analysis.Real.Sqrt

/-!
# Positive similitudes of a real algebra with involution

Let `E` be a real algebra with an `ℝ`-linear involution `star`. Its *positive similitudes* are the
units `f` with `star f * f = c` for a real `c > 0`, the multiplier of `f`. They form a subgroup
`TauCeti.positiveSimilitudes E` of the units of `E`, containing the unitary elements (multiplier
`1`) and the nonzero real scalars `c` (multiplier `c ^ 2`). A positive similitude with multiplier
`c` is `√c` times the unitary element `(√c)⁻¹ • f`.

## Main definitions

* `TauCeti.positiveSimilitudes E`: the subgroup of positive similitudes of `E`.

## Main results

* `IsUnit.mul_star_eq_algebraMap_of_star_mul_eq`: if `star f * f` is a scalar `c` for a unit `f`,
  then so is `f * star f`.
* `IsUnit.inv_sqrt_smul_mem_unitary`: a positive similitude with multiplier `c` is `√c` times a
  unitary element.
* `TauCeti.toUnits_mem_positiveSimilitudes`, `TauCeti.range_map_algebraMap_le_positiveSimilitudes`:
  the unitary elements and the nonzero real scalars are positive similitudes.
-/

public section

/-- If `star f * f` is a scalar `c` for a unit `f`, then `f * star f` is the same scalar: it is the
conjugate `f * (star f * f) * f⁻¹` of a central element. -/
theorem IsUnit.mul_star_eq_algebraMap_of_star_mul_eq {R E : Type*} [CommSemiring R] [Semiring E]
    [Algebra R E] [Star E] {f : E} (hf : IsUnit f) {c : R} (h : star f * f = algebraMap R E c) :
    f * star f = algebraMap R E c := by
  obtain ⟨u, rfl⟩ := hf
  calc (u : E) * star (u : E) = u * (star (u : E) * u) * ↑u⁻¹ := by simp [mul_assoc]
    _ = algebraMap R E c := by rw [h, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

namespace TauCeti

variable {E : Type*} [Ring E] [Algebra ℝ E] [StarRing E]

/-- A positive similitude is a positive real multiple of a unitary element: if `f` is a unit with
`star f * f = c` for a real `c > 0`, then `(√c)⁻¹ • f` is unitary. -/
theorem _root_.IsUnit.inv_sqrt_smul_mem_unitary [StarModule ℝ E] {f : E} (hf : IsUnit f) {c : ℝ}
    (hc : 0 < c) (h : star f * f = algebraMap ℝ E c) : (√c)⁻¹ • f ∈ unitary E := by
  have hsc : (√c)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hc).ne'
  have hu : IsUnit ((√c)⁻¹ • f) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr hsc).map (algebraMap ℝ E)).mul hf
  refine hu.mem_unitary_iff_star_mul_self.mpr ?_
  have hcc : (√c)⁻¹ * (√c)⁻¹ * c = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  rw [star_smul, star_trivial, smul_mul_smul_comm, h, Algebra.smul_def, ← map_mul, hcc, map_one]

variable (E) in
/-- The **positive similitudes** of a real algebra with involution: the units `f` with
`star f * f = c` for a real `c > 0`, the multiplier of `f`. They form a subgroup of the units
containing the unitary elements and the nonzero real scalars. -/
def positiveSimilitudes : Subgroup Eˣ where
  carrier := {f | ∃ c : ℝ, 0 < c ∧ star (f : E) * f = algebraMap ℝ E c}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨d, hd, hg⟩
    refine ⟨c * d, mul_pos hc hd, ?_⟩
    rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc (star (f : E)), hf, Algebra.left_comm,
      hg, ← map_mul]
  inv_mem' := by
    rintro f ⟨c, hc, hf⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    have hf' := f.isUnit.mul_star_eq_algebraMap_of_star_mul_eq hf
    -- `star f⁻¹ * f⁻¹` is a left inverse of `f * star f = c`, hence equals `c⁻¹`.
    calc star ((f⁻¹ : Eˣ) : E) * ↑f⁻¹
        = star ((f⁻¹ : Eˣ) : E) * ↑f⁻¹ * ((f : E) * star (f : E)) * algebraMap ℝ E c⁻¹ := by
          rw [hf', mul_assoc _ (algebraMap ℝ E c), ← map_mul, mul_inv_cancel₀ hc.ne', map_one,
            mul_one]
      _ = algebraMap ℝ E c⁻¹ := by
          rw [mul_assoc (star _), Units.inv_mul_cancel_left, ← star_mul, Units.mul_inv, star_one,
            one_mul]

/-- A unit is a positive similitude exactly when `star f * f` is a positive real scalar. -/
@[simp]
theorem mem_positiveSimilitudes_iff {f : Eˣ} :
    f ∈ positiveSimilitudes E ↔ ∃ c : ℝ, 0 < c ∧ star (f : E) * f = algebraMap ℝ E c :=
  Iff.rfl

/-- A unitary element is a positive similitude, with multiplier `1`. -/
theorem toUnits_mem_positiveSimilitudes (u : unitary E) :
    Unitary.toUnits u ∈ positiveSimilitudes E :=
  ⟨1, one_pos, by simp⟩

/-- A nonzero real scalar `c` is a positive similitude, with multiplier `c ^ 2`. -/
theorem map_algebraMap_mem_positiveSimilitudes [StarModule ℝ E] (c : ℝˣ) :
    Units.map (algebraMap ℝ E).toMonoidHom c ∈ positiveSimilitudes E :=
  ⟨c * c, mul_self_pos.mpr c.ne_zero, by simp [Algebra.algebraMap_eq_smul_one, star_smul,
    smul_smul]⟩

/-- The nonzero real scalars form a subgroup of the positive similitudes. -/
theorem range_map_algebraMap_le_positiveSimilitudes [StarModule ℝ E] :
    (Units.map (algebraMap ℝ E).toMonoidHom).range ≤ positiveSimilitudes E := by
  rintro _ ⟨c, rfl⟩
  exact map_algebraMap_mem_positiveSimilitudes c

end TauCeti
