/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-!
# The positive norms of the archimedean Weil groups

For the complex Weil group the normalized absolute value is `z ↦ |z|²`. For the real Weil
group it is the absolute value of the reciprocity norm, so it restricts to the complex norm and
sends `j` to `1`. Both are continuous homomorphisms into the group of positive real units.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

namespace WeilGroupComplex

/-- The normalized absolute value `z ↦ |z|²` on `W_ℂ`, as a continuous group homomorphism. -/
def absNorm : WeilGroupComplex →ₜ* Units.posSubgroup ℝ where
  toMonoidHom := (Units.map (Complex.normSq : ℂ →* ℝ)).codRestrict _ fun z ↦
    (Units.mem_posSubgroup _).2 (Complex.normSq_pos.2 z.ne_zero)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.isEmbedding_val₀.continuous_iff]
    exact Complex.continuous_normSq.comp Units.continuous_val

/-- The complex Weil norm is the square of the Euclidean norm. -/
@[simp]
theorem coe_absNorm (z : WeilGroupComplex) :
    ((absNorm z : ℝˣ) : ℝ) = ‖(z : ℂ)‖ ^ 2 :=
  Complex.normSq_eq_norm_sq _

/-- The kernel of the complex Weil norm is the unit circle. -/
theorem mem_ker_absNorm (z : WeilGroupComplex) :
    z ∈ absNorm.ker ↔ ‖(z : ℂ)‖ = 1 := by
  change absNorm z = 1 ↔ _
  constructor
  · intro h
    have hsq := congrArg (fun u : Units.posSubgroup ℝ ↦ ((u : ℝˣ) : ℝ)) h
    simp only [coe_absNorm, OneMemClass.coe_one, Units.val_one] at hsq
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).1 hsq
  · intro h
    apply Subtype.ext
    apply Units.ext
    simp [h]

/-- Every positive real number occurs as a complex Weil norm. -/
theorem absNorm_surjective : Function.Surjective absNorm := by
  intro r
  have hr := (Units.mem_posSubgroup (r : ℝˣ)).1 r.property
  have hmem : ((r : ℝˣ) : ℝ) ∈ Set.range Complex.normSq := by
    rw [Complex.range_normSq]
    exact hr.le
  obtain ⟨z, hz⟩ := hmem
  have hz₀ : z ≠ 0 := Complex.normSq_pos.1 (hz.symm ▸ hr)
  refine ⟨Units.mk0 z hz₀, Subtype.ext (Units.ext hz)⟩

end WeilGroupComplex

namespace WeilGroupReal

/-- The positive Weil norm on `W_ℝ`, obtained by taking the absolute value of `normHom`. -/
def absNorm : WeilGroupReal →ₜ* Units.posSubgroup ℝ where
  toMonoidHom := ((Units.map (absHom : ℝ →*₀ ℝ).toMonoidHom).comp norm).codRestrict _ fun w ↦
    (Units.mem_posSubgroup _).2 (abs_pos.2 (norm w).ne_zero)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.isEmbedding_val₀.continuous_iff]
    exact (Units.continuous_val.comp continuous_norm).abs

/-- The real Weil norm is the absolute value of the reciprocity norm. -/
@[simp]
theorem coe_absNorm (w : WeilGroupReal) :
    ((absNorm w : ℝˣ) : ℝ) = |(norm w : ℝ)| :=
  (rfl)

/-- The positive real Weil norm restricts to the complex Weil norm on `W_ℂ`. -/
@[simp]
theorem absNorm_includeComplex (z : WeilGroupComplex) :
    absNorm (includeComplex z) = WeilGroupComplex.absNorm z := by
  apply Subtype.ext
  apply Units.ext
  change |(norm (includeComplex z) : ℝ)| = Complex.normSq (z : ℂ)
  rw [coe_norm_includeComplex, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- The element `j` has positive Weil norm `1`. -/
@[simp]
theorem absNorm_j : absNorm j = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp

/-- The positive real Weil norm is surjective. -/
theorem absNorm_surjective : Function.Surjective absNorm := by
  intro r
  obtain ⟨z, hz⟩ := WeilGroupComplex.absNorm_surjective r
  exact ⟨includeComplex z, (absNorm_includeComplex z).trans hz⟩

/-- On the nonidentity component, the norm of `jz` is again `|z|²`. -/
@[simp]
theorem absNorm_j_mul_includeComplex (z : WeilGroupComplex) :
    absNorm (j * includeComplex z) = WeilGroupComplex.absNorm z := by
  rw [map_mul, absNorm_j, one_mul, absNorm_includeComplex]

end WeilGroupReal

end TauCeti.ClassFieldTheory
