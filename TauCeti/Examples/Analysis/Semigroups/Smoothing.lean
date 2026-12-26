/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Identity
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The hypotheses of the smoothing bound

For a strongly continuous semigroup `S` on a real Hilbert space with symmetric nonpositive
generator `A`, `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_generator_apply_le_div` states
`‖A (S t x)‖ ≤ ‖x‖ / t` for `t > 0`.

* For `S t = e ^ (-c t)` on `ℝ` and `c = 1 / t` the left side is `e⁻¹ ‖x‖ / t`, so the bound has the
  right order in `t`.
* **Nonpositivity.** The semigroup `S t = e ^ t` on `ℝ` has the symmetric generator `A = 1`, and the
  bound fails at `t = 1`.
* **Symmetry.** The rotations `S t = e ^ (2 i t)` of the plane have the generator `A = 2 i`, with
  `⟪A x, x⟫ = 0`, and the bound fails at `t = 1`.
-/

public section

open scoped InnerProductSpace NNReal

namespace TauCeti.Examples.SemigroupSmoothing

open TauCeti.Semigroups StronglyContinuousSemigroup

/-- The semigroup `S t = e ^ (-c t)` on the real line. -/
noncomputable def scaling (c : ℝ) : StronglyContinuousSemigroup ℝ :=
  (StronglyContinuousSemigroup.id ℝ).expShift c

/-- The operators of the semigroup `scaling c`. -/
theorem scaling_apply (c : ℝ) (t : ℝ≥0) (x : ℝ) : scaling c t x = Real.exp (-(c * t)) * x := by
  rw [scaling, expShift_apply_apply, StronglyContinuousSemigroup.id_apply_apply, smul_eq_mul]

/-- The generator of `scaling c` is defined on the whole line. -/
@[simp]
theorem scaling_domain (c : ℝ) : (scaling c).domain = ⊤ := by
  rw [← generator_domain, scaling, generator_expShift, id_generator_eq_zero,
    LinearPMap.subScalar_domain]
  rfl

/-- The generator of `scaling c` is multiplication by `-c`. -/
theorem generator_scaling (c : ℝ) {x : ℝ} (hx : x ∈ (scaling c).generator.domain) :
    (scaling c).generator ⟨x, hx⟩ = -c * x := by
  have h := (StronglyContinuousSemigroup.id ℝ).generator_expShift c
  rw [id_generator_eq_zero] at h
  have hx' : x ∈ (LinearPMap.subScalar (0 : ℝ →ₗ.[ℝ] ℝ) c).domain := h ▸ hx
  exact (LinearPMap.congr_fun h hx hx').trans (by simp [LinearPMap.subScalar_apply])

/-- The generator of `scaling c` is symmetric. -/
theorem isFormalAdjoint_generator_scaling (c : ℝ) :
    (scaling c).generator.IsFormalAdjoint (scaling c).generator := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
  simp only [generator_scaling, RCLike.inner_apply, conj_trivial]
  ring

/-- **The order of the bound.** For `S t = e ^ (-c t)` and `c = 1 / t` the norm of `A (S t x)` is
`e⁻¹ ‖x‖ / t`. -/
theorem norm_generator_scaling_inv (t : ℝ≥0) (x : ℝ) :
    ‖(scaling (t : ℝ)⁻¹).generator ⟨scaling (t : ℝ)⁻¹ t x, by simp⟩‖ =
      Real.exp (-1) * (‖x‖ / t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [generator_scaling]
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [generator_scaling, scaling_apply, inv_mul_cancel₀ ht']
  simp only [norm_mul, norm_neg, norm_inv, Real.norm_eq_abs, Real.abs_exp, NNReal.abs_eq]
  ring

/-- **Non-example: nonpositivity is needed.** For the semigroup `S t = e ^ t` on the real line,
whose generator is symmetric (`isFormalAdjoint_generator_scaling`), the bound
`‖A (S t x)‖ ≤ ‖x‖ / t` fails at `t = 1` for every `x ≠ 0`. -/
theorem lt_norm_generator_scaling {x : ℝ} (hx : x ≠ 0) :
    ‖x‖ / (1 : ℝ≥0) < ‖(scaling (-1)).generator ⟨scaling (-1) 1 x, by simp⟩‖ := by
  rw [generator_scaling, scaling_apply]
  have h1 : 0 < |x| := abs_pos.2 hx
  have h2 := Real.add_one_lt_exp one_ne_zero
  simp only [NNReal.coe_one, div_one, neg_neg, one_mul, mul_one, Real.norm_eq_abs, abs_mul,
    Real.abs_exp]
  nlinarith

/-- The rotations `S t = e ^ (2 i t)` of the plane. -/
noncomputable def rotation : StronglyContinuousSemigroup ℂ :=
  ofBounded (ContinuousLinearMap.mul ℝ ℂ (2 * Complex.I))

/-- The generator of `rotation` is defined on the whole plane. -/
@[simp]
theorem rotation_domain : rotation.domain = ⊤ := by
  rw [← generator_domain, rotation, ofBounded_generator]
  rfl

/-- The generator of `rotation` is multiplication by `2 i`. -/
theorem generator_rotation {z : ℂ} (hz : z ∈ rotation.generator.domain) :
    rotation.generator ⟨z, hz⟩ = 2 * Complex.I * z :=
  (LinearPMap.congr_fun (ofBounded_generator _) hz Submodule.mem_top).trans
    (by simp [mul_assoc])

/-- The operators of `rotation` are multiplications by `e ^ (2 i t)`. -/
theorem rotation_apply (t : ℝ≥0) (z : ℂ) :
    rotation t z = Complex.exp (2 * t * Complex.I) * z := by
  rw [rotation, ofBounded_apply_apply, ← map_smul, exp_mulLeft_apply, ← Complex.exp_eq_exp_ℂ]
  congr 2
  rw [Complex.real_smul]
  ring

/-- **Non-example: symmetry is needed.** The generator `A` of the rotations `S t = e ^ (2 i t)`
is nonpositive, and the bound `‖A (S t z)‖ ≤ ‖z‖ / t` fails at `t = 1` for every `z ≠ 0`. -/
theorem lt_norm_generator_rotation {z : ℂ} (hz : z ≠ 0) :
    (∀ w : rotation.generator.domain, ⟪rotation.generator w, (w : ℂ)⟫_ℝ ≤ 0) ∧
      ‖z‖ / (1 : ℝ≥0) < ‖rotation.generator ⟨rotation 1 z, by simp⟩‖ := by
  constructor
  · rintro ⟨w, hw⟩
    rw [generator_rotation, Complex.inner]
    simp [mul_comm, mul_left_comm]
  · rw [generator_rotation, rotation_apply]
    have := norm_pos_iff.2 hz
    simp [Complex.norm_exp]
    linarith

end TauCeti.Examples.SemigroupSmoothing
