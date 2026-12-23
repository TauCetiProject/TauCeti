/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.NumberTheory.ModularForms.Basic

/-!
# The unitary slash action of `GL(2, ℝ)`

For `g ∈ GL(2, ℝ)` of positive determinant the **unitary slash** of weight `k` is

`(f |ᵤ g)(z) = (det g)^{k/2} j(g, z)^{-k} f(g • z)`,  `j((a b; c d), z) = c z + d`,

with the positive real power of the determinant. It is the normalization in which positive real
scalars act trivially, and the one used to pass from modular forms to functions on the adelic
group. Mathlib's slash `f ∣[k] g` has the factor `|det g|^{k-1}` instead; the two differ by the
explicit power `|det g|^{k/2-1}` of the determinant, and agree when `det g = ± 1`.

The unitary slash is defined on all of `GL(2, ℝ)` from Mathlib's slash, so that it is a right action
there. The Hilbert modular analogue is `TauCeti.HilbertModularForm.unitarySlash`.

## Main definitions

* `TauCeti.unitarySlash k g f`: the unitary slash of weight `k` of `f : ℍ → ℂ` by `g`.

## Main results

* `TauCeti.unitarySlash_apply_of_det_pos`: the formula above.
* `TauCeti.unitarySlash_mul`: the unitary slash is a right action.
* `TauCeti.slash_eq_smul_unitarySlash`: the comparison with Mathlib's slash.
* `TauCeti.unitarySlash_scalar`: positive real scalars act trivially.
* `TauCeti.unitarySlash_mul_rotation_apply_I`: right translation by the rotation of angle `θ`
  multiplies the value at `i` by `e^{ikθ}`.
* `TauCeti.unitarySlash_toSL2R_apply_I`: the value at `i` of the slash by the standard section
  `UpperHalfPlane.toSL2R` is `y^{k/2} f(z)`.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace TauCeti

/-- The **unitary slash** of weight `k`: Mathlib's slash `f ∣[k] g` multiplied by
`|det g|^{1-k/2}`. For `det g > 0` it is `z ↦ (det g)^{k/2} j(g, z)^{-k} f(g • z)`
(`TauCeti.unitarySlash_apply_of_det_pos`). -/
def unitarySlash (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ((|g.det.val| ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) • (f ∣[k] g)

/-- The definition of the unitary slash through Mathlib's slash. -/
theorem unitarySlash_def (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    unitarySlash k g f = ((|g.det.val| ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) • (f ∣[k] g) :=
  (rfl)

/-- For `det g > 0` the unitary slash is `z ↦ (det g)^{k/2} j(g, z)^{-k} f(g • z)`. -/
theorem unitarySlash_apply_of_det_pos (k : ℤ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (f : ℍ → ℂ) (z : ℍ) :
    unitarySlash k g f z =
      ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g z ^ (-k) * f (g • z) := by
  have h : g.det.val ^ ((k : ℝ) / 2) = g.det.val ^ (1 - (k : ℝ) / 2) * g.det.val ^ (k - 1) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hg]
    congr 1
    push_cast
    ring
  have hσ : σ g (f (g • z)) = f (g • z) := by simp only [σ, ite_eq_left hg]; rfl
  rw [unitarySlash_def, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply, hσ, abs_of_pos hg, h]
  push_cast
  ring

/-- **Comparison of the normalizations**: Mathlib's slash is the unitary slash multiplied by
`|det g|^{k/2-1}`. -/
theorem slash_eq_smul_unitarySlash (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    f ∣[k] g = ((|g.det.val| ^ ((k : ℝ) / 2 - 1) : ℝ) : ℂ) • unitarySlash k g f := by
  have h : 0 < |g.det.val| := abs_pos.mpr g.det.ne_zero
  rw [unitarySlash_def, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add h]
  simp

/-- On matrices of determinant `± 1` the unitary slash is Mathlib's slash. -/
theorem unitarySlash_eq_slash {k : ℤ} {g : GL (Fin 2) ℝ} (hg : |g.det.val| = 1) (f : ℍ → ℂ) :
    unitarySlash k g f = f ∣[k] g := by
  rw [unitarySlash_def, hg, Real.one_rpow, Complex.ofReal_one, one_smul]

/-- The unitary slash by the identity matrix is trivial. -/
@[simp]
theorem unitarySlash_one (k : ℤ) (f : ℍ → ℂ) : unitarySlash k 1 f = f := by
  simp [unitarySlash_def]

/-- **The unitary slash is a right action** of `GL(2, ℝ)`. -/
theorem unitarySlash_mul (k : ℤ) (g h : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    unitarySlash k (g * h) f = unitarySlash k h (unitarySlash k g f) := by
  rw [unitarySlash_def, unitarySlash_def, unitarySlash_def, ModularForm.smul_slash, σ_ofReal,
    SlashAction.slash_mul, smul_smul, map_mul, Units.val_mul, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm (|g.det.val| ^ _), Complex.ofReal_mul]

/-- The unitary slash of the zero function vanishes. -/
@[simp]
theorem unitarySlash_zero (k : ℤ) (g : GL (Fin 2) ℝ) : unitarySlash k g 0 = 0 := by
  simp [unitarySlash_def]

/-- The unitary slash is additive in the function. -/
@[simp]
theorem unitarySlash_add (k : ℤ) (g : GL (Fin 2) ℝ) (f₁ f₂ : ℍ → ℂ) :
    unitarySlash k g (f₁ + f₂) = unitarySlash k g f₁ + unitarySlash k g f₂ := by
  simp [unitarySlash_def]

/-- For `det g > 0` the unitary slash commutes with complex scalars. -/
theorem unitarySlash_smul (k : ℤ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (c : ℂ) (f : ℍ → ℂ) :
    unitarySlash k g (c • f) = c • unitarySlash k g f := by
  rw [unitarySlash_def, unitarySlash_def, ModularForm.smul_slash_of_det_pos k hg, smul_comm]

/-- **Positive real scalars act trivially** by the unitary slash: `t^k · t^{-k} = 1`. -/
theorem unitarySlash_scalar (k : ℤ) {t : ℝˣ} (ht : 0 < (t : ℝ)) (f : ℍ → ℂ) :
    unitarySlash k (GeneralLinearGroup.scalar (Fin 2) t) f = f := by
  have hdet : (GeneralLinearGroup.scalar (Fin 2) t).det.val = (t : ℝ) ^ 2 := by simp
  funext z
  have hz : GeneralLinearGroup.scalar (Fin 2) t • z = z := by
    ext
    rw [coe_smul_of_det_pos (by rw [hdet]; positivity)]
    simp [num, denom]
  have hpow : ((t : ℝ) ^ 2) ^ ((k : ℝ) / 2) = (t : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hden : denom (GeneralLinearGroup.scalar (Fin 2) t) z = (t : ℝ) := by simp [denom]
  rw [unitarySlash_apply_of_det_pos k (by rw [hdet]; positivity), hz, hdet, hpow, hden,
    Complex.ofReal_zpow, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  simp

/-- Right translation by the rotation `(cos θ, sin θ; -sin θ, cos θ)` multiplies the value at `i`
of the unitary slash by `e^{ikθ}`. -/
theorem unitarySlash_mul_rotation_apply_I (k : ℤ) (g : GL (Fin 2) ℝ) (θ : ℝ) (f : ℍ → ℂ) :
    unitarySlash k (g * mapGL ℝ (rotation θ)) f UpperHalfPlane.I =
      Complex.exp (k * θ * Complex.I) * unitarySlash k g f UpperHalfPlane.I := by
  have hI : mapGL ℝ (rotation θ) • UpperHalfPlane.I = UpperHalfPlane.I := by
    simpa [MulAction.compHom_smul_def] using TauCeti.UpperHalfPlane.rotation_smul_I θ
  rw [unitarySlash_mul, unitarySlash_apply_of_det_pos k (by simp), hI, coe_I,
    TauCeti.UpperHalfPlane.denom_rotation_I, ← Complex.exp_intCast_mul]
  simp only [det_mapGL, Units.val_one, Real.one_rpow, Complex.ofReal_one, one_mul]
  congr 2
  push_cast
  ring

/-- The value at `i` of the unitary slash by the section `z = x + iy ↦ toSL2R z` of
`g ↦ g • i` is `y^{k/2} f(z)`, with `y^{k/2}` written as an integral power of `√y`. -/
theorem unitarySlash_toSL2R_apply_I (k : ℤ) (z : ℍ) (f : ℍ → ℂ) :
    unitarySlash k (mapGL ℝ z.toSL2R) f UpperHalfPlane.I =
      ((√z.im : ℝ) : ℂ) ^ k * f z := by
  have hI : mapGL ℝ z.toSL2R • UpperHalfPlane.I = z := by
    simpa [MulAction.compHom_smul_def] using toSL2R_smul_I z
  have hden : denom (mapGL ℝ z.toSL2R) UpperHalfPlane.I = ((√z.im : ℝ) : ℂ)⁻¹ := by
    simp [denom, mapGL_coe_matrix]
  rw [unitarySlash_apply_of_det_pos k (by simp), hI, hden, _root_.zpow_neg,
    _root_.inv_zpow, inv_inv, det_mapGL, Units.val_one, Real.one_rpow, Complex.ofReal_one, one_mul]

end TauCeti
