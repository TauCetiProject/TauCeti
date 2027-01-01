/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.NumberTheory.ModularForms.Basic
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
* `TauCeti.unitarySlash_mapGL`: on matrices of determinant one the two slashes agree.
* `TauCeti.unitarySlash_scalar`: positive real scalars act trivially.
* `TauCeti.unitarySlash_upperRightHom`: the matrices `(1, t; 0, 1)` act by translation.
* `TauCeti.unitarySlash_mul_rotation_apply_I`: right translation by the rotation of angle `θ`
  multiplies the value at `i` by `e^{ikθ}`.
* `TauCeti.unitarySlash_toSL2R_apply_I`: the value at `i` of the slash by the standard section
  `UpperHalfPlane.toSL2R` is `y^{k/2} f(z)`.
* `TauCeti.im_rpow_mul_norm_unitarySlash`: `y^{k/2} |f|` is equivariant under the unitary slash.
* `TauCeti.norm_unitarySlash_apply_I`: the absolute value at `i` of the slash by `g` is
  `y^{k/2} |f(z)|`, for `z = g • i`.
* `TauCeti.continuous_unitarySlash`, `TauCeti.measurable_unitarySlash`,
  `TauCeti.mdifferentiable_unitarySlash`: the unitary slash preserves continuity, Borel
  measurability and holomorphy.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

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

/-- The exponents of the determinant in the unitary normalization and in Mathlib's slash add up to
`k/2`. -/
private theorem rpow_one_sub_mul_zpow_sub_one (k : ℤ) {x : ℝ} (hx : 0 < x) :
    x ^ (1 - (k : ℝ) / 2) * x ^ (k - 1) = x ^ ((k : ℝ) / 2) := by
  rw [← Real.rpow_intCast, ← Real.rpow_add hx]
  congr 1
  push_cast
  ring

/-- For `det g > 0` the unitary slash is `z ↦ (det g)^{k/2} j(g, z)^{-k} f(g • z)`. -/
theorem unitarySlash_apply_of_det_pos (k : ℤ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (f : ℍ → ℂ) (z : ℍ) :
    unitarySlash k g f z =
      ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g z ^ (-k) * f (g • z) := by
  rw [unitarySlash_def, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply_of_det_pos k hg,
    abs_of_pos hg, ← rpow_one_sub_mul_zpow_sub_one k hg]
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

/-- By the image of a matrix of determinant one the unitary slash is Mathlib's slash. -/
theorem unitarySlash_mapGL {R : Type*} [CommRing R] [Algebra R ℝ] (k : ℤ) (g : SL(2, R))
    (f : ℍ → ℂ) : unitarySlash k (mapGL ℝ g) f = f ∣[k] (mapGL ℝ g : GL (Fin 2) ℝ) :=
  unitarySlash_eq_slash (by simp) f

/-- The unitary slash by the identity matrix is trivial. -/
@[simp]
theorem unitarySlash_one (k : ℤ) (f : ℍ → ℂ) : unitarySlash k 1 f = f := by
  simp [unitarySlash_def]

/-- **The unitary slash is a right action** of `GL(2, ℝ)`. -/
theorem unitarySlash_mul (k : ℤ) (g h : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    unitarySlash k (g * h) f = unitarySlash k h (unitarySlash k g f) := by
  simp only [unitarySlash_def, ModularForm.smul_slash, σ_ofReal, SlashAction.slash_mul, smul_smul]
  congr 1
  simp [abs_mul, Real.mul_rpow, mul_comm]

/-- The unitary slash of the zero function vanishes. -/
@[simp]
theorem unitarySlash_zero (k : ℤ) (g : GL (Fin 2) ℝ) : unitarySlash k g 0 = 0 := by
  simp [unitarySlash_def]

/-- The unitary slash is additive in the function. -/
@[simp]
theorem unitarySlash_add (k : ℤ) (g : GL (Fin 2) ℝ) (f₁ f₂ : ℍ → ℂ) :
    unitarySlash k g (f₁ + f₂) = unitarySlash k g f₁ + unitarySlash k g f₂ := by
  simp [unitarySlash_def]

/-- The unitary slash commutes with finite sums. -/
@[simp]
theorem unitarySlash_sum {ι : Type*} (k : ℤ) (g : GL (Fin 2) ℝ) (s : Finset ι) (f : ι → ℍ → ℂ) :
    unitarySlash k g (∑ i ∈ s, f i) = ∑ i ∈ s, unitarySlash k g (f i) :=
  map_sum (AddMonoidHom.mk' (unitarySlash k g) (unitarySlash_add k g)) f s

/-- For `det g > 0` the unitary slash commutes with complex scalars. -/
theorem unitarySlash_smul (k : ℤ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (c : ℂ) (f : ℍ → ℂ) :
    unitarySlash k g (c • f) = c • unitarySlash k g f := by
  rw [unitarySlash_def, unitarySlash_def, ModularForm.smul_slash_of_det_pos k hg, smul_comm]

/-- **Positive real scalars act trivially** by the unitary slash: `t^k · t^{-k} = 1`. -/
theorem unitarySlash_scalar (k : ℤ) {t : ℝˣ} (ht : 0 < (t : ℝ)) (f : ℍ → ℂ) :
    unitarySlash k (GeneralLinearGroup.scalar (Fin 2) t) f = f := by
  have hdet : |(GeneralLinearGroup.scalar (Fin 2) t).det.val| = (t : ℝ) ^ 2 := by simp
  have hpow : ((t : ℝ) ^ 2) ^ (1 - (k : ℝ) / 2) * (t : ℝ) ^ (k - 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_intCast, ← Real.rpow_add ht]
    convert Real.rpow_zero (t : ℝ) using 2
    push_cast
    ring
  have hpow' := congrArg ((↑) : ℝ → ℂ) hpow
  push_cast at hpow'
  rw [unitarySlash_def, ModularForm.slash_scalar, smul_smul, hdet]
  simp [hpow']

/-- The unitary slash by `(1, t; 0, 1)` is translation by `t`. -/
theorem unitarySlash_upperRightHom (k : ℤ) (t : ℝ) (f : ℍ → ℂ) :
    unitarySlash k (GeneralLinearGroup.upperRightHom t) f = fun z ↦ f (t +ᵥ z) := by
  funext z
  rw [unitarySlash_apply_of_det_pos k (by simp), UpperHalfPlane.upperRightHom_smul]
  simp [denom]

/-- Right translation by the rotation `(cos θ, sin θ; -sin θ, cos θ)` multiplies the value at `i`
of the unitary slash by `e^{ikθ}`. -/
theorem unitarySlash_mul_rotation_apply_I (k : ℤ) (g : GL (Fin 2) ℝ) (θ : ℝ) (f : ℍ → ℂ) :
    unitarySlash k (g * mapGL ℝ (rotation θ)) f UpperHalfPlane.I =
      Complex.exp (k * θ * Complex.I) * unitarySlash k g f UpperHalfPlane.I := by
  have hI : mapGL ℝ (rotation θ) • UpperHalfPlane.I = UpperHalfPlane.I :=
    (mapGL_smul _ _).trans (TauCeti.UpperHalfPlane.rotation_smul_I θ)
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
  have hI : mapGL ℝ z.toSL2R • UpperHalfPlane.I = z :=
    (mapGL_smul _ _).trans (toSL2R_smul_I z)
  have hden : denom (mapGL ℝ z.toSL2R) UpperHalfPlane.I = ((√z.im : ℝ) : ℂ)⁻¹ := by
    simp [denom, mapGL_coe_matrix]
  rw [unitarySlash_apply_of_det_pos k (by simp), hI, hden]
  simp

/-- **Equivariance of `y^{k/2} |f|`**: its value for the unitary slash of `f` by `g`, at `τ`, is its
value for `f` at `g • τ`. This holds for either sign of `det g`. -/
theorem im_rpow_mul_norm_unitarySlash (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    τ.im ^ ((k : ℝ) / 2) * ‖unitarySlash k g f τ‖ =
      (g • τ).im ^ ((k : ℝ) / 2) * ‖f (g • τ)‖ := by
  have hn : 0 < ‖denom g τ‖ := norm_pos_iff.mpr (denom_ne_zero g τ)
  have hdet : 0 < |g.det.val| := abs_pos.mpr g.det.ne_zero
  have him : (g • τ).im = |g.det.val| * τ.im / ‖denom g τ‖ ^ 2 := by
    rw [im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have hpow : (‖denom g τ‖ ^ 2) ^ ((k : ℝ) / 2) = ‖denom g τ‖ ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hnorm : ‖unitarySlash k g f τ‖ = |g.det.val| ^ (1 - (k : ℝ) / 2) *
      (‖f (g • τ)‖ * |g.det.val| ^ (k - 1) * ‖denom g τ‖ ^ (-k)) := by
    simp only [unitarySlash_def, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply, norm_mul,
      norm_zpow, norm_σ, Complex.norm_real, Real.norm_eq_abs, abs_abs,
      abs_of_pos (Real.rpow_pos_of_pos hdet _)]
  rw [hnorm, him, Real.div_rpow (by positivity) (by positivity), hpow,
    Real.mul_rpow hdet.le τ.im_pos.le, ← rpow_one_sub_mul_zpow_sub_one k hdet, _root_.zpow_neg]
  ring

/-- The absolute value at `i` of the unitary slash by `g` is `y^{k/2} |f(z)|` with `z = g • i` and
`y = Im z`. This holds for either sign of `det g`. -/
theorem norm_unitarySlash_apply_I (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    ‖unitarySlash k g f UpperHalfPlane.I‖ =
      (g • UpperHalfPlane.I).im ^ ((k : ℝ) / 2) * ‖f (g • UpperHalfPlane.I)‖ := by
  simpa only [I_im, Real.one_rpow, one_mul] using
    im_rpow_mul_norm_unitarySlash k g f UpperHalfPlane.I

/-- The unitary slash of a continuous function is continuous. -/
theorem continuous_unitarySlash (k : ℤ) (g : GL (Fin 2) ℝ) {f : ℍ → ℂ} (hf : Continuous f) :
    Continuous (unitarySlash k g f) := by
  have h : f ∣[k] g = fun τ ↦ σ g (f (g • τ)) * |g.det.val| ^ (k - 1) * denom g τ ^ (-k) :=
    funext fun τ ↦ ModularForm.slash_apply ..
  rw [unitarySlash_def, h]
  exact ((((σ g).continuous.comp (hf.comp (continuous_const_smul g))).mul continuous_const).mul
    (mdifferentiable_denom_zpow g (-k)).continuous).const_smul _

/-- The unitary slash of a Borel measurable function is Borel measurable. -/
theorem measurable_unitarySlash (k : ℤ) (g : GL (Fin 2) ℝ) {f : ℍ → ℂ} (hf : Measurable f) :
    Measurable (unitarySlash k g f) := by
  have h : f ∣[k] g = fun τ ↦ σ g (f (g • τ)) * |g.det.val| ^ (k - 1) * denom g τ ^ (-k) :=
    funext fun τ ↦ ModularForm.slash_apply ..
  rw [unitarySlash_def, h]
  exact ((((σ g).continuous.measurable.comp (hf.comp (continuous_const_smul g).measurable)).mul
    measurable_const).mul (mdifferentiable_denom_zpow g (-k)).continuous.measurable).const_smul _

/-- The unitary slash of a holomorphic function is holomorphic. -/
theorem mdifferentiable_unitarySlash (k : ℤ) (g : GL (Fin 2) ℝ) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (unitarySlash k g f) := by
  rw [unitarySlash_def]
  exact (hf.slash k g).const_smul _

end TauCeti
