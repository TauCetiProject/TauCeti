/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Derivation.NormedExp.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing

/-!
# Cartan involutions of `𝔰𝔩₂(ℝ)` and of an abelian Lie algebra

Worked examples: the Cartan involution `X ↦ -Xᵀ` of `𝔰𝔩₂(ℝ)`, its `𝔨`/`𝔭` decomposition and
twisted Killing form, and two non-examples.

* On `𝔰𝔩₂(ℝ)` with `θ X = -Xᵀ`: `𝔨` is `𝔰𝔬(2)` (the skew-symmetric matrices), `𝔭` the symmetric
  trace-zero matrices, `B(X, Y) = 4 tr(XY)` (`TauCeti.killingForm_slFinTwo_apply`), and
  `B_θ(X, X) = 4 tr(XXᵀ) > 0` for `X ≠ 0`.
* `θ = 1` is not a Cartan involution of `𝔰𝔩₂(ℝ)`: `B_θ(H, H) = -B(H, H) = -8 < 0` for
  `H = diag(1, -1)`.
* On `𝔰𝔩₂(ℝ)`, `θ' X = -g Xᵀ g⁻¹` with `g = diag(2, 1/2)` is the conjugate `e^{ad Z} θ e^{-ad Z}` of
  `θ X = -Xᵀ` by `Z = diag(log √2, -log √2) ∈ 𝔭`, an instance of the conjugacy of Cartan involutions
  (`LieEquiv.IsCartanInvolution.exists_conj_normedExp_ad_eq`).
* No involution of the abelian Lie algebra `ℝ` is a Cartan involution, because its Killing form
  vanishes (`LieEquiv.IsCartanInvolution.not_isLieAbelian`).
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Cartan involution `X ↦ -Xᵀ` of `𝔰𝔩₂(ℝ)`. -/
local notation "θ₂" => SpecialLinear.cartanInvolution (Fin 2) ℝ

/-- `X ↦ -Xᵀ` is a Cartan involution of `𝔰𝔩₂(ℝ)`. -/
example : (θ₂).IsCartanInvolution :=
  SpecialLinear.isCartanInvolution_cartanInvolution

/-- **`𝔨 = 𝔰𝔬(2)`**: the fixed subalgebra of `X ↦ -Xᵀ` on `𝔰𝔩₂(ℝ)` is the skew-symmetric
matrices. -/
example {X : sl (Fin 2) ℝ} :
    X ∈ (θ₂).toLieHom.fixedSubalgebra ↔
      (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -(X : Matrix (Fin 2) (Fin 2) ℝ) :=
  SpecialLinear.mem_fixedSubalgebra_cartanInvolution_iff X

/-- **`𝔭` is the symmetric trace-zero matrices**: the `-1`-eigenspace of `X ↦ -Xᵀ` on
`𝔰𝔩₂(ℝ)`. -/
example {X : sl (Fin 2) ℝ} :
    X ∈ (θ₂).cartanP ↔ (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = (X : Matrix (Fin 2) (Fin 2) ℝ) :=
  SpecialLinear.mem_cartanP_cartanInvolution_iff X

/-- The Killing form of `𝔰𝔩₂(ℝ)` is `B(X, Y) = 4 tr(XY)`. -/
example (X Y : sl (Fin 2) ℝ) :
    killingForm ℝ (sl (Fin 2) ℝ) X Y =
      4 * ((X : Matrix (Fin 2) (Fin 2) ℝ) * (Y : Matrix (Fin 2) (Fin 2) ℝ)).trace :=
  killingForm_slFinTwo_apply X Y

/-- The twisted Killing form of `X ↦ -Xᵀ` on `𝔰𝔩₂(ℝ)` is `B_θ(X, X) = 4 tr(XXᵀ)`. -/
example (X : sl (Fin 2) ℝ) :
    (θ₂).twistedKillingForm X X =
      4 * ((X : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).trace := by
  rw [SpecialLinear.twistedKillingForm_cartanInvolution_apply]
  norm_num

/-- `B_θ(X, X) = 4 tr(XXᵀ) > 0` for nonzero `X ∈ 𝔰𝔩₂(ℝ)`. -/
example {X : sl (Fin 2) ℝ} (hX : X ≠ 0) :
    0 < 4 * ((X : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).trace := by
  have htw : (θ₂).twistedKillingForm X X =
      4 * ((X : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).trace := by
    rw [SpecialLinear.twistedKillingForm_cartanInvolution_apply]
    norm_num
  rw [← htw]
  exact SpecialLinear.isCartanInvolution_cartanInvolution.posDef_twistedKillingForm X hX

/-- **`θ = 1` is not a Cartan involution of `𝔰𝔩₂(ℝ)`**: for `H = diag(1, -1)`,
`B_θ(H, H) = -B(H, H) = -8 < 0`. -/
example :
    ¬ (LieEquiv.refl : sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ sl (Fin 2) ℝ).IsCartanInvolution := by
  simp [SpecialLinear.isCartanInvolution_refl_iff]

/-- The element `Z = diag(log √2, -log √2)` of `𝔰𝔩₂(ℝ)`. -/
private noncomputable def slTwoLogSqrtTwo : sl (Fin 2) ℝ :=
  ⟨!![Real.log √2, 0; 0, -Real.log √2], by simp [mem_sl_iff, trace_fin_two]⟩

/-- `Z = diag(log √2, -log √2)` is in `𝔭`, being symmetric. -/
private theorem slTwoLogSqrtTwo_mem_cartanP : slTwoLogSqrtTwo ∈ (θ₂).cartanP := by
  rw [SpecialLinear.mem_cartanP_cartanInvolution_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slTwoLogSqrtTwo]

/-- `e^{ad Z}` for `Z = diag(log √2, -log √2)` scales the upper right entry of a matrix in `𝔰𝔩₂(ℝ)`
by `2` and the lower left entry by `1/2`: it is conjugation by `h = diag(√2, 1/√2)`. -/
private theorem coe_normedExp_ad_slTwoLogSqrtTwo_apply (X : sl (Fin 2) ℝ) :
    ((LieDerivation.ad ℝ _ slTwoLogSqrtTwo).normedExp X : Matrix (Fin 2) (Fin 2) ℝ) =
      !![X.val 0 0, 2 * X.val 0 1; X.val 1 0 / 2, X.val 1 1] := by
  -- Split `X` into its diagonal, upper and lower parts, which are eigenvectors of `ad Z`.
  let D : sl (Fin 2) ℝ := ⟨!![X.val 0 0, 0; 0, X.val 1 1], by
    simp [mem_sl_iff, trace_fin_two]⟩
  let U : sl (Fin 2) ℝ := ⟨!![0, X.val 0 1; 0, 0], by simp [mem_sl_iff, trace_fin_two]⟩
  let V : sl (Fin 2) ℝ := ⟨!![0, 0; X.val 1 0, 0], by simp [mem_sl_iff, trace_fin_two]⟩
  have hX : X = D + U + V := Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, U, V]
  have hlog : Real.log √2 + Real.log √2 = Real.log 2 := by
    rw [← Real.log_mul (by simp) (by simp), Real.mul_self_sqrt (by norm_num)]
  have hD : LieDerivation.ad ℝ _ slTwoLogSqrtTwo D = 0 := Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, slTwoLogSqrtTwo, LieRing.of_associative_ring_bracket, mul_comm]
  have hU : LieDerivation.ad ℝ _ slTwoLogSqrtTwo U = Real.log 2 • U := Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, slTwoLogSqrtTwo, LieRing.of_associative_ring_bracket, ← hlog, add_mul, mul_comm]
  have hV : LieDerivation.ad ℝ _ slTwoLogSqrtTwo V = (-Real.log 2) • V := Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, slTwoLogSqrtTwo, LieRing.of_associative_ring_bracket, ← hlog, add_mul, mul_comm,
        sub_eq_add_neg]
  conv_lhs => rw [hX]
  rw [map_add, map_add, LieDerivation.normedExp_apply_of_apply_eq_zero _ hD,
    LieDerivation.normedExp_apply_of_apply_eq_smul _ hU,
    LieDerivation.normedExp_apply_of_apply_eq_smul _ hV, ← Real.exp_eq_exp_ℝ, Real.exp_neg,
    Real.exp_log (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, U, V, div_eq_inv_mul]

/-- **Two Cartan involutions of `𝔰𝔩₂(ℝ)` and the inner automorphism between them.** For
`g = diag(2, 1/2)` and `Z = diag(log √2, -log √2) ∈ 𝔭`, the conjugate `e^{ad Z} θ e^{-ad Z}` of
`θ X = -Xᵀ` is `X ↦ -g Xᵀ g⁻¹`. -/
example (X : sl (Fin 2) ℝ) :
    ((LieDerivation.ad ℝ _ slTwoLogSqrtTwo).normedExp.conj θ₂ X : Matrix (Fin 2) (Fin 2) ℝ) =
      -(!![2, 0; 0, 1 / 2] * (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![2, 0; 0, 1 / 2]⁻¹) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, (LieDerivation.ad ℝ _ slTwoLogSqrtTwo).normedExp Y = X :=
    ⟨_, LieEquiv.apply_symm_apply _ X⟩
  have hinv : (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 2, 0; 0, 2] :=
    Matrix.inv_eq_right_inv <| by simp [← Matrix.one_fin_two]
  have ht (a b c d : ℝ) : !![a, b; c, d]ᵀ = !![a, c; b, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hinv, LieEquiv.conj_apply, LieEquiv.symm_apply_apply, coe_normedExp_ad_slTwoLogSqrtTwo_apply,
    coe_normedExp_ad_slTwoLogSqrtTwo_apply, ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;> ring

/-- **No involution of the abelian Lie algebra `ℝ` is a Cartan involution**: its Killing form
vanishes. -/
theorem not_isCartanInvolution_real (θ : ℝ ≃ₗ⁅ℝ⁆ ℝ) : ¬ θ.IsCartanInvolution :=
  fun h ↦ h.not_isLieAbelian (isMulCommutative_iff_isLieAbelian.mp inferInstance)

end TauCeti
