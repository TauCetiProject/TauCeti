/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Quasi-norms with values in `ℝ≥0∞`

A quasi-norm on a module `X` over a normed field `𝕜` is a function `N : X → ℝ≥0∞` with `N 0 = 0`,
`N (c • x) = ‖c‖ₑ * N x` and the quasi-triangle inequality `N (x + y) ≤ K * (N x + N y)` for a
constant `K ≥ 1` (`TauCeti.QuasiENorm`). It is the setting of approximation spaces and of the real
interpolation of quasi-normed spaces, where the spaces `Lᵖ` with `0 < p < 1` enter: there the
triangle inequality fails and only its quasi-form survives.

The value `∞` is allowed. The elements of finite quasi-norm form a submodule
(`TauCeti.QuasiENorm.finiteSubmodule`), so a space defined by the finiteness of a quasi-norm is a
submodule of the ambient module, and two quasi-norms on one module describe two spaces at once, as
in an interpolation couple. A quasi-norm is data rather than a class, because one module carries
several of them. The constant `K` is part of that data, since the constants of the estimates built
on a quasi-norm depend on it. A quasi-norm is definite (`TauCeti.QuasiENorm.IsDefinite`) when it
vanishes only at `0`.

## Main definitions

* `TauCeti.normQuasiENorm 𝕜 E`: the extended norm `‖·‖ₑ` of a seminormed module, with `K = 1`.
* `TauCeti.eLpNormQuasiENorm 𝕜 E p μ`: the seminorm `eLpNorm · p μ` on all functions `α → E`, for
  every exponent `p`, with Mathlib's constant `ENNReal.LpAddConst p` (`2 ^ (1 / p - 1)` for
  `0 < p < 1`, else `1`). Its finite elements are the functions in `Lᵖ`
  (`TauCeti.mem_finiteSubmodule_eLpNormQuasiENorm`). For the counting measure on a countable type
  they are the sequences in `ℓᵖ` (`TauCeti.mem_finiteSubmodule_eLpNormQuasiENorm_count`), so this
  is the quasi-norm of `ℓ^q(E)` for every `0 < q ≤ ∞`, including `q < 1`, where Mathlib's `lp`
  carries no norm.
* `TauCeti.lpQuasiENorm 𝕜 E p μ`: the same quasi-norm on the space `Lp E p μ` of classes, definite
  for `p ≠ 0` (`TauCeti.isDefinite_lpQuasiENorm`) and equal to `normQuasiENorm` for `1 ≤ p`
  (`TauCeti.lpQuasiENorm_eq_normQuasiENorm`).

The quasi-norms `eLpNorm · p μ` also satisfy the `ρ`-triangle inequality with `ρ = min 1 p`
(`TauCeti.eLpNorm_add_rpow_min_le`), which unlike the quasi-triangle inequality can be iterated
over many summands without loss.

## References

* N. J. Kalton, N. T. Peck and J. W. Roberts, *An F-space sampler*, London Math. Soc. Lecture Note
  Ser. **89**, Cambridge University Press, 1984, §1.
* A. Pietsch, *Approximation spaces*, J. Approx. Theory **32** (1981), 115–134.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- A quasi-norm with constant `K ≥ 1` on a `𝕜`-module `X`, with values in `ℝ≥0∞`: it vanishes at
`0`, is homogeneous, `N (c • x) = ‖c‖ₑ * N x`, and satisfies the quasi-triangle inequality
`N (x + y) ≤ K * (N x + N y)`. The value `∞` is allowed, so that several quasi-norms describing
different spaces live on one ambient module. -/
@[ext]
structure QuasiENorm (𝕜 X : Type*) [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The quasi-norm. -/
  toFun : X → ℝ≥0∞
  /-- The constant of the quasi-triangle inequality. -/
  K : ℝ≥0
  /-- The constant is at least `1`. -/
  one_le_K : 1 ≤ K
  /-- The quasi-norm vanishes at `0`. -/
  map_zero : toFun 0 = 0
  /-- Homogeneity. -/
  map_smul : ∀ (c : 𝕜) (x : X), toFun (c • x) = ‖c‖ₑ * toFun x
  /-- The quasi-triangle inequality. -/
  add_le : ∀ x y, toFun (x + y) ≤ K * (toFun x + toFun y)

namespace QuasiENorm

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

instance : CoeFun (QuasiENorm 𝕜 X) fun _ ↦ X → ℝ≥0∞ :=
  ⟨QuasiENorm.toFun⟩

attribute [simp] map_zero map_smul

variable (N : QuasiENorm 𝕜 X)

@[simp]
theorem map_neg (x : X) : N (-x) = N x := by
  rw [← neg_one_smul 𝕜 x, N.map_smul, eNorm_neg, eNorm_one, one_mul]

theorem map_sub_rev (x y : X) : N (x - y) = N (y - x) := by
  rw [← neg_sub, N.map_neg]

/-- The quasi-triangle inequality for a difference. -/
theorem sub_le (x y : X) : N (x - y) ≤ N.K * (N x + N y) := by
  simpa [sub_eq_add_neg] using N.add_le x (-y)

theorem add_lt_top {x y : X} (hx : N x < ∞) (hy : N y < ∞) : N (x + y) < ∞ :=
  (N.add_le x y).trans_lt <| ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hx, hy⟩)

theorem smul_lt_top (c : 𝕜) {x : X} (hx : N x < ∞) : N (c • x) < ∞ := by
  rw [N.map_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top hx

/-- The submodule of the elements of finite quasi-norm. -/
def finiteSubmodule : Submodule 𝕜 X where
  carrier := {x | N x < ∞}
  add_mem' := N.add_lt_top
  zero_mem' := by simp [N.map_zero]
  smul_mem' c _ := N.smul_lt_top c

@[simp]
theorem mem_finiteSubmodule {x : X} : x ∈ N.finiteSubmodule ↔ N x < ∞ :=
  Iff.rfl

/-- A quasi-norm is definite when it vanishes only at `0`. -/
def IsDefinite : Prop :=
  ∀ x, N x = 0 → x = 0

theorem isDefinite_iff : N.IsDefinite ↔ ∀ x, N x = 0 → x = 0 :=
  Iff.rfl

theorem map_eq_zero_iff {N : QuasiENorm 𝕜 X} (hN : N.IsDefinite) {x : X} : N x = 0 ↔ x = 0 :=
  ⟨hN x, fun h ↦ h ▸ N.map_zero⟩

end QuasiENorm

section Norm

variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E]

/-- The extended norm `‖·‖ₑ` of a seminormed module, a quasi-norm with constant `1`. -/
def normQuasiENorm : QuasiENorm 𝕜 E where
  toFun x := ‖x‖ₑ
  K := 1
  one_le_K := le_rfl
  map_zero := eNorm_zero
  map_smul := eNorm_smul
  add_le x y := by simpa using eNorm_add_le x y

variable {𝕜 E}

@[simp]
theorem normQuasiENorm_apply (x : E) : normQuasiENorm 𝕜 E x = ‖x‖ₑ :=
  (rfl)

@[simp]
theorem normQuasiENorm_K : (normQuasiENorm 𝕜 E).K = 1 :=
  (rfl)

@[simp]
theorem finiteSubmodule_normQuasiENorm : (normQuasiENorm 𝕜 E).finiteSubmodule = ⊤ :=
  Submodule.eq_top_iff'.2 fun x ↦ by simp

theorem isDefinite_normQuasiENorm {F : Type*} [NormedAddCommGroup F] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] : (normQuasiENorm 𝕜 F).IsDefinite :=
  fun x hx ↦ by simpa using hx

end Norm

section eLpNorm

variable (𝕜 : Type*) {α : Type*} (E : Type*) [NormedField 𝕜] [MeasurableSpace α]
  [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] (p : ℝ≥0∞) (μ : Measure α)

/-- The seminorm `eLpNorm · p μ` on all functions `α → E`, a quasi-norm for every exponent `p`
with Mathlib's constant `ENNReal.LpAddConst p`, which is `2 ^ (1 / p - 1)` for `0 < p < 1` and `1`
otherwise. For the counting measure on a countable type it is the quasi-norm of `ℓᵖ(E)`. -/
def eLpNormQuasiENorm : QuasiENorm 𝕜 (α → E) where
  toFun f := eLpNorm f p μ
  K := (ENNReal.LpAddConst p).toNNReal
  one_le_K := by
    -- `LpAddConst p` is `2 ^ (1 / p - 1)` with a positive exponent for `0 < p < 1`, else `1`.
    rw [← ENNReal.one_le_coe_iff, ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top p).ne,
      ENNReal.LpAddConst]
    split_ifs with h
    · have hp : 0 < p.toReal := ENNReal.toReal_pos h.1.ne' h.2.ne_top
      have hp1 : p.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using h.2)
      exact ENNReal.one_le_rpow one_le_two (sub_pos.2 (one_lt_one_div hp hp1))
    · exact le_rfl
  map_zero := eLpNorm_zero
  map_smul c f := eLpNorm_const_smul c f p μ
  add_le f g := by
    rw [ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top p).ne]
    exact eLpNorm_add_le' p

variable {𝕜 E p μ}

@[simp]
theorem eLpNormQuasiENorm_apply (f : α → E) : eLpNormQuasiENorm 𝕜 E p μ f = eLpNorm f p μ :=
  (rfl)

@[simp]
theorem eLpNormQuasiENorm_K : (eLpNormQuasiENorm 𝕜 E p μ).K = (ENNReal.LpAddConst p).toNNReal :=
  (rfl)

theorem coe_eLpNormQuasiENorm_K :
    ((eLpNormQuasiENorm 𝕜 E p μ).K : ℝ≥0∞) = ENNReal.LpAddConst p := by
  rw [eLpNormQuasiENorm_K, ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top p).ne]

/-- The functions of finite quasi-norm `eLpNorm · p μ` are those of `Lᵖ(μ)`. -/
theorem mem_finiteSubmodule_eLpNormQuasiENorm {f : α → E} :
    f ∈ (eLpNormQuasiENorm 𝕜 E p μ).finiteSubmodule ↔ MemLp f p μ := by
  rw [QuasiENorm.mem_finiteSubmodule, eLpNormQuasiENorm_apply, memLp_iff]

/-- For the counting measure on a countable type and `p ≠ 0`, the functions of finite quasi-norm
`eLpNorm · p count` are the sequences in `ℓᵖ`. -/
theorem mem_finiteSubmodule_eLpNormQuasiENorm_count [MeasurableSingletonClass α] [Countable α]
    (hp : p ≠ 0) {f : α → E} :
    f ∈ (eLpNormQuasiENorm 𝕜 E p Measure.count).finiteSubmodule ↔ Memℓp f p := by
  rw [QuasiENorm.mem_finiteSubmodule, eLpNormQuasiENorm_apply, memℓp_iff_eLpNorm_count_lt_top hp]

end eLpNorm

section Lp

variable (𝕜 : Type*) {α : Type*} (E : Type*) [NormedField 𝕜] [MeasurableSpace α]
  [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] (p : ℝ≥0∞) (μ : Measure α)

/-- The quasi-norm `‖f‖ₑ = eLpNorm f p μ` on the space `Lp E p μ`, for every exponent `p`, with
Mathlib's constant `ENNReal.LpAddConst p`. For `1 ≤ p` it is the norm of the Banach space
`Lp E p μ` (`TauCeti.lpQuasiENorm_eq_normQuasiENorm`); for `0 < p < 1` the space carries no norm. -/
def lpQuasiENorm : QuasiENorm 𝕜 (Lp E p μ) where
  toFun f := ‖f‖ₑ
  K := (eLpNormQuasiENorm 𝕜 E p μ).K
  one_le_K := (eLpNormQuasiENorm 𝕜 E p μ).one_le_K
  map_zero := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_zero E p μ), eLpNorm_zero]
  map_smul c f := by
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_smul c f), eLpNorm_const_smul]
  add_le f g := by
    rw [Lp.eNorm_def, Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_add f g)]
    exact (eLpNormQuasiENorm 𝕜 E p μ).add_le f g

variable {𝕜 E p μ}

@[simp]
theorem lpQuasiENorm_apply (f : Lp E p μ) : lpQuasiENorm 𝕜 E p μ f = ‖f‖ₑ :=
  (rfl)

@[simp]
theorem lpQuasiENorm_K : (lpQuasiENorm 𝕜 E p μ).K = (ENNReal.LpAddConst p).toNNReal :=
  (rfl)

@[simp]
theorem finiteSubmodule_lpQuasiENorm : (lpQuasiENorm 𝕜 E p μ).finiteSubmodule = ⊤ :=
  Submodule.eq_top_iff'.2 fun f ↦ by simp [Lp.eNorm_def, Lp.eLpNorm_lt_top]

/-- For `p ≠ 0` the quasi-norm of `Lp E p μ` vanishes only at `0`. -/
theorem isDefinite_lpQuasiENorm (hp : p ≠ 0) : (lpQuasiENorm 𝕜 E p μ).IsDefinite := fun f hf ↦ by
  rw [lpQuasiENorm_apply, Lp.eNorm_def, eLpNorm_eq_zero_iff hp] at hf
  exact Lp.eq_zero_iff_ae_eq_zero.2 hf

/-- For `1 ≤ p` the quasi-norm of `Lp E p μ` is the extended norm of the Banach space `Lp E p μ`,
with constant `1`. -/
theorem lpQuasiENorm_eq_normQuasiENorm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [Fact (1 ≤ p)] : lpQuasiENorm 𝕜 F p μ = normQuasiENorm 𝕜 (Lp F p μ) := by
  ext
  · rfl
  · simp [ENNReal.LpAddConst_of_one_le Fact.out]

end Lp

end TauCeti
