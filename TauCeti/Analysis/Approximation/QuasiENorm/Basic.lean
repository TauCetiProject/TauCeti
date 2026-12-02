/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Quasi-norms with values in `ℝ≥0∞`

A *quasi-norm* on a module `X` over a normed field `𝕜` is a function `N : X → ℝ≥0∞` that is
homogeneous, `N (c • x) = ‖c‖ₑ N x`, and satisfies the quasi-triangle inequality
`N (x + y) ≤ K (N x + N y)` for some constant `K`. The value `∞` is allowed, so that several
quasi-norms, such as the two quasi-norms of an interpolation couple, can live on one ambient
module; the elements of finite quasi-norm form a submodule (`TauCeti.QuasiENorm.finiteSubmodule`).
A quasi-norm is data rather than a class, since one module carries several of them.

The main examples are the `Lᵖ` quasi-norms `eLpNorm` for `0 < p < 1`, which are not norms. They
satisfy the stronger `ρ`-triangle inequality `N (x + y) ^ ρ ≤ N x ^ ρ + N y ^ ρ` with
`ρ = min 1 p` (`TauCeti.QuasiENorm.IsRhoNorm`), which, unlike the quasi-triangle inequality, does
not deteriorate when iterated over many summands. By the Aoki–Rolewicz theorem
(`TauCeti.QuasiENorm.exists_isRhoNorm_le_le` in
`TauCeti.Analysis.Approximation.QuasiENorm.AokiRolewicz`) every quasi-norm is equivalent to a
`ρ`-norm.

## Main definitions

* `TauCeti.QuasiENorm 𝕜 X`: quasi-norms on `X` with values in `ℝ≥0∞`.
* `TauCeti.QuasiENorm.K`: the least constant `K ≥ 1` of the quasi-triangle inequality.
* `TauCeti.QuasiENorm.finiteSubmodule`: the submodule of elements of finite quasi-norm.
* `TauCeti.QuasiENorm.IsDefinite`: the quasi-norm vanishes only at `0`.
* `TauCeti.QuasiENorm.IsRhoNorm`: the `ρ`-triangle inequality.
* `TauCeti.QuasiENorm.ofRpowAddLe`: the quasi-norm defined by a homogeneous function satisfying
  the `ρ`-triangle inequality for some `0 < ρ ≤ 1`.
* `TauCeti.QuasiENorm.ofENorm`: the extended norm of a seminormed space, a `1`-norm.

## Main results

* `TauCeti.QuasiENorm.add_le`: the quasi-triangle inequality with the constant `N.K`.
* `TauCeti.QuasiENorm.IsRhoNorm.add_le` and `TauCeti.QuasiENorm.IsRhoNorm.K_le`: a `ρ`-norm,
  `0 < ρ ≤ 1`, is a quasi-norm with constant `2 ^ (ρ⁻¹ - 1)`.
* `TauCeti.QuasiENorm.IsRhoNorm.rpow_sum_le`: the `ρ`-triangle inequality for finite sums.

## References

* N. J. Kalton, N. T. Peck and J. W. Roberts, *An F-space sampler*, London Math. Soc. Lecture
  Note Ser. 89, Cambridge University Press, 1984, §1.1.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

/-- A **quasi-norm** on a `𝕜`-module `X`, with values in `ℝ≥0∞`: a function `N : X → ℝ≥0∞` with
`N (c • x) = ‖c‖ₑ N x` that satisfies the quasi-triangle inequality `N (x + y) ≤ C (N x + N y)`
for some constant `C`. The least such constant `C ≥ 1` is `TauCeti.QuasiENorm.K`. The value `∞`
is allowed; the elements of finite quasi-norm form `TauCeti.QuasiENorm.finiteSubmodule`. -/
structure QuasiENorm (𝕜 X : Type*) [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The underlying function. Use the coercion `⇑N` instead. -/
  toFun : X → ℝ≥0∞
  /-- Homogeneity: `N (c • x) = ‖c‖ₑ N x`. -/
  map_smul' : ∀ (c : 𝕜) (x : X), toFun (c • x) = ‖c‖ₑ * toFun x
  /-- The quasi-triangle inequality holds with some constant. -/
  exists_add_le' : ∃ C : ℝ≥0, ∀ x y, toFun (x + y) ≤ C * (toFun x + toFun y)

namespace QuasiENorm

section Basic

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

instance : FunLike (QuasiENorm 𝕜 X) X ℝ≥0∞ where
  coe := toFun
  coe_injective N N' h := by
    cases N
    cases N'
    congr

variable (N : QuasiENorm 𝕜 X)

/-- Two quasi-norms are equal when they agree at every point. -/
@[ext]
theorem ext {N N' : QuasiENorm 𝕜 X} (h : ∀ x, N x = N' x) : N = N' :=
  DFunLike.ext N N' h

@[simp]
theorem toFun_eq_coe : N.toFun = ⇑N := rfl

@[simp]
theorem coe_mk (f : X → ℝ≥0∞) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : QuasiENorm 𝕜 X) = f := rfl

/-- Homogeneity of a quasi-norm. -/
@[simp]
theorem map_smul_eq_mul (c : 𝕜) (x : X) : N (c • x) = ‖c‖ₑ * N x :=
  N.map_smul' c x

@[simp]
protected theorem map_zero : N 0 = 0 := by
  simpa using N.map_smul_eq_mul 0 0

@[simp]
theorem map_neg_eq_map (x : X) : N (-x) = N x := by
  simpa using N.map_smul_eq_mul (-1) x

theorem map_sub_rev (x y : X) : N (x - y) = N (y - x) := by
  rw [← neg_sub, map_neg_eq_map]

/-- The constants `C ≥ 1` for which the quasi-triangle inequality holds. -/
private def constants : Set ℝ≥0 :=
  {C | 1 ≤ C ∧ ∀ x y, N (x + y) ≤ C * (N x + N y)}

private theorem constants_nonempty : N.constants.Nonempty := by
  obtain ⟨C, hC⟩ := N.exists_add_le'
  simp only [toFun_eq_coe] at hC
  refine ⟨max 1 C, le_max_left _ _, fun x y => (hC x y).trans ?_⟩
  gcongr
  exact le_max_right _ _

/-- The **quasi-triangle constant** of a quasi-norm `N`: the least `K ≥ 1` with
`N (x + y) ≤ K (N x + N y)` for all `x, y` (`TauCeti.QuasiENorm.add_le`,
`TauCeti.QuasiENorm.K_le`). -/
def K : ℝ≥0 :=
  sInf N.constants

theorem one_le_K : 1 ≤ N.K :=
  le_csInf N.constants_nonempty fun _ hC => hC.1

theorem K_pos : 0 < N.K :=
  zero_lt_one.trans_le N.one_le_K

/-- The **quasi-triangle inequality** with the constant `N.K`. -/
theorem add_le (x y : X) : N (x + y) ≤ N.K * (N x + N y) := by
  rcases eq_or_ne (N x + N y) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using N.K_pos.ne')]
    exact le_top
  rcases eq_or_ne (N x + N y) 0 with h0 | h0
  · obtain ⟨C, hC⟩ := N.constants_nonempty
    simpa [h0] using hC.2 x y
  rw [K, ENNReal.coe_sInf N.constants_nonempty]
  simp_rw [ENNReal.iInf_mul_of_ne h0 htop]
  exact le_iInf₂ fun C hC => hC.2 x y

/-- `N.K` is at most every constant `C ≥ 1` of a quasi-triangle inequality for `N`. -/
theorem K_le {C : ℝ≥0∞} (hC₁ : 1 ≤ C) (hC : ∀ x y, N (x + y) ≤ C * (N x + N y)) :
    (N.K : ℝ≥0∞) ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC_top
  · exact le_top
  rw [← ENNReal.coe_toNNReal hC_top, ENNReal.coe_le_coe]
  refine csInf_le (OrderBot.bddBelow _) ⟨?_, fun x y => ?_⟩
  · rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hC_top, ENNReal.coe_one]
  · rw [ENNReal.coe_toNNReal hC_top]
    exact hC x y

theorem add_lt_top {x y : X} (hx : N x < ∞) (hy : N y < ∞) : N (x + y) < ∞ :=
  (N.add_le x y).trans_lt <| ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hx, hy⟩)

/-- The submodule of elements of finite quasi-norm. -/
def finiteSubmodule : Submodule 𝕜 X where
  carrier := {x | N x < ∞}
  add_mem' hx hy := N.add_lt_top hx hy
  zero_mem' := by simp
  smul_mem' c x hx := by
    simpa using ENNReal.mul_lt_top eNorm_lt_top hx

@[simp]
theorem mem_finiteSubmodule {x : X} : x ∈ N.finiteSubmodule ↔ N x < ∞ :=
  Iff.rfl

/-- A quasi-norm is **definite** when it vanishes only at `0`. -/
def IsDefinite : Prop :=
  ∀ x, N x = 0 → x = 0

theorem isDefinite_iff : N.IsDefinite ↔ ∀ x, N x = 0 → x = 0 :=
  Iff.rfl

theorem IsDefinite.eq_zero {N : QuasiENorm 𝕜 X} (hN : N.IsDefinite) {x : X} (hx : N x = 0) :
    x = 0 :=
  hN x hx

theorem IsDefinite.map_eq_zero_iff {N : QuasiENorm 𝕜 X} (hN : N.IsDefinite) {x : X} :
    N x = 0 ↔ x = 0 :=
  ⟨hN x, fun h => h ▸ N.map_zero⟩

/-- A quasi-norm `N` is a **`ρ`-norm** when it satisfies the `ρ`-triangle inequality
`N (x + y) ^ ρ ≤ N x ^ ρ + N y ^ ρ`. The notion is used for `0 < ρ ≤ 1`, where
`TauCeti.QuasiENorm.IsRhoNorm.add_le` gives the quasi-triangle inequality with the constant
`2 ^ (ρ⁻¹ - 1)`, and where the `ρ`-triangle inequality extends to finite sums
(`TauCeti.QuasiENorm.IsRhoNorm.rpow_sum_le`). For `ρ = 1` it is the triangle inequality. -/
def IsRhoNorm (ρ : ℝ) : Prop :=
  ∀ x y, N (x + y) ^ ρ ≤ N x ^ ρ + N y ^ ρ

theorem isRhoNorm_iff {ρ : ℝ} : N.IsRhoNorm ρ ↔ ∀ x y, N (x + y) ^ ρ ≤ N x ^ ρ + N y ^ ρ :=
  Iff.rfl

/-- The `ρ`-triangle inequality of a `ρ`-norm. -/
theorem IsRhoNorm.rpow_add_le {N : QuasiENorm 𝕜 X} {ρ : ℝ} (h : N.IsRhoNorm ρ) (x y : X) :
    N (x + y) ^ ρ ≤ N x ^ ρ + N y ^ ρ :=
  h x y

end Basic

/-- The `ρ`-triangle inequality `c ^ ρ ≤ a ^ ρ + b ^ ρ`, `0 < ρ ≤ 1`, gives
`c ≤ 2 ^ (ρ⁻¹ - 1) (a + b)`. -/
private theorem le_two_rpow_mul_add_of_rpow_le {a b c : ℝ≥0∞} {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (h : c ^ ρ ≤ a ^ ρ + b ^ ρ) : c ≤ 2 ^ (ρ⁻¹ - 1) * (a + b) := by
  calc c = (c ^ ρ) ^ ρ⁻¹ := (ENNReal.rpow_rpow_inv hρ₀.ne' c).symm
    _ ≤ (a ^ ρ + b ^ ρ) ^ ρ⁻¹ := ENNReal.rpow_le_rpow h (inv_nonneg.2 hρ₀.le)
    _ ≤ 2 ^ (ρ⁻¹ - 1) * ((a ^ ρ) ^ ρ⁻¹ + (b ^ ρ) ^ ρ⁻¹) :=
      ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_inv₀ hρ₀ |>.2 hρ₁)
    _ = 2 ^ (ρ⁻¹ - 1) * (a + b) := by
      rw [ENNReal.rpow_rpow_inv hρ₀.ne', ENNReal.rpow_rpow_inv hρ₀.ne']

private theorem one_le_two_rpow_inv_sub_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (1 : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1) := by
  rcases (sub_nonneg.2 (one_le_inv₀ hρ₀ |>.2 hρ₁)).eq_or_lt with h | h
  · rw [← h, ENNReal.rpow_zero]
  · exact ENNReal.one_le_rpow one_le_two h

section RhoNorm

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}
  {ρ : ℝ}

/-- A `ρ`-norm, `0 < ρ ≤ 1`, satisfies the quasi-triangle inequality with the constant
`2 ^ (ρ⁻¹ - 1)`. -/
theorem IsRhoNorm.add_le (h : N.IsRhoNorm ρ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (x y : X) :
    N (x + y) ≤ 2 ^ (ρ⁻¹ - 1) * (N x + N y) :=
  le_two_rpow_mul_add_of_rpow_le hρ₀ hρ₁ (h x y)

/-- The quasi-triangle constant of a `ρ`-norm, `0 < ρ ≤ 1`, is at most `2 ^ (ρ⁻¹ - 1)`. -/
theorem IsRhoNorm.K_le (h : N.IsRhoNorm ρ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1) :=
  N.K_le (one_le_two_rpow_inv_sub_one hρ₀ hρ₁) (h.add_le hρ₀ hρ₁)

/-- The `ρ`-triangle inequality for finite sums. -/
theorem IsRhoNorm.rpow_sum_le (h : N.IsRhoNorm ρ) (hρ₀ : 0 < ρ) {ι : Type*} (s : Finset ι)
    (f : ι → X) : N (∑ i ∈ s, f i) ^ ρ ≤ ∑ i ∈ s, N (f i) ^ ρ :=
  Finset.le_sum_of_subadditive (fun x => N x ^ ρ) (by simp [ENNReal.zero_rpow_of_pos hρ₀]) h s f

/-- A function `f` with `f (c • x) = ‖c‖ₑ f x` that satisfies the `ρ`-triangle inequality
`f (x + y) ^ ρ ≤ f x ^ ρ + f y ^ ρ` for some `0 < ρ ≤ 1` is a quasi-norm, and a `ρ`-norm
(`TauCeti.QuasiENorm.isRhoNorm_ofRpowAddLe`). -/
def ofRpowAddLe (f : X → ℝ≥0∞) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (map_smul : ∀ (c : 𝕜) (x : X), f (c • x) = ‖c‖ₑ * f x)
    (rpow_add_le : ∀ x y, f (x + y) ^ ρ ≤ f x ^ ρ + f y ^ ρ) : QuasiENorm 𝕜 X where
  toFun := f
  map_smul' := map_smul
  exists_add_le' := ⟨(2 : ℝ≥0) ^ (ρ⁻¹ - 1), fun x y => by
    rw [ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]
    exact le_two_rpow_mul_add_of_rpow_le hρ₀ hρ₁ (rpow_add_le x y)⟩

@[simp]
theorem coe_ofRpowAddLe (f : X → ℝ≥0∞) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (map_smul rpow_add_le) :
    ⇑(ofRpowAddLe (𝕜 := 𝕜) f hρ₀ hρ₁ map_smul rpow_add_le) = f :=
  (rfl)

theorem isRhoNorm_ofRpowAddLe (f : X → ℝ≥0∞) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (map_smul rpow_add_le) :
    (ofRpowAddLe (𝕜 := 𝕜) f hρ₀ hρ₁ map_smul rpow_add_le).IsRhoNorm ρ :=
  rpow_add_le

end RhoNorm

section ENorm

variable (𝕜 X : Type*) [NormedField 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [NormSMulClass 𝕜 X]

/-- The extended norm `‖·‖ₑ` of a seminormed space, as a quasi-norm. It is a `1`-norm
(`TauCeti.QuasiENorm.isRhoNorm_ofENorm`) with constant `1`, and definite when `X` is a normed
space. -/
def ofENorm : QuasiENorm 𝕜 X where
  toFun x := ‖x‖ₑ
  map_smul' := eNorm_smul
  exists_add_le' := ⟨1, fun x y => by simpa using eNorm_add_le x y⟩

variable {𝕜 X}

@[simp]
theorem ofENorm_apply (x : X) : ofENorm 𝕜 X x = ‖x‖ₑ :=
  (rfl)

theorem isRhoNorm_ofENorm : (ofENorm 𝕜 X).IsRhoNorm 1 := fun x y => by
  simpa using eNorm_add_le x y

@[simp]
theorem K_ofENorm : (ofENorm 𝕜 X).K = 1 := by
  refine le_antisymm ?_ (ofENorm 𝕜 X).one_le_K
  simpa using isRhoNorm_ofENorm.K_le zero_lt_one le_rfl

theorem isDefinite_ofENorm {X : Type*} [NormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X] :
    (ofENorm 𝕜 X).IsDefinite := fun _ hx => eNorm_eq_zero.1 hx

end ENorm

end QuasiENorm

end TauCeti
