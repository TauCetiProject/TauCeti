/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.QuasiENorm.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SumIntegralComparisons.Dyadic.MultHaar
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Real interpolation of quasi-normed couples

A *quasi-normed couple* (`TauCeti.QuasiCouple`) is a module `V` with two quasi-norms `N₀` and `N₁`
with values in `ℝ≥0∞`; the two spaces of the couple are the submodules on which they are finite.
Peetre's K-functional is `K(t, x) = inf {N₀ x₀ + t N₁ x₁ : x₀ + x₁ = x}`
(`TauCeti.QuasiCouple.kFunctional`), and the K-method quasi-norm of `x`, for a real `θ` and an
exponent `0 < q ≤ ∞`, is

`‖x‖_{θ,q} = ‖t ↦ t ^ (-θ) K(t, x)‖_{L_q(dt / t)}`

(`TauCeti.QuasiCouple.kMethodENorm`). It is a quasi-norm on `V`
(`TauCeti.QuasiCouple.kMethodQuasiENorm`), and the real interpolation space `(X₀, X₁)_{θ,q}` is the
submodule of `V` on which it is finite.

The theory of `TauCeti.CompatibleCouple` treats couples of normed spaces and exponents `q ≥ 1`.
Here neither the endpoints nor the interpolation spaces need to satisfy the triangle inequality, as
is the case for `L_p` with `p < 1` and for the approximation spaces `A^s_q` with `q < 1`.

The integral over `t` is comparable with a sum over a geometric sequence. For `κ > 0` and `θ > 0`,
the quasi-norm `N₀ x + ‖x‖_{θ,q}` is equivalent to
`N₀ x + ‖(2^{kκθ} K(2^{-kκ}, x))_{k ≥ 0}‖_{ℓ_q}`. If `N₀ ≤ C N₁` then the first summand can be
left out of `N₀ x + ‖x‖_{θ,q}`, since then `N₀ x` is at most a multiple of `‖x‖_{θ,q}`.

## Main definitions

* `TauCeti.QuasiCouple`: couples of quasi-norms on one module.
* `TauCeti.QuasiCouple.kFunctional`: Peetre's K-functional.
* `TauCeti.QuasiCouple.kMethodENorm`, `TauCeti.QuasiCouple.kMethodQuasiENorm`: the quasi-norm of
  the K-method, as a function and as a `TauCeti.QuasiENorm`.

## Main results

* `TauCeti.QuasiCouple.kFunctional_add_le`: the quasi-triangle inequality of `K(t, ·)`, with the
  constant `max K₀ K₁`.
* `TauCeti.QuasiCouple.exists_kFunctional_le_mul_kMethodENorm`: `K(t, x) ≤ D t ^ θ ‖x‖_{θ,q}`.
* `TauCeti.QuasiCouple.exists_kMethodENorm_le_mul_add_eLpNorm` and
  `TauCeti.QuasiCouple.exists_eLpNorm_kFunctional_le_mul_kMethodENorm`: the two halves of the
  comparison with the samples of the K-functional at `2^{-kκ}`, `k ≥ 0`.
* `TauCeti.QuasiCouple.exists_apply_le_mul_kMethodENorm`: if `N₀ ≤ C N₁`, then `N₀` is at most a
  multiple of the K-method quasi-norm.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, §3.1 (Lemma 3.1.3) and §3.11.
-/

public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti

/-- A **quasi-normed couple**: two quasi-norms `N₀` and `N₁`, with values in `ℝ≥0∞`, on one
`𝕜`-module `V`. The spaces of the couple are `N₀.finiteSubmodule` and `N₁.finiteSubmodule`. -/
@[ext]
structure QuasiCouple (𝕜 V : Type*) [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] where
  /-- The quasi-norm of the first space. -/
  N₀ : QuasiENorm 𝕜 V
  /-- The quasi-norm of the second space. -/
  N₁ : QuasiENorm 𝕜 V

namespace QuasiCouple

variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] (C : QuasiCouple 𝕜 V)

/-! ### The K-functional -/

/-- **Peetre's K-functional** `K(t, x) = inf {N₀ x₀ + t N₁ x₁ : x₀ + x₁ = x}` of a quasi-normed
couple. -/
def kFunctional (t : ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  ⨅ (x₀ : V) (x₁ : V) (_ : x₀ + x₁ = x), C.N₀ x₀ + t * C.N₁ x₁

theorem kFunctional_def (t : ℝ≥0∞) (x : V) :
    C.kFunctional t x = ⨅ (x₀ : V) (x₁ : V) (_ : x₀ + x₁ = x), C.N₀ x₀ + t * C.N₁ x₁ :=
  (rfl)

variable {C} {r t : ℝ≥0∞} {x x₀ x₁ : V}

theorem le_kFunctional_iff :
    r ≤ C.kFunctional t x ↔ ∀ x₀ x₁, x₀ + x₁ = x → r ≤ C.N₀ x₀ + t * C.N₁ x₁ := by
  simp only [kFunctional_def, le_iInf_iff]

/-- The characterization of the K-functional, for a multiple of it: a bound by `c * K(t, x)` can be
checked on the decompositions of `x`. -/
theorem le_mul_kFunctional_iff {c : ℝ≥0∞} (hc : c ≠ ∞) :
    r ≤ c * C.kFunctional t x ↔ ∀ x₀ x₁, x₀ + x₁ = x → r ≤ c * (C.N₀ x₀ + t * C.N₁ x₁) := by
  rcases eq_or_ne c 0 with rfl | hc₀
  · simpa using ⟨fun h _ _ _ ↦ h, fun h ↦ h x 0 (add_zero x)⟩
  simp only [kFunctional_def, ENNReal.mul_iInf_of_ne hc₀ hc, le_iInf_iff]

theorem kFunctional_lt_iff :
    C.kFunctional t x < r ↔ ∃ x₀ x₁, x₀ + x₁ = x ∧ C.N₀ x₀ + t * C.N₁ x₁ < r := by
  simp only [kFunctional_def, iInf_lt_iff, exists_prop]

/-- Each decomposition `x = x₀ + x₁` bounds `K(t, x)` by `N₀ x₀ + t N₁ x₁`. -/
theorem kFunctional_le (h : x₀ + x₁ = x) : C.kFunctional t x ≤ C.N₀ x₀ + t * C.N₁ x₁ :=
  le_kFunctional_iff.1 le_rfl x₀ x₁ h

variable (C)

theorem kFunctional_le_left (t : ℝ≥0∞) (x : V) : C.kFunctional t x ≤ C.N₀ x := by
  simpa using C.kFunctional_le (t := t) (add_zero x)

theorem kFunctional_le_right (t : ℝ≥0∞) (x : V) : C.kFunctional t x ≤ t * C.N₁ x := by
  simpa using C.kFunctional_le (t := t) (zero_add x)

@[simp]
theorem kFunctional_zero_left (x : V) : C.kFunctional 0 x = 0 :=
  nonpos_iff_eq_zero.1 <| by simpa using C.kFunctional_le_right 0 x

@[simp]
theorem kFunctional_zero_right (t : ℝ≥0∞) : C.kFunctional t 0 = 0 :=
  nonpos_iff_eq_zero.1 <| by simpa using C.kFunctional_le_left t 0

/-- The K-functional is monotone in the parameter. -/
theorem kFunctional_mono (x : V) : Monotone (C.kFunctional · x) := fun _ _ hst ↦
  le_kFunctional_iff.2 fun _ _ h ↦ (kFunctional_le h).trans (by gcongr)

/-- Changing the parameter from `s` to `t` multiplies the K-functional by at least
`min 1 (t / s)`. -/
theorem min_mul_kFunctional_le (s t : ℝ≥0∞) (x : V) :
    min 1 (t / s) * C.kFunctional s x ≤ C.kFunctional t x := by
  refine le_kFunctional_iff.2 fun x₀ x₁ h ↦ ?_
  calc min 1 (t / s) * C.kFunctional s x ≤ min 1 (t / s) * (C.N₀ x₀ + s * C.N₁ x₁) := by
        gcongr
        exact kFunctional_le h
    _ = min 1 (t / s) * C.N₀ x₀ + min 1 (t / s) * s * C.N₁ x₁ := by rw [mul_add, mul_assoc]
    _ ≤ 1 * C.N₀ x₀ + t / s * s * C.N₁ x₁ := by
        gcongr
        exacts [min_le_left _ _, min_le_right _ _]
    _ ≤ C.N₀ x₀ + t * C.N₁ x₁ := by
        rw [one_mul]
        gcongr
        exact ENNReal.mul_le_of_le_div le_rfl

variable {C} in
/-- Couples with comparable quasi-norms have comparable K-functionals. -/
theorem kFunctional_le_mul_kFunctional {C' : QuasiCouple 𝕜 V} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h₀ : ∀ x, C.N₀ x ≤ c * C'.N₀ x) (h₁ : ∀ x, C.N₁ x ≤ c * C'.N₁ x) (t : ℝ≥0∞) (x : V) :
    C.kFunctional t x ≤ c * C'.kFunctional t x := by
  refine (le_mul_kFunctional_iff hc).2 fun x₀ x₁ h ↦ (kFunctional_le h).trans ?_
  calc C.N₀ x₀ + t * C.N₁ x₁ ≤ c * C'.N₀ x₀ + t * (c * C'.N₁ x₁) := by
        gcongr
        exacts [h₀ x₀, h₁ x₁]
    _ = _ := by ring

private theorem kFunctional_smul_le (t : ℝ≥0∞) (c : 𝕜) (x : V) :
    C.kFunctional t (c • x) ≤ ‖c‖ₑ * C.kFunctional t x := by
  refine (le_mul_kFunctional_iff eNorm_ne_top).2 fun x₀ x₁ h ↦ ?_
  refine (kFunctional_le (x₀ := c • x₀) (x₁ := c • x₁) (by rw [← smul_add, h])).trans_eq ?_
  simp only [QuasiENorm.map_smul_eq_mul]
  ring

/-- The K-functional is homogeneous. -/
@[simp]
theorem kFunctional_smul (t : ℝ≥0∞) (c : 𝕜) (x : V) :
    C.kFunctional t (c • x) = ‖c‖ₑ * C.kFunctional t x :=
  map_smul_eq_eNorm_mul_of_le (C.kFunctional_smul_le t) c x

@[simp]
theorem kFunctional_neg (t : ℝ≥0∞) (x : V) : C.kFunctional t (-x) = C.kFunctional t x := by
  simpa using C.kFunctional_smul t (-1 : 𝕜) x

/-- The quasi-triangle inequality of the K-functional, with the larger of the two quasi-triangle
constants of the couple. -/
theorem kFunctional_add_le (t : ℝ≥0∞) (x y : V) :
    C.kFunctional t (x + y) ≤
      (max C.N₀.K C.N₁.K : ℝ≥0) * (C.kFunctional t x + C.kFunctional t y) := by
  set K := max C.N₀.K C.N₁.K
  have hK : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (lt_max_of_lt_left C.N₀.K_pos).ne'
  simp only [C.kFunctional_def t x, C.kFunctional_def t y, ENNReal.iInf_add, ENNReal.add_iInf,
    ENNReal.mul_iInf_of_ne hK ENNReal.coe_ne_top]
  refine le_iInf fun y₀ ↦ le_iInf₂ fun y₁ hy ↦ le_iInf fun x₀ ↦ le_iInf₂ fun x₁ hx ↦ ?_
  calc C.kFunctional t (x + y) ≤ C.N₀ (x₀ + y₀) + t * C.N₁ (x₁ + y₁) :=
        kFunctional_le (by rw [← hx, ← hy]; abel)
    _ ≤ K * (C.N₀ x₀ + C.N₀ y₀) + t * (K * (C.N₁ x₁ + C.N₁ y₁)) := by
        gcongr
        · refine (C.N₀.add_le x₀ y₀).trans ?_
          gcongr
          exact le_max_left _ _
        · refine (C.N₁.add_le x₁ y₁).trans ?_
          gcongr
          exact le_max_right _ _
    _ = _ := by ring

variable {C} in
/-- A function `F` that satisfies `F (x₀ + x₁) ≤ K (N₀ x₀ + F x₁)` and is bounded by the second
quasi-norm, `F x ≤ B t N₁ x`, is at most a multiple of the K-functional at `t`. -/
theorem apply_le_mul_kFunctional {F : V → ℝ≥0∞} {K B : ℝ≥0}
    (hF : ∀ x₀ x₁, F (x₀ + x₁) ≤ K * (C.N₀ x₀ + F x₁)) (hB : ∀ x, F x ≤ B * t * C.N₁ x) (x : V) :
    F x ≤ (K * max 1 B : ℝ≥0) * C.kFunctional t x := by
  refine (le_mul_kFunctional_iff ENNReal.coe_ne_top).2 fun x₀ x₁ h ↦ ?_
  calc F x ≤ K * (C.N₀ x₀ + F x₁) := h ▸ hF x₀ x₁
    _ ≤ K * ((max 1 B : ℝ≥0) * C.N₀ x₀ + (max 1 B : ℝ≥0) * t * C.N₁ x₁) := by
        gcongr
        · exact le_mul_of_one_le_left' (by exact_mod_cast le_max_left 1 B)
        · refine (hB x₁).trans ?_
          gcongr
          exact le_max_right _ _
    _ = _ := by push_cast; ring

/-! ### The K-method -/

/-- **The K-method quasi-norm** `‖t ↦ t ^ (-θ) K(t, x)‖_{L_q(dt / t)}` of a quasi-normed couple. -/
def kMethodENorm (θ : ℝ) (q : ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * C.kFunctional (ENNReal.ofReal t) x) q multHaar

theorem kMethodENorm_def (θ : ℝ) (q : ℝ≥0∞) (x : V) :
    C.kMethodENorm θ q x = eLpNorm (fun t : ℝ ↦
      ENNReal.ofReal (t ^ (-θ)) * C.kFunctional (ENNReal.ofReal t) x) q multHaar :=
  (rfl)

/-- The integrand `t ↦ t ^ (-θ) K(t, x)` of the K-method quasi-norm is measurable. -/
theorem measurable_rpow_neg_mul_kFunctional (θ : ℝ) (x : V) :
    Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * C.kFunctional (ENNReal.ofReal t) x :=
  (measurable_id.pow_const _).ennreal_ofReal.mul
    ((C.kFunctional_mono x).comp ENNReal.ofReal_mono).measurable

/-- For the exponent `q = 0` the K-method quasi-norm vanishes, as `L_0` seminorms do. -/
@[simp]
theorem kMethodENorm_exponent_zero (θ : ℝ) (x : V) : C.kMethodENorm θ 0 x = 0 :=
  eLpNorm_exponent_zero (C.measurable_rpow_neg_mul_kFunctional θ x).aestronglyMeasurable

/-- The K-method quasi-norm is homogeneous. -/
@[simp]
theorem kMethodENorm_smul (θ : ℝ) (q : ℝ≥0∞) (c : 𝕜) (x : V) :
    C.kMethodENorm θ q (c • x) = ‖c‖ₑ * C.kMethodENorm θ q x := by
  simp only [kMethodENorm_def, kFunctional_smul, mul_left_comm _ ‖c‖ₑ]
  exact eLpNorm_const_mul_ennreal (C.measurable_rpow_neg_mul_kFunctional θ x).aestronglyMeasurable

@[simp]
theorem kMethodENorm_zero (θ : ℝ) (q : ℝ≥0∞) : C.kMethodENorm θ q 0 = 0 := by
  simpa using C.kMethodENorm_smul θ q 0 0

@[simp]
theorem kMethodENorm_neg (θ : ℝ) (q : ℝ≥0∞) (x : V) :
    C.kMethodENorm θ q (-x) = C.kMethodENorm θ q x := by
  simpa using C.kMethodENorm_smul θ q (-1) x

/-- The quasi-triangle inequality of the K-method quasi-norm: its constant is the product of that
of `L_q` and the larger one of the couple. -/
theorem kMethodENorm_add_le (θ : ℝ) (q : ℝ≥0∞) (x y : V) :
    C.kMethodENorm θ q (x + y) ≤ (max C.N₀.K C.N₁.K : ℝ≥0) * ENNReal.LpAddConst q *
      (C.kMethodENorm θ q x + C.kMethodENorm θ q y) := by
  set F : V → ℝ → ℝ≥0∞ := fun x t ↦
    ENNReal.ofReal (t ^ (-θ)) * C.kFunctional (ENNReal.ofReal t) x
  have hF (x : V) : AEStronglyMeasurable (F x) multHaar :=
    (C.measurable_rpow_neg_mul_kFunctional θ x).aestronglyMeasurable
  calc eLpNorm (F (x + y)) q multHaar
      ≤ eLpNorm (fun t ↦ (max C.N₀.K C.N₁.K : ℝ≥0) * (F x + F y) t) q multHaar := by
        refine eLpNorm_mono_eNorm (hF _) fun t ↦ ?_
        simp only [eNorm_eq_self, F, Pi.add_apply]
        refine (mul_le_mul_right (C.kFunctional_add_le _ x y) _).trans_eq ?_
        ring
    _ = (max C.N₀.K C.N₁.K : ℝ≥0) * eLpNorm (F x + F y) q multHaar :=
        eLpNorm_const_mul_ennreal ((hF x).add (hF y))
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact eLpNorm_add_le' q

/-- The **K-method quasi-norm** of a quasi-normed couple, as a quasi-norm on the ambient module.
The real interpolation space `(X₀, X₁)_{θ,q}` is its `TauCeti.QuasiENorm.finiteSubmodule`. -/
def kMethodQuasiENorm (θ : ℝ) (q : ℝ≥0∞) : QuasiENorm 𝕜 V where
  toFun := C.kMethodENorm θ q
  map_smul' := C.kMethodENorm_smul θ q
  exists_add_le' := by
    refine ⟨max C.N₀.K C.N₁.K * (ENNReal.LpAddConst q).toNNReal, fun x y ↦ ?_⟩
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top q).ne]
    exact C.kMethodENorm_add_le θ q x y

@[simp]
theorem kMethodQuasiENorm_apply (θ : ℝ) (q : ℝ≥0∞) (x : V) :
    C.kMethodQuasiENorm θ q x = C.kMethodENorm θ q x :=
  (rfl)

/-- The quasi-triangle constant of the K-method quasi-norm is at most the product of that of `L_q`
and the larger one of the couple. -/
theorem K_kMethodQuasiENorm_le (θ : ℝ) (q : ℝ≥0∞) :
    ((C.kMethodQuasiENorm θ q).K : ℝ≥0∞) ≤
      (max C.N₀.K C.N₁.K : ℝ≥0) * ENNReal.LpAddConst q :=
  (C.kMethodQuasiENorm θ q).K_le
    (one_le_mul (by exact_mod_cast C.N₀.one_le_K.trans (le_max_left _ _))
      (ENNReal.one_le_LpAddConst q))
    (C.kMethodENorm_add_le θ q)

/-! ### The K-functional is bounded by the K-method -/

/-- A weight in `L_q(dt / t)` with nonzero norm that is at most `t ^ (-θ) min 1 t`. -/
private theorem exists_weight_le (θ : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ w : ℝ → ℝ≥0∞, Measurable w ∧ (∀ t, 0 < t → w t ≤ ENNReal.ofReal (t ^ (-θ) * min 1 t)) ∧
      eLpNorm w q multHaar ≠ 0 ∧ eLpNorm w q multHaar ≠ ∞ := by
  have hw : Measurable fun t : ℝ ↦
      ENNReal.ofReal (min (t ^ (-θ)) (t ^ (-(1 / 2) : ℝ)) * min 1 t) :=
    Measurable.ennreal_ofReal (by fun_prop)
  refine ⟨_, hw, fun t ht ↦ ?_, ?_, ?_⟩
  · gcongr
    exact min_le_left _ _
  · rw [ne_eq, eLpNorm_eq_zero_iff hq]
    intro h
    obtain ⟨t, ht, hwt⟩ := (ae_pos_multHaar.and h).exists
    refine (ENNReal.ofReal_pos.2 ?_).ne' hwt
    positivity
  · have h := CompatibleCouple.kMethodConst_lt_top (θ := 1 / 2) (by norm_num) q
    rw [← CompatibleCouple.eLpNorm_ofReal_rpow_neg_mul_min_one] at h
    refine ((eLpNorm_mono_eNorm_ae hw.aestronglyMeasurable ?_).trans_lt h).ne
    filter_upwards [ae_pos_multHaar] with t ht
    simp only [eNorm_eq_self]
    gcongr
    exact min_le_right _ _

/-- `K(t, x)` is at most a multiple of `t ^ θ ‖x‖_{θ,q}`, for `q ≠ 0`. The constant depends only on
`θ` and `q`. For `t ≤ 0` the left-hand side is `K(0, x) = 0`. -/
theorem exists_kFunctional_le_mul_kMethodENorm (θ : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ D : ℝ≥0, ∀ {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
      (C : QuasiCouple 𝕜 V) (x : V) (t : ℝ),
      C.kFunctional (ENNReal.ofReal t) x ≤
        D * ENNReal.ofReal (t ^ θ) * C.kMethodENorm θ q x := by
  obtain ⟨w, hw, hwle, hw₀, hw'⟩ := exists_weight_le θ hq
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D : ℝ≥0∞) = (eLpNorm w q multHaar)⁻¹ :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨D, fun C x t ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · simp [ENNReal.ofReal_of_nonpos ht]
  have hm : Measurable fun s : ℝ ↦
      ENNReal.ofReal ((t * s) ^ (-θ)) * C.kFunctional (ENNReal.ofReal (t * s)) x :=
    (C.measurable_rpow_neg_mul_kFunctional θ x).comp (measurable_const_mul t)
  rw [hD, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hw₀) (.inl hw'),
    ← eLpNorm_const_mul_ennreal hw.aestronglyMeasurable, kMethodENorm_def,
    ← eLpNorm_comp_mul_left_multHaar
      (fun s ↦ ENNReal.ofReal (s ^ (-θ)) * C.kFunctional (ENNReal.ofReal s) x) ht,
    ← eLpNorm_const_mul_ennreal hm.aestronglyMeasurable]
  refine eLpNorm_mono_eNorm_ae (hw.const_mul _).aestronglyMeasurable ?_
  filter_upwards [ae_pos_multHaar] with s hs
  have hdiv : ENNReal.ofReal (t * s) / ENNReal.ofReal t = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_div_of_pos ht, mul_div_cancel_left₀ s ht.ne']
  have hpow : t ^ θ * (t * s) ^ (-θ) = s ^ (-θ) := by
    rw [Real.mul_rpow ht.le hs.le, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel,
      Real.rpow_zero, one_mul]
  simp only [eNorm_eq_self]
  calc C.kFunctional (ENNReal.ofReal t) x * w s
      ≤ C.kFunctional (ENNReal.ofReal t) x * ENNReal.ofReal (s ^ (-θ) * min 1 s) := by
        gcongr
        exact hwle s hs
    _ = ENNReal.ofReal (s ^ (-θ)) * (min 1 (ENNReal.ofReal (t * s) / ENNReal.ofReal t) *
          C.kFunctional (ENNReal.ofReal t) x) := by
        rw [hdiv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_min, ENNReal.ofReal_one]
        ring
    _ ≤ ENNReal.ofReal (s ^ (-θ)) * C.kFunctional (ENNReal.ofReal (t * s)) x := by
        gcongr
        exact C.min_mul_kFunctional_le _ _ x
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hpow]

/-- If `N₀ ≤ B N₁`, then `N₀ x` is at most a multiple of the K-method quasi-norm of `x`, for
`q ≠ 0`. The constant depends only on `θ`, `q`, `B` and a bound `κ₀` for the quasi-triangle constant
of `N₀`. -/
theorem exists_apply_le_mul_kMethodENorm (θ : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) (κ₀ B : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
      (C : QuasiCouple 𝕜 V), C.N₀.K ≤ κ₀ → (∀ x, C.N₀ x ≤ B * C.N₁ x) → ∀ x,
      C.N₀ x ≤ D * C.kMethodENorm θ q x := by
  obtain ⟨D, hD⟩ := exists_kFunctional_le_mul_kMethodENorm θ hq
  refine ⟨κ₀ * max 1 B * D, fun C hK hB x ↦ ?_⟩
  have h : C.N₀ x ≤ (κ₀ * max 1 B : ℝ≥0) * C.kFunctional 1 x :=
    apply_le_mul_kFunctional (fun x₀ x₁ ↦ (C.N₀.add_le x₀ x₁).trans (by gcongr))
      (by simpa using hB) x
  refine h.trans ?_
  rw [ENNReal.coe_mul _ D, mul_assoc]
  gcongr
  simpa using hD C x 1

/-! ### Comparison with a geometric sequence of samples -/

/-- The K-functional at the parameter `t ^ κ`, `κ ≥ 0`, as a function of `t : ℝ`, is monotone. -/
private theorem monotone_kFunctional_ofReal_rpow {κ : ℝ} (hκ : 0 ≤ κ) (x : V) :
    Monotone fun t : ℝ ↦ C.kFunctional (ENNReal.ofReal t ^ κ) x := fun _ _ hst ↦
  C.kFunctional_mono x (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hst) hκ)

/-- The substitution `t ↦ t ^ κ` in the K-method quasi-norm. -/
private theorem eLpNorm_kFunctional_rpow (θ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (q : ℝ≥0∞) (x : V) :
    eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(κ * θ))) *
        C.kFunctional (ENNReal.ofReal t ^ κ) x) q multHaar =
      ENNReal.ofReal |κ⁻¹| ^ (1 / q).toReal * C.kMethodENorm θ q x := by
  have hm := (C.measurable_rpow_neg_mul_kFunctional θ x).aestronglyMeasurable (μ := multHaar)
  rw [kMethodENorm_def, ← eLpNorm_comp_rpow_multHaar hm hκ q]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_pos_multHaar] with t ht
  rw [← Real.rpow_mul ht.le, mul_neg, ENNReal.ofReal_rpow_of_pos ht]

/-- The K-method quasi-norm after the substitution `t ↦ t ^ κ`, bounded by samples of the
K-functional on `(0, 1]` and by `K(t, x) ≤ N₀ x` on `(1, ∞)`. There the weight `t ^ (-κθ)` is at
most `t ^ (-σ)`. -/
private theorem rpow_mul_kMethodENorm_le {κ θ σ : ℝ} (hκ : 0 < κ) (hσ : σ ≤ κ * θ) (q : ℝ≥0∞)
    (x : V) :
    ENNReal.ofReal |κ⁻¹| ^ (1 / q).toReal * C.kMethodENorm θ q x ≤ ENNReal.LpAddConst q *
      (2 ^ |κ * θ| * ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹ * eLpNorm (fun k : ℕ ↦
          (2 : ℝ≥0∞) ^ ((k : ℝ) * (κ * θ)) * C.kFunctional (2 ^ (-((k : ℝ) * κ))) x) q count +
        C.N₀ x * eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-σ) * min 1 t)) q multHaar) := by
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-σ) * min 1 t)
  have hw : AEStronglyMeasurable w multHaar :=
    Measurable.aestronglyMeasurable (Measurable.ennreal_ofReal (by fun_prop))
  set ω : ℝ → ℝ≥0∞ := fun t ↦ C.kFunctional (ENNReal.ofReal t ^ κ) x
  have hω : Monotone ω := C.monotone_kFunctional_ofReal_rpow hκ.le x
  set F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-(κ * θ))) * ω t
  have hF : Measurable F := (measurable_id.pow_const _).ennreal_ofReal.mul hω.measurable
  have hle : ∀ᵐ t ∂multHaar,
      ‖F t‖ₑ ≤ ‖((Set.Ioc 0 1).indicator F + fun t ↦ C.N₀ x * w t) t‖ₑ := by
    filter_upwards [ae_pos_multHaar] with t ht
    simp only [eNorm_eq_self, Pi.add_apply]
    by_cases h1 : t ≤ 1
    · rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨ht, h1⟩)]
      exact le_self_add
    · refine le_add_of_le_right ?_
      have h1 : 1 ≤ t := (not_le.1 h1).le
      rw [mul_comm]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (C.kFunctional_le_left _ x)
      rw [min_eq_left h1, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hσ)
  rw [← C.eLpNorm_kFunctional_rpow θ hκ.ne' q x]
  refine (eLpNorm_mono_eNorm_ae hF.aestronglyMeasurable hle).trans ((eLpNorm_add_le' q).trans ?_)
  rw [eLpNorm_const_mul_ennreal hw,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
  gcongr
  simpa only [ω, ENNReal.ofReal_inv_two_pow_rpow]
    using hω.eLpNorm_rpow_neg_mul_multHaar_le (κ * θ) q

/-- **The K-method quasi-norm is bounded by samples of the K-functional.** For `κ, θ > 0` and every
exponent `q` there is a constant `D`, depending only on `κ`, `θ` and `q`, such that
`‖x‖_{θ,q} ≤ D (N₀ x + ‖(2^{kκθ} K(2^{-kκ}, x))_{k ≥ 0}‖_{ℓ_q})` for every quasi-normed couple. -/
theorem exists_kMethodENorm_le_mul_add_eLpNorm {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (q : ℝ≥0∞) :
    ∃ D : ℝ≥0, ∀ {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
      (C : QuasiCouple 𝕜 V) (x : V),
      C.kMethodENorm θ q x ≤ D * (C.N₀ x + eLpNorm (fun k : ℕ ↦
        (2 : ℝ≥0∞) ^ ((k : ℝ) * (κ * θ)) * C.kFunctional (2 ^ (-((k : ℝ) * κ))) x) q count) := by
  set σ := min (κ * θ) (1 / 2)
  have hσ : σ ∈ Set.Ioo 0 1 :=
    ⟨lt_min (mul_pos hκ hθ) one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one⟩
  set W := eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-σ) * min 1 t)) q multHaar with hWdef
  have hW : W ≠ ∞ := by
    rw [hWdef, CompatibleCouple.eLpNorm_ofReal_rpow_neg_mul_min_one]
    exact (CompatibleCouple.kMethodConst_lt_top hσ q).ne
  set a := ENNReal.ofReal |κ⁻¹| ^ (1 / q).toReal
  have ha₀ : a ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hκ.ne')))
    ENNReal.ofReal_ne_top).ne'
  have ha : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  set b := (2 : ℝ≥0∞) ^ |κ * θ| * ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹
  have hb : b ≠ ∞ := ENNReal.mul_ne_top (by finiteness)
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top)
  set L := ENNReal.LpAddConst q
  have hL : L ≠ ∞ := (ENNReal.LpAddConst_lt_top q).ne
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D : ℝ≥0∞) = a⁻¹ * (L * (b + W)) :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨D, fun C x ↦ ?_⟩
  set S := eLpNorm (fun k : ℕ ↦
    (2 : ℝ≥0∞) ^ ((k : ℝ) * (κ * θ)) * C.kFunctional (2 ^ (-((k : ℝ) * κ))) x) q count
  calc C.kMethodENorm θ q x = a⁻¹ * (a * C.kMethodENorm θ q x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha₀ ha, one_mul]
    _ ≤ a⁻¹ * (L * ((b + W) * S + C.N₀ x * (b + W))) := by
        refine mul_le_mul_right
          ((C.rpow_mul_kMethodENorm_le (σ := σ) hκ (min_le_left _ _) q x).trans ?_) _
        gcongr
        exacts [le_self_add, le_add_self]
    _ = D * (C.N₀ x + S) := by rw [hD]; ring

/-- **Samples of the K-functional are bounded by the K-method quasi-norm.** For `κ > 0`, every real
`θ` and every exponent `q` there is a constant `D`, depending only on `κ`, `θ` and `q`, such that
`‖(2^{kκθ} K(2^{-kκ}, x))_{k ≥ 0}‖_{ℓ_q} ≤ D ‖x‖_{θ,q}` for every quasi-normed couple. -/
theorem exists_eLpNorm_kFunctional_le_mul_kMethodENorm {κ : ℝ} (hκ : 0 < κ) (θ : ℝ)
    (q : ℝ≥0∞) :
    ∃ D : ℝ≥0, ∀ {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
      (C : QuasiCouple 𝕜 V) (x : V),
      eLpNorm (fun k : ℕ ↦
          (2 : ℝ≥0∞) ^ ((k : ℝ) * (κ * θ)) * C.kFunctional (2 ^ (-((k : ℝ) * κ))) x) q count ≤
        D * C.kMethodENorm θ q x := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, fun C x ↦ by simp [eLpNorm_exponent_zero .of_discrete]⟩
  obtain ⟨D₁, hD₁⟩ := exists_kFunctional_le_mul_kMethodENorm θ hq
  set s := κ * θ
  set a := ENNReal.ofReal |κ⁻¹| ^ (1 / q).toReal
  have ha : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  set l := ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹
  have hl₀ : l ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)) ENNReal.ofReal_ne_top).ne'
  have hl : l ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top
  set L := ENNReal.LpAddConst q
  have hL : L ≠ ∞ := (ENNReal.LpAddConst_lt_top q).ne
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D : ℝ≥0∞) = L * (D₁ + l⁻¹ * (2 ^ |s| * a)) :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨D, fun C x ↦ ?_⟩
  set u : ℕ → ℝ≥0∞ := fun k ↦
    2 ^ ((k : ℝ) * s) * C.kFunctional (2 ^ (-((k : ℝ) * κ))) x
  have hω := C.monotone_kFunctional_ofReal_rpow hκ.le x
  have htail : l * eLpNorm (fun k ↦ u (k + 1)) q count ≤ 2 ^ |s| * (a * C.kMethodENorm θ q x) := by
    have h := hω.ofReal_rpow_mul_eLpNorm_count_succ_le_eLpNorm_rpow_neg_mul_multHaar s q
    simp only [ENNReal.ofReal_inv_two_pow_rpow, ← Nat.cast_add_one] at h
    refine h.trans ?_
    rw [← C.eLpNorm_kFunctional_rpow θ hκ.ne' q x]
    exact mul_le_mul_right (eLpNorm_mono_measure _ restrict_le_self) _
  calc eLpNorm u q count ≤ L * (‖u 0‖ₑ + eLpNorm (fun k ↦ u (k + 1)) q count) :=
        eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ u q
    _ ≤ L * (D₁ * C.kMethodENorm θ q x + l⁻¹ * (2 ^ |s| * (a * C.kMethodENorm θ q x))) := by
        gcongr
        · simpa [u] using hD₁ C x 1
        · rwa [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hl₀) (.inl hl), mul_comm]
    _ = D * C.kMethodENorm θ q x := by rw [hD]; ring

end QuasiCouple

end TauCeti
