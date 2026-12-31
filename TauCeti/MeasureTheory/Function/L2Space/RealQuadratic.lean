/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Real square-integrable functions: affine combinations and second-moment comparisons

For real functions `f` and `g` in `L²(μ)`, the second moment of `f + t g` is a quadratic
polynomial in `t`. If `t = 0` minimises it, then `f` and `g` are orthogonal: this is the
variational form of the normal equations of a least-squares problem. Comparing these quadratics
under two measures gives Cleveland's inequality and ratio bounds, used for prediction under a
misspecified second-order structure. Finite affine combinations and their residuals remain in
`L²` under a finite measure; the closure lemmas here supply such lines in applications.

## Main results

* `MeasureTheory.MemLp.integral_add_const_mul_sq`:
  `∫ (f + t g)² = ∫ f² + 2 t ∫ f g + t² ∫ g²`.
* `MeasureTheory.MemLp.two_mul_mul_integral_norm_mul_norm_le`: the weighted
  arithmetic-geometric mean inequality `2 t ∫ ‖f‖ ‖g‖ ≤ t² ∫ ‖f‖² + ∫ ‖g‖²`.
* `MeasureTheory.MemLp.integral_mul_eq_zero_of_forall_integral_sq_le`: if
  `∫ f² ≤ ∫ (f + t g)²` for every `t`, then `∫ f g = 0`.
* `MeasureTheory.MemLp.four_mul_mul_mul_integral_sq_le`: Cleveland's inequality for two
  comparable second moments.
* `MeasureTheory.MemLp.integral_add_sq_div_bounds`: Pythagoras and the corresponding ratio
  bounds, assuming `0 < a` and `0 < ∫ ω, e ω ^ 2 ∂P₀`.
* `TauCeti.memLp_const_add_sum_mul`, `TauCeti.memLp_sub_sub_sum_mul`: square integrability
  of finite affine combinations and their residuals under a finite measure.

The expansion and comparison bounds are adapted from `MSSS/Geostatistics/Equivalence.lean`
in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), following Stein, *Interpolation of Spatial Data*,
§3.2, Theorem 1, pp. 60–61.
-/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- The second moment of `f + t g`, for real `f` and `g` in `L²`, is the quadratic polynomial
`∫ f² + 2 t ∫ f g + t² ∫ g²` in `t`. -/
theorem MemLp.integral_add_const_mul_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (t : ℝ) :
    ∫ x, (f x + t * g x) ^ 2 ∂μ =
      ∫ x, f x ^ 2 ∂μ + 2 * t * ∫ x, f x * g x ∂μ + t ^ 2 * ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  calc ∫ x, (f x + t * g x) ^ 2 ∂μ
      = ∫ x, (f x ^ 2 + 2 * t * (f x * g x) + t ^ 2 * g x ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ = _ := by
        rw [integral_add (f := fun x ↦ f x ^ 2 + 2 * t * (f x * g x))
          (hf.integrable_sq.add (hfg.const_mul (2 * t))) (hg.integrable_sq.const_mul (t ^ 2)),
          integral_add hf.integrable_sq (hfg.const_mul (2 * t)), integral_const_mul,
          integral_const_mul]

/-- **The weighted arithmetic-geometric mean inequality for square-integrable functions**:
`2 t ∫ ‖f‖ ‖g‖ ≤ t² ∫ ‖f‖² + ∫ ‖g‖²`. -/
theorem MemLp.two_mul_mul_integral_norm_mul_norm_le {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {f : α → F} {g : α → G} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (t : ℝ) :
    2 * t * ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ t ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h := hg.norm.integral_add_const_mul_sq hf.norm (-t)
  have h0 : 0 ≤ ∫ x, (‖g x‖ + -t * ‖f x‖) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  simp only [mul_comm ‖g _‖] at h
  linarith

/-- If `V` and `D` have the same moment against `V - Q`, then `V` approximates `D` at least
as well as `Q` in `L²(μ)`. -/
theorem MemLp.integral_sub_sq_le_of_integral_mul_sub_eq {D V Q : α → ℝ}
    (hD : MemLp D 2 μ) (hV : MemLp V 2 μ) (hQ : MemLp Q 2 μ)
    (horth : ∫ x, V x * (V x - Q x) ∂μ = ∫ x, D x * (V x - Q x) ∂μ) :
    ∫ x, (D x - V x) ^ 2 ∂μ ≤ ∫ x, (D x - Q x) ^ 2 ∂μ := by
  have hd := hV.sub hQ
  have h0 : ∫ x, (D x - V x) * (V x - Q x) ∂μ = 0 := by
    simp only [sub_mul (D _)]
    rw [integral_sub (f := fun x ↦ D x * (V x - Q x)) (g := fun x ↦ V x * (V x - Q x))
      (hD.integrable_mul hd) (hV.integrable_mul hd), horth, sub_self]
  have h := (hD.sub hV).integral_add_const_mul_sq hd 1
  simp only [Pi.sub_apply, one_mul, sub_add_sub_cancel, h0, mul_zero, add_zero, one_pow] at h
  rw [h]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- If `t = 0` minimises the second moment of `f + t g`, for real `f` and `g` in `L²`, then
`f` and `g` are orthogonal. -/
theorem MemLp.integral_mul_eq_zero_of_forall_integral_sq_le (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (h : ∀ t : ℝ, ∫ x, f x ^ 2 ∂μ ≤ ∫ x, (f x + t * g x) ^ 2 ∂μ) :
    ∫ x, f x * g x ∂μ = 0 := by
  have hmin (t : ℝ) : 0 ≤ (∫ x, g x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t + 0 := by
    have ht := h t
    rw [hf.integral_add_const_mul_sq hg] at ht
    linarith
  have hd := discrim_le_zero hmin
  rw [discrim, mul_zero, sub_zero] at hd
  exact (mul_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    (le_antisymm hd (sq_nonneg _)))).resolve_left two_ne_zero

variable {Ω : Type*} [MeasurableSpace Ω] {P₀ P₁ : Measure Ω}

/-- **Cleveland's inequality.** Let `e` and `d` be square integrable under `P₀` and `P₁`, with
`e ⊥ d` under `P₀` and `e + d ⊥ d` under `P₁`. If the second moments under `P₁` of the functions
`e + t d` lie between `a` and `b` times those under `P₀`, then
`4 a b E₀ d² ≤ (b − a)² E₀ e²`. -/
theorem MemLp.four_mul_mul_mul_integral_sq_le {e d : Ω → ℝ} (he₀ : MemLp e 2 P₀)
    (he₁ : MemLp e 2 P₁)
    (hd₀ : MemLp d 2 P₀) (hd₁ : MemLp d 2 P₁) (hor₀ : ∫ ω, e ω * d ω ∂P₀ = 0)
    (hor₁ : ∫ ω, (e ω + d ω) * d ω ∂P₁ = 0) {a b : ℝ}
    (hcomp : ∀ t : ℝ,
      a * ∫ ω, (e ω + t * d ω) ^ 2 ∂P₀ ≤ ∫ ω, (e ω + t * d ω) ^ 2 ∂P₁ ∧
        ∫ ω, (e ω + t * d ω) ^ 2 ∂P₁ ≤ b * ∫ ω, (e ω + t * d ω) ^ 2 ∂P₀) :
    4 * a * b * ∫ ω, d ω ^ 2 ∂P₀ ≤ (b - a) ^ 2 * ∫ ω, e ω ^ 2 ∂P₀ := by
  rcases (integral_nonneg fun ω ↦ sq_nonneg (d ω) : 0 ≤ ∫ ω, d ω ^ 2 ∂P₀).eq_or_lt with hD0 | hD
  · rw [← hD0, mul_zero]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hcross : ∫ ω, e ω * d ω ∂P₁ = -∫ ω, d ω ^ 2 ∂P₁ := by
      have hsum : ∫ ω, (e ω + d ω) * d ω ∂P₁ = ∫ ω, e ω * d ω ∂P₁ + ∫ ω, d ω ^ 2 ∂P₁ := by
        have hed : Integrable (fun ω ↦ e ω * d ω) P₁ := he₁.integrable_mul hd₁
        rw [← integral_add hed hd₁.integrable_sq]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      linarith
    refine TauCeti.four_mul_mul_mul_le_sq_sub_mul_of_forall_quadratic_le (α := ∫ ω, e ω ^ 2 ∂P₁)
      (β := ∫ ω, d ω ^ 2 ∂P₁) hD fun t ↦ ?_
    have ht := hcomp t
    rw [he₀.integral_add_const_mul_sq hd₀, he₁.integral_add_const_mul_sq hd₁, hor₀, hcross]
      at ht
    constructor <;> linarith [ht.1, ht.2]

/-- **Pythagoras, Cleveland's bound and the presumed-error bounds**, for functions `e` and `d`
square integrable under `P₀` and `P₁` with `e ⊥ d` under `P₀` and `e + d ⊥ d` under `P₁`. If the
second moments under `P₁` of the functions `e + t d` lie between `a` and `b` times those under
`P₀`, with `a > 0`, and `E₀ e² > 0`, then
`1 ≤ E₀ (e + d)² / E₀ e² = 1 + E₀ d² / E₀ e² ≤ 1 + (b − a)² / (4ab)` and
`a ≤ E₁ (e + d)² / E₀ (e + d)² ≤ b`. -/
theorem MemLp.integral_add_sq_div_bounds {e d : Ω → ℝ} (he₀ : MemLp e 2 P₀) (he₁ : MemLp e 2 P₁)
    (hd₀ : MemLp d 2 P₀) (hd₁ : MemLp d 2 P₁) (hor₀ : ∫ ω, e ω * d ω ∂P₀ = 0)
    (hor₁ : ∫ ω, (e ω + d ω) * d ω ∂P₁ = 0) {a b : ℝ} (ha : 0 < a)
    (hQ : 0 < ∫ ω, e ω ^ 2 ∂P₀)
    (hcomp : ∀ t : ℝ,
      a * ∫ ω, (e ω + t * d ω) ^ 2 ∂P₀ ≤ ∫ ω, (e ω + t * d ω) ^ 2 ∂P₁ ∧
        ∫ ω, (e ω + t * d ω) ^ 2 ∂P₁ ≤ b * ∫ ω, (e ω + t * d ω) ^ 2 ∂P₀) :
    1 ≤ (∫ ω, (e ω + d ω) ^ 2 ∂P₀) / ∫ ω, e ω ^ 2 ∂P₀ ∧
      (∫ ω, (e ω + d ω) ^ 2 ∂P₀) / (∫ ω, e ω ^ 2 ∂P₀) =
        1 + (∫ ω, d ω ^ 2 ∂P₀) / ∫ ω, e ω ^ 2 ∂P₀ ∧
      (∫ ω, (e ω + d ω) ^ 2 ∂P₀) / (∫ ω, e ω ^ 2 ∂P₀) ≤ 1 + (b - a) ^ 2 / (4 * a * b) ∧
      a ≤ (∫ ω, (e ω + d ω) ^ 2 ∂P₁) / ∫ ω, (e ω + d ω) ^ 2 ∂P₀ ∧
      (∫ ω, (e ω + d ω) ^ 2 ∂P₁) / (∫ ω, (e ω + d ω) ^ 2 ∂P₀) ≤ b := by
  have hD : 0 ≤ ∫ ω, d ω ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsplit : ∫ ω, (e ω + d ω) ^ 2 ∂P₀ = ∫ ω, e ω ^ 2 ∂P₀ + ∫ ω, d ω ^ 2 ∂P₀ := by
    have h1 := he₀.integral_add_const_mul_sq hd₀ 1
    simpa only [one_mul, hor₀, mul_zero, add_zero, one_pow] using h1
  have hcmp := hcomp 1
  simp only [one_mul] at hcmp
  have hE : 0 < ∫ ω, (e ω + d ω) ^ 2 ∂P₀ := by
    rw [hsplit]
    exact add_pos_of_pos_of_nonneg hQ hD
  have hb : 0 < b :=
    (mul_pos_iff_of_pos_right hE).1 ((mul_pos ha hE).trans_le (hcmp.1.trans hcmp.2))
  have hbound := he₀.four_mul_mul_mul_integral_sq_le he₁ hd₀ hd₁ hor₀ hor₁ hcomp
  have hratio : (∫ ω, d ω ^ 2 ∂P₀) / (∫ ω, e ω ^ 2 ∂P₀) ≤ (b - a) ^ 2 / (4 * a * b) :=
    (div_le_div_iff₀ hQ (by positivity)).2 (by linarith)
  refine ⟨(le_div_iff₀ hQ).2 ?_, ?_, ?_, (le_div_iff₀ hE).2 hcmp.1, (div_le_iff₀ hE).2 hcmp.2⟩
  · rw [hsplit, one_mul]
    exact le_add_of_nonneg_right hD
  · rw [hsplit, add_div, div_self hQ.ne']
  · rw [hsplit, add_div, div_self hQ.ne']
    linarith

end MeasureTheory

namespace TauCeti

open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]

/-- A finite affine combination of square-integrable real functions is square integrable
under a finite measure. -/
theorem memLp_const_add_sum_mul {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    (c : ℝ) (w : ι → ℝ) : MemLp (fun ω ↦ c + ∑ i, w i * Y i ω) 2 P :=
  (memLp_const c).add (memLp_finsetSum Finset.univ fun i _ ↦ (hY i).const_mul (w i))

/-- The residual `ψ − c − ∑ wᵢ Yᵢ` of square-integrable real functions is square integrable
under a finite measure. -/
theorem memLp_sub_sub_sum_mul {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 P) (c : ℝ) (w : ι → ℝ) :
    MemLp (fun ω ↦ ψ ω - c - ∑ i, w i * Y i ω) 2 P := by
  convert hψ.sub (memLp_const_add_sum_mul hY c w) using 1
  ext ω
  exact (sub_add_eq_sub_sub _ _ _).symm

end TauCeti
