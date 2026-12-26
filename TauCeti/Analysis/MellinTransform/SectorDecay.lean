/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Exponential decay of Mellin transforms on vertical lines

Let `0 < α, β ≤ π` and let `F` be holomorphic on the sector `-α < arg z < β`, with power bounds
`O(|z| ^ (-a - δ))` at `0` and `O(|z| ^ (-b + δ))` at `∞` on every closed subsector and for every
`δ > 0`. Then the Mellin integral of `f = F` on `(0, ∞)` may be taken along any ray `arg z = η`
with `-α < η < β`: in the variable `u = -log z` a truncated sector is a rectangle, Cauchy's theorem
on rectangles applies to `u ↦ e^{-s u} F(e^{-u})`, and the vertical sides vanish in the limit by
the power bounds. On that ray `|z ^ (s - 1)| = |z| ^ (σ - 1) e^{-τ η}`, which gives exponential
decay of `mellin f (σ + τ i)` as `τ → ±∞`, uniformly on closed substrips.

## Main results

* `TauCeti.mellin_eq_integral_argRay`: the Mellin integral along a rotated ray.
* `TauCeti.integrable_mellin_argRay`: the integrand along the rotated ray is integrable.
* `TauCeti.norm_mellin_le_argRay`: the resulting bound `‖𝓜f(s)‖ ≤ e^{-τ η} ∫ e^{-σ u} ‖F‖ du`.
* `TauCeti.isBigO_mellin_of_differentiableOn_sector`: `𝓜f(σ + iτ) = O(e^{-(β - ε) τ})` as
  `τ → +∞` and `O(e^{(α - ε) τ})` as `τ → -∞`, uniformly for `σ` in a closed substrip.
* `Complex.isOpen_setOf_ne_zero_and_neg_lt_arg_and_arg_lt`: the punctured open sector
  `-α < arg z < β` is open for `β ≤ π`.
* `Complex.arg_exp_ofReal_add_ofReal_mul_I`: `arg (exp (x + y i)) = y` for `y ∈ (-π, π]`.

The file is adapted from B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>), file `SFIT/Mellin/RayRotation.lean`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, Lemma 3.2 and the examples following it, pp. 85–86.
-/

public section

open Set MeasureTheory Complex Filter Topology Asymptotics
open scoped Interval

namespace TauCeti

/-- The punctured open sector `-α < arg z < β` is open when `β ≤ π`. -/
theorem _root_.Complex.isOpen_setOf_ne_zero_and_neg_lt_arg_and_arg_lt (α : ℝ) {β : ℝ}
    (hβ : β ≤ Real.pi) : IsOpen {z : ℂ | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β} := by
  refine isOpen_iff_eventually.2 fun z0 hz0 => ?_
  have hslit : z0 ∈ slitPlane :=
    mem_slitPlane_iff_arg.2 ⟨(lt_of_lt_of_le hz0.2.2 hβ).ne, hz0.1⟩
  filter_upwards [(continuousAt_arg hslit).eventually (eventually_gt_nhds hz0.2.1),
    (continuousAt_arg hslit).eventually (eventually_lt_nhds hz0.2.2),
    eventually_ne_nhds hz0.1] with z hlo hhi hne
  exact ⟨hne, hlo, hhi⟩

/-- `arg (exp (x + y I)) = y` for `y ∈ (-π, π]`. -/
theorem _root_.Complex.arg_exp_ofReal_add_ofReal_mul_I {x y : ℝ} (hy : y ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp (↑x + ↑y * I)) = y := by
  rw [arg_exp]
  have him : (↑x + ↑y * I).im = y := by simp
  rw [him, toIocMod_eq_self]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  exact hy

/-- Modulus of `exp(-s (u - η I))`. -/
private theorem norm_exp_neg_mul_sub_I (s : ℂ) (u η : ℝ) :
    ‖exp (-s * (↑u - η * I))‖ = Real.exp (-s.re * u - s.im * η) := by
  rw [norm_exp]
  congr 1
  rw [← re_add_im s]
  simp only [sub_eq_add_neg, neg_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, neg_re, neg_im,
    mul_zero, mul_one, add_zero, zero_add]
  ring

/-- An interval `[σ₁, σ₂]` with `a < σ₁` and `σ₂ < b` keeps a margin `δ > 0` from `a` and `b`. -/
private theorem exists_margin {a b σ₁ σ₂ : ℝ} (ha : a < σ₁) (hb : σ₂ < b) :
    ∃ δ > 0, a + δ < σ₁ ∧ σ₂ < b - δ := by
  have h₁ := min_le_left (σ₁ - a) (b - σ₂)
  have h₂ := min_le_right (σ₁ - a) (b - σ₂)
  have h₃ : 0 < min (σ₁ - a) (b - σ₂) := lt_min (by linarith) (by linarith)
  exact ⟨min (σ₁ - a) (b - σ₂) / 2, by linarith, by linarith, by linarith⟩

/-- On a closed subsector, an `O(|z| ^ p)` bound as `z → 0` holds on a punctured ball. -/
private theorem exists_forall_norm_le_of_isBigO_argSector_nhds {F : ℂ → ℂ} {p α' β' : ℝ}
    (hO : F =O[𝓝[≠] 0 ⊓ 𝓟 {z : ℂ | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ p) :
    ∃ C, 0 ≤ C ∧ ∃ ε > 0, ∀ z, z ≠ 0 → ‖z‖ < ε → -α' ≤ z.arg → z.arg ≤ β' →
      ‖F z‖ ≤ C * ‖z‖ ^ p := by
  obtain ⟨C₀, hC₀⟩ := hO.bound
  rw [eventually_inf_principal, eventually_nhdsWithin_iff] at hC₀
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.mp hC₀
  refine ⟨max C₀ 0, le_max_right _ _, ε, hε, fun z hz0 hzn harg₁ harg₂ => ?_⟩
  have hzball : z ∈ Metric.ball 0 ε := by rwa [Metric.mem_ball, dist_zero_right]
  have hle := hε' z hzball hz0 ⟨harg₁, harg₂⟩
  have hr : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_rpow_of_nonneg (norm_nonneg z), Real.norm_of_nonneg (norm_nonneg z)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

/-- On a closed subsector, an `O(|z| ^ p)` bound as `z → ∞` holds outside a ball. -/
private theorem exists_forall_norm_le_of_isBigO_argSector_cobounded {F : ℂ → ℂ} {p α' β' : ℝ}
    (hO : F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | -α' ≤ z.arg ∧ z.arg ≤ β'}]
      fun z => ‖z‖ ^ p) :
    ∃ C, 0 ≤ C ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → -α' ≤ z.arg → z.arg ≤ β' →
      ‖F z‖ ≤ C * ‖z‖ ^ p := by
  obtain ⟨C₀, hC₀⟩ := hO.bound
  rw [eventually_inf_principal] at hC₀
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hC₀
  refine ⟨max C₀ 0, le_max_right _ _, R, fun z hz harg₁ harg₂ => ?_⟩
  have hle := hR hz ⟨harg₁, harg₂⟩
  have hr : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_rpow_of_nonneg (norm_nonneg z), Real.norm_of_nonneg (norm_nonneg z)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

/-- An angle strictly above `β - ε` and strictly inside `(0, β)`. -/
private theorem exists_angle_Ioo_of_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ θ : ℝ, β - ε < θ ∧ 0 < θ ∧ θ < β := by
  have h₁ := min_le_left ε β
  have h₂ := min_le_right ε β
  have h₃ : 0 < min ε β := lt_min hε hβ
  exact ⟨β - min ε β / 2, by linarith, by linarith, by linarith⟩

/-- Closed bounds `-α' ≤ -y ≤ β'` for `y` between `0` and `-η`, strictly inside `(-α, β)`. -/
private theorem exists_argBounds_uIcc {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hηα : -α < η)
    (hηβ : η < β) :
    ∃ α' β', α' < α ∧ β' < β ∧ ∀ y ∈ [[(0 : ℝ), -η]], -α' ≤ -y ∧ -y ≤ β' := by
  have h₁ := le_max_left 0 (-η)
  have h₂ := le_max_right 0 (-η)
  have h₃ := le_max_left 0 η
  have h₄ := le_max_right 0 η
  have h₅ : max 0 (-η) < α := max_lt hα (by linarith)
  have h₆ : max 0 η < β := max_lt hβ hηβ
  refine ⟨(α + max 0 (-η)) / 2, (β + max 0 η) / 2, by linarith, by linarith, fun y hy => ?_⟩
  rcases mem_uIcc.1 hy with h | h <;> constructor <;> linarith [h.1, h.2]

/-- An angle of the open sector `-α < η < β`, with `α, β ≤ π`, lies in `(-π, π]`. -/
private theorem mem_Ioc_of_sector {α β η : ℝ} (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) : η ∈ Ioc (-Real.pi) Real.pi :=
  ⟨by linarith, by linarith⟩

/-- The point `exp(-u + η I)` has argument `η` for `η ∈ (-π, π]`. -/
private theorem arg_exp_neg_add_mul_I {u η : ℝ} (hη : η ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp (-↑u + η * I)) = η := by
  simpa using arg_exp_ofReal_add_ofReal_mul_I (x := -u) hη

/-- `u ↦ F(exp(-u + η I))` is continuous when the ray lies in the open sector. -/
private theorem continuous_comp_exp_neg_add_mul_I {F : ℂ → ℂ} {α β η : ℝ} (hαπ : α ≤ Real.pi)
    (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    Continuous fun u : ℝ => F (exp (-↑u + η * I)) := by
  refine hF.continuousOn.comp_continuous (by fun_prop) fun u => ?_
  have harg := arg_exp_neg_add_mul_I (u := u) (mem_Ioc_of_sector hαπ hβπ hηα hηβ)
  exact ⟨exp_ne_zero _, harg.symm ▸ hηα, harg.symm ▸ hηβ⟩

/-- Factor `exp(A) (C exp(B))` once the exponents add. -/
private theorem mul_exp_linear {C A B X Y : ℝ} (h : A + B = X + Y) :
    Real.exp A * (C * Real.exp B) = C * Real.exp X * Real.exp Y := by
  calc Real.exp A * (C * Real.exp B)
      = C * Real.exp (A + B) := by rw [mul_left_comm, ← Real.exp_add]
    _ = C * Real.exp (X + Y) := by rw [h]
    _ = C * Real.exp X * Real.exp Y := by rw [Real.exp_add, ← mul_assoc]

/-- Modulus of a point on the ray of argument `η`. -/
private theorem norm_exp_neg_add_mul_I (u η : ℝ) : ‖exp (-↑u + η * I)‖ = Real.exp (-u) := by
  rw [norm_exp]
  congr 1
  simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, I_re, I_im]

/-- Modulus of `exp(-(u + y I))`. -/
private theorem norm_exp_neg_ofReal_add_I (u y : ℝ) :
    ‖exp (-(↑u + y * I))‖ = Real.exp (-u) := by
  rw [norm_exp]
  congr 1
  simp

/-- `arg(exp(-(u + y I))) = -y` for `-y ∈ (-π, π]`. -/
private theorem arg_exp_neg_ofReal_add_I {u y : ℝ} (hy : -y ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp (-(↑u + y * I))) = -y := by
  have hEq : -(↑u + y * I) = ↑(-u) + ↑(-y) * I := by
    apply Complex.ext <;> simp
  rw [hEq]
  exact arg_exp_ofReal_add_ofReal_mul_I hy

/-- Modulus of `exp(-s (u + y I))`. -/
private theorem norm_exp_neg_mul_add_I (s : ℂ) (u y : ℝ) :
    ‖exp (-s * (↑u + y * I))‖ = Real.exp (-s.re * u + s.im * y) := by
  rw [norm_exp]
  congr 1
  rw [← re_add_im s]
  simp only [neg_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, neg_re, mul_zero, mul_one, zero_add]
  ring

/-- On a vertical side, `‖exp(-s (u + y I))‖ ≤ exp(-σ u + |τ| |η|)` for `y` between `0` and `-η`. -/
private theorem norm_exp_neg_mul_add_I_le (s : ℂ) (u : ℝ) {η y : ℝ} (hy : y ∈ Ι (0 : ℝ) (-η)) :
    ‖exp (-s * (↑u + y * I))‖ ≤ Real.exp (-s.re * u + |s.im| * |η|) := by
  rw [norm_exp_neg_mul_add_I, Real.exp_le_exp]
  have hy' : |y| ≤ |η| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hy)
  have hτ : s.im * y ≤ |s.im| * |η| := (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hy' (abs_nonneg _)))
  linarith

/-- A vertical parameter between `0` and `-η` has argument in `(-π, π]`. -/
private theorem mem_Ioc_neg_of_mem_Ι_zero {η y : ℝ} (hη : η ∈ Ioc (-Real.pi) Real.pi)
    (hy : y ∈ Ι (0 : ℝ) (-η)) : -y ∈ Ioc (-Real.pi) Real.pi := by
  have := Real.pi_pos
  rw [mem_uIoc] at hy
  constructor <;> rcases hy with h | h <;> linarith [h.1, h.2, hη.1, hη.2]

/-- Norm of the shifted Mellin integrand. -/
private theorem norm_integrand_argRay (s : ℂ) (u η : ℝ) (F : ℂ → ℂ) :
    ‖exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))‖ =
      Real.exp (-s.im * η) *
        (Real.exp (-s.re * u) * ‖F (exp (-↑u + η * I))‖) := by
  have hE : exp (-(↑u - η * I)) = exp (-↑u + η * I) := by
    congr 1
    apply Complex.ext <;> simp
  have hsplit : -s.re * u - s.im * η = -s.im * η + (-s.re * u) := by ring
  rw [norm_mul, norm_exp_neg_mul_sub_I, hE, hsplit, Real.exp_add, mul_assoc]

/-- The near-zero tail on a sectorial ray is integrable. -/
private theorem integrableOn_exp_mul_norm_argRay_Ioi {F : ℂ → ℂ} {a α β σ η δ : ℝ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : a + δ < σ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ)) :
    ∃ t : ℝ, IntegrableOn (fun u : ℝ =>
      Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) (Ioi t) := by
  -- The degenerate closed subsector `arg z = η` suffices on the ray.
  have hlo : -(-η) ≤ η := (neg_neg η).le
  obtain ⟨C, _, ε, hε, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_nhds (h0 (-η) (by linarith) η hηβ δ hδ)
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  set t := -Real.log (min ε 1)
  have hcont := continuous_comp_exp_neg_add_mul_I hαπ hβπ hF hηα hηβ
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hφ : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul (continuous_norm.comp hcont)
  have hpt : ∀ u ∈ Ioi t, φ u ≤ C * Real.exp ((a + δ - σ) * u) := by
    intro u hu
    simp only [mem_Ioi] at hu
    set z := exp (-↑u + η * I)
    have hzn := norm_exp_neg_add_mul_I u η
    have harg : arg z = η := arg_exp_neg_add_mul_I (mem_Ioc_of_sector hαπ hβπ hηα hηβ)
    have hzu : ‖z‖ < ε := by
      rw [hzn]
      refine lt_of_lt_of_le ?_ (min_le_left ε 1)
      rw [← Real.exp_log hε1, Real.exp_lt_exp]
      linarith [hu]
    have hFle := hball z (exp_ne_zero _) hzu (harg.symm ▸ hlo) (harg.symm ▸ le_rfl)
    rw [hzn, ← Real.exp_mul, show -u * (-a - δ) = (a + δ) * u by ring] at hFle
    calc φ u = Real.exp (-σ * u) * ‖F z‖ := rfl
      _ ≤ Real.exp (-σ * u) * (C * Real.exp ((a + δ) * u)) :=
          mul_le_mul_of_nonneg_left hFle (Real.exp_nonneg _)
      _ = C * Real.exp ((a + δ - σ) * u) := by
          simpa [Real.exp_zero] using mul_exp_linear
            (by ring : -σ * u + (a + δ) * u = 0 + (a + δ - σ) * u)
  have hexp : Integrable (fun u => Real.exp ((a + δ - σ) * u))
      (volume.restrict (Ioi t)) := integrableOn_exp_mul_Ioi (by linarith) t
  refine ⟨t, (hexp.const_mul C).mono' hφ.aestronglyMeasurable.restrict ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := t))] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  exact hpt u hu

/-- The large-`|z|` tail on a sectorial ray is integrable. -/
private theorem integrableOn_exp_mul_norm_argRay_Iic {F : ℂ → ℂ} {b α β σ η δ : ℝ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : σ < b - δ)
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    ∃ t : ℝ, IntegrableOn (fun u : ℝ =>
      Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) (Iic t) := by
  -- The degenerate closed subsector `arg z = η` suffices on the ray.
  have hlo : -(-η) ≤ η := (neg_neg η).le
  obtain ⟨C, _, R, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_cobounded (hinf (-η) (by linarith) η hηβ δ hδ)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set t := -Real.log (max R 1)
  have hcont := continuous_comp_exp_neg_add_mul_I hαπ hβπ hF hηα hηβ
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hφ : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul (continuous_norm.comp hcont)
  have hpt : ∀ u ∈ Iic t, φ u ≤ C * Real.exp ((b - δ - σ) * u) := by
    intro u hu
    simp only [mem_Iic] at hu
    set z := exp (-↑u + η * I)
    have hzn := norm_exp_neg_add_mul_I u η
    have harg : arg z = η := arg_exp_neg_add_mul_I (mem_Ioc_of_sector hαπ hβπ hηα hηβ)
    have hge : max R 1 ≤ ‖z‖ := by
      rw [hzn, ← Real.exp_log hR1, Real.exp_le_exp]
      linarith [hu]
    have hFle := hball z (le_trans (le_max_left _ _) hge) (harg.symm ▸ hlo)
      (harg.symm ▸ le_rfl)
    rw [hzn, ← Real.exp_mul, show -u * (-b + δ) = (b - δ) * u by ring] at hFle
    calc φ u = Real.exp (-σ * u) * ‖F z‖ := rfl
      _ ≤ Real.exp (-σ * u) * (C * Real.exp ((b - δ) * u)) :=
          mul_le_mul_of_nonneg_left hFle (Real.exp_nonneg _)
      _ = C * Real.exp ((b - δ - σ) * u) := by
          simpa [Real.exp_zero] using mul_exp_linear
            (by ring : -σ * u + (b - δ) * u = 0 + (b - δ - σ) * u)
  have hexp : Integrable (fun u => Real.exp ((b - δ - σ) * u))
      (volume.restrict (Iic t)) := integrableOn_exp_mul_Iic (by linarith) t
  refine ⟨t, (hexp.const_mul C).mono' hφ.aestronglyMeasurable.restrict ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Iic (a := t))] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  exact hpt u hu

/-- `u ↦ exp(-σ u) ‖F(exp(-u + η I))‖` is integrable on `ℝ`. -/
private theorem integrable_exp_mul_norm_argRay {F : ℂ → ℂ} {a b α β σ η δ : ℝ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < σ) (hσb : σ < b - δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Integrable fun u : ℝ => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖ := by
  obtain ⟨tR, hR⟩ := integrableOn_exp_mul_norm_argRay_Ioi hαπ hβπ hF hηα hηβ hδ hσa h0
  obtain ⟨tL, hL⟩ := integrableOn_exp_mul_norm_argRay_Iic hαπ hβπ hF hηα hηβ hδ hσb hinf
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hcont : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul
      (continuous_norm.comp (continuous_comp_exp_neg_add_mul_I hαπ hβπ hF hηα hηβ))
  set uL := min tL tR
  set uR := max tL tR
  have hleft : IntegrableOn φ (Iic uL) :=
    hL.mono_set (Iic_subset_Iic.mpr (min_le_left _ _))
  have hright : IntegrableOn φ (Ioi uR) :=
    hR.mono_set ((Ioi_subset_Ioi_iff).mpr (le_max_right _ _))
  have hmid : IntegrableOn φ (Icc uL uR) := hcont.integrableOn_Icc
  have hIic : IntegrableOn φ (Iic uR) := by
    rw [← Iic_union_Icc_eq_Iic (min_le_max (a := tL) (b := tR))]
    exact hleft.union hmid
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := uR)]
  exact hIic.union hright

/-- The complex integrand on a sectorial ray is integrable, with a margin `δ`. -/
private theorem integrable_mellin_argRay_of_margin {F : ℂ → ℂ} {a b α β η δ : ℝ} {s : ℂ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < s.re) (hσb : s.re < b - δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Integrable fun u : ℝ => exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  have hR := integrable_exp_mul_norm_argRay hαπ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  have hcont : Continuous (fun u : ℝ =>
      exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))) := by
    have hFc : Continuous (fun u : ℝ => F (exp (-(↑u - η * I)))) := by
      refine (continuous_comp_exp_neg_add_mul_I hαπ hβπ hF hηα hηβ).congr fun u => ?_
      have hEq : -(↑u - η * I) = -↑u + η * I := by apply Complex.ext <;> simp
      simp [hEq]
    exact (by fun_prop : Continuous fun u : ℝ => exp (-s * (↑u - η * I))).mul hFc
  refine (hR.const_mul (Real.exp (-s.im * η))).congr' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))), norm_integrand_argRay]

/-- For `a < Re s < b` and `-α < η < β`, the Mellin integrand rotated to the ray `arg z = η`,
`u ↦ e^{-s(u - iη)} F(e^{-(u - iη)})`, is integrable. -/
theorem integrable_mellin_argRay {F : ℂ → ℂ} {a b α β η : ℝ} {s : ℂ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hσa : a < s.re) (hσb : s.re < b)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Integrable fun u : ℝ => exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  obtain ⟨δ, hδ, hσa', hσb'⟩ := exists_margin hσa hσb
  exact integrable_mellin_argRay_of_margin hαπ hβπ hF hηα hηβ hδ hσa' hσb' h0 hinf

/-- Pointwise bound on the vertical side that approaches `0`. -/
private theorem exists_norm_le_vertical_nearZero {F : ℂ → ℂ} {a α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ)) :
    ∃ C, ∃ T0 : ℝ, ∀ T ≥ T0, ∀ y ∈ Ι (0 : ℝ) (-η),
      ‖exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))‖ ≤
        C * Real.exp (-(s.re - a - δ) * T) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_uIcc hα hβ hηα hηβ
  obtain ⟨C0, _, ε, hε, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_nhds (h0 α' hα' β' hβ' δ hδ)
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  have hη := mem_Ioc_of_sector hαπ hβπ hηα hηβ
  refine ⟨C0 * Real.exp (|s.im| * |η|), -Real.log (min ε 1) + 1, fun T hT y hy => ?_⟩
  set z := exp (-(↑T + y * I))
  have hzn := norm_exp_neg_ofReal_add_I T y
  have harg := arg_exp_neg_ofReal_add_I (u := T) (mem_Ioc_neg_of_mem_Ι_zero hη hy)
  obtain ⟨hlo, hhi⟩ := hbnd y (uIoc_subset_uIcc hy)
  have hzu : ‖z‖ < ε := by
    rw [hzn]
    refine lt_of_lt_of_le ?_ (min_le_left ε 1)
    rw [← Real.exp_log hε1, Real.exp_lt_exp]
    linarith [hT]
  have hFle := hball z (exp_ne_zero _) hzu (harg.symm ▸ hlo) (harg.symm ▸ hhi)
  have hpow : ‖z‖ ^ (-a - δ) = Real.exp ((a + δ) * T) := by
    rw [hzn, ← Real.exp_mul]; congr 1; ring
  calc ‖exp (-s * (↑T + y * I)) * F z‖
      = ‖exp (-s * (↑T + y * I))‖ * ‖F z‖ := norm_mul _ _
    _ ≤ Real.exp (-s.re * T + |s.im| * |η|) * (C0 * ‖z‖ ^ (-a - δ)) :=
        mul_le_mul (norm_exp_neg_mul_add_I_le s T hy) hFle (norm_nonneg _) (Real.exp_nonneg _)
    _ = C0 * Real.exp (|s.im| * |η|) * Real.exp (-(s.re - a - δ) * T) := by
        rw [hpow]; exact mul_exp_linear (by ring)

/-- Pointwise bound on the vertical side that approaches infinity. -/
private theorem exists_norm_le_vertical_far {F : ℂ → ℂ} {b α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ)
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    ∃ C, ∃ T0 : ℝ, ∀ T ≥ T0, ∀ y ∈ Ι (0 : ℝ) (-η),
      ‖exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))‖ ≤
        C * Real.exp (-(b - δ - s.re) * T) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_uIcc hα hβ hηα hηβ
  obtain ⟨C0, _, R, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_cobounded (hinf α' hα' β' hβ' δ hδ)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη := mem_Ioc_of_sector hαπ hβπ hηα hηβ
  refine ⟨C0 * Real.exp (|s.im| * |η|), Real.log (max R 1), fun T hT y hy => ?_⟩
  set z := exp (-(↑(-T) + y * I))
  have hznT : ‖z‖ = Real.exp T := by rw [norm_exp_neg_ofReal_add_I, neg_neg]
  have harg := arg_exp_neg_ofReal_add_I (u := -T) (mem_Ioc_neg_of_mem_Ι_zero hη hy)
  obtain ⟨hlo, hhi⟩ := hbnd y (uIoc_subset_uIcc hy)
  have hge : max R 1 ≤ ‖z‖ := by
    rw [hznT, ← Real.exp_log hR1, Real.exp_le_exp]
    linarith [hT]
  have hFle := hball z (le_trans (le_max_left _ _) hge) (harg.symm ▸ hlo)
    (harg.symm ▸ hhi)
  have hpow : ‖z‖ ^ (-b + δ) = Real.exp ((-b + δ) * T) := by
    rw [hznT, ← Real.exp_mul]; congr 1; ring
  calc ‖exp (-s * (↑(-T) + y * I)) * F z‖
      = ‖exp (-s * (↑(-T) + y * I))‖ * ‖F z‖ := norm_mul _ _
    _ ≤ Real.exp (-s.re * -T + |s.im| * |η|) * (C0 * ‖z‖ ^ (-b + δ)) :=
        mul_le_mul (norm_exp_neg_mul_add_I_le s (-T) hy) hFle (norm_nonneg _)
          (Real.exp_nonneg _)
    _ = C0 * Real.exp (|s.im| * |η|) * Real.exp (-(b - δ - s.re) * T) := by
        rw [hpow]; exact mul_exp_linear (by ring)

/-- An interval integral over `[0, -η]` whose integrand is eventually bounded by `C e^{-c T}`,
with `c > 0`, tends to `0` as `T → ∞`. -/
private theorem tendsto_intervalIntegral_of_norm_le_exp {g : ℝ → ℝ → ℂ} {η c C T0 : ℝ}
    (hc : 0 < c) (hg : ∀ T ≥ T0, ∀ y ∈ Ι (0 : ℝ) (-η), ‖g T y‖ ≤ C * Real.exp (-c * T)) :
    Tendsto (fun T => ∫ y in (0 : ℝ)..(-η), g T y) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun T : ℝ => C * Real.exp (-c * T) * |-η - 0|) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    simpa [Function.comp_def, neg_mul] using (h.const_mul C).mul_const |-η - 0|
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop T0] with T hT
  exact intervalIntegral.norm_integral_le_of_norm_le_const (hg T hT)

/-- The logarithmic Mellin integrand is holomorphic on the rectangle from the real axis to the ray
of argument `η`. -/
private theorem differentiableOn_mellinSector_integrand {F : ℂ → ℂ} {α β η T : ℝ} {s : ℂ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    DifferentiableOn ℂ (fun w : ℂ => exp (-s * w) * F (exp (-w)))
      ([[-T, T]] ×ℂ [[0, -η]]) := by
  intro w hw
  rw [mem_reProdIm] at hw
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_uIcc hα hβ hηα hηβ
  obtain ⟨hlo, hhi⟩ := hbnd _ hw.2
  have hopen₁ : -α < -w.im := lt_of_lt_of_le (neg_lt_neg hα') hlo
  have hopen₂ : -w.im < β := lt_of_le_of_lt hhi hβ'
  have harg : arg (exp (-w)) = -w.im := by
    simpa using arg_exp_neg_ofReal_add_I (u := w.re) (y := w.im)
      (mem_Ioc_of_sector hαπ hβπ hopen₁ hopen₂)
  have hmem : exp (-w) ∈ {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β} :=
    ⟨exp_ne_zero _, harg.symm ▸ hopen₁, harg.symm ▸ hopen₂⟩
  have hFd := hF.differentiableAt
    ((isOpen_setOf_ne_zero_and_neg_lt_arg_and_arg_lt α hβπ).mem_nhds hmem)
  have hE : DifferentiableAt ℂ (fun w : ℂ => exp (-s * w)) w := by fun_prop
  have hN : DifferentiableAt ℂ (fun w : ℂ => exp (-w)) w := by fun_prop
  exact (hE.mul (hFd.comp w hN)).differentiableWithinAt

/-- Cauchy on the rectangle between the real axis and the ray of argument `η`. -/
private theorem integral_rect_mellinSector {F : ℂ → ℂ} {α β η T : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    (∫ x in -T..T, exp (-s * ↑x) * F (exp (-↑x))) -
        (∫ x in -T..T, exp (-s * (↑x - η * I)) * F (exp (-(↑x - η * I)))) +
        I * (∫ y in (0 : ℝ)..(-η),
          exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))) -
        I * (∫ y in (0 : ℝ)..(-η),
          exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))) = 0 := by
  have hdiff := differentiableOn_mellinSector_integrand (T := T) (s := s) hαπ hβπ hα hβ hF
    hηα hηβ
  have H := integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w => exp (-s * w) * F (exp (-w))) (-↑T) (↑T - η * I) (by simpa using hdiff)
  simpa [smul_eq_mul, sub_eq_add_neg] using H

/-- Rotating the Mellin ray, with a margin `δ` between `Re s` and the growth exponents. -/
private theorem mellin_eq_integral_argRay_of_margin {f : ℝ → ℂ} {F : ℂ → ℂ} {a b α β η δ : ℝ}
    {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < s.re) (hσb : s.re < b - δ) :
    mellin f s =
      ∫ (u : ℝ), exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  set Gre : ℝ → ℂ := fun u => exp (-s * ↑u) * F (exp (-↑u))
  set Gs : ℝ → ℂ := fun u => exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))
  set Gv : ℝ → ℝ → ℂ := fun T y => exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))
  have h0α : -α < (0 : ℝ) := neg_lt_zero.mpr hα
  have hGre : Integrable Gre := by
    simpa [Gre, sub_zero, zero_mul] using
      integrable_mellin_argRay_of_margin (s := s) hαπ hβπ hF h0α hβ hδ hσa hσb h0 hinf
  have hGs : Integrable Gs :=
    integrable_mellin_argRay_of_margin hαπ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  obtain ⟨C₀, T₀, hv0⟩ := exists_norm_le_vertical_nearZero (s := s) hα hαπ hβ hβπ hηα hηβ hδ h0
  obtain ⟨C₁, T₁, hv1⟩ := exists_norm_le_vertical_far (s := s) hα hαπ hβ hβπ hηα hηβ hδ hinf
  have hlimG := intervalIntegral_tendsto_integral hGre tendsto_neg_atTop_atBot tendsto_id
  have hlimS := intervalIntegral_tendsto_integral hGs tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ T : ℝ, (∫ x in -T..T, Gre x) =
      (∫ x in -T..T, Gs x) - I * (∫ y in (0 : ℝ)..(-η), Gv T y) +
        I * (∫ y in (0 : ℝ)..(-η), Gv (-T) y) := by
    intro T
    have H := integral_rect_mellinSector (T := T) (s := s) hα hαπ hβ hβπ hF hηα hηβ
    set A : ℂ := ∫ x in -T..T, Gre x
    set B : ℂ := ∫ x in -T..T, Gs x
    set C : ℂ := ∫ y in (0 : ℝ)..(-η), Gv T y
    set D : ℂ := ∫ y in (0 : ℝ)..(-η), Gv (-T) y
    have hring : A - (B - I * C + I * D) = A - B + I * C - I * D := by ring
    rw [← sub_eq_zero, hring]
    simpa [A, B, C, D] using H
  have hnear : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η), Gv T y) atTop (𝓝 0) :=
    tendsto_intervalIntegral_of_norm_le_exp (by linarith) hv0
  have hfar : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η), Gv (-T) y) atTop (𝓝 0) :=
    tendsto_intervalIntegral_of_norm_le_exp (by linarith) hv1
  have hlim : Tendsto (fun T : ℝ => (∫ x in -T..T, Gs x) -
      I * (∫ y in (0 : ℝ)..(-η), Gv T y) + I * (∫ y in (0 : ℝ)..(-η), Gv (-T) y))
      atTop (𝓝 (∫ u, Gs u)) := by
    simpa [smul_eq_mul] using (hlimS.sub (hnear.const_smul I)).add (hfar.const_smul I)
  have hint : (∫ u, Gre u) = ∫ u, Gs u :=
    tendsto_nhds_unique hlimG ((tendsto_congr fun T => (hrect T).symm).mp hlim)
  rw [TauCeti.mellin_eq_integral_exp_smul]
  refine Eq.trans ?_ hint
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [Gre, smul_eq_mul, hfF _ (Real.exp_pos _), ofReal_exp, ofReal_neg]

/-- Rotating the Mellin ray inside the sector does not change the integral: for
`a < Re s < b` and `-α < η < β`, `𝓜f(s) = ∫ e^{-s(u - iη)} F(e^{-(u - iη)}) du`. -/
theorem mellin_eq_integral_argRay {f : ℝ → ℂ} {F : ℂ → ℂ} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσa : a < s.re) (hσb : s.re < b) :
    mellin f s =
      ∫ (u : ℝ), exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  obtain ⟨δ, hδ, hσa', hσb'⟩ := exists_margin hσa hσb
  exact mellin_eq_integral_argRay_of_margin hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hδ hσa' hσb'

/-- Norm bound after rotating the Mellin ray. -/
theorem norm_mellin_le_argRay {f : ℝ → ℂ} {F : ℂ → ℂ} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hs : s.re ∈ Ioo a b) :
    ‖mellin f s‖ ≤ Real.exp (-s.im * η) *
      ∫ u, Real.exp (-s.re * u) * ‖F (exp (-↑u + η * I))‖ := by
  obtain ⟨δ, hδ, hσa, hσb⟩ := exists_margin hs.1 hs.2
  rw [mellin_eq_integral_argRay_of_margin hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hδ hσa hσb]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hInt := integrable_exp_mul_norm_argRay hαπ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hInt.const_mul (Real.exp (-s.im * η))) ?_
  filter_upwards with u
  rw [norm_integrand_argRay]

/-- A uniform integrable majorant for `exp(-σ u) ‖F‖` on a compact abscissa interval. -/
private theorem exists_integral_bound_argRay {F : ℂ → ℂ} {a b α β σ₁ σ₂ η : ℝ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hle : σ₁ ≤ σ₂) :
    ∃ M : ℝ, ∀ σ ∈ Icc σ₁ σ₂,
      Integrable (fun u : ℝ => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) ∧
        (∫ u, Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) ≤ M := by
  obtain ⟨δ, hδ, hσa1, hσb2⟩ :=
    exists_margin (hσ (left_mem_Icc.mpr hle)).1 (hσ (right_mem_Icc.mpr hle)).2
  have hI1 := integrable_exp_mul_norm_argRay hαπ hβπ hF hηα hηβ hδ hσa1
    (lt_of_le_of_lt hle hσb2) h0 hinf
  have hI2 := integrable_exp_mul_norm_argRay hαπ hβπ hF hηα hηβ hδ
    (lt_of_lt_of_le hσa1 hle) hσb2 h0 hinf
  set φ1 : ℝ → ℝ := fun u => Real.exp (-σ₁ * u) * ‖F (exp (-↑u + η * I))‖
  set φ2 : ℝ → ℝ := fun u => Real.exp (-σ₂ * u) * ‖F (exp (-↑u + η * I))‖
  have hSum : Integrable (φ1 + φ2) := by simpa [φ1, φ2] using hI1.add hI2
  refine ⟨∫ u, (φ1 + φ2) u, fun σ hσ' => ?_⟩
  have hInt := integrable_exp_mul_norm_argRay hαπ hβπ hF hηα hηβ hδ
    (lt_of_lt_of_le hσa1 hσ'.1) (lt_of_le_of_lt hσ'.2 hσb2) h0 hinf
  refine ⟨hInt, integral_mono hInt hSum fun u => ?_⟩
  have hexp (t : ℝ) : Real.exp (-t * u) = Real.exp (-u) ^ t := by
    rw [← Real.exp_mul, neg_mul, mul_comm, neg_mul]
  calc Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
      ≤ (Real.exp (-σ₁ * u) + Real.exp (-σ₂ * u)) * ‖F (exp (-↑u + η * I))‖ := by
        gcongr
        simpa only [hexp] using Real.rpow_le_rpow_add_rpow_of_mem_Icc (Real.exp_pos (-u)) hσ'
    _ = (φ1 + φ2) u := by simp [φ1, φ2, add_mul, Pi.add_apply]

/-- On a closed substrip, rotating the Mellin ray to angle `η` gives
`‖𝓜f(σ + iτ)‖ ≤ M e^{-τη}` uniformly. -/
private theorem exists_norm_mellin_le_exp_argRay {f : ℝ → ℂ} {F : ℂ → ℂ}
    {a b α β σ₁ σ₂ η : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hle : σ₁ ≤ σ₂) :
    ∃ M : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ τ : ℝ,
      ‖mellin f (σ + τ * I)‖ ≤ M * Real.exp (-τ * η) := by
  obtain ⟨M, hM⟩ := exists_integral_bound_argRay hαπ hβπ hF h0 hinf hηα hηβ hσ hle
  refine ⟨M, fun σ hσ' τ => ?_⟩
  have hs : ((σ : ℂ) + τ * I).re ∈ Ioo a b := by simpa using hσ hσ'
  have hN := norm_mellin_le_argRay hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hs
  have hre : ((σ : ℂ) + τ * I).re = σ := by simp
  have him : ((σ : ℂ) + τ * I).im = τ := by simp
  calc ‖mellin f (↑σ + ↑τ * I)‖
      ≤ Real.exp (-τ * η) * ∫ u, Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖ := by
        simpa [hre, him] using hN
    _ ≤ Real.exp (-τ * η) * M := mul_le_mul_of_nonneg_left (hM σ hσ').2 (Real.exp_nonneg _)
    _ = M * Real.exp (-τ * η) := mul_comm _ _

/-- A uniform bound `M e^{-τη}` with `-τη ≤ κτ` eventually along `l` gives `O(e^{κτ})`
uniformly on the substrip. -/
private theorem isBigO_mellin_of_norm_le_exp {f : ℝ → ℂ} {σ₁ σ₂ η κ M : ℝ} {l : Filter ℝ}
    (hM : ∀ σ ∈ Icc σ₁ σ₂, ∀ τ : ℝ, ‖mellin f (σ + τ * I)‖ ≤ M * Real.exp (-τ * η))
    (hl : ∀ᶠ τ in l, -τ * η ≤ κ * τ) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      =O[𝓟 (Icc σ₁ σ₂) ×ˢ l] fun p => Real.exp (κ * p.2) := by
  refine IsBigO.of_bound |M| ?_
  rw [eventually_prod_iff]
  refine ⟨fun σ => σ ∈ Icc σ₁ σ₂, eventually_principal.2 fun _ h => h, _, hl, ?_⟩
  intro σ hσ τ hτ
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (hM σ hσ τ).trans
    (mul_le_mul (le_abs_self M) (Real.exp_le_exp.2 hτ) (Real.exp_nonneg _) (abs_nonneg M))

/-- **Exponential decay on vertical lines from holomorphy in a sector.** Let `0 < α, β ≤ π`, let
`F` be holomorphic on the sector `-α < arg z < β` (with `z ≠ 0`) and equal to `f` on `(0, ∞)`, and
suppose that on every closed subsector `-α' ≤ arg z ≤ β'` with `α' < α`, `β' < β`, and for every
`δ > 0`, `F(z) = O(|z| ^ (-a - δ))` as `z → 0` and `F(z) = O(|z| ^ (-b + δ))` as `z → ∞`. Then for
`ε > 0` and `[σ₁, σ₂] ⊆ (a, b)`, uniformly in `σ ∈ [σ₁, σ₂]`,
`𝓜f(σ + iτ) = O(e^{-(β - ε) τ})` as `τ → +∞` and `𝓜f(σ + iτ) = O(e^{(α - ε) τ})` as `τ → -∞`. -/
theorem isBigO_mellin_of_differentiableOn_sector {f : ℝ → ℂ} {F : ℂ → ℂ}
    {a b α β σ₁ σ₂ ε : ℝ} (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hε : 0 < ε) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
        =O[𝓟 (Icc σ₁ σ₂) ×ˢ atTop] (fun p => Real.exp (-(β - ε) * p.2)) ∧
      (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
        =O[𝓟 (Icc σ₁ σ₂) ×ˢ atBot] (fun p => Real.exp ((α - ε) * p.2)) := by
  rcases lt_or_ge σ₂ σ₁ with hlt | hle
  · simp only [Icc_eq_empty_of_lt hlt, principal_empty, bot_prod, isBigO_bot, and_self]
  -- Rotate the ray to an angle `θ ∈ (β - ε, β)` for `τ → +∞`, to `-θ'` for `τ → -∞`.
  obtain ⟨θ, hθε, hθ0, hθβ⟩ := exists_angle_Ioo_of_pos hβ hε
  obtain ⟨θ', hθ'ε, hθ'0, hθ'α⟩ := exists_angle_Ioo_of_pos hα hε
  obtain ⟨M, hM⟩ := exists_norm_mellin_le_exp_argRay hα hαπ hβ hβπ hF hfF h0 hinf
    (by linarith) hθβ hσ hle
  obtain ⟨M', hM'⟩ := exists_norm_mellin_le_exp_argRay (η := -θ') hα hαπ hβ hβπ hF hfF h0
    hinf (by linarith) (by linarith) hσ hle
  refine ⟨isBigO_mellin_of_norm_le_exp hM ?_, isBigO_mellin_of_norm_le_exp hM' ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with τ hτ
    nlinarith
  · filter_upwards [eventually_le_atBot 0] with τ hτ
    nlinarith

end TauCeti
