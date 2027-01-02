/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Triangle

/-!
# The resolvent kernel of a Volterra equation of the second kind

For a real kernel `K` continuous on the triangle `D = {(t, s) | 0 ≤ s ≤ t ≤ T}`, the Volterra
equation of the second kind

`y(t) = g(t) + ∫₀ᵗ K(t, s) y(s) ds`, `t ∈ [0, T]`,

has exactly one continuous solution for every continuous `g`, and it is
`y(t) = g(t) + ∫₀ᵗ R(t, s) g(s) ds`. Here `R` is the resolvent kernel of `K`, the unique
continuous solution on `D` of the first resolvent equation

`R(t, s) = K(t, s) + ∫ₛᵗ K(t, v) R(v, s) dv`.

It also satisfies the second resolvent equation `R(t, s) = K(t, s) + ∫ₛᵗ R(t, v) K(v, s) dv`.

The resolvent kernel is constructed as the sum `R = ∑ Kₙ` of the iterated kernels `K₁ = K`,
`Kₙ₊₁(t, s) = ∫ₛᵗ K(t, v) Kₙ(v, s) dv`. They satisfy `|Kₙ(t, s)| ≤ Mⁿ (t - s)ⁿ⁻¹ / (n - 1)!`
for a bound `M` of `K`, so the series converges uniformly on `D` whatever the size of `K` and
`T`: no smallness condition is needed, unlike for Fredholm equations. Uniqueness, for the
resolvent kernel and for the solution, is Grönwall's inequality for the difference. The second
resolvent equation follows from the first one, associativity of the product
`(F ⋆ G)(t, s) = ∫ₛᵗ F(t, v) G(v, s) dv` (Fubini's theorem on a triangle), and uniqueness.

In the proofs a kernel on `D` is extended to a continuous kernel on the plane through a
retraction of the plane onto `D`. The integrals only involve values on `D`.

If `K` is `Cᵐ` on `D` and `g` is `Cᵐ` on `[0, T]`, the continuous solution is also `Cᵐ` there.
For positive orders, differentiation of the integral gives a diagonal term and the integral
of the first partial derivative of the kernel. For continuous `K` and `y`, the primitive
formula only requires differentiation in the first variable for `0 < s < v < T`, with
a continuous extension of this derivative to the triangle. In the lower limit, the same argument
gives `∂ₛ ∫ₛᵗ a(v) B(v, s) dv = ∫ₛᵗ a(v) ∂₂B(v, s) dv - a(s) B(s, s)`, the formula behind the
smoothness of the resolvent kernel in its second variable.

## Main definitions

* `TauCeti.volterraTriangle T`: the closed triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}`.

## Main results

* `TauCeti.exists_volterra_resolvent`: existence of the continuous resolvent kernel, with both
  resolvent equations and uniqueness.
* `TauCeti.eqOn_volterraTriangle_of_resolvent_eq`: two continuous solutions of the first
  resolvent equation agree on the triangle.
* `TauCeti.volterra_resolvent_eq_integral_mul`: a continuous solution of the first resolvent
  equation satisfies the second.
* `TauCeti.volterra_resolvent_solution`: the function `g + ∫₀ R(·, s) g(s) ds` is continuous and
  solves the Volterra equation.
* `TauCeti.volterra_existsUnique_solution`: unique solvability of the Volterra equation, with
  the solution given by the resolvent kernel.
* `TauCeti.eqOn_zero_of_eq_integral_volterra`: a continuous solution on `[a, T]` of the
  homogeneous equation `e(t) = ∫ₐᵗ K(t, v) e(v) dv` vanishes.
* `TauCeti.convex_volterraTriangle`, `TauCeti.volterraTriangle_mono`: convexity of `D` for every
  `T`, and its monotonicity in `T`.
* `TauCeti.continuousOn_integral_mul_volterra`: the Volterra product
  `(t, s) ↦ ∫ₛᵗ F(t, v) G(v, s) dv` of kernels continuous on `D` is continuous on `D`.
* `ContinuousOn.intervalIntegrable_volterra_mul`: for continuous `K` on `D` and continuous
  `y` on `[0, T]`, the product `K(t, s) y(s)` is integrable over `[0, t]` for each `t ∈ [0, T]`.
* `TauCeti.uniqueDiffOn_volterraTriangle`: uniqueness of derivatives on `D` for `T ≠ 0`.
* `TauCeti.integral_volterra_eq_primitive`: the primitive formula for a moving upper limit.
* `TauCeti.hasDerivWithinAt_integral_mul_volterra_left`: differentiation of
  `s ↦ ∫ₛᵗ a(v) B(v, s) dv` within `[0, t]`, in the lower limit and in the kernel.
* `ContDiffOn.integral_volterra_mul`: integration against a `Cᵐ` kernel gains one derivative
  up to order `m`.
* `ContDiffOn.of_volterra_eq`: a continuous solution inherits the smoothness of the data.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Definition 2.1.1 and Theorem 2.1.2, p. 56, with
  the resolvent equations (2.1.9), p. 55.
* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences 82, Springer,
  2014, Theorem 3.10, p. 41.

The construction of the resolvent kernel by iterated kernels, with the extension of the kernel
through a retraction and the factorial bound, is adapted from
`NASC/IntegralEquations/Volterra.lean` of B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>).
-/

public section

open Set MeasureTheory

namespace TauCeti

/-- The closed triangle `{(t, s) : 0 ≤ s ≤ t ≤ T}` on which a Volterra kernel lives. -/
def volterraTriangle (T : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}

@[simp]
theorem mem_volterraTriangle {T : ℝ} {p : ℝ × ℝ} :
    p ∈ volterraTriangle T ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T :=
  Iff.rfl

/-- The Volterra triangle is closed. -/
theorem isClosed_volterraTriangle (T : ℝ) : IsClosed (volterraTriangle T) :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))

/-- The Volterra triangle is compact. -/
theorem isCompact_volterraTriangle (T : ℝ) : IsCompact (volterraTriangle T) :=
  ((isCompact_Icc (a := 0) (b := T)).prod (isCompact_Icc (a := 0) (b := T))).of_isClosed_subset
    (isClosed_volterraTriangle T) fun _ hp ↦
      ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

/-- The Volterra triangle grows with `T`. -/
theorem volterraTriangle_mono : Monotone volterraTriangle :=
  fun _ _ h _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans h⟩

/-- The Volterra triangle is convex. -/
theorem convex_volterraTriangle (T : ℝ) : Convex ℝ (volterraTriangle T) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_volterraTriangle, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst]
    at hx hy ⊢
  exact ⟨convex_Ici (0 : ℝ) hx.1 hy.1 ha hb hab,
    add_le_add (smul_le_smul_of_nonneg_left hx.2.1 ha) (smul_le_smul_of_nonneg_left hy.2.1 hb),
    convex_Iic T hx.2.2 hy.2.2 ha hb hab⟩

/-- A weakly singular Volterra kernel times a function continuous on `[x, y]` is integrable
on that interval whenever `0 ≤ x ≤ y ≤ τ ≤ T`, even when `y = τ`. -/
theorem intervalIntegrable_sub_rpow_mul_volterra_mul {T α : ℝ} (hα1 : α < 1)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    {τ x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ τ) (hτ : τ ≤ T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc x y)) :
    IntervalIntegrable (fun s ↦ (τ - s) ^ (-α) * K τ s * f s) volume x y := by
  have h1 := (intervalIntegrable_sub_rpow (r := -α) (by linarith) x τ).mono_set (by
    rw [uIcc_of_le hxy, uIcc_of_le (hxy.trans hy)]
    exact Icc_subset_Icc_right hy)
  refine (h1.mul_continuousOn ?_).mul_continuousOn (by rwa [uIcc_of_le hxy])
  rw [uIcc_of_le hxy]
  exact hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
    mem_volterraTriangle.2 ⟨hx.trans hs.1, hs.2.trans hy, hτ⟩

/-- For a continuous kernel on the Volterra triangle and a continuous function `y` on
`[0, T]`, the product `K(t, s) y(s)` is integrable in `s` from zero to each `t ∈ [0, T]`. -/
theorem _root_.ContinuousOn.intervalIntegrable_volterra_mul {T : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ K t s * y s) volume 0 t := by
  simpa only [neg_zero, Real.rpow_zero, one_mul] using
    intervalIntegrable_sub_rpow_mul_volterra_mul zero_lt_one hK le_rfl ht.1 le_rfl ht.2
      (hy.mono (Icc_subset_Icc_right ht.2))

/-! ### Continuous extension of a kernel from the triangle to the plane -/

/-- The retraction of the plane onto the triangle `0 ≤ s ≤ t ≤ T`. -/
private def volterraClamp (T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (min T p.1), max 0 (min (max 0 (min T p.1)) p.2))

private theorem continuous_volterraClamp (T : ℝ) : Continuous (volterraClamp T) := by
  unfold volterraClamp
  fun_prop

private theorem volterraClamp_mem {T : ℝ} (hT : 0 ≤ T) (p : ℝ × ℝ) :
    volterraClamp T p ∈ volterraTriangle T :=
  ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _), max_le hT (min_le_left _ _)⟩

private theorem volterraClamp_eq_of_mem {T : ℝ} {p : ℝ × ℝ} (hp : p ∈ volterraTriangle T) :
    volterraClamp T p = p := by
  rw [volterraClamp, min_eq_right hp.2.2, max_eq_right (hp.1.trans hp.2.1),
    min_eq_right hp.2.1, max_eq_right hp.1]

/-- The extension of a kernel on the triangle to the plane, through the retraction. -/
private def volterraExtend (T : ℝ) (K : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  K (volterraClamp T (t, s)).1 (volterraClamp T (t, s)).2

private theorem continuous_volterraExtend {T : ℝ} (hT : 0 ≤ T) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    Continuous (Function.uncurry (volterraExtend T K)) :=
  (hK.comp_continuous (continuous_volterraClamp T) (volterraClamp_mem hT)).congr fun _ ↦ rfl

private theorem volterraExtend_eq {T : ℝ} {K : ℝ → ℝ → ℝ} {t s : ℝ}
    (hp : (t, s) ∈ volterraTriangle T) : volterraExtend T K t s = K t s := by
  rw [volterraExtend, volterraClamp_eq_of_mem hp]

private theorem integral_volterraExtend_eq {T : ℝ} {K : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, volterraExtend T K t s = ∫ s in (0 : ℝ)..t, K t s :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact volterraExtend_eq (mem_volterraTriangle.mpr ⟨hs.1, hs.2, ht.2⟩)

private theorem exists_volterraExtend_bound {T : ℝ} (hT : 0 ≤ T) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t s, ‖volterraExtend T K t s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  exact ⟨M, (norm_nonneg _).trans (hM (0, 0) ⟨le_rfl, le_rfl, hT⟩),
    fun t s ↦ hM _ (volterraClamp_mem hT (t, s))⟩

/-! ### The Volterra product of two kernels -/

/-- The Volterra product `(F ⋆ G)(t, s) = ∫ₛᵗ F(t, v) G(v, s) dv` of two kernels. -/
private noncomputable def volterraProd (F G : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∫ v in s..t, F t v * G v s

/-- The Volterra product of two continuous kernels is continuous. -/
private theorem continuous_volterraProd {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) : Continuous (Function.uncurry (volterraProd F G)) := by
  have hf : Continuous (Function.uncurry fun (p : ℝ × ℝ) (v : ℝ) ↦ F p.1 v * G v p.2) :=
    (hF.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2))).mul
      (hG.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2)))
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hf continuous_fst
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hf continuous_snd
  refine (h1.sub h2).congr fun p ↦ ?_
  have hs := (hF.uncurry_left p.1).mul (hG.uncurry_right p.2)
  exact intervalIntegral.integral_interval_sub_left (hs.intervalIntegrable _ _)
    (hs.intervalIntegrable _ _)

/-- The Volterra product of continuous kernels is associative: Fubini's theorem on the triangle
`s ≤ w ≤ v ≤ t`. -/
private theorem volterraProd_assoc {F G H : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (hH : Continuous (Function.uncurry H)) (t s : ℝ) :
    volterraProd F (volterraProd G H) t s = volterraProd (volterraProd F G) H t s := by
  have hg : Continuous (Function.uncurry fun v w : ℝ ↦ F t v * (G v w * H w s)) :=
    (hF.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (t, q.1))).mul
      (hG.mul (hH.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2, s))))
  have hswap := intervalIntegral.integral_integral_swap_triangle (c := s) (d := t)
    (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  simp only [volterraProd]
  calc ∫ v in s..t, F t v * ∫ w in s..v, G v w * H w s
      = ∫ v in s..t, ∫ w in s..v, F t v * (G v w * H w s) := by
        simp only [intervalIntegral.integral_const_mul]
    _ = ∫ w in s..t, ∫ v in w..t, F t v * (G v w * H w s) := hswap
    _ = ∫ w in s..t, (∫ v in w..t, F t v * G v w) * H w s := by
        simp only [← mul_assoc, intervalIntegral.integral_mul_const]

/-- On the triangle the Volterra product only sees the values of the kernels on the triangle. -/
private theorem volterraProd_congr {T : ℝ} {F F' G G' : ℝ → ℝ → ℝ}
    (hF : ∀ p ∈ volterraTriangle T, F p.1 p.2 = F' p.1 p.2)
    (hG : ∀ p ∈ volterraTriangle T, G p.1 p.2 = G' p.1 p.2) {t s : ℝ}
    (hp : (t, s) ∈ volterraTriangle T) : volterraProd F G t s = volterraProd F' G' t s := by
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le hp.2.1] at hv
  simp only [hF (t, v) ⟨hp.1.trans hv.1, hv.2, hp.2.2⟩, hG (v, s) ⟨hp.1, hv.1, hv.2.trans hp.2.2⟩]

/-- The first resolvent equation on the triangle passes to the extended kernels. -/
private theorem volterraExtend_eq_add_volterraProd {T : ℝ} {K R : ℝ → ℝ → ℝ}
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2)
    {p : ℝ × ℝ} (hp : p ∈ volterraTriangle T) :
    volterraExtend T R p.1 p.2 = volterraExtend T K p.1 p.2 +
      volterraProd (volterraExtend T K) (volterraExtend T R) p.1 p.2 := by
  rw [volterraExtend_eq hp, volterraExtend_eq hp, hRK p hp]
  exact congrArg (K p.1 p.2 + ·) (volterraProd_congr (fun q hq ↦ volterraExtend_eq hq)
    (fun q hq ↦ volterraExtend_eq hq) hp).symm

/-! ### Iterated kernels and their sum -/

/-- The iterated kernels `K₁ = H`, `Kₙ₊₁ = H ⋆ Kₙ` of a kernel `H`, indexed from `0`. -/
private noncomputable def volterraIterate (H : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => H
  | n + 1 => volterraProd H (volterraIterate H n)

private theorem continuous_volterraIterate {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) :
    ∀ n, Continuous (Function.uncurry (volterraIterate H n))
  | 0 => hH
  | n + 1 => continuous_volterraProd hH (continuous_volterraIterate hH n)

/-- The iterated kernels of a continuous kernel bounded by `M` satisfy
`|Kₙ₊₁(t, s)| ≤ Mⁿ⁺¹ (t - s)ⁿ / n!` for `s ≤ t`. -/
private theorem norm_volterraIterate_le {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hM0 : 0 ≤ M) (hbound : ∀ t s, ‖H t s‖ ≤ M) :
    ∀ (n : ℕ) (t s : ℝ), s ≤ t →
      ‖volterraIterate H n t s‖ ≤ M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ)
  | 0, t, s, _ => by simpa [volterraIterate] using hbound t s
  | n + 1, t, s, hst => by
    have hslice := (hH.uncurry_left t).mul ((continuous_volterraIterate hH n).uncurry_right s)
    have hmaj : Continuous fun v ↦ M ^ (n + 2) / (n.factorial : ℝ) * (v - s) ^ n := by fun_prop
    refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
    refine (intervalIntegral.integral_mono_on hst (hslice.intervalIntegrable s t).norm
      (hmaj.intervalIntegrable s t) fun v hv ↦ ?_).trans_eq ?_
    · calc ‖H t v * volterraIterate H n v s‖
          = ‖H t v‖ * ‖volterraIterate H n v s‖ := norm_mul _ _
        _ ≤ M * (M ^ (n + 1) * (v - s) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul (hbound t v) (norm_volterraIterate_le hH hM0 hbound n v s hv.1)
              (norm_nonneg _) hM0
        _ = M ^ (n + 2) / (n.factorial : ℝ) * (v - s) ^ n := by ring
    · rw [intervalIntegral.integral_const_mul]
      have h := integral_sub_const_rpow (r := (n : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) s t
      simp only [← Nat.cast_add_one, Real.rpow_natCast] at h
      rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp

/-- The sum of the iterated kernels: the resolvent kernel of `H`. -/
private noncomputable def volterraSeries (H : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∑' n, volterraIterate H n t s

private theorem summable_volterraIterate {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hM0 : 0 ≤ M) (hbound : ∀ t s, ‖H t s‖ ≤ M)
    {t s : ℝ} (hst : s ≤ t) : Summable fun n ↦ volterraIterate H n t s :=
  .of_norm_bounded ((Real.summable_pow_div_factorial (M * (t - s))).mul_left M) fun n ↦
    (norm_volterraIterate_le hH hM0 hbound n t s hst).trans_eq
      (by rw [pow_succ', mul_assoc, ← mul_pow, mul_div_assoc])

/-- The sum of the iterated kernels is continuous on the triangle. -/
private theorem continuousOn_volterraSeries {H : ℝ → ℝ → ℝ} {M : ℝ} (T : ℝ)
    (hH : Continuous (Function.uncurry H)) (hM0 : 0 ≤ M) (hbound : ∀ t s, ‖H t s‖ ≤ M) :
    ContinuousOn (Function.uncurry (volterraSeries H)) (volterraTriangle T) := by
  refine (continuousOn_tsum (fun n ↦ (continuous_volterraIterate hH n).continuousOn)
    ((Real.summable_pow_div_factorial (M * T)).mul_left M) fun n p hp ↦ ?_).congr fun p _ ↦ rfl
  calc ‖volterraIterate H n p.1 p.2‖
      ≤ M ^ (n + 1) * (p.1 - p.2) ^ n / (n.factorial : ℝ) :=
        norm_volterraIterate_le hH hM0 hbound n p.1 p.2 hp.2.1
    _ ≤ M ^ (n + 1) * T ^ n / (n.factorial : ℝ) := by
        gcongr
        · exact sub_nonneg.2 hp.2.1
        · linarith [hp.1, hp.2.2]
    _ = M * ((M * T) ^ n / (n.factorial : ℝ)) := by
        rw [pow_succ', mul_assoc, ← mul_pow, mul_div_assoc]

private theorem summable_integral_norm_volterraIterate {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hM0 : 0 ≤ M) (hbound : ∀ t s, ‖H t s‖ ≤ M)
    {t s : ℝ} (hst : s ≤ t) :
    Summable fun n ↦ ∫ v in Ioc s t, ‖H t v * volterraIterate H n v s‖ := by
  refine .of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial (M * (t - s))).mul_left ((t - s) * M ^ 2))
  have hslice := (hH.uncurry_left t).mul ((continuous_volterraIterate hH n).uncurry_right s)
  rw [← intervalIntegral.integral_of_le hst]
  refine (intervalIntegral.integral_mono_on hst (hslice.norm.intervalIntegrable s t)
    (intervalIntegrable_const (c := M * (M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ))))
    fun v hv ↦ ?_).trans_eq ?_
  · simp only [Pi.mul_apply, norm_mul]
    refine mul_le_mul (hbound t v) ((norm_volterraIterate_le hH hM0 hbound n v s hv.1).trans ?_)
      (norm_nonneg _) hM0
    gcongr
    · exact sub_nonneg.2 hv.1
    · exact hv.2
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow]
    ring

/-- **The first resolvent equation for the sum of the iterated kernels**: `R = H + H ⋆ R` at
every pair `s ≤ t`, for a bounded continuous kernel `H`. -/
private theorem volterraSeries_eq {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hM0 : 0 ≤ M) (hbound : ∀ t s, ‖H t s‖ ≤ M)
    {t s : ℝ} (hst : s ≤ t) :
    volterraSeries H t s = H t s + volterraProd H (volterraSeries H) t s := by
  have hint (n : ℕ) : IntegrableOn (fun v ↦ H t v * volterraIterate H n v s) (Ioc s t) :=
    ((hH.uncurry_left t).mul ((continuous_volterraIterate hH n).uncurry_right s)).integrableOn_Ioc
  rw [volterraSeries, (summable_volterraIterate hH hM0 hbound hst).tsum_eq_zero_add]
  refine congrArg (H t s + ·) ?_
  simp only [volterraIterate, volterraProd, volterraSeries, intervalIntegral.integral_of_le hst]
  rw [integral_tsum_of_summable_integral_norm hint
    (summable_integral_norm_volterraIterate hH hM0 hbound hst)]
  simp only [tsum_mul_left]

/-! ### Uniqueness for the homogeneous equation -/

/-- For `0 ≤ a` and `K` continuous on `volterraTriangle T`, a continuous solution on `[a, T]`
of the homogeneous Volterra equation `e(t) = ∫ₐᵗ K(t, v) e(v) dv` vanishes. -/
theorem eqOn_zero_of_eq_integral_volterra {T a : ℝ} (ha : 0 ≤ a) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc a T)) (heq : ∀ t ∈ Icc a T, e t = ∫ v in a..t, K t v * e v) :
    EqOn e 0 (Icc a T) := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  have hint : IntegrableOn (fun v ↦ ‖e v‖) (Icc a T) := he.norm.integrableOn_Icc
  have key (t : ℝ) (ht : t ∈ Icc a T) : ‖e t‖ ≤ 0 + max M 0 * ∫ v in a..t, ‖e v‖ := by
    rw [zero_add, heq t ht, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ fun v hv ↦ ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.norm (ContinuousOn.mul ?_
        (he.mono (Icc_subset_Icc_right ht.2))))
      exact hK.comp (by fun_prop : ContinuousOn (fun v : ℝ ↦ (t, v)) (Icc a t))
        fun v hv ↦ ⟨ha.trans hv.1, hv.2, ht.2⟩
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
        (hint.mono_set (Icc_subset_Icc_right ht.2))).const_mul _
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM (t, v) ⟨ha.trans hv.1, hv.2, ht.2⟩).trans (le_max_left _ _)) (norm_nonneg _)
  intro t ht
  have h := le_mul_exp_of_le_add_mul_integral hint (le_max_right M 0)
    (ae_restrict_of_forall_mem measurableSet_Icc key) ht (key t ht)
  rw [zero_mul] at h
  exact norm_le_zero_iff.1 h

/-! ### The resolvent equations -/

private theorem intervalIntegrable_volterra_mul {T : ℝ} {K Q : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hQ : ContinuousOn (Function.uncurry Q) (volterraTriangle T)) {t s : ℝ}
    (hp : (t, s) ∈ volterraTriangle T) : IntervalIntegrable (fun v ↦ K t v * Q v s) volume s t :=
  ContinuousOn.intervalIntegrable_of_Icc hp.2.1 <|
    (hK.comp (by fun_prop : ContinuousOn (fun v : ℝ ↦ (t, v)) (Icc s t))
      fun v hv ↦ ⟨hp.1.trans hv.1, hv.2, hp.2.2⟩).mul
    (hQ.comp (by fun_prop : ContinuousOn (fun v : ℝ ↦ (v, s)) (Icc s t))
      fun v hv ↦ ⟨hp.1, hv.1, hv.2.trans hp.2.2⟩)

/-- **Uniqueness of the resolvent kernel.** Two kernels continuous on the triangle that satisfy
the first resolvent equation `R(t, s) = K(t, s) + ∫ₛᵗ K(t, v) R(v, s) dv` there agree on the
triangle. -/
theorem eqOn_volterraTriangle_of_resolvent_eq {T : ℝ} {K R R' : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hR' : ContinuousOn (Function.uncurry R') (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2)
    (hRK' : ∀ p ∈ volterraTriangle T,
      R' p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R' v p.2) :
    EqOn (Function.uncurry R') (Function.uncurry R) (volterraTriangle T) := by
  rintro ⟨t, s⟩ hp
  have hmem (τ : ℝ) (hτ : τ ∈ Icc s T) : (τ, s) ∈ volterraTriangle T := ⟨hp.1, hτ.1, hτ.2⟩
  have hcol : ContinuousOn (fun τ : ℝ ↦ (τ, s)) (Icc s T) := by fun_prop
  have h0 := eqOn_zero_of_eq_integral_volterra hp.1 hK (e := fun τ ↦ R' τ s - R τ s)
    ((hR'.comp hcol hmem).sub (hR.comp hcol hmem)) fun τ hτ ↦ by
      rw [hRK' (τ, s) (hmem τ hτ), hRK (τ, s) (hmem τ hτ), add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (intervalIntegrable_volterra_mul hK hR' (hmem τ hτ))
          (intervalIntegrable_volterra_mul hK hR (hmem τ hτ))]
      simp only [mul_sub]
  exact sub_eq_zero.1 (h0 ⟨hp.2.1, hp.2.2⟩)

/-- If `R = H + H ⋆ R` on the triangle, then `Q = H + R ⋆ H` satisfies `H ⋆ Q = R ⋆ H` there. -/
private theorem volterraProd_add_volterraProd {T : ℝ} {H R : ℝ → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) (hR : Continuous (Function.uncurry R))
    (hRH : ∀ p ∈ volterraTriangle T, R p.1 p.2 = H p.1 p.2 + volterraProd H R p.1 p.2)
    {t s : ℝ} (hp : (t, s) ∈ volterraTriangle T) :
    volterraProd H (fun t s ↦ H t s + volterraProd R H t s) t s = volterraProd R H t s := by
  have hRHc := continuous_volterraProd hR hH
  have hHRc := continuous_volterraProd hH hR
  calc volterraProd H (fun t s ↦ H t s + volterraProd R H t s) t s
      = volterraProd H H t s + volterraProd H (volterraProd R H) t s := by
        simp only [volterraProd, mul_add]
        exact intervalIntegral.integral_add
          (((hH.uncurry_left t).mul (hH.uncurry_right s)).intervalIntegrable _ _)
          (((hH.uncurry_left t).mul (hRHc.uncurry_right s)).intervalIntegrable _ _)
    _ = volterraProd H H t s + volterraProd (volterraProd H R) H t s := by
        rw [volterraProd_assoc hH hR hH]
    _ = ∫ v in s..t, (H t v + volterraProd H R t v) * H v s := by
        simp only [add_mul]
        exact (intervalIntegral.integral_add
          (((hH.uncurry_left t).mul (hH.uncurry_right s)).intervalIntegrable _ _)
          (((hHRc.uncurry_left t).mul (hH.uncurry_right s)).intervalIntegrable _ _)).symm
    _ = volterraProd R H t s := intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le hp.2.1] at hv
        simp only [← hRH (t, v) ⟨hp.1.trans hv.1, hv.2, hp.2.2⟩]

/-- **The second resolvent equation.** A kernel `R` continuous on the triangle that satisfies the
first resolvent equation `R(t, s) = K(t, s) + ∫ₛᵗ K(t, v) R(v, s) dv` also satisfies
`R(t, s) = K(t, s) + ∫ₛᵗ R(t, v) K(v, s) dv`. -/
theorem volterra_resolvent_eq_integral_mul {T : ℝ} {K R : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2)
    {p : ℝ × ℝ} (hp : p ∈ volterraTriangle T) :
    R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, R p.1 v * K v p.2 := by
  have hT : 0 ≤ T := hp.1.trans (hp.2.1.trans hp.2.2)
  have hH := continuous_volterraExtend hT hK
  have hRc := continuous_volterraExtend hT hR
  have hHK (q : ℝ × ℝ) (hq : q ∈ volterraTriangle T) :
      volterraExtend T K q.1 q.2 = K q.1 q.2 := volterraExtend_eq hq
  have hRR (q : ℝ × ℝ) (hq : q ∈ volterraTriangle T) :
      volterraExtend T R q.1 q.2 = R q.1 q.2 := volterraExtend_eq hq
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ → ℝ, Q = fun t s ↦ volterraExtend T K t s +
      volterraProd (volterraExtend T R) (volterraExtend T K) t s := ⟨_, rfl⟩
  have hQapp (t s : ℝ) : Q t s = volterraExtend T K t s +
      volterraProd (volterraExtend T R) (volterraExtend T K) t s := by rw [hQ]
  have hQc : Continuous (Function.uncurry Q) := by
    rw [hQ]
    exact hH.add (continuous_volterraProd hRc hH)
  have hQK (q : ℝ × ℝ) (hq : q ∈ volterraTriangle T) :
      Q q.1 q.2 = K q.1 q.2 + ∫ v in q.2..q.1, K q.1 v * Q v q.2 := by
    have h := volterraProd_add_volterraProd hH hRc
      (fun r hr ↦ volterraExtend_eq_add_volterraProd hRK hr) hq
    rw [← hQ] at h
    rw [hQapp, ← h, hHK q hq]
    exact congrArg (K q.1 q.2 + ·) (volterraProd_congr hHK (fun _ _ ↦ rfl) hq)
  have hQR : Q p.1 p.2 = R p.1 p.2 :=
    eqOn_volterraTriangle_of_resolvent_eq hK hR hQc.continuousOn hRK hQK hp
  rw [← hQR, hQapp, hHK p hp]
  exact congrArg (K p.1 p.2 + ·) (volterraProd_congr hRR hHK hp)

/-- **The resolvent kernel.** A kernel `K` continuous on the triangle `0 ≤ s ≤ t ≤ T` has a
continuous resolvent kernel `R` with `R(t, s) = K(t, s) + ∫ₛᵗ K(t, v) R(v, s) dv` on the
triangle. It also satisfies `R(t, s) = K(t, s) + ∫ₛᵗ R(t, v) K(v, s) dv`, and every continuous
solution of the first equation agrees with it on the triangle. -/
theorem exists_volterra_resolvent {T : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ R : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry R) (volterraTriangle T) ∧
      (∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2) ∧
      (∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, R p.1 v * K v p.2) ∧
      ∀ R' : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry R') (volterraTriangle T) →
        (∀ p ∈ volterraTriangle T,
          R' p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R' v p.2) →
        EqOn (Function.uncurry R') (Function.uncurry R) (volterraTriangle T) := by
  suffices h : ∃ R : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry R) (volterraTriangle T) ∧
      ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2 by
    obtain ⟨R, hR, hRK⟩ := h
    exact ⟨R, hR, hRK, fun p hp ↦ volterra_resolvent_eq_integral_mul hK hR hRK hp,
      fun R' hR' hRK' ↦ eqOn_volterraTriangle_of_resolvent_eq hK hR hR' hRK hRK'⟩
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨K, hK, fun p hp ↦ absurd (hp.1.trans (hp.2.1.trans hp.2.2)) hT.not_ge⟩
  obtain ⟨M, hM0, hM⟩ := exists_volterraExtend_bound hT hK
  have hH := continuous_volterraExtend hT hK
  refine ⟨volterraSeries (volterraExtend T K), continuousOn_volterraSeries T hH hM0 hM,
    fun p hp ↦ ?_⟩
  rw [volterraSeries_eq hH hM0 hM hp.2.1, volterraExtend_eq hp]
  exact congrArg (K p.1 p.2 + ·)
    (volterraProd_congr (fun q hq ↦ volterraExtend_eq hq) (fun _ _ ↦ rfl) hp)

/-! ### Solution of the Volterra equation by the resolvent -/

/-- For continuous kernels with `R = H + H ⋆ R` on the triangle and continuous `g`, the function
`y = g + ∫₀ R(·, s) g(s) ds` satisfies `∫₀ᵗ H(t, s) y(s) ds = ∫₀ᵗ R(t, s) g(s) ds`: Fubini's
theorem on the triangle `0 ≤ w ≤ s ≤ t`. -/
private theorem integral_mul_add_integral_eq {T : ℝ} {H R : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) (hR : Continuous (Function.uncurry R))
    (hg : Continuous g)
    (hRH : ∀ p ∈ volterraTriangle T, R p.1 p.2 = H p.1 p.2 + volterraProd H R p.1 p.2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, H t s * (g s + ∫ w in (0 : ℝ)..s, R s w * g w) =
      ∫ s in (0 : ℝ)..t, R t s * g s := by
  have hRg : Continuous (Function.uncurry fun s w : ℝ ↦ R s w * g w) :=
    hR.mul (hg.comp continuous_snd)
  have hinner : Continuous fun s ↦ ∫ w in (0 : ℝ)..s, R s w * g w :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hRg continuous_id
  have hHt : Continuous fun s ↦ H t s := hH.uncurry_left t
  have hHRt : Continuous fun s ↦ volterraProd H R t s :=
    (continuous_volterraProd hH hR).uncurry_left t
  have hF : Continuous (Function.uncurry fun s w : ℝ ↦ H t s * (R s w * g w)) :=
    (hHt.comp continuous_fst).mul hRg
  have hswap := intervalIntegral.integral_integral_swap_triangle (c := 0) (d := t)
    (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  calc ∫ s in (0 : ℝ)..t, H t s * (g s + ∫ w in (0 : ℝ)..s, R s w * g w)
      = (∫ s in (0 : ℝ)..t, H t s * g s) +
          ∫ s in (0 : ℝ)..t, H t s * ∫ w in (0 : ℝ)..s, R s w * g w := by
        simp only [mul_add]
        exact intervalIntegral.integral_add ((hHt.mul hg).intervalIntegrable _ _)
          ((hHt.mul hinner).intervalIntegrable _ _)
    _ = (∫ s in (0 : ℝ)..t, H t s * g s) +
          ∫ w in (0 : ℝ)..t, ∫ s in w..t, H t s * (R s w * g w) := by
        rw [← hswap]
        simp only [intervalIntegral.integral_const_mul]
    _ = (∫ s in (0 : ℝ)..t, H t s * g s) + ∫ w in (0 : ℝ)..t, volterraProd H R t w * g w := by
        simp only [← mul_assoc, intervalIntegral.integral_mul_const, volterraProd]
    _ = ∫ w in (0 : ℝ)..t, (H t w + volterraProd H R t w) * g w := by
        simp only [add_mul]
        exact (intervalIntegral.integral_add ((hHt.mul hg).intervalIntegrable _ _)
          ((hHRt.mul hg).intervalIntegrable _ _)).symm
    _ = ∫ w in (0 : ℝ)..t, R t w * g w := intervalIntegral.integral_congr fun w hw ↦ by
        rw [uIcc_of_le ht.1] at hw
        simp only [← hRH (t, w) ⟨hw.1, hw.2, ht.2⟩]

/-- If `d` is continuous on the triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}` and `y` is continuous on
`[0, T]`, then `(v, s) ↦ d (v, s) * y s` is continuous on the triangle. -/
theorem continuousOn_volterra_mul {T : ℝ} {y : ℝ → ℝ} {d : ℝ × ℝ → ℝ}
    (hd : ContinuousOn d (volterraTriangle T)) (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (Function.uncurry fun v s ↦ d (v, s) * y s) (volterraTriangle T) := by
  have hm : MapsTo Prod.snd (volterraTriangle T) (Icc 0 T) := by
    intro p hp
    obtain ⟨hs, hst, ht⟩ := mem_volterraTriangle.mp hp
    exact ⟨hs, hst.trans ht⟩
  simpa only [Function.uncurry_def, Function.comp_def] using
    hd.fun_mul (hy.comp continuous_snd.continuousOn hm)

private theorem continuousOn_integral_volterra_mul {T : ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, K t s * y s) (Icc 0 T) := by
  rcases (Icc (0 : ℝ) T).eq_empty_or_nonempty with hE | hne
  · rw [hE]
    exact continuousOn_empty _
  let F (t s : ℝ) := K t s * y s
  have hF : ContinuousOn (Function.uncurry F) (volterraTriangle T) := by
    simpa only [Function.uncurry_apply_pair, F] using continuousOn_volterra_mul hK hy
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) (continuous_volterraExtend (nonempty_Icc.mp hne) hF)
    continuous_id).continuousOn.congr fun t ht ↦ (integral_volterraExtend_eq (K := F) ht).symm

/-- **The solution formula.** Let `K` and `R` be continuous on the triangle, with `R` satisfying
the first resolvent equation, and let `g` be continuous on `[0, T]`. Then
`y(t) = g(t) + ∫₀ᵗ R(t, s) g(s) ds` is continuous on `[0, T]` and solves the Volterra equation
`y(t) = g(t) + ∫₀ᵗ K(t, s) y(s) ds` there. -/
theorem volterra_resolvent_solution {T : ℝ} {K R : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t ↦ g t + ∫ s in (0 : ℝ)..t, R t s * g s) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, g t + ∫ s in (0 : ℝ)..t, R t s * g s =
        g t + ∫ s in (0 : ℝ)..t, K t s * (g s + ∫ w in (0 : ℝ)..s, R s w * g w) := by
  refine ⟨hg.add (continuousOn_integral_volterra_mul hR hg), fun t ht ↦ ?_⟩
  have hT := ht.1.trans ht.2
  have hgc : Continuous fun s ↦ g (max 0 (min T s)) :=
    hg.comp_continuous (by fun_prop) fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hgeq (s : ℝ) (hs : s ∈ Icc 0 T) : g (max 0 (min T s)) = g s := by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hH := continuous_volterraExtend hT hK
  have hRc := continuous_volterraExtend hT hR
  have hI (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∫ s in (0 : ℝ)..t, volterraExtend T R t s * g (max 0 (min T s)) =
        ∫ s in (0 : ℝ)..t, R t s * g s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      simp only [volterraExtend_eq (⟨hs.1, hs.2, ht.2⟩ : (t, s) ∈ volterraTriangle T),
        hgeq s ⟨hs.1, hs.2.trans ht.2⟩]
  have h := integral_mul_add_integral_eq hH hRc hgc
    (fun p hp ↦ volterraExtend_eq_add_volterraProd hRK hp) ht
  rw [hI t ht] at h
  rw [← h]
  refine congrArg (g t + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [volterraExtend_eq (⟨hs.1, hs.2, ht.2⟩ : (t, s) ∈ volterraTriangle T), hgeq s hsT,
    hI s hsT]

/-- **Unique solvability by the resolvent.** Let `K` and `R` be continuous on the triangle, with
`R` satisfying the first resolvent equation. For every `g` continuous on `[0, T]` the Volterra
equation `y(t) = g(t) + ∫₀ᵗ K(t, s) y(s) ds` has exactly one continuous solution on `[0, T]`,
and it is `y(t) = g(t) + ∫₀ᵗ R(t, s) g(s) ds`. -/
theorem volterra_existsUnique_solution {T : ℝ} {K R : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T,
      R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) ∧
      (∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, R t s * g s) ∧
      ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) →
        (∀ t ∈ Icc (0 : ℝ) T, u t = g t + ∫ s in (0 : ℝ)..t, K t s * u s) →
        EqOn u y (Icc 0 T) := by
  obtain ⟨hyc, hy⟩ := volterra_resolvent_solution hK hR hRK hg
  refine ⟨fun t ↦ g t + ∫ s in (0 : ℝ)..t, R t s * g s, hyc, hy, fun _ _ ↦ rfl,
    fun u hu hu' t ht ↦ ?_⟩
  have h0 := eqOn_zero_of_eq_integral_volterra le_rfl hK
    (e := fun τ ↦ u τ - (g τ + ∫ s in (0 : ℝ)..τ, R τ s * g s)) (hu.sub hyc) fun τ hτ ↦ by
      rw [hu' τ hτ, hy τ hτ, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hK.intervalIntegrable_volterra_mul hu hτ)
          (hK.intervalIntegrable_volterra_mul hyc hτ)]
      simp only [mul_sub]
  exact sub_eq_zero.1 (h0 ht)

/-! ### Regularity up to the endpoints -/

/-- The Volterra triangle has unique derivatives up to the boundary for nonzero final time. -/
theorem uniqueDiffOn_volterraTriangle {T : ℝ} (hT : T ≠ 0) :
    UniqueDiffOn ℝ (volterraTriangle T) := by
  rcases hT.lt_or_gt with hT | hT
  · intro p hp
    obtain ⟨hs, hst, ht⟩ := mem_volterraTriangle.mp hp
    exact (hT.not_ge (hs.trans (hst.trans ht))).elim
  apply uniqueDiffOn_convex (convex_volterraTriangle T)
  refine ⟨(T / 2, T / 4), mem_interior_iff_mem_nhds.mpr ?_⟩
  have ho : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < T} :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))
  exact Filter.mem_of_superset (ho.mem_nhds (by simp only [mem_ofPred_eq]; grind))
    fun _ hp ↦ mem_volterraTriangle.mpr ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

variable {T : ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}

private theorem mapsTo_volterraTriangle_diag (T : ℝ) :
    MapsTo (fun v ↦ (v, v)) (Icc 0 T) (volterraTriangle T) :=
  fun _ hv ↦ mem_volterraTriangle.mpr ⟨hv.1, le_rfl, hv.2⟩

/-- Let `K` and `d` be continuous on the triangle and `y` continuous on `[0, T]`. If
`v ↦ K v s` has derivative `d (v, s)` for `0 < s < v < T`, then the Volterra integral on
`[0, T]` is the primitive vanishing at zero of `K(v, v) y(v) + ∫₀ᵛ d(v, s) y(s) ds`. -/
theorem integral_volterra_eq_primitive
    {d : ℝ × ℝ → ℝ}
    (hD : ∀ s > 0, ∀ v ∈ Ioo s T, HasDerivAt (fun r ↦ K r s) (d (v, s)) v)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hd : ContinuousOn d (volterraTriangle T))
    (hy : ContinuousOn y (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, K t s * y s = ∫ v in (0 : ℝ)..t,
      K v v * y v + ∫ s in (0 : ℝ)..v, d (v, s) * y s := by
  let F (v s : ℝ) := d (v, s) * y s
  have he := continuous_volterraExtend (ht.1.trans ht.2) (continuousOn_volterra_mul hd hy)
  have hdiag : ContinuousOn (fun v ↦ K v v * y v) (Icc 0 t) := by
    refine (ContinuousOn.fun_mul ?_ hy).mono (Icc_subset_Icc_right ht.2)
    simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
      hK.comp (continuousOn_id.prodMk continuousOn_id) (mapsTo_volterraTriangle_diag T)
  have hi : Continuous fun v ↦ ∫ s in (0 : ℝ)..v, volterraExtend T F v s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous he continuous_id
  -- Apply triangular Fubini to a continuous extension on the square.
  refine Eq.trans ?_ (intervalIntegral.integral_congr fun v hv ↦
    congrArg (K v v * y v + ·) (integral_volterraExtend_eq (K := F)
      (Icc_subset_Icc_right ht.2 (by rwa [uIcc_of_le ht.1] at hv))))
  rw [intervalIntegral.integral_add (hdiag.intervalIntegrable_of_Icc ht.1)
    (hi.intervalIntegrable _ _), intervalIntegral.integral_integral_swap_triangle
      (he.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)),
    ← sub_eq_iff_eq_add', ← intervalIntegral.integral_sub (hK.intervalIntegrable_volterra_mul hy ht)
      (hdiag.intervalIntegrable_of_Icc ht.1)]
  refine intervalIntegral.integral_congr_Ioo_of_le ht.1 fun s hs ↦ ?_
  have hm : MapsTo (fun v ↦ (v, s)) (Icc s t) (volterraTriangle T) :=
    fun _ hv ↦ mem_volterraTriangle.mpr ⟨hs.1.le, hv.1, hv.2.trans ht.2⟩
  have hc : ContinuousOn (fun v ↦ K v s) (Icc s t) := by
    simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
      hK.comp (continuousOn_id.prodMk continuousOn_const) hm
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le
    (f := fun v ↦ K v s * y s) (hc.fun_mul continuousOn_const)
    (fun v hv ↦ ?_) ((he.uncurry_right s).intervalIntegrable _ _)).symm
  rw [volterraExtend_eq (hm (Ioo_subset_Icc_self hv))]
  exact (hD s hs.1 v ⟨hv.1, hv.2.trans_le ht.2⟩).mul_const _

/-- The Volterra product `(t, s) ↦ ∫ₛᵗ F(t, v) G(v, s) dv` of two kernels continuous on the
triangle is continuous on the triangle. -/
theorem continuousOn_integral_mul_volterra {F G : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle T))
    (hG : ContinuousOn (Function.uncurry G) (volterraTriangle T)) :
    ContinuousOn (Function.uncurry fun t s ↦ ∫ v in s..t, F t v * G v s) (volterraTriangle T) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact fun p hp ↦ absurd (hp.1.trans (hp.2.1.trans hp.2.2)) hT.not_ge
  refine (continuous_volterraProd (continuous_volterraExtend hT hF)
    (continuous_volterraExtend hT hG)).continuousOn.congr fun p hp ↦ ?_
  exact volterraProd_congr (fun q hq ↦ (volterraExtend_eq hq).symm)
    (fun q hq ↦ (volterraExtend_eq hq).symm) hp

/-- For `a` continuous on `[0, t]` and `B` continuous on the triangle of side `t`, the function
`r ↦ ∫ᵣᵗ a(v) B(v, r) dv` is continuous on `[0, t]`. -/
private theorem continuousOn_integral_left {t : ℝ} {a : ℝ → ℝ} {B : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 t)) (hB : ContinuousOn (Function.uncurry B) (volterraTriangle t)) :
    ContinuousOn (fun r ↦ ∫ v in r..t, a v * B v r) (Icc 0 t) := by
  have ha' : ContinuousOn (Function.uncurry fun (_ : ℝ) v ↦ a v) (volterraTriangle t) :=
    ha.comp continuous_snd.continuousOn fun p hp ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩
  exact (continuousOn_integral_mul_volterra ha' hB).comp
    (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨hr.1, hr.2, le_rfl⟩

/-- Let `a` be continuous on `[0, t]`, let `B` and `B'` be continuous on the triangle of side `t`,
and let `B'(v, r)` be the derivative of `r ↦ B(v, r)` for `0 < r < v ≤ t`. For `0 ≤ s ≤ t`,
`∫ₛᵗ ∫ᵣᵗ a(v) B'(v, r) dv dr = ∫ₛᵗ a(v) (B(v, v) - B(v, s)) dv`: Fubini's theorem on the triangle
`s ≤ r ≤ v ≤ t`, then the fundamental theorem of calculus in `r`. -/
private theorem integral_integral_volterra_left {t : ℝ} {a : ℝ → ℝ} {B B' : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 t)) (hB : ContinuousOn (Function.uncurry B) (volterraTriangle t))
    (hB' : ContinuousOn (Function.uncurry B') (volterraTriangle t))
    (hD : ∀ v ≤ t, ∀ r ∈ Ioo 0 v, HasDerivAt (B v) (B' v r) r) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ∫ r in s..t, ∫ v in r..t, a v * B' v r = ∫ v in s..t, a v * (B v v - B v s) := by
  have ht : 0 ≤ t := hs.1.trans hs.2
  -- Extend the integrand continuously to the plane to apply Fubini's theorem on a triangle.
  have hac : Continuous fun v ↦ a (max 0 (min t v)) :=
    ha.comp_continuous (by fun_prop) fun v ↦ ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  set g : ℝ → ℝ → ℝ := fun v w ↦ a (max 0 (min t v)) * volterraExtend t B' v w
  have hg : Continuous (Function.uncurry g) :=
    (hac.comp continuous_fst).mul (continuous_volterraExtend ht hB')
  have hgeq {v w : ℝ} (hw : s ≤ w) (hwv : w ≤ v) (hv : v ≤ t) : g v w = a v * B' v w := by
    simp only [g, min_eq_right hv, max_eq_right (hs.1.trans (hw.trans hwv)),
      volterraExtend_eq (⟨hs.1.trans hw, hwv, hv⟩ : (v, w) ∈ volterraTriangle t)]
  -- The inner integral of `B'(v, ·)` over `[s, v]` is `B(v, v) - B(v, s)`.
  have hinner (v : ℝ) (hv : v ∈ Icc s t) : ∫ w in s..v, B' v w = B v v - B v s := by
    have hmaps : MapsTo (fun w ↦ (v, w)) (Icc s v) (volterraTriangle t) :=
      fun w hw ↦ ⟨hs.1.trans hw.1, hw.2, hv.2⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
      (hB.comp (continuousOn_const.prodMk continuousOn_id) hmaps)
      (fun w hw ↦ hD v hv.2 w ⟨hs.1.trans_lt hw.1, hw.2⟩) ?_
    exact ContinuousOn.intervalIntegrable_of_Icc hv.1
      (hB'.comp (continuousOn_const.prodMk continuousOn_id) hmaps)
  calc ∫ r in s..t, ∫ v in r..t, a v * B' v r = ∫ w in s..t, ∫ v in w..t, g v w :=
        intervalIntegral.integral_congr fun w hw ↦ by
          rw [uIcc_of_le hs.2] at hw
          exact intervalIntegral.integral_congr fun v hv ↦ by
            rw [uIcc_of_le hw.2] at hv
            exact (hgeq hw.1 hv.1 hv.2).symm
    _ = ∫ v in s..t, ∫ w in s..v, g v w := (intervalIntegral.integral_integral_swap_triangle
        (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))).symm
    _ = ∫ v in s..t, a v * (B v v - B v s) := intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le hs.2] at hv
        rw [← hinner v hv, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le hv.1] at hw
        exact hgeq hw.1 hw.2 hv.2

/-- **The primitive formula in the lower limit.** Let `a` be continuous on `[0, t]`, let `B` and
`B'` be continuous on the triangle of side `t`, and let `B'(v, r)` be the derivative of
`r ↦ B(v, r)` for `0 < r < v ≤ t`. For `0 ≤ s ≤ t`, the integral `∫ₛᵗ a(v) B(v, s) dv` is the
integral over `[s, t]` of `a(r) B(r, r) - ∫ᵣᵗ a(v) B'(v, r) dv`. -/
private theorem integral_volterra_left_eq_primitive {t : ℝ} {a : ℝ → ℝ} {B B' : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 t)) (hB : ContinuousOn (Function.uncurry B) (volterraTriangle t))
    (hB' : ContinuousOn (Function.uncurry B') (volterraTriangle t))
    (hD : ∀ v ≤ t, ∀ r ∈ Ioo 0 v, HasDerivAt (B v) (B' v r) r) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ∫ v in s..t, a v * B v s = ∫ r in s..t, (a r * B r r - ∫ v in r..t, a v * B' v r) := by
  have hst : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.1
  have hdiag : ContinuousOn (fun v ↦ B v v) (Icc 0 t) :=
    hB.comp (continuousOn_id.prodMk continuousOn_id) fun v hv ↦ ⟨hv.1, le_rfl, hv.2⟩
  have hcol : ContinuousOn (fun v ↦ B v s) (Icc s t) :=
    hB.comp (continuousOn_id.prodMk continuousOn_const) fun v hv ↦ ⟨hs.1, hv.1, hv.2⟩
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) : IntervalIntegrable f volume s t :=
    hf.intervalIntegrable_of_Icc hs.2
  have h₁ : IntervalIntegrable (fun r ↦ a r * B r r) volume s t := hint ((ha.mul hdiag).mono hst)
  have h₂ : IntervalIntegrable (fun r ↦ ∫ v in r..t, a v * B' v r) volume s t :=
    hint ((continuousOn_integral_left ha hB').mono hst)
  have h₃ : IntervalIntegrable (fun v ↦ a v * (B v v - B v s)) volume s t :=
    hint ((ha.mono hst).mul ((hdiag.mono hst).sub hcol))
  rw [intervalIntegral.integral_sub h₁ h₂, integral_integral_volterra_left ha hB hB' hD hs,
    ← intervalIntegral.integral_sub h₁ h₃]
  exact intervalIntegral.integral_congr fun v _ ↦ by ring

/-- **Differentiation in the lower limit.** Let `a` be continuous on `[0, t]`, let `B` and `B'`
be continuous on the triangle of side `t`, and let `B'(v, r)` be the derivative of
`r ↦ B(v, r)` for `0 < r < v ≤ t`. Then `σ ↦ ∫_σ^t a(v) B(v, σ) dv` has derivative
`∫ₛᵗ a(v) B'(v, s) dv - a(s) B(s, s)` within `[0, t]` at every `s`. For `s ∉ [0, t]` this holds
trivially, as `s` is not in the closure of `[0, t]`. -/
theorem hasDerivWithinAt_integral_mul_volterra_left {t : ℝ} {a : ℝ → ℝ} {B B' : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 t)) (hB : ContinuousOn (Function.uncurry B) (volterraTriangle t))
    (hB' : ContinuousOn (Function.uncurry B') (volterraTriangle t))
    (hD : ∀ v ≤ t, ∀ r ∈ Ioo 0 v, HasDerivAt (B v) (B' v r) r) (s : ℝ) :
    HasDerivWithinAt (fun σ ↦ ∫ v in σ..t, a v * B v σ)
      ((∫ v in s..t, a v * B' v s) - a s * B s s) (Icc 0 t) s := by
  by_cases hs : s ∉ Icc 0 t
  · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  rw [not_not] at hs
  have hdiag : ContinuousOn (fun v ↦ B v v) (Icc 0 t) :=
    hB.comp (continuousOn_id.prodMk continuousOn_id) fun v hv ↦ ⟨hv.1, le_rfl, hv.2⟩
  have hφ : ContinuousOn (fun r ↦ a r * B r r - ∫ v in r..t, a v * B' v r) (Icc 0 t) :=
    (ha.mul hdiag).sub (continuousOn_integral_left ha hB')
  have h := (hφ.hasDerivWithinAt_integral (right_mem_Icc.2 (hs.1.trans hs.2)) hs).neg
  refine (h.congr_of_mem (fun σ hσ ↦ ?_) hs).congr_deriv (by ring)
  rw [integral_volterra_left_eq_primitive ha hB hB' hD hσ, intervalIntegral.integral_symm,
    Pi.neg_apply]

/-- Integration against a kernel of class `Cᵐ` on the triangle takes `Cᵐ⁻¹` functions on
`[0, T]` to `Cᵐ` functions there. At order zero both assumptions mean continuity. -/
theorem _root_.ContDiffOn.integral_volterra_mul {m : ℕ}
    (hK : ContDiffOn ℝ m (Function.uncurry K) (volterraTriangle T))
    (hy : ContDiffOn ℝ (m - 1 : ℕ) y (Icc 0 T)) :
    ContDiffOn ℝ m (fun t ↦ ∫ s in (0 : ℝ)..t, K t s * y s) (Icc 0 T) := by
  by_cases hT : 0 < T
  · induction m generalizing K with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact continuousOn_integral_volterra_mul hK.continuousOn hy.continuousOn
    | succ n ih =>
      rw [Nat.succ_sub_one] at hy
      rw [Nat.cast_succ] at hK ⊢
      obtain ⟨D, hd, hD⟩ :=
        ((contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
          (uniqueDiffOn_volterraTriangle hT.ne')).mp hK).2
      let q (v : ℝ) := K v v * y v + ∫ s in (0 : ℝ)..v, D (v, s) (1, 0) * y s
      have hdiag : ContDiffOn ℝ n (fun v ↦ K v v) (Icc 0 T) := by
        simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
          (hK.of_le (le_self_add : (n : WithTop ℕ∞) ≤ n + 1)).comp
            (contDiffOn_id.prodMk contDiffOn_id) (mapsTo_volterraTriangle_diag T)
      have hq : ContDiffOn ℝ n q (Icc 0 T) :=
        (hdiag.mul hy).add (ih (K := fun v s ↦ D (v, s) (1, 0))
          (by simpa only [Function.uncurry_def] using hd.clm_apply (contDiffOn_const (c := (1, 0))))
          (hy.of_le (by exact_mod_cast Nat.sub_le n 1)))
      refine (hq.contDiffOn_primitive (n := n) ordConnected_Icc 0).congr fun t ht ↦ ?_
      refine integral_volterra_eq_primitive (d := fun p ↦ D p (1, 0)) ?_ hK.continuousOn
        (hd.continuousOn.clm_apply continuousOn_const) hy.continuousOn ht
      intro s hs v hv
      -- Near v the path r ↦ (r, s) stays in the triangle and has velocity (1, 0).
      have hvs : (v, s) ∈ volterraTriangle T :=
        mem_volterraTriangle.mpr ⟨hs.le, hv.1.le, hv.2.le⟩
      simpa only [Function.comp_def, Function.uncurry_def] using
        (hD (v, s) hvs).comp_hasDerivAt v
          ((hasDerivAt_id' v).prodMk (hasDerivAt_const v s))
          (Filter.mem_of_superset (Icc_mem_nhds hv.1 hv.2) fun _ hr ↦
            mem_volterraTriangle.mpr ⟨hs.le, hr.1, hr.2⟩)
  · intro t ht
    exact contDiffWithinAt_singleton.mono fun s hs ↦ mem_singleton_iff.mpr (by grind)

/-- A continuous solution of a second-kind Volterra equation with `Cᵐ` data is `Cᵐ` on
the whole closed interval. -/
theorem _root_.ContDiffOn.of_volterra_eq {m : ℕ} {g : ℝ → ℝ}
    (hK : ContDiffOn ℝ m (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ m g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) :
    ContDiffOn ℝ m y (Icc 0 T) := by
  induction m with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hy
  | succ m ih =>
    have hle : (m : WithTop ℕ∞) ≤ ↑(m + 1) := by exact_mod_cast Nat.le_succ m
    have hc := ih (hK.of_le hle) (hg.of_le hle)
    exact (hg.add (hK.integral_volterra_mul
      (by simpa only [Nat.succ_sub_one] using hc))).congr heq

end TauCeti
