/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Equation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.Increment

/-!
# Uniqueness of the Jacobi function

The Jacobi equation `L u = -(λ² + ρ²) u` on `t > 0`, with
`L u = u'' + ((2α + 1) coth t + (2β + 1) tanh t) u'` and `ρ = α + β + 1`, has a regular singular
point at `t = 0` with indicial exponents `0` and `-2α`. The Jacobi function `φ_λ^{(α,β)}` is the
solution of exponent `0`, with `φ_λ(0) = 1`; a second solution behaves like `t^{-2α}`, or like
`log t` when `α = 0`. For `Re α ≥ 0` that second solution has no limit at `0`, so a solution that
is continuous at `0` is a multiple of `φ_λ` (`Complex.eq_mul_jacobiFunction_of_jacobiOperator`),
and it is `φ_λ` itself when its value at `0` is `1` (`Complex.eq_jacobiFunction_of_jacobiOperator`).
This is how the radial eigenfunctions of the Laplace–Beltrami operator of a rank-one symmetric space
that are regular at the origin are identified with Jacobi functions.

## Main results

* `Complex.eq_mul_jacobiFunction_of_jacobiOperator`: for `Re α ≥ 0`, a solution of the Jacobi
  equation on `(0, ∞)` that is continuous at `0` within `[0, ∞)` is `u(0) φ_λ` on `[0, ∞)`.
* `Complex.eq_jacobiFunction_of_jacobiOperator`: such a solution with `u(0) = 1` is `φ_λ`.

## Implementation notes

The proof uses no local series solutions at `0`. With the weight
`D(t) = sinh^{2α+1} t cosh^{2β+1} t`, Abel's identity makes the Wronskian `D (w φ' - w' φ)` of
two solutions a constant `C`. If `w` tends to `0` at `0`, then near `0`, where `φ ≠ 0`, the
quotient `w/φ` tends to `0` and has derivative `-C/(D φ²) = -C t^{-2α-1}(1 + o(1))`. For a fixed
`q ∈ (0, 1)`, an antiderivative of `t^{-2α-1}` increases by `κ t^{-2α}` over `[q t, t]`, with
`κ ≠ 0`, so the increment of `w/φ` over `[q t, t]` has norm at least about `|C| |κ| t^{-2 Re α}`,
which is at least about `|C| |κ|` when `Re α ≥ 0`. Since the increment tends to `0`, `C = 0`
(`Complex.eq_zero_of_hasDerivAt_cpow_mul`).
Then `w/φ` is constant near `0`, hence `0`, and `w` vanishes together with its derivative at a
point of `(0, ∞)`, so `w ≡ 0` by uniqueness for linear differential systems
(`IsOpen.eqOn_of_hasDerivAt_clm_apply`).

## References

* T. H. Koornwinder, *Jacobi functions and analysis on noncompact semisimple Lie groups*, in
  *Special Functions: Group Theoretical Aspects and Applications*, Reidel, 1984, §2.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  §11.4.1.
* G. Heckman and H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric
  Spaces*, Part II, Lecture 8, Example 8.1.
-/

public section

open Filter Set Topology

namespace Complex

/-- The first-order coefficient `(2α + 1) coth s + (2β + 1) tanh s` of the Jacobi operator. -/
private noncomputable def jacobiCoeff (α β : ℂ) (s : ℝ) : ℂ :=
  (2 * α + 1) * Real.coth s + (2 * β + 1) * Real.tanh s

/-- The weight `sinh^{2α+1} s cosh^{2β+1} s` of Abel's identity for the Jacobi equation, written
as an exponential so that it has no zeros. -/
private noncomputable def jacobiWronskianWeight (α β : ℂ) (s : ℝ) : ℂ :=
  exp ((2 * α + 1) * Real.log (Real.sinh s) + (2 * β + 1) * Real.log (Real.cosh s))

private theorem continuousOn_jacobiCoeff (α β : ℂ) : ContinuousOn (jacobiCoeff α β) (Ioi 0) := by
  have hcoth : ContinuousOn Real.coth (Ioi 0) :=
    (Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn fun s hs =>
      (Real.sinh_pos_iff.mpr hs).ne').congr fun s _ => Real.coth_eq_cosh_div_sinh s
  unfold jacobiCoeff
  fun_prop (disch := assumption)

/-- The weight `D` satisfies `D' = D · ((2α + 1) coth s + (2β + 1) tanh s)` on `s > 0`. -/
private theorem hasDerivAt_jacobiWronskianWeight (α β : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (jacobiWronskianWeight α β)
      (jacobiWronskianWeight α β s * jacobiCoeff α β s) s := by
  have h1 := ((Real.hasDerivAt_sinh s).log (Real.sinh_pos_iff.mpr hs).ne').ofReal_comp
  have h2 := ((Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne').ofReal_comp
  unfold jacobiWronskianWeight jacobiCoeff
  convert ((h1.const_mul (2 * α + 1)).add (h2.const_mul (2 * β + 1))).cexp using 1
  rw [Real.coth_eq_cosh_div_sinh, Real.tanh_eq_sinh_div_cosh]
  push_cast [Pi.add_apply]
  ring

/-- **Abel's identity** for the Jacobi equation: the Wronskian `D (w v' - w' v)` of two solutions
`w`, `v` of `f'' = μ f - ((2α + 1) coth s + (2β + 1) tanh s) f'` has derivative `0` at `s > 0`. -/
private theorem hasDerivAt_jacobiWronskian {α β μ : ℂ} {w w' v v' : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hw : HasDerivAt w (w' s) s) (hw' : HasDerivAt w' (μ * w s - jacobiCoeff α β s * w' s) s)
    (hv : HasDerivAt v (v' s) s) (hv' : HasDerivAt v' (μ * v s - jacobiCoeff α β s * v' s) s) :
    HasDerivAt (fun s => jacobiWronskianWeight α β s * (w s * v' s - w' s * v s)) 0 s := by
  convert (hasDerivAt_jacobiWronskianWeight α β hs).mul ((hw.mul hv').sub (hw'.mul hv)) using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- Near `0`, `D(s) s^{-(2α+1)} → 1`, since `sinh s / s → 1` and `cosh s → 1`. -/
private theorem tendsto_jacobiWronskianWeight_mul_cpow (α β : ℂ) :
    Tendsto (fun s : ℝ => jacobiWronskianWeight α β s * (s : ℂ) ^ (-(2 * α + 1))) (𝓝[>] 0)
      (𝓝 1) := by
  -- `sinh s / s → 1`, since `sinh ~ id` at `0`.
  have hsinh : Tendsto (fun s : ℝ => Real.sinh s / s) (𝓝[>] 0) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => hs.ne')).mp
      (Real.isEquivalent_sinh.mono nhdsWithin_le_nhds)
  have hlog : Tendsto (fun s : ℝ => (2 * α + 1) * (Real.log (Real.sinh s / s) : ℂ) +
      (2 * β + 1) * (Real.log (Real.cosh s) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hsinh).ofReal
    have hcosh : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) :=
      (Real.continuous_cosh.tendsto' 0 1 Real.cosh_zero).mono_left nhdsWithin_le_nhds
    have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hcosh).ofReal
    simpa using (h1.const_mul (2 * α + 1)).add (h2.const_mul (2 * β + 1))
  have h := (continuous_exp.tendsto 0).comp hlog
  rw [exp_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
  have hsinh0 := Real.sinh_pos_iff.mpr hs
  simp only [Function.comp_apply, jacobiWronskianWeight]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hs.ne'),
    ← ofReal_log hs.le, ← exp_add, Real.log_div hsinh0.ne' hs.ne']
  congr 1
  push_cast
  ring

/-- The Jacobi equation as a first-order linear system for `(u, u')`. -/
private noncomputable def jacobiSystem (α β μ : ℂ) (s : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (μ • ContinuousLinearMap.fst ℝ ℂ ℂ) +
    jacobiCoeff α β s • (0 : ℂ × ℂ →L[ℝ] ℂ).prod (-ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- A solution of `w'' = μ w - ((2α + 1) coth s + (2β + 1) tanh s) w'` on `(0, ∞)` that vanishes
together with its derivative at one point of `(0, ∞)` vanishes on `(0, ∞)`. -/
private theorem eq_zero_of_eq_zero_of_eq_zero {α β μ : ℂ} {w w' : ℝ → ℂ}
    (hw : ∀ s : ℝ, 0 < s → HasDerivAt w (w' s) s)
    (hw' : ∀ s : ℝ, 0 < s → HasDerivAt w' (μ * w s - jacobiCoeff α β s * w' s) s)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (h₀ : w s₀ = 0) (h₀' : w' s₀ = 0) {s : ℝ} (hs : 0 < s) :
    w s = 0 := by
  have hA : ContinuousOn (jacobiSystem α β μ) (Ioi 0) :=
    continuousOn_const.add ((continuousOn_jacobiCoeff α β).smul continuousOn_const)
  have hsys : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s => (w s, w' s))
      (jacobiSystem α β μ s (w s, w' s)) s := by
    intro s hs
    refine ((hw s hs).prodMk (hw' s hs)).congr_deriv ?_
    ext
    · simp [jacobiSystem]
    · simp [jacobiSystem]
      ring
  have hzero : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun _ => (0 : ℂ × ℂ))
      (jacobiSystem α β μ s 0) s := fun s _ => by
    rw [map_zero]
    exact hasDerivAt_const _ _
  have h := isOpen_Ioi.eqOn_of_hasDerivAt_clm_apply isPreconnected_Ioi hA hsys hzero hs₀
    (by simp [h₀, h₀']) hs
  exact congrArg Prod.fst h

/-- The quotient `w / v` has derivative `-W / (D v²)`, where `W = D (w v' - w' v)`. -/
private theorem hasDerivAt_div_of_jacobiWronskian {α β : ℂ} {w w' v v' : ℝ → ℂ} {s : ℝ}
    (hw : HasDerivAt w (w' s) s) (hv : HasDerivAt v (v' s) s) (hvs : v s ≠ 0) :
    HasDerivAt (fun s => w s / v s)
      (-(jacobiWronskianWeight α β s * (w s * v' s - w' s * v s)) /
        (jacobiWronskianWeight α β s * v s ^ 2)) s := by
  convert hw.div hv hvs using 1
  have hD : jacobiWronskianWeight α β s ≠ 0 := exp_ne_zero _
  field_simp
  ring

/-- For `Re α ≥ 0`, let `w` and `v` solve `f'' = μ f - ((2α + 1) coth s + (2β + 1) tanh s) f'` on
`(0, ∞)`, with `w → 0` and `v → 1` at `0+`. Then their Wronskian `D (w v' - w' v)` vanishes. -/
private theorem jacobiWronskian_eq_zero {α β μ : ℂ} (hα : 0 ≤ α.re) {w w' v v' : ℝ → ℂ}
    (hw : ∀ s : ℝ, 0 < s → HasDerivAt w (w' s) s)
    (hw' : ∀ s : ℝ, 0 < s → HasDerivAt w' (μ * w s - jacobiCoeff α β s * w' s) s)
    (hv : ∀ s : ℝ, 0 < s → HasDerivAt v (v' s) s)
    (hv' : ∀ s : ℝ, 0 < s → HasDerivAt v' (μ * v s - jacobiCoeff α β s * v' s) s)
    (hw0 : Tendsto w (𝓝[>] 0) (𝓝 0)) (hv0 : Tendsto v (𝓝[>] 0) (𝓝 1)) {s : ℝ} (hs : 0 < s) :
    jacobiWronskianWeight α β s * (w s * v' s - w' s * v s) = 0 := by
  -- Abel's identity: the Wronskian is a constant `C` on `(0, ∞)`.
  have hW := fun s (hs : 0 < s) =>
    hasDerivAt_jacobiWronskian hs (hw s hs) (hw' s hs) (hv s hs) (hv' s hs)
  set C := jacobiWronskianWeight α β 1 * (w 1 * v' 1 - w' 1 * v 1)
  have hWC : ∀ s : ℝ, 0 < s →
      jacobiWronskianWeight α β s * (w s * v' s - w' s * v s) = C := fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hW s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hW s hs).deriv) hs (mem_Ioi.mpr one_pos)
  rw [hWC s hs]
  -- Near `0`, `w / v` tends to `0` and has derivative `-C / (D v²) = -C s^{-(2α+1)} (1 + o(1))`.
  obtain ⟨δ, hδ, hvδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hv0.eventually_ne one_ne_zero)
  have hH0 : Tendsto (fun s => w s / v s) (𝓝[>] 0) (𝓝 0) := by
    rw [← zero_div (1 : ℂ)]
    exact hw0.div hv0 one_ne_zero
  have hg := ((tendsto_jacobiWronskianWeight_mul_cpow α β).mul (hv0.pow 2)).inv₀ (by simp)
  rw [one_pow, mul_one, inv_one] at hg
  refine neg_eq_zero.mp (eq_zero_of_hasDerivAt_cpow_mul (a := 2 * α) (by simpa using hα) hδ
    (fun s hs => ?_) hg hH0)
  have hs0 : (s : ℂ) ^ (-(2 * α + 1)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    simp [hs.1.ne']
  have hD : jacobiWronskianWeight α β s ≠ 0 := exp_ne_zero _
  have hvs : v s ≠ 0 := hvδ hs
  convert hasDerivAt_div_of_jacobiWronskian (α := α) (β := β) (hw s hs.1) (hv s hs.1) hvs using 1
  rw [hWC s hs.1]
  field_simp

/-- The core of the uniqueness theorem. For `Re α ≥ 0`, let `w` and `v` solve
`f'' = μ f - ((2α + 1) coth s + (2β + 1) tanh s) f'` on `(0, ∞)`, with `w → 0` and `v → 1` at
`0+`. Then `w` vanishes on `(0, ∞)`. -/
private theorem eq_zero_of_tendsto_nhdsGT {α β μ : ℂ} (hα : 0 ≤ α.re) {w w' v v' : ℝ → ℂ}
    (hw : ∀ s : ℝ, 0 < s → HasDerivAt w (w' s) s)
    (hw' : ∀ s : ℝ, 0 < s → HasDerivAt w' (μ * w s - jacobiCoeff α β s * w' s) s)
    (hv : ∀ s : ℝ, 0 < s → HasDerivAt v (v' s) s)
    (hv' : ∀ s : ℝ, 0 < s → HasDerivAt v' (μ * v s - jacobiCoeff α β s * v' s) s)
    (hw0 : Tendsto w (𝓝[>] 0) (𝓝 0)) (hv0 : Tendsto v (𝓝[>] 0) (𝓝 1)) {s : ℝ} (hs : 0 < s) :
    w s = 0 := by
  have hW := fun s (hs : 0 < s) => jacobiWronskian_eq_zero hα hw hw' hv hv' hw0 hv0 hs
  -- Near `0`, `v ≠ 0` and `w / v` has derivative `0`, so it is constant, with limit `0`.
  obtain ⟨δ, hδ, hvδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hv0.eventually_ne one_ne_zero)
  have hδ : 0 < δ := hδ
  have hH : ∀ s ∈ Ioo 0 δ, HasDerivAt (fun s => w s / v s) 0 s := fun s hs => by
    simpa [hW s hs.1] using
      hasDerivAt_div_of_jacobiWronskian (α := α) (β := β) (hw s hs.1) (hv s hs.1) (hvδ hs)
  have hmid : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hconst : ∀ s ∈ Ioo 0 δ, w s / v s = w (δ / 2) / v (δ / 2) := fun s hs =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hH s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hH s hs).deriv) hs hmid
  have hH0 : Tendsto (fun s => w s / v s) (𝓝[>] 0) (𝓝 0) := by
    rw [← zero_div (1 : ℂ)]
    exact hw0.div hv0 one_ne_zero
  have hwv : w (δ / 2) / v (δ / 2) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun s hs =>
      (hconst s hs).symm)) hH0
  -- So `w` vanishes at `δ / 2`, and so does `w'`, since the Wronskian vanishes there.
  have hw₀ : w (δ / 2) = 0 := (div_eq_zero_iff.mp hwv).resolve_right (hvδ hmid)
  have hw₀' : w' (δ / 2) = 0 := by
    have h := hW (δ / 2) hmid.1
    rw [hw₀, zero_mul, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero, mul_eq_zero] at h
    exact (h.resolve_left (exp_ne_zero _)).resolve_right (hvδ hmid)
  exact eq_zero_of_eq_zero_of_eq_zero hw hw' hmid.1 hw₀ hw₀' hs

/-- A twice differentiable solution of the Jacobi equation at `s` has second derivative
`μ u - ((2α + 1) coth s + (2β + 1) tanh s) u'` there. -/
private theorem hasDerivAt_deriv_of_jacobiOperator {α β μ : ℂ} {u : ℝ → ℂ} {s : ℝ}
    (hu : DifferentiableAt ℝ (deriv u) s) (heq : jacobiOperator α β u s = μ * u s) :
    HasDerivAt (deriv u) (μ * u s - jacobiCoeff α β s * deriv u s) s := by
  convert hu.hasDerivAt using 1
  rw [jacobiOperator_def] at heq
  rw [jacobiCoeff]
  linear_combination -heq

/-- **Uniqueness of the Jacobi function**, scaled form: for `Re α ≥ 0`, a solution `u` of the Jacobi
equation `L u = -(λ² + ρ²) u` on `(0, ∞)`, twice differentiable there and continuous at `0`
within `[0, ∞)`, is `u(0) φ_λ` on `[0, ∞)`. -/
theorem eq_mul_jacobiFunction_of_jacobiOperator (α β lam : ℂ) (hα : 0 ≤ α.re) {u : ℝ → ℂ}
    (hu : DifferentiableOn ℝ u (Ioi 0)) (hu' : DifferentiableOn ℝ (deriv u) (Ioi 0))
    (hc : ContinuousWithinAt u (Ici 0) 0)
    (heq : ∀ t > 0, jacobiOperator α β u t = -(lam ^ 2 + (α + β + 1) ^ 2) * u t) :
    ∀ t ≥ 0, u t = u 0 * jacobiFunction α β lam t := by
  set φ := jacobiFunction α β lam
  have hα1 : ∀ k : ℕ, α + 1 ≠ -k := fun k hk => by
    have h := congrArg re hk
    simp only [add_re, one_re, neg_re, natCast_re] at h
    linarith [k.cast_nonneg (α := ℝ)]
  have hφ : ContDiff ℝ 2 φ := contDiff_jacobiFunction α β lam
  have hφd : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hφd' : Differentiable ℝ (deriv φ) :=
    (hφ.iterate_deriv' 1 1).differentiable one_ne_zero
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 1) := by
    rw [← jacobiFunction_zero α β lam hα1]
    exact hφd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  -- `w = u - u(0) φ` solves the equation and tends to `0` at `0`.
  have hw : ∀ s : ℝ, 0 < s → u s - u 0 * φ s = 0 := fun s hs =>
    eq_zero_of_tendsto_nhdsGT hα (w := fun s => u s - u 0 * φ s)
    (w' := fun s => deriv u s - u 0 * deriv φ s)
    (fun s hs => (hu.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt.sub
      ((hφd s).hasDerivAt.const_mul _))
    (fun s hs => by
      convert (hasDerivAt_deriv_of_jacobiOperator (hu'.differentiableAt (Ioi_mem_nhds hs))
        (heq s hs)).sub ((hasDerivAt_deriv_of_jacobiOperator (hφd' s)
          (jacobiOperator_jacobiFunction α β lam hs.ne')).const_mul (u 0)) using 1
      ring)
    (fun s _ => (hφd s).hasDerivAt)
    (fun s hs => hasDerivAt_deriv_of_jacobiOperator (hφd' s)
      (jacobiOperator_jacobiFunction α β lam hs.ne'))
    (by simpa using hu0.sub (hφ0.const_mul (u 0))) hφ0 hs
  intro t ht
  rcases ht.lt_or_eq with ht | rfl
  · exact sub_eq_zero.mp (hw t ht)
  · simp only [φ, jacobiFunction_zero α β lam hα1, mul_one]

/-- **Uniqueness of the Jacobi function**: for `Re α ≥ 0`, a solution `u` of the Jacobi equation
`L u = -(λ² + ρ²) u` on `(0, ∞)`, twice differentiable there, continuous at `0` within `[0, ∞)`
and with `u(0) = 1`, is the Jacobi function `φ_λ` on `[0, ∞)`. -/
theorem eq_jacobiFunction_of_jacobiOperator (α β lam : ℂ) (hα : 0 ≤ α.re) {u : ℝ → ℂ}
    (hu : DifferentiableOn ℝ u (Ioi 0)) (hu' : DifferentiableOn ℝ (deriv u) (Ioi 0))
    (hc : ContinuousWithinAt u (Ici 0) 0) (h0 : u 0 = 1)
    (heq : ∀ t > 0, jacobiOperator α β u t = -(lam ^ 2 + (α + β + 1) ^ 2) * u t) :
    ∀ t ≥ 0, u t = jacobiFunction α β lam t := fun t ht => by
  simpa [h0] using eq_mul_jacobiFunction_of_jacobiOperator α β lam hα hu hu' hc heq t ht

end Complex
