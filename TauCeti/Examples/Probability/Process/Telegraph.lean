/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.CharFun
public import TauCeti.Probability.Process.Telegraph.DiffusiveLimit

/-!
# Examples for the telegraph equation and the diffusive limit

The telegraph equation for `f y = y ^ 2` and `f y = cos (ξ y)`, the characteristic function for a symmetric start and at
the double root `r = 0`, and the scaling `a = m + 1`, `c = √(m + 1)`, for which the position at time
`t` tends to a centred Gaussian variable of variance `t`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace TauCeti.Examples.Telegraph

open TauCeti.Probability

section Fixed

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0} {σ : Ω → ℝ}
  (hindep : iIndepFun T P)
  (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (hσm : AEMeasurable σ P)
  (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (hσT : IndepFun σ (fun ω n ↦ T n ω) P)

include hindep hlaw hσm hσ hσT

/-- For `f y = y ^ 2` the telegraph equation says that `v = E[V_t 2 (x + X_t)]`, the derivative of
the second moment, satisfies `v' = 2 c² - 2 a v`. -/
example (c x t : ℝ) :
    HasDerivWithinAt
      (fun s ↦ ∫ ω, telegraphVelocity c σ T s ω * (2 * (x + telegraphPosition c σ T s ω)) ∂P)
      (2 * c ^ 2 -
        2 * a * ∫ ω, telegraphVelocity c σ T t ω * (2 * (x + telegraphPosition c σ T t ω)) ∂P)
      (Ici 0) t := by
  have := hindep.isProbabilityMeasure
  have h₁ : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := by ext y; simp
  have h₂ : deriv (fun y : ℝ ↦ 2 * y) = fun _ ↦ 2 := by ext y; simp
  have h := hasDerivWithinAt_telegraph_equation hindep hlaw hσm hσ hσT
    (f := fun y ↦ y ^ 2) (by fun_prop) c x t
  simp only [h₁, h₂, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  exact h.congr_deriv (by ring)

/-- For the test function `f y = cos (ξ y)` the space derivative is replaced by the factor `-ξ²`: the
function `u(t) = E cos (ξ (x + X_t))` has a time derivative `v` with `v' = -c² ξ² u - 2a v`. -/
example (c ξ x : ℝ) : ∃ v : ℝ → ℝ,
    (∀ t, HasDerivAt (fun s ↦ ∫ ω, Real.cos (ξ * (x + telegraphPosition c σ T s ω)) ∂P) (v t) t) ∧
      ∀ t ≥ 0, HasDerivWithinAt v (-(c ^ 2 * ξ ^ 2 *
        ∫ ω, Real.cos (ξ * (x + telegraphPosition c σ T t ω)) ∂P) - 2 * a * v t) (Ici 0) t := by
  have hlin (y : ℝ) : HasDerivAt (fun y ↦ ξ * y) ξ y := by simpa using (hasDerivAt_id y).const_mul ξ
  have h₁ : deriv (fun y ↦ Real.cos (ξ * y)) = fun y ↦ -ξ * Real.sin (ξ * y) :=
    deriv_eq fun y ↦ (hlin y).cos.congr_deriv (by ring)
  have h₂ : deriv (fun y ↦ -ξ * Real.sin (ξ * y)) = fun y ↦ -ξ ^ 2 * Real.cos (ξ * y) :=
    deriv_eq fun y ↦ ((hlin y).sin.const_mul (-ξ)).congr_deriv (by ring)
  have hf : ContDiff ℝ 2 fun y ↦ Real.cos (ξ * y) := by fun_prop
  refine ⟨_, hasDerivAt_time_integral_comp_telegraphPosition hindep hlaw hσm (C := 1)
    (hσ.mono fun ω h ↦ by rcases h with h | h <;> simp [h]) hf.of_succ c x, fun t _ ↦ ?_⟩
  refine (hasDerivWithinAt_telegraph_equation hindep hlaw hσm hσ hσT hf c x t).congr_deriv ?_
  simp only [h₁, h₂, integral_const_mul]
  ring

/-- For a symmetric start and rate `2`, speed `1`, the characteristic function at `1` is
`e^(-2t) (cosh (√3 t) + 2 sinh (√3 t) / √3)`. -/
example (ha : a = 2) (hσ₀ : ∫ ω, σ ω ∂P = 0) {t : ℝ} (ht : 0 ≤ t) :
    charFun (P.map (telegraphPosition 1 σ T t)) 1 =
      (Real.exp (-(2 * t)) * (Real.cosh (√3 * t) + 2 * (Real.sinh (√3 * t) / √3)) : ℝ) := by
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by simp
  rw [charFun_map_telegraphPosition hindep hlaw hσm hσ hσT 1 1 ht (r := (√3 : ℝ)),
    ite_eq_right h3, hσ₀, ha]
  · push_cast
    ring_nf
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), ha]
    norm_num

/-- At the double root, for speed `a` and `ξ = 1`, the characteristic function is
`e^(-at) (1 + (a + i a E[σ]) t)`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    charFun (P.map (telegraphPosition a σ T t)) 1 =
      Complex.exp (-(a * t)) * (1 + (a + Complex.I * a * (∫ ω, σ ω ∂P : ℝ)) * t) := by
  rw [charFun_map_telegraphPosition hindep hlaw hσm hσ hσT a 1 ht (r := 0) (by simp)]
  simp

end Fixed

/-- With the rates `m + 1` and the speeds `√(m + 1)` the position at time `t` converges in
distribution to the centred Gaussian law of variance `t`. -/
example {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {T : ∀ m, ℕ → Ω m → ℝ≥0}
    (hindep : ∀ m, iIndepFun (T m) (P m))
    (hlaw : ∀ m n, HasLaw (fun ω ↦ (T m n ω : ℝ)) (expMeasure (m + 1 : ℝ≥0)) (P m))
    {σ : ∀ m, Ω m → ℝ} (hσm : ∀ m, AEMeasurable (σ m) (P m))
    (hσ : ∀ m, ∀ᵐ ω ∂P m, σ m ω = 1 ∨ σ m ω = -1)
    (hσT : ∀ m, IndepFun (σ m) (fun ω n ↦ T m n ω) (P m)) {t : ℝ} (ht : 0 ≤ t) :
    TendstoInDistribution (fun m : ℕ ↦ telegraphPosition √(m + 1) (σ m) (T m) t) atTop id P
      (gaussianReal 0 t.toNNReal) := by
  have ha : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ≥0)) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_self_add) tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun m : ℕ ↦ √(m + 1 : ℝ) ^ 2 / ((m + 1 : ℝ≥0) : ℝ)) atTop (𝓝 (1 : ℝ≥0)) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have : (0 : ℝ) < m + 1 := by positivity
    rw [Real.sq_sqrt this.le]
    push_cast
    exact (div_self this.ne').symm
  have h := tendstoInDistribution_telegraphPosition ha hc hindep hlaw hσm hσ hσT ht
  rwa [one_mul] at h

end TauCeti.Examples.Telegraph
