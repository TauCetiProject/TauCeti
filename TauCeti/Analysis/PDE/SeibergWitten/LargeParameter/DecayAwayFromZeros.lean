/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.ExponentialDecay
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.PhaseDecay
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.ModulusLowerBound
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Exponential decay of flat limits away from their zeros

Let `V = ℂ_base × ℂ_normal` be flat four-space with a constant orthogonal complex structure `J`
and Kähler form `ω`, and let `(b, α u₀)` be a smooth solution of the flat large-parameter
Seiberg–Witten equations at a parameter `r`, with `u₀` a constant unit spinor on the canonical
line:

`∑ₖ c(eₖ) ∇_{eₖ}(α u₀) = 0`,  `F + ⋆F = (r / 4) ω - q(√r α u₀)`,  `F = -db`.

Its length scale is `h = (2 r)^(-1/2)`. Taubes's Proposition 4.4 says that such a solution is
exponentially close to the vacuum away from the zeros of `α`, on the scale `h`: the curvature
`F`, the covariant derivative `∇_a α`, the vacuum defect `1 - |α|²` and the phase form
`τ = a - a_α`, the difference of the connection and the canonical connection of `α`, decay like
`exp (-c √r d)` in the distance `d` to `α⁻¹(0)`.

The interior estimates
`TauCeti.SeibergWitten.one_sub_norm_sq_le_two_mul_mul_exp_of_add_hodgeStar_eq`,
`TauCeti.SeibergWitten.norm_le_mul_exp_of_add_hodgeStar_eq`,
`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq` and
`TauCeti.SeibergWitten.norm_covariantDeriv_le_mul_exp_of_add_hodgeStar_eq` prove this decay on a
ball on which `|α|²` stays above a constant `θ > 0`, which they take as a hypothesis. This file
supplies that lower bound at every point at distance at least `ϱ h` from the zeros, with `θ`
uniform over a class of solutions, and so states the decay in terms of the distance to the
zeros alone.

**The class.** The constants depend on bounds `A m R` and `B m R` on the derivatives of order `m`
of the curvature and of the section, blown up by `h` about each point, on the ball of radius `R`,
and on Taubes's quadratic bound `E_r(B_τ) ≤ C τ²` on the defect energy
`E_r(B) = (r / 4) ∫_B |1 - |α|²|` (`TauCeti.SeibergWitten.defectMeasure`) at every radius
`τ ≥ c₀ / √r`. These are the bounds that the blown-up limits of Taubes's large-parameter solutions
satisfy. For the vacuum defect and the curvature the section is also assumed to satisfy
`|α| ≤ 1`, as such limits do.

**The lower bound by rescaling.** Pulling `(b, α)` back along `y ↦ s⁻¹ • y` gives a solution at
the parameter `r' = s² r`, whose blow-up by its scale `h' = s h` about `s • x` is the blow-up of
`(b, α)` by `h` about `x`; the quadratic defect bound is invariant. The uniform lower bound for
large-parameter solutions at parameters `r' ≥ r₀`
(`TauCeti.SeibergWitten.exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero`, proved by
Taubes's blow-up argument, Hurwitz's theorem for flat pairs and the classification of zero-free
flat limits) therefore applies to the rescaled solution with `r'` large, and gives `θ` for
`(b, α)` at every parameter
(`exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero_of_add_hodgeStar_eq`).
Unqualified names below are in the namespace `TauCeti.SeibergWitten`.

**The decay.** If `α` has no zeros within distance `R + ϱ h` of `z`, every point of the closed ball
of radius `R` about `z` is at distance at least `ϱ h` from the zeros, so `|α|² ≥ θ` there, and the
interior estimates apply with the rate `c = √(r θ / 2) = √θ / (2 h)`. The derivative bounds at
order one and zero bound `∇_a α` by `B / h`, and the curvature by `K₀ A / h²`. The resulting
constants `K` and `κ` depend only on the bounds of the class:

* `‖τ(z)‖ ≤ (K / h) exp (-κ R / h)`
  (`exists_pos_forall_norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq`);
* `‖∇_a α(z)‖ ≤ (K / h) exp (-κ R / h)`
  (`exists_pos_forall_norm_covariantDeriv_le_mul_exp_of_add_hodgeStar_eq`);
* `1 - |α(z)|² ≤ K exp (-κ R / h)`
  (`exists_pos_forall_one_sub_norm_sq_le_mul_exp_of_add_hodgeStar_eq`);
* `‖F(z)‖ ≤ (K / h²) exp (-κ R / h)`
  (`exists_pos_forall_norm_le_mul_exp_of_add_hodgeStar_eq`).

Since `1 / h = √(2 r)`, these are the bounds `C √r exp (-c √r R)` and `C r exp (-c √r R)` at
distance `R + ϱ h` from `α⁻¹(0)`.

## Main results

All in the namespace `TauCeti.SeibergWitten`:

* `exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero_of_add_hodgeStar_eq`: the uniform
  lower bound `|α|² ≥ θ` at distance `ϱ h` from the zeros.
* `exists_pos_forall_norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq`,
  `exists_pos_forall_norm_covariantDeriv_le_mul_exp_of_add_hodgeStar_eq`,
  `exists_pos_forall_one_sub_norm_sq_le_mul_exp_of_add_hodgeStar_eq`,
  `exists_pos_forall_norm_le_mul_exp_of_add_hodgeStar_eq`: exponential
  decay of the phase form, the covariant derivative, the vacuum defect and the curvature away from
  the zeros, with uniform constants.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Propositions 4.2 and 4.4).
-/

public section

open CliffordAlgebra Filter Metric Module MeasureTheory Set
open scoped Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The preimage of a closed ball about `p` under the dilation `z ↦ p + c • z` about its centre,
for `c > 0`. -/
private theorem preimage_add_smul_closedBall {p : V} {c t : ℝ} (hc : 0 < c) :
    (fun z ↦ p + c • z) ⁻¹' closedBall p t = closedBall 0 (t / c) := by
  have h := TauCeti.preimage_smul_vadd_closedBall (E := V) p (c := c) (by simpa using hc.ne')
    (t / c)
  rwa [Real.norm_of_nonneg hc.le, mul_div_cancel₀ _ hc.ne',
    show (fun y : V ↦ c • y +ᵥ p) = fun z ↦ p + c • z from
      funext fun z ↦ by rw [vadd_eq_add, add_comm]] at h

/-- Pulling back along `y ↦ s⁻¹ • y` turns the blow-up by `h' = s h` about `s • p` into the
blow-up by `h` about `p`. -/
private theorem inv_smul_add_smul_eq {s h h' : ℝ} (hs : s ≠ 0) (hsh : h' * s⁻¹ = h) (p z : V) :
    s⁻¹ • (s • p + h' • z) = p + h • z := by
  rw [smul_add, inv_smul_smul₀ hs, smul_smul, mul_comm, hsh]

/-- At the scale `h > 0` of the parameter `r`, `h² r = 1 / 2`, the product `√r h` is `√(1 / 2)`. -/
private theorem sqrt_mul_eq_of_sq_mul_eq {h r : ℝ} (hh : 0 < h) (hr : h ^ 2 * r = 1 / 2) :
    √r * h = √(1 / 2) := by
  rw [← hr, mul_comm (h ^ 2), Real.sqrt_mul' _ (sq_nonneg h), Real.sqrt_sq hh.le]

/-- The decay factor of the interior estimates at a lower bound `θ` on `|α|²`: with
`c = √(r θ / 2)` and the rate `k = c / 2`, the factor `exp (-k (R - 4 c / (c² - k²)))` is
`exp (8 / 3) exp (-√θ R / (4 h))` at the scale `h` of `r`. -/
private theorem exp_decayRate_eq {h r θ R : ℝ} (hh : 0 < h) (hr : h ^ 2 * r = 1 / 2)
    (hθ : 0 < θ) :
    Real.exp (-(√(r / 2 * θ) / 2 *
        (R - 4 * √(r / 2 * θ) / (√(r / 2 * θ) ^ 2 - (√(r / 2 * θ) / 2) ^ 2)))) =
      Real.exp (8 / 3) * Real.exp (-(√θ / 4 * R / h)) := by
  have hc : √(r / 2 * θ) = √θ / (2 * h) := by
    have hr' : r = 1 / (2 * h ^ 2) := by
      field_simp
      linarith
    rw [hr', show 1 / (2 * h ^ 2) / 2 * θ = (√θ / (2 * h)) ^ 2 by
      rw [div_pow, Real.sq_sqrt hθ.le]
      ring]
    exact Real.sqrt_sq (by positivity)
  rw [← Real.exp_add, hc]
  congr 1
  field_simp
  ring

/-- A bound on the first iterated covariant derivative, at the origin, of the blow-up of `(b, α)`
by `h > 0` about `y` bounds the covariant derivative of `α` at `y` by its quotient by `h`. -/
private theorem norm_covariantDeriv_le_div {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {y : V}
    {h M : ℝ} (hh : 0 < h)
    (hM : ‖iteratedCovariantDeriv (fun z ↦ h • b (y + h • z)) (fun z ↦ α (y + h • z)) 1 0‖ ≤
      M) :
    ‖covariantDeriv b α y‖ ≤ M / h := by
  rw [norm_iteratedCovariantDeriv_one, covariantDeriv_comp_add_smul, smul_zero, add_zero,
    norm_smul, Real.norm_of_nonneg hh.le] at hM
  rw [le_div_iff₀ hh, mul_comm]
  exact hM

variable [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-- The comass norm of a two-form bounds its norm as a two-vector, up to a constant. -/
private theorem exists_norm_alternatingFormEquiv_symm_le :
    ∃ K₀ ≥ 0, ∀ ω : V [⋀^Fin 2]→L[ℝ] ℝ, ‖(alternatingFormEquiv V 2).symm ω‖ ≤ K₀ * ‖ω‖ :=
  ⟨_, norm_nonneg _, fun ω ↦
    (LinearMap.toContinuousLinearMap (alternatingFormEquiv V 2).symm.toLinearMap).le_opNorm ω⟩

/-- The bounds of the blow-ups at the origin bound the curvature and the covariant derivative:
`‖F‖ ≤ K₀ A / h²` and `‖∇_a α‖ ≤ B / h`. -/
private theorem norm_le_div_sq_of_norm_iteratedFDeriv_le {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {y : V}
    {h K₀ A : ℝ} (hh : 0 < h)
    (hK₀ : ∀ ω : V [⋀^Fin 2]→L[ℝ] ℝ, ‖(alternatingFormEquiv V 2).symm ω‖ ≤ K₀ * ‖ω‖)
    (hA : ‖iteratedFDeriv ℝ 0 (extDeriv fun z ↦ h • b (y + h • z)) 0‖ ≤ A) (hK₀0 : 0 ≤ K₀) :
    ‖(alternatingFormEquiv V 2).symm (-extDeriv b y)‖ ≤ K₀ * A / h ^ 2 := by
  have hblow := alternatingFormEquiv_symm_neg_extDeriv_comp_add_smul h b y 0
  rw [smul_zero, add_zero] at hblow
  rw [norm_iteratedFDeriv_zero] at hA
  have h1 := hK₀ (-extDeriv (fun z ↦ h • b (y + h • z)) 0)
  rw [hblow, norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg h)] at h1
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left hA hK₀0)

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)

/-! ### Rescaling a flat limit

A solution `(b, α u₀)` of the flat equations at the parameter `r`, with scale `h`, pulled back
along `y ↦ s⁻¹ • y`, is a solution `(b', α' u₀)` at the parameter `r'` with scale `h' = s h`, whose
blow-up by `h'` about `s • x` is the blow-up of `(b, α)` by `h` about `x`. The section is written as
the pair of coefficients `(α', 0)` of the two spinors `u₀, u₀`, the form in which the lower bound
`TauCeti.SeibergWitten.exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero` takes it. -/

omit [FiniteDimensional ℂ W] in
/-- The rescaled pair solves the Dirac equation. -/
private theorem sum_sum_covariantDeriv_rescale_eq_zero {b : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {α : V → ℂ} {s : ℝ} (hD : ∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (y : V) :
    ∑ i, ∑ j, covariantDeriv (fun y ↦ s⁻¹ • b (s⁻¹ • y))
        (![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] j) y (e i) •
      ρ (ι Q (e i)) (((fun _ ↦ u₀) j : positiveHalfSpinors o ρ) : W) = 0 := by
  have h1 : covariantDeriv (fun y ↦ s⁻¹ • b (s⁻¹ • y))
      (![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] 1) y = 0 := by
    ext v
    simp [covariantDeriv_apply]
  have h0 : covariantDeriv (fun y ↦ s⁻¹ • b (s⁻¹ • y)) (![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] 0) y =
      s⁻¹ • covariantDeriv b α (s⁻¹ • y) := by
    simpa using covariantDeriv_comp_add_smul (0 : V) s⁻¹ b α y
  simp only [Fin.sum_univ_two, h0, h1, zero_apply, zero_smul, add_zero, smul_apply,
    Complex.real_smul, mul_smul, ← Finset.smul_sum, hD (s⁻¹ • y), smul_zero]

include hkl in
/-- The rescaled pair solves the curvature equation at the parameter `r'`. -/
private theorem add_hodgeStar_rescale_eq {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ}
    {h r h' r' s : ℝ} (hr : h ^ 2 * r = 1 / 2) (hr' : h' ^ 2 * r' = 1 / 2) (hsh : h' * s⁻¹ = h)
    (hF : ∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V)) (y : V) :
    (alternatingFormEquiv V 2).symm (-extDeriv (fun y ↦ s⁻¹ • b (s⁻¹ • y)) y) +
        o.hodgeStar hkl
          ((alternatingFormEquiv V 2).symm (-extDeriv (fun y ↦ s⁻¹ • b (s⁻¹ • y)) y)) =
      (r' / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
        (((√r' : ℝ) : ℂ) • ∑ j, ![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] j y • (fun _ ↦ u₀) j) :
          ⋀[ℝ]^2 V) - (fun _ ↦ (0 : ⋀[ℝ]^2 V)) y := by
  have hscale : h' ^ 2 •
      (alternatingFormEquiv V 2).symm (-extDeriv (fun y ↦ s⁻¹ • b (s⁻¹ • y)) y) =
      h ^ 2 • (alternatingFormEquiv V 2).symm (-extDeriv b (s⁻¹ • y)) := by
    have hcurv := alternatingFormEquiv_symm_neg_extDeriv_comp_add_smul s⁻¹ b 0 y
    simp only [zero_add] at hcurv
    rw [hcurv, smul_smul, ← mul_pow, hsh]
  have hψ : ∑ j, ![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] j y • (fun _ ↦ u₀) j = α (s⁻¹ • y) • u₀ := by
    simp [Fin.sum_univ_two]
  have hflat := (smul_add_hodgeStar_smul_eq_iff hkl hr J.kahlerForm _ 0
    (α (s⁻¹ • y) • u₀)).2 (by rw [sub_zero]; exact hF (s⁻¹ • y))
  rw [hψ]
  refine (smul_add_hodgeStar_smul_eq_iff hkl hr' J.kahlerForm _ 0 _).1 ?_
  rw [hscale, smul_zero]
  simpa using hflat

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The quadratic bound on the defect energy passes to the rescaled pair: its defect energy on the
closed ball of radius `σ` about `s • x` is that of `(b, α)` on the closed ball of radius `σ / s`
about `x`, times `s²`. -/
private theorem defectMeasure_rescale_le {α : V → ℂ} {x : V} {h r h' r' s C c₀ σ : ℝ}
    (hh : 0 < h) (hr : h ^ 2 * r = 1 / 2) (hh' : 0 < h') (hr' : h' ^ 2 * r' = 1 / 2) (hs : 0 < s)
    (hsh : h' * s⁻¹ = h)
    (hdef : ∀ τ, c₀ / √r ≤ τ →
      defectMeasure μ r α (fun _ ↦ (0 : ℂ)) (closedBall x τ) ≤ ENNReal.ofReal (C * τ ^ 2))
    (hσ : c₀ / √r' ≤ σ) :
    defectMeasure μ r' (![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] 0)
        (![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] 1) (closedBall (s • x) σ) ≤
      ENNReal.ofReal (C * σ ^ 2) := by
  -- Both energies are read on the blown-up ball of radius `σ / h'`.
  have e1 := setLIntegral_preimage_add_smul_eq_mul_defectMeasure (μ := μ) hh'.ne' hr'
    (![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] 0) (![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] 1) (s • x)
    (closedBall (s • x) σ)
  have e2 := setLIntegral_preimage_add_smul_eq_mul_defectMeasure (μ := μ) hh.ne' hr α
    (fun _ ↦ (0 : ℂ)) x (closedBall x (s⁻¹ * σ))
  have hrad : s⁻¹ * σ / h = σ / h' := by
    rw [← hsh]
    field_simp
  rw [preimage_add_smul_closedBall hh', ← hrad] at e1
  rw [preimage_add_smul_closedBall hh] at e2
  have hα0 (z : V) : ![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0] 0 (s • x + h' • z) = α (x + h • z) := by
    simp [inv_smul_add_smul_eq hs.ne' hsh]
  have hα1 (y : V) : ![fun y ↦ α (s⁻¹ • y), fun _ ↦ (0 : ℂ)] 1 y = 0 := by simp
  simp only [hα0, hα1, norm_zero] at e1
  simp only [norm_zero] at e2
  rw [e1, Fact.out (p := finrank ℝ V = 4), abs_of_pos hh, abs_of_pos hh'] at e2
  -- The smallest admissible radius scales with `h`: `c₀ / √r ≤ σ / s`.
  have hc₀ : c₀ / √r ≤ s⁻¹ * σ := by
    have hsr : √r = √r' * s := by
      have h1 := sqrt_mul_eq_of_sq_mul_eq hh hr
      have h2 := sqrt_mul_eq_of_sq_mul_eq hh' hr'
      rw [← hsh] at h1
      have h3 : (√r * s⁻¹ - √r') * h' = 0 := by linear_combination h1 - h2
      have h4 : √r * s⁻¹ = √r' := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hh'.ne')
      rw [← h4, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
    rw [hsr, div_mul_eq_div_div, div_eq_mul_inv _ s, mul_comm s⁻¹ σ]
    exact mul_le_mul_of_nonneg_right hσ (inv_nonneg.2 hs.le)
  have ha' : ENNReal.ofReal (8 * h' ^ 2 / h' ^ 4) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine (ENNReal.mul_le_mul_iff_right ha' ENNReal.ofReal_ne_top).1 ?_
  rw [e2, ← ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (8 * h ^ 2 / h ^ 4) * defectMeasure μ r α (fun _ ↦ (0 : ℂ))
        (closedBall x (s⁻¹ * σ))
      ≤ ENNReal.ofReal (8 * h ^ 2 / h ^ 4) * ENNReal.ofReal (C * (s⁻¹ * σ) ^ 2) := by
        gcongr
        exact hdef _ hc₀
    _ = ENNReal.ofReal (8 * h' ^ 2 / h' ^ 4 * (C * σ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← hsh]
        field_simp

/-! ### The lower bound away from the zeros -/

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **A uniform lower bound on a flat limit away from its zeros.** Fix bounds `A m R` and `B m R`
on the derivatives of order `m` of the blown-up curvature and section on the ball of radius `R`,
a defect constant `C`, a scale `c₀` and a radius `ϱ > 0`. There is `θ > 0` with the following
property. Let `(b, α u₀)` be a smooth solution of the flat large-parameter Dirac and curvature
equations at a parameter `r`, with `h > 0` and `h² r = 1 / 2`, and let `x` be a point such that,
blown up by `h` about `x`,

* the curvature and the section have their derivatives of order `m` on the ball of radius `R`
  bounded by `A m R` and `B m R`;
* the defect energy satisfies `E_r(B_τ(x)) ≤ C τ²` for every `τ ≥ c₀ / √r`;
* `α` has no zeros within distance `ϱ h` of `x`.

Then `θ ≤ |α x|²`. The constant `θ` depends only on the bounds, not on `r`, the solution or the
point. -/
theorem exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero_of_add_hodgeStar_eq
    (A B : ℕ → ℝ → ℝ) {C c₀ ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ θ > 0, ∀ {h r : ℝ} {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {x : V},
      0 < h → h ^ 2 * r = 1 / 2 → ContDiff ℝ (⊤ : ℕ∞) b → ContDiff ℝ (⊤ : ℕ∞) α →
      (∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0) →
      (∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (r / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V)) →
      (∀ m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h • b (x + h • z)) z‖ ≤ A m R) →
      (∀ m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedCovariantDeriv (fun z ↦ h • b (x + h • z)) (fun z ↦ α (x + h • z)) m z‖ ≤
          B m R) →
      (∀ τ, c₀ / √r ≤ τ →
        defectMeasure μ r α (fun _ ↦ (0 : ℂ)) (closedBall x τ) ≤ ENNReal.ofReal (C * τ ^ 2)) →
      (∀ y ∈ ball x (ϱ * h), α y ≠ 0) →
      θ ≤ ‖α x‖ ^ 2 := by
  obtain ⟨θ, hθ, r₀, H⟩ := exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero hkl he h₀ h₂₃
    hQ h₂ hρ (w := fun _ ↦ u₀) hu₀ hu₀₁ μ A B (ε := fun _ _ ↦ 0) (fun _ ↦ tendsto_const_nhds)
    (C := C) (c₀ := c₀) one_pos hϱ
  refine ⟨θ, hθ, fun {h r b α x} hh hr hb hα hD hF hA hB hdef hzero ↦ ?_⟩
  -- Rescale the solution to the parameter `r' = max r₀ 1`, at its scale `h'`, so that its blow-up
  -- by `h'` about `s • x` is the blow-up of `(b, α)` by `h` about `x`, where `s = h' / h`.
  set r' := max r₀ 1
  have hr'pos : 0 < r' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set h' := 1 / √(2 * r') with hh'_def
  have hh' : 0 < h' := by positivity
  have hr' : h' ^ 2 * r' = 1 / 2 := by
    rw [hh'_def, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  set s := h' / h with hs_def
  have hs : 0 < s := div_pos hh' hh
  have hsh : h' * s⁻¹ = h := by
    rw [hs_def, inv_div]
    field_simp
  have hkey := inv_smul_add_smul_eq hs.ne' hsh x
  have hblow : (fun z ↦ h' • (fun y ↦ s⁻¹ • b (s⁻¹ • y)) (s • x + h' • z)) =
      fun z ↦ h • b (x + h • z) := by
    funext z
    simp only [hkey, smul_smul, hsh]
  have hmem (y : V) (hy : y ∈ ball (s • x) (ϱ * h')) : s⁻¹ • y ∈ ball x (ϱ * h) := by
    rw [mem_ball, ← inv_smul_smul₀ hs.ne' x, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
      ← hsh, show ϱ * (h' * s⁻¹) = s⁻¹ * (ϱ * h') by ring]
    exact mul_lt_mul_of_pos_left (mem_ball.1 hy) (inv_pos.2 hs)
  have hlow := H (h := h') (r := r') (b := fun y ↦ s⁻¹ • b (s⁻¹ • y))
    (α := ![fun y ↦ α (s⁻¹ • y), fun _ ↦ 0]) (η := fun _ ↦ 0) (x := s • x) hh' hr'
    (le_max_left _ _) ((hb.comp (contDiff_id.const_smul s⁻¹)).const_smul s⁻¹)
    (fun j ↦ by
      fin_cases j
      · exact hα.comp (contDiff_id.const_smul s⁻¹)
      · exact contDiff_const)
    (sum_sum_covariantDeriv_rescale_eq_zero hD)
    (add_hodgeStar_rescale_eq hkl hr hr' hsh hF) (fun _ ↦ by simp)
    (fun m R z hz ↦ by rw [hblow]; exact hA m R z hz)
    (fun m R j z hz ↦ by
      rw [hblow]
      fin_cases j
      · simpa [hkey] using hB m R z hz
      · simpa using (norm_nonneg _).trans (hB m R z hz))
    (fun z ↦ by simp) (fun σ hσ _ ↦ defectMeasure_rescale_le μ hh hr hh' hr' hs hsh hdef hσ)
    (fun y hy ↦ by simpa using hzero _ (hmem y hy))
  simpa [inv_smul_smul₀ hs.ne'] using hlow

/-! ### Exponential decay away from the zeros -/

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **Exponential decay of the phase form of a flat limit away from its zeros.** Under the bounds
of `exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero_of_add_hodgeStar_eq`, holding about
every point, there are `K > 0` and `κ > 0` such that the phase form `τ = a - a_α`, the difference of
the connection and the canonical connection of `α`, satisfies

`‖τ(z)‖ ≤ (K / h) exp (-κ R / h)`

at every point `z` such that `α` has no zeros within distance `R + ϱ h` of `z`. Since
`h = (2 r)^(-1/2)`, this is a bound `C √r exp (-c √r R)`. -/
theorem exists_pos_forall_norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq
    (A B : ℕ → ℝ → ℝ) {C c₀ ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ K > 0, ∃ κ > 0, ∀ {h r : ℝ} {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {z : V} {R : ℝ},
      0 < h → h ^ 2 * r = 1 / 2 → ContDiff ℝ (⊤ : ℕ∞) b → ContDiff ℝ (⊤ : ℕ∞) α →
      (∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0) →
      (∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (r / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V)) →
      (∀ x m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h • b (x + h • z)) z‖ ≤ A m R) →
      (∀ x m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedCovariantDeriv (fun z ↦ h • b (x + h • z)) (fun z ↦ α (x + h • z)) m z‖ ≤
          B m R) →
      (∀ x τ, c₀ / √r ≤ τ →
        defectMeasure μ r α (fun _ ↦ (0 : ℂ)) (closedBall x τ) ≤ ENNReal.ofReal (C * τ ^ 2)) →
      0 < R → (∀ y ∈ ball z (R + ϱ * h), α y ≠ 0) →
      ‖covariantPhaseForm b α z‖ ≤ K / h * Real.exp (-(κ * R / h)) := by
  obtain ⟨θ, hθ, hlow⟩ :=
    exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃
      h₂ hρ hu₀ hu₀₁ μ A B (C := C) (c₀ := c₀) hϱ
  set B₁ := max (B 1 1) 1
  refine ⟨2 * B₁ * Real.exp (8 / 3) / √θ, by positivity, √θ / 4, by positivity,
    fun {h r b α z R} hh hr hb hα hD hF hA hB hdef hR hzero ↦ ?_⟩
  have hr0 : 0 < r := by nlinarith [sq_nonneg h]
  have hθα (y : V) (hy : y ∈ ball z R) : θ ≤ ‖α y‖ ^ 2 :=
    hlow hh hr hb hα hD hF (hA y) (hB y) (hdef y) fun y' hy' ↦ hzero y' <|
      ball_subset_ball' (by rw [mem_ball] at hy; linarith [dist_comm y z]) hy'
  have hM (y : V) : ‖covariantDeriv b α y‖ ≤ B₁ / h :=
    (norm_covariantDeriv_le_div hh (hB y 1 1 0 (mem_ball_self one_pos))).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hh.le)
  have hc : 0 < √(r / 2 * θ) := Real.sqrt_pos.2 (by positivity)
  have hdecay := norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃ h₂ hρ
    hu₀ hu₀₁ hr0.le isOpen_univ (hα.of_le (by simp)).contDiffOn (fun y _ ↦ hD y)
    (fun y _ ↦ hF y) hR (subset_univ _) hθ (k := √(r / 2 * θ) / 2) (by positivity)
    (by linarith) (Real.sq_sqrt (by positivity)).le hθα (fun y _ ↦ hM y)
  rw [exp_decayRate_eq hh hr hθ] at hdecay
  refine hdecay.trans (le_of_eq ?_)
  have : 0 < √θ := Real.sqrt_pos.2 hθ
  field_simp

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **Exponential decay of the covariant derivative of a flat limit away from its zeros.** Under
the hypotheses of
`exists_pos_forall_norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq`, there are `K > 0` and
`κ > 0` such that `‖∇_a α(z)‖ ≤ (K / h) exp (-κ R / h)` at every point `z` such that `α` has no
zeros within distance `R + ϱ h` of `z`. -/
theorem exists_pos_forall_norm_covariantDeriv_le_mul_exp_of_add_hodgeStar_eq
    (A B : ℕ → ℝ → ℝ) {C c₀ ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ K > 0, ∃ κ > 0, ∀ {h r : ℝ} {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {z : V} {R : ℝ},
      0 < h → h ^ 2 * r = 1 / 2 → ContDiff ℝ (⊤ : ℕ∞) b → ContDiff ℝ (⊤ : ℕ∞) α →
      (∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0) →
      (∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (r / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V)) →
      (∀ x m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h • b (x + h • z)) z‖ ≤ A m R) →
      (∀ x m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedCovariantDeriv (fun z ↦ h • b (x + h • z)) (fun z ↦ α (x + h • z)) m z‖ ≤
          B m R) →
      (∀ x τ, c₀ / √r ≤ τ →
        defectMeasure μ r α (fun _ ↦ (0 : ℂ)) (closedBall x τ) ≤ ENNReal.ofReal (C * τ ^ 2)) →
      0 < R → (∀ y ∈ ball z (R + ϱ * h), α y ≠ 0) →
      ‖covariantDeriv b α z‖ ≤ K / h * Real.exp (-(κ * R / h)) := by
  obtain ⟨θ, hθ, hlow⟩ :=
    exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃
      h₂ hρ hu₀ hu₀₁ μ A B (C := C) (c₀ := c₀) hϱ
  set B₀ := max (B 0 1) 1
  set B₁ := max (B 1 1) 1
  refine ⟨4 * B₁ * B₀ * Real.exp (8 / 3) / √θ, by positivity, √θ / 4, by positivity,
    fun {h r b α z R} hh hr hb hα hD hF hA hB hdef hR hzero ↦ ?_⟩
  have hr0 : 0 < r := by nlinarith [sq_nonneg h]
  have hθα (y : V) (hy : y ∈ ball z R) : θ ≤ ‖α y‖ ^ 2 :=
    hlow hh hr hb hα hD hF (hA y) (hB y) (hdef y) fun y' hy' ↦ hzero y' <|
      ball_subset_ball' (by rw [mem_ball] at hy; linarith [dist_comm y z]) hy'
  have hM (y : V) : ‖covariantDeriv b α y‖ ≤ B₁ / h :=
    (norm_covariantDeriv_le_div hh (hB y 1 1 0 (mem_ball_self one_pos))).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hh.le)
  have hαz : ‖α z‖ ≤ B₀ :=
    (by simpa using hB z 0 1 0 (mem_ball_self one_pos) : ‖α z‖ ≤ B 0 1).trans (le_max_left _ _)
  have hc : 0 < √(r / 2 * θ) := Real.sqrt_pos.2 (by positivity)
  have hdecay := norm_covariantDeriv_le_mul_exp_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃ h₂ hρ
    hu₀ hu₀₁ hr0.le isOpen_univ (hα.of_le (by simp)).contDiffOn (fun y _ ↦ hD y)
    (fun y _ ↦ hF y) hR (subset_univ _) hθ (k := √(r / 2 * θ) / 2) (by positivity)
    (by linarith) (Real.sq_sqrt (by positivity)).le hθα (fun y _ ↦ hM y)
  rw [exp_decayRate_eq hh hr hθ] at hdecay
  have : 0 < √θ := Real.sqrt_pos.2 hθ
  calc ‖covariantDeriv b α z‖
      ≤ 4 * (B₁ / h) / √θ * ‖α z‖ * (Real.exp (8 / 3) * Real.exp (-(√θ / 4 * R / h))) := hdecay
    _ ≤ 4 * (B₁ / h) / √θ * B₀ * (Real.exp (8 / 3) * Real.exp (-(√θ / 4 * R / h))) := by gcongr
    _ = _ := by field_simp

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **Exponential decay of the vacuum defect of a flat limit away from its zeros.** Under the
hypotheses of `exists_pos_forall_norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq`, with
`|α| ≤ 1`, there are `K > 0` and `κ > 0` such that `1 - |α(z)|² ≤ K exp (-κ R / h)` at every point
`z` such that `α` has no zeros within distance `R + ϱ h` of `z`. -/
theorem exists_pos_forall_one_sub_norm_sq_le_mul_exp_of_add_hodgeStar_eq
    (A B : ℕ → ℝ → ℝ) {C c₀ ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ K > 0, ∃ κ > 0, ∀ {h r : ℝ} {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {z : V} {R : ℝ},
      0 < h → h ^ 2 * r = 1 / 2 → ContDiff ℝ (⊤ : ℕ∞) b → ContDiff ℝ (⊤ : ℕ∞) α →
      (∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0) →
      (∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (r / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V)) →
      (∀ x m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h • b (x + h • z)) z‖ ≤ A m R) →
      (∀ x m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedCovariantDeriv (fun z ↦ h • b (x + h • z)) (fun z ↦ α (x + h • z)) m z‖ ≤
          B m R) →
      (∀ x τ, c₀ / √r ≤ τ →
        defectMeasure μ r α (fun _ ↦ (0 : ℂ)) (closedBall x τ) ≤ ENNReal.ofReal (C * τ ^ 2)) →
      (∀ y, ‖α y‖ ≤ 1) → 0 ≤ R → (∀ y ∈ ball z (R + ϱ * h), α y ≠ 0) →
      1 - ‖α z‖ ^ 2 ≤ K * Real.exp (-(κ * R / h)) := by
  obtain ⟨θ, hθ, hlow⟩ :=
    exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃
      h₂ hρ hu₀ hu₀₁ μ A B (C := C) (c₀ := c₀) hϱ
  refine ⟨2 * max (-Real.log θ) 1 * Real.exp (8 / 3), by positivity, √θ / 4, by positivity,
    fun {h r b α z R} hh hr hb hα hD hF hA hB hdef hα₁ hR hzero ↦ ?_⟩
  have hr0 : 0 < r := by nlinarith [sq_nonneg h]
  have hθα (y : V) (hy : y ∈ closedBall z R) : θ ≤ ‖α y‖ ^ 2 :=
    hlow hh hr hb hα hD hF (hA y) (hB y) (hdef y) fun y' hy' ↦ hzero y' <|
      ball_subset_ball' (by rw [mem_closedBall] at hy; linarith [dist_comm y z]) hy'
  have hc : 0 < √(r / 2 * θ) := Real.sqrt_pos.2 (by positivity)
  have hdecay := one_sub_norm_sq_le_two_mul_mul_exp_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃ h₂ hρ
    hu₀ hu₀₁ hr0.le isOpen_univ (hα.of_le (by simp)).contDiffOn (fun y _ ↦ hD y)
    (fun y _ ↦ hF y) hR (subset_univ _) hθ (k := √(r / 2 * θ) / 2) (by positivity)
    (by linarith) (Real.sq_sqrt (by positivity)).le hθα (fun y _ ↦ hα₁ y)
  rw [exp_decayRate_eq hh hr hθ] at hdecay
  calc 1 - ‖α z‖ ^ 2 ≤ 2 * -Real.log θ * (Real.exp (8 / 3) * Real.exp (-(√θ / 4 * R / h))) := hdecay
    _ ≤ 2 * max (-Real.log θ) 1 * (Real.exp (8 / 3) * Real.exp (-(√θ / 4 * R / h))) := by
      gcongr
      exact le_max_left _ _
    _ = _ := by ring

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **Exponential decay of the curvature of a flat limit away from its zeros.** Under the
hypotheses of `exists_pos_forall_norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq`, with
`|α| ≤ 1`, there are `K > 0` and `κ > 0` such that the real curvature `F = -db` satisfies
`‖F(z)‖ ≤ (K / h²) exp (-κ R / h)` at every point `z` such that `α` has no zeros within distance
`R + ϱ h` of `z`. Since `h = (2 r)^(-1/2)`, this is a bound `C r exp (-c √r R)`. -/
theorem exists_pos_forall_norm_le_mul_exp_of_add_hodgeStar_eq
    (A B : ℕ → ℝ → ℝ) {C c₀ ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ K > 0, ∃ κ > 0, ∀ {h r : ℝ} {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {z : V} {R : ℝ},
      0 < h → h ^ 2 * r = 1 / 2 → ContDiff ℝ (⊤ : ℕ∞) b → ContDiff ℝ (⊤ : ℕ∞) α →
      (∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0) →
      (∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (r / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V)) →
      (∀ x m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h • b (x + h • z)) z‖ ≤ A m R) →
      (∀ x m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedCovariantDeriv (fun z ↦ h • b (x + h • z)) (fun z ↦ α (x + h • z)) m z‖ ≤
          B m R) →
      (∀ x τ, c₀ / √r ≤ τ →
        defectMeasure μ r α (fun _ ↦ (0 : ℂ)) (closedBall x τ) ≤ ENNReal.ofReal (C * τ ^ 2)) →
      (∀ y, ‖α y‖ ≤ 1) → 0 ≤ R → (∀ y ∈ ball z (R + ϱ * h), α y ≠ 0) →
      ‖(alternatingFormEquiv V 2).symm (-extDeriv b z)‖ ≤ K / h ^ 2 * Real.exp (-(κ * R / h)) := by
  obtain ⟨θ, hθ, hlow⟩ :=
    exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃
      h₂ hρ hu₀ hu₀₁ μ A B (C := C) (c₀ := c₀) hϱ
  obtain ⟨K₀, hK₀, hK₀ω⟩ := exists_norm_alternatingFormEquiv_symm_le (V := V)
  set A₀ := max (A 0 1) 0
  refine ⟨√2 * (max (-Real.log θ) 1 / 4 + 2 * (K₀ * A₀)) * Real.exp (8 / 3), by positivity,
    √θ / 4, by positivity, fun {h r b α z R} hh hr hb hα hD hF hA hB hdef hα₁ hR hzero ↦ ?_⟩
  have hr0 : 0 < r := by nlinarith [sq_nonneg h]
  have hθα (y : V) (hy : y ∈ closedBall z R) : θ ≤ ‖α y‖ ^ 2 :=
    hlow hh hr hb hα hD hF (hA y) (hB y) (hdef y) fun y' hy' ↦ hzero y' <|
      ball_subset_ball' (by rw [mem_closedBall] at hy; linarith [dist_comm y z]) hy'
  have hMF (y : V) : ‖(alternatingFormEquiv V 2).symm (-extDeriv b y)‖ ≤ K₀ * A₀ / h ^ 2 :=
    (norm_le_div_sq_of_norm_iteratedFDeriv_le hh hK₀ω
      ((hA y 0 1 0 (mem_ball_self one_pos)).trans (le_max_left _ _)) hK₀)
  have hc : 0 < √(r / 2 * θ) := Real.sqrt_pos.2 (by positivity)
  have hdecay := norm_le_mul_exp_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃ h₂ hρ
    hu₀ hu₀₁ hr0.le isOpen_univ (hb.of_le (by simp)).contDiffOn (hα.of_le (by simp)).contDiffOn
    (fun y _ ↦ hD y) (fun y _ ↦ hF y) hR (subset_univ _) hθ (k := √(r / 2 * θ) / 2)
    (by positivity) (by linarith) (Real.sq_sqrt (by positivity)).le hθα (fun y _ ↦ hα₁ y)
    (fun y _ ↦ hMF y)
  rw [exp_decayRate_eq hh hr hθ] at hdecay
  have hr2 : r / 2 = 1 / (4 * h ^ 2) := by
    field_simp
    linarith
  rw [hr2] at hdecay
  calc ‖(alternatingFormEquiv V 2).symm (-extDeriv b z)‖
      ≤ √2 * (1 / (4 * h ^ 2) * -Real.log θ + 2 * (K₀ * A₀ / h ^ 2)) *
          (Real.exp (8 / 3) * Real.exp (-(√θ / 4 * R / h))) := hdecay
    _ ≤ √2 * (1 / (4 * h ^ 2) * max (-Real.log θ) 1 + 2 * (K₀ * A₀ / h ^ 2)) *
          (Real.exp (8 / 3) * Real.exp (-(√θ / 4 * R / h))) := by
      gcongr
      exact le_max_left _ _
    _ = _ := by field_simp

end TauCeti.SeibergWitten
