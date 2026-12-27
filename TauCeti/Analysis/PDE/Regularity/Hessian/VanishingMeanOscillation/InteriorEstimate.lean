/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Calculus.IteratedGradient.Trace
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.PDE.Regularity.Hessian.Bootstrap
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Interpolation
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Sobolev.Wkp.Restriction.Comparison
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Sets.Opens

/-!
# The interior `W^{2,q}` estimate for `W^{2,p}` solutions, for VMO coefficients

Let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, and let

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` almost everywhere on `B_R = B(x₀, R)`

for some `u ∈ W^{2,p}(Ω)`, where `B_R ⊆ Ω`, `1 < p, q < ∞` and `f ∈ L^q(B_R)`. This file proves that
`u ∈ W^{2,q}(B_{θR})` for every `0 < θ < 1`, with the estimate

`R² ‖D²u‖_{L^q(B_{θR})} + R ‖∇u‖_{L^q(B_{θR})} + ‖u‖_{L^q(B_{θR})}
  ≤ C (R² ‖f‖_{L^q(B_R)} / λ + |B_R|^(1/q - 1/p) ‖u‖_{Lᵖ(B_R)})`,

provided that `a` is uniformly elliptic on `B_{2R}` with constants `λ ≤ Λ`, that its VMO modulus
satisfies `η_a(16 R) ≤ λ δ`, and that `R ‖b‖ ≤ B λ` and `R² |c| ≤ G λ` on `B_R`. The constants `C`
and `δ > 0` depend only on `n`, `p`, `q`, `θ`, `B`, `G` and a bound for `Λ / λ`. For `a` of
vanishing mean oscillation the smallness holds below a radius `r₀` that depends on `a`, and `C`
does not.

The solution is not assumed to have second derivatives in `L^q`, and its norm on the right is the
one in `Lᵖ`. The interior estimate of `Hessian/VanishingMeanOscillation/Normalized.lean` is the case
`p = q`, where the membership is an assumption. The interior theorem of
`Hessian/VanishingMeanOscillation/Bootstrap.lean` gives the membership without an estimate, for `a`
of vanishing mean oscillation; here a small modulus at the one radius `16 R` is enough.

## The argument

* **Integrability.** On `B_R` the coefficient agrees with one that is elliptic everywhere and has
  small mean oscillation on all balls
  (`TauCeti.PDE.UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball`). The bootstrap
  `TauCeti.PDE.exists_finset_forall_exists_wkp_value_ae_eq_of_interior_gain` passes from `p` to `q`
  through finitely many exponents known in advance. Each asks for its own bound of the mean
  oscillation, and `δ` is the smallest of them.
* **Estimate.** Let `Φ(σ)` be the left side on `B_{σR}`, now finite for `σ < 1`. For `σ < τ` the
  interior estimate in `L^q` and the interpolation of `∇u` between `D²u` and `u`
  (`TauCeti.Wkp.exists_lpNorm_gradient_ball_le`) bound `Φ(σ)` by `Φ(τ) / 4` and a multiple of
  `(τ - σ)⁻² (R² ‖f‖_{L^q} / λ + ‖u‖_{L^q(B_{τR})})`. The last norm is at most
  `ε R ‖∇u‖_{L^q(B_{τR})} + C ε⁻ᵐ |B_R|^(1/q - 1/p) ‖u‖_{Lᵖ(B_R)}`
  (`TauCeti.W1p.exists_lpNorm_value_ball_le`), and `ε` proportional to `(τ - σ)²` gives
  `Φ(σ) ≤ Φ(τ) / 2 + C (τ - σ)^(-2 - 2m) (…)`. The absorption lemma
  `TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add` removes `Φ(τ)`.

## Main declarations

* `TauCeti.PDE.exists_wkp_value_ae_eq_ball_of_vmoModulus_le`: `W^{2,q}` regularity on smaller balls
  for coefficients of small mean oscillation.
* `TauCeti.PDE.exists_lpNorm_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le`: the estimate for
  solutions already in `W^{2,q}(Ω)`, with the `Lᵖ` norm of `u` on the right for any `1 ≤ p ≤ ∞`.
* `TauCeti.PDE.exists_wkp_value_ae_eq_and_lpNorm_ball_le_of_vmoModulus_le`: regularity and estimate
  for solutions in `W^{2,p}(Ω)`.
* `TauCeti.PDE.exists_wkp_value_ae_eq_and_lpNorm_ball_le_of_memVMO`: the same below a radius `r₀`,
  for coefficients of vanishing mean oscillation.

## References

* F. Chiarenza, M. Frasca, P. Longo, *Interior `W^{2,p}` estimates for non divergence elliptic
  equations with discontinuous coefficients*, Ricerche Mat. **40** (1991), 149–168.
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.11 and Lemma 9.16.
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic Systems*,
  Princeton University Press, 1983, Chapter V, Lemma 3.1 (the absorption lemma).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace

/-! ### Absorption -/

/-- The interpolation inequality for `∇u` at the parameter `η = d / (4 (c + 1))`, where `d ≤ 1` is
the difference of the scaled radii. -/
private theorem le_quarter_add_of_forall_le {c N d h k' h' y' : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hd : 0 < d) (hd1 : d ≤ 1) (hk' : 0 ≤ k') (hh' : 0 ≤ h') (hy' : 0 ≤ y')
    (hh : ∀ {η : ℝ}, 0 < η → h ≤ η * (k' + c / d * h' + c / d ^ 2 * y') + N / η * y') :
    h ≤ 1 / 4 * (k' + h') + (c + 4 * (c + 1) * N) * (d ^ 2)⁻¹ * y' := by
  have hη : 0 < d / (4 * (c + 1)) := by positivity
  refine (hh hη).trans ?_
  have e : d / (4 * (c + 1)) * (k' + c / d * h' + c / d ^ 2 * y') + N / (d / (4 * (c + 1))) * y' =
      d / (4 * (c + 1)) * k' + c / (4 * (c + 1)) * h' +
        (c / (4 * (c + 1)) * d + 4 * (c + 1) * N * d) * (d ^ 2)⁻¹ * y' := by
    field_simp
    ring
  have b1 : d / (4 * (c + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b2 : c / (4 * (c + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b3 : c / (4 * (c + 1)) * d + 4 * (c + 1) * N * d ≤ c + 4 * (c + 1) * N := by
    refine add_le_add ?_ (mul_le_of_le_one_right (by positivity) hd1)
    exact (mul_le_of_le_one_right (by positivity) hd1).trans
      (div_le_self hc (by nlinarith))
  rw [e, mul_add (1 / 4 : ℝ)]
  gcongr

/-- The interpolation inequality for `u` at the parameter `ε = d² / (4 A)`. -/
private theorem mul_inv_sq_mul_le_of_forall_le {A C₃ m d W h' y' : ℝ} (hA : 1 ≤ A) (hd : 0 < d)
    (hd1 : d ≤ 1)
    (hint : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → y' ≤ ε * h' + C₃ * ε ^ (-m) * W) :
    A * (d ^ 2)⁻¹ * y' ≤
      1 / 4 * h' + A * (C₃ * (4 * A) ^ m) * ((d ^ 2)⁻¹ * d ^ (-(2 * m))) * W := by
  have hd2 : 0 < d ^ 2 := by positivity
  have h4 := hint (ε := d ^ 2 / (4 * A)) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith [pow_le_one₀ (n := 2) hd.le hd1]))
  have e2 : (d ^ 2 / (4 * A)) ^ (-m) = (4 * A) ^ m * d ^ (-(2 * m)) := by
    rw [Real.div_rpow hd2.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 4 * A),
      div_inv_eq_mul, mul_comm, ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]
    push_cast
    ring_nf
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  rw [e2]
  field_simp

/-- **One step of the absorption.** The estimates for the scaled norms `k`, `h`, `y` of `D²u`, `∇u`
and `u` on `B_{σR}` combine, when `y` is interpolated with a parameter proportional to
`(τ - σ)²`, into a bound of `k + h + y` at `σ` by half of its value at `τ`. -/
private theorem step_le {A₁ c N C₃ m G W d k h y k' h' y' : ℝ} (hA₁ : 0 ≤ A₁) (hc : 0 ≤ c)
    (hN : 0 ≤ N) (hC₃ : 0 ≤ C₃) (hm : 0 ≤ m) (hG : 0 ≤ G) (hW : 0 ≤ W) (hd : 0 < d) (hd1 : d ≤ 1)
    (hk' : 0 ≤ k') (hh' : 0 ≤ h') (hy' : 0 ≤ y') (hy : y ≤ y')
    (hk : d ^ 2 * k ≤ A₁ * (G + y'))
    (hh : ∀ {η : ℝ}, 0 < η → h ≤ η * (k' + c / d * h' + c / d ^ 2 * y') + N / η * y')
    (hint : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → y' ≤ ε * h' + C₃ * ε ^ (-m) * W) :
    k + h + y ≤ 1 / 2 * (k' + h' + y') +
      ((A₁ + c + 4 * (c + 1) * N + 1) *
        (1 + C₃ * (4 * (A₁ + c + 4 * (c + 1) * N + 1)) ^ m) * (G + W)) * d ^ (-(2 + 2 * m)) := by
  set A := A₁ + c + 4 * (c + 1) * N + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith [mul_nonneg hc hN]
  have hd2 : 0 < d ^ 2 := by positivity
  have hd21 : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hd1
  have hi1 : 1 ≤ (d ^ 2)⁻¹ := one_le_inv₀ hd2 |>.2 hd21
  -- The bound of `k + h + y` by the data and `y'`.
  have h1 : k ≤ A₁ * (G + y') * (d ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hd2]
    linarith
  have h2 : h ≤ 1 / 4 * (k' + h') + (c + 4 * (c + 1) * N) * (d ^ 2)⁻¹ * y' :=
    le_quarter_add_of_forall_le hc hN hd hd1 hk' hh' hy' hh
  have h3 : k + h + y ≤ 1 / 4 * (k' + h') + A * (d ^ 2)⁻¹ * (G + y') := by
    have b1 : y' ≤ (d ^ 2)⁻¹ * y' := le_mul_of_one_le_left hy' hi1
    have b2 : 0 ≤ (c + 4 * (c + 1) * N + 1) * (d ^ 2)⁻¹ * G := by positivity
    have e : A * (d ^ 2)⁻¹ * (G + y') = A₁ * (G + y') * (d ^ 2)⁻¹ +
        (c + 4 * (c + 1) * N) * (d ^ 2)⁻¹ * y' + (d ^ 2)⁻¹ * y' +
        (c + 4 * (c + 1) * N + 1) * (d ^ 2)⁻¹ * G := by rw [hA]; ring
    rw [e]
    linarith
  have e1 : (d ^ 2)⁻¹ * d ^ (-(2 * m)) = d ^ (-(2 + 2 * m)) := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    push_cast
    ring_nf
  have h5 := mul_inv_sq_mul_le_of_forall_le hA1 hd hd1 hint
  rw [e1] at h5
  have h6 : (d ^ 2)⁻¹ ≤ d ^ (-(2 + 2 * m)) := by
    rw [← e1]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith))
  have h7 : A * (d ^ 2)⁻¹ * G ≤ A * d ^ (-(2 + 2 * m)) * G := by gcongr
  have h8 : 0 ≤ A * d ^ (-(2 + 2 * m)) * W := by positivity
  have h9 : 0 ≤ A * (C₃ * (4 * A) ^ m) * d ^ (-(2 + 2 * m)) * G := by positivity
  have e3 : A * (1 + C₃ * (4 * A) ^ m) * (G + W) * d ^ (-(2 + 2 * m)) =
      A * d ^ (-(2 + 2 * m)) * G + A * d ^ (-(2 + 2 * m)) * W +
        A * (C₃ * (4 * A) ^ m) * d ^ (-(2 + 2 * m)) * G +
        A * (C₃ * (4 * A) ^ m) * d ^ (-(2 + 2 * m)) * W := by ring
  rw [e3]
  linarith

/-- **The absorption over concentric balls.** Three nonnegative monotone functions `k`, `h`, `y` of
the scaled radius, linked by the interior estimate for `k`, the interpolation inequality for `h` and
the interpolation inequality for `y` against `W`, are bounded at `θ` by the data `G + W`. -/
private theorem exists_add_add_le {A₁ c N C₃ m θ : ℝ} (hA₁ : 0 ≤ A₁) (hc : 0 ≤ c)
    (hN : 0 ≤ N) (hC₃ : 0 ≤ C₃) (hm : 0 ≤ m) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k h y : ℝ → ℝ} {G W : ℝ}, 0 ≤ G → 0 ≤ W →
      (∀ σ, 0 ≤ k σ) → (∀ σ, 0 ≤ h σ) → (∀ σ, 0 ≤ y σ) →
      MonotoneOn k (Icc θ 1) → MonotoneOn h (Icc θ 1) → MonotoneOn y (Icc θ 1) →
      (∀ {σ τ : ℝ}, θ ≤ σ → σ < τ → τ ≤ 1 → (τ - σ) ^ 2 * k σ ≤ A₁ * (G + y τ)) →
      (∀ {σ τ : ℝ}, θ ≤ σ → σ < τ → τ ≤ 1 → ∀ {η : ℝ}, 0 < η →
        h σ ≤ η * (k τ + c / (τ - σ) * h τ + c / (τ - σ) ^ 2 * y τ) + N / η * y τ) →
      (∀ {τ : ℝ}, θ ≤ τ → τ ≤ 1 → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        y τ ≤ ε * h τ + C₃ * ε ^ (-m) * W) →
      k θ + h θ + y θ ≤ C * (G + W) := by
  obtain ⟨C, hC, H⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2) (by norm_num)
    (by norm_num) (2 + 2 * m)
  set A := A₁ + c + 4 * (c + 1) * N + 1
  set D := A * (1 + C₃ * (4 * A) ^ m)
  have : 0 ≤ D := by positivity
  have : 0 < 1 - θ := sub_pos.2 hθ1
  refine ⟨C * (D * (1 - θ) ^ (-(2 + 2 * m))), by positivity,
    fun {k h y G W} hG hW hk0 hh0 hy0 hkm hhm hym h₁ h₂ h₃ => ?_⟩
  have h1mem : 1 ∈ Icc θ 1 := right_mem_Icc.2 hθ1.le
  have := H (f := fun σ => k σ + h σ + y σ) (A := D * (G + W)) (B := 0) hθ1 (by positivity)
    le_rfl ⟨k 1 + h 1 + y 1, by
      rintro _ ⟨σ, hσ, rfl⟩
      exact add_le_add (add_le_add (hkm hσ h1mem hσ.2) (hhm hσ h1mem hσ.2))
        (hym hσ h1mem hσ.2)⟩ fun σ τ hσ hστ hτ => by
      rw [add_zero]
      exact step_le hA₁ hc hN hC₃ hm hG hW (sub_pos.2 hστ) (by linarith) (hk0 τ) (hh0 τ) (hy0 τ)
        (hym ⟨hσ, hστ.le.trans hτ⟩ ⟨hσ.trans hστ.le, hτ⟩ hστ.le) (h₁ hσ hστ hτ)
        (h₂ hσ hστ hτ) (h₃ (hσ.trans hστ.le) hτ)
  refine this.trans_eq ?_
  ring

/-! ### The interpolation and interior estimates on concentric balls -/

variable {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))

/-- The interpolation inequality on the balls `B_{τR}`, `θ ≤ τ ≤ 1`, with the volume of `B_R`. -/
private theorem exists_lpNorm_value_ball_mul_le (hq_top : q ≠ ⊤) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧ ∀ {Omega : Opens 𝔼} {x₀ : 𝔼} {R : ℝ}, 0 < R →
      ball x₀ R ⊆ Omega → ∀ u : Wkp (volume : Measure 𝔼) Omega q 2,
      MemLp (Wkp.value 2 u) p (volume.restrict (ball x₀ R)) →
      ∀ {τ : ℝ}, θ ≤ τ → τ ≤ 1 → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (τ * R))) ≤
          ε * (R * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
            (volume.restrict (ball x₀ (τ * R)))) +
          C * ε ^ (-m) * (volume.real (ball x₀ R) ^ (q.toReal⁻¹ - p.toReal⁻¹) *
            lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, m, hC, hm, H⟩ := W1p.exists_lpNorm_value_ball_le (E := 𝔼) (mu := volume)
    (p := p) (q := q) hq_top
  refine ⟨C * (θ⁻¹) ^ finrank ℝ 𝔼, m, by positivity, hm,
    fun {Omega x₀ R} hR hball u hup {τ} hθτ hτ1 {ε} hε hε1 => ?_⟩
  have hτ : 0 < τ := hθ.trans_le hθτ
  have hsub : ball x₀ (τ * R) ⊆ ball x₀ R := ball_subset_ball (mul_le_of_le_one_left hR.le hτ1)
  have hres : volume.restrict (ball x₀ (τ * R)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono hsub le_rfl
  have h := H (mul_pos hτ hR) (hsub.trans hball) (Wkp.firstOrder 1 u)
    (by rw [Wkp.value_firstOrder]; exact hup.mono_measure hres) hε hε1
  rw [Wkp.value_firstOrder, Wkp.gradient_firstOrder_one] at h
  have he : -1 ≤ q.toReal⁻¹ - p.toReal⁻¹ := by
    have := ENNReal.toReal_inv_sub_toReal_inv_le_one (Fact.out : 1 ≤ p) q
    linarith
  have hvol := volume.addHaar_real_ball_div_rpow_le x₀ x₀ hR (one_le_inv₀ hτ |>.2 hτ1) he
  rw [div_inv_eq_mul, mul_comm R] at hvol
  refine h.trans ?_
  have hκ : (τ⁻¹) ^ finrank ℝ 𝔼 ≤ (θ⁻¹) ^ finrank ℝ 𝔼 := by gcongr
  calc _ ≤ ε * (1 * R * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
            (volume.restrict (ball x₀ (τ * R)))) +
          C * ε ^ (-m) * ((θ⁻¹) ^ finrank ℝ 𝔼 * volume.real (ball x₀ R) ^
            (q.toReal⁻¹ - p.toReal⁻¹) *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
        gcongr
        · exact lpNorm_nonneg
        · exact lpNorm_nonneg
        · exact hvol.trans (by gcongr)
        · exact lpNorm_mono_measure hup hres
    _ = _ := by ring

/-- The interior estimate for `D²u` between the balls `B_{σR}` and `B_{τR}`, with a constant uniform
in `σ < τ ≤ 1`. -/
private theorem exists_sq_mul_lpNorm_ball_mul_le (hq : 1 < q) (hq_top : q ≠ ⊤) (ratio B G : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : 𝔼 → 𝔼} {c : 𝔼 → ℝ}
        {x₀ : 𝔼} {R : ℝ}, 0 < R →
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → R * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → R ^ 2 * |c x| ≤ G * lam) →
      ∀ {Omega : Opens 𝔼}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure 𝔼) Omega q 2) {f : 𝔼 → ℝ},
        MemLp f q (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
      ∀ {σ τ : ℝ}, 0 < σ → σ < τ → τ ≤ 1 →
        (τ - σ) ^ 2 * (R ^ 2 *
            lpNorm (Wkp.iteratedGradient 1 u) q (volume.restrict (ball x₀ (σ * R)))) ≤
          A * (R ^ 2 * (lpNorm f q (volume.restrict (ball x₀ R)) / lam) +
            lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (τ * R)))) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_mul_lpNorm_iteratedGradient_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul
      (n := n) hq hq_top ratio
  set M := 1 + max B 0 + max G 0 with hMdef
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hG : 0 ≤ max G 0 := le_max_right _ _
  have hM : 1 ≤ M ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨C * M ^ 2, by positivity, δ, hδ, fun {lam Lam a b c x₀ R} hR hloc hell hratio hη hb hbB hc
    hcG {Omega} hball u {f} hf heq {σ τ} hσ hστ hτ => ?_⟩
  have hlam : 0 < lam := hell.pos
  have hτ0 : 0 < τ := hσ.trans hστ
  have hτR : τ * R ≤ R := mul_le_of_le_one_left hR.le hτ
  have hsub : ball x₀ (τ * R) ⊆ ball x₀ R := ball_subset_ball hτR
  have hres : volume.restrict (ball x₀ (τ * R)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono hsub le_rfl
  have h := H (β := max B 0 / R) (γ := max G 0 / R ^ 2) hloc
    (hell.mono_set (ball_subset_ball (by linarith))) hratio
    ((monotone_vmoModulus _ volume (by linarith)).trans hη) (hb.mono_measure hres)
    (hbB.mono fun x hx hxτ => by
      rw [div_mul_eq_mul_div, le_div_iff₀' hR]
      exact (hx (hsub hxτ)).trans (by gcongr; exact le_max_left _ _))
    (hc.mono_measure hres)
    (hcG.mono fun x hx hxτ => by
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
      exact (hx (hsub hxτ)).trans (by gcongr; exact le_max_left _ _))
    (hsub.trans hball) u f (ae_mono hres heq) (mul_lt_mul_of_pos_right hστ hR)
  have hlow : 1 + max B 0 / R * (τ * R) + max G 0 / R ^ 2 * (τ * R) ^ 2 ≤ M := by
    have e : 1 + max B 0 / R * (τ * R) + max G 0 / R ^ 2 * (τ * R) ^ 2 =
        1 + max B 0 * τ + max G 0 * τ ^ 2 := by field_simp
    rw [e, hMdef]
    exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_right hB hτ))
      (mul_le_of_le_one_right hG (pow_le_one₀ hτ0.le hτ))
  have hF : 0 ≤ (τ * R) ^ 2 * (lpNorm f q (volume.restrict (ball x₀ (τ * R))) / lam) :=
    mul_nonneg (sq_nonneg _) (div_nonneg lpNorm_nonneg hlam.le)
  have hy : 0 ≤ lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (τ * R))) := lpNorm_nonneg
  calc _ = (τ * R - σ * R) ^ 2 *
        lpNorm (Wkp.iteratedGradient 1 u) q (volume.restrict (ball x₀ (σ * R))) := by ring
    _ ≤ _ := h
    _ ≤ C * (M ^ 2 * ((τ * R) ^ 2 * (lpNorm f q (volume.restrict (ball x₀ (τ * R))) / lam)) +
          M ^ 2 * lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (τ * R)))) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hF hM)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow 2) hy)) C.coe_nonneg
    _ ≤ C * (M ^ 2 * (R ^ 2 * (lpNorm f q (volume.restrict (ball x₀ R)) / lam)) +
          M ^ 2 * lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (τ * R)))) := by
        gcongr
        · exact div_nonneg lpNorm_nonneg hlam.le
        · exact lpNorm_mono_measure hf hres
    _ = _ := by ring

/-- **The interior estimate in `L^q` with a lower norm of the solution.** Let `1 < q < ∞`,
`1 ≤ p ≤ ∞`, `0 < θ < 1` and `ratio, B, G ∈ ℝ`. There are constants `C` and `δ > 0`, depending only
on `n`, `p`, `q`, `θ`, `ratio`, `B` and `G`, with the following property. Let
`0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable, uniformly elliptic with the
constants `λ, Λ` on `B(x₀, 2 R)`, and of VMO modulus `η_a(16 R) ≤ λ δ`, `R > 0`. Let
`b` and `c` be measurable with `R ‖b(x)‖ ≤ B λ` and `R² |c(x)| ≤ G λ` for almost every
`x ∈ B_R = B(x₀, R) ⊆ Ω`, and let `f ∈ L^q(B_R)`. Then every `u ∈ W^{2,q}(Ω)` with `u ∈ Lᵖ(B_R)` and
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` almost everywhere on `B_R` satisfies

`R² ‖D²u‖_{L^q(B_{θR})} + R ‖∇u‖_{L^q(B_{θR})} + ‖u‖_{L^q(B_{θR})}
  ≤ C (R² ‖f‖_{L^q(B_R)} / λ + |B_R|^(1/q - 1/p) ‖u‖_{Lᵖ(B_R)})`.

For `p < q` the norm of `u` on the right is weaker than the `L^q` norm in the interior estimate of
`Hessian/VanishingMeanOscillation/Normalized.lean`. -/
theorem exists_lpNorm_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le (hq : 1 < q)
    (hq_top : q ≠ ⊤) (ratio B G : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : 𝔼 → 𝔼} {c : 𝔼 → ℝ}
        {x₀ : 𝔼} {R : ℝ}, 0 < R →
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → R * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → R ^ 2 * |c x| ≤ G * lam) →
      ∀ {Omega : Opens 𝔼}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure 𝔼) Omega q 2) {f : 𝔼 → ℝ},
        MemLp (Wkp.value 2 u) p (volume.restrict (ball x₀ R)) →
        MemLp f q (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
        R ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) q (volume.restrict (ball x₀ (θ * R))) +
          R * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
            (volume.restrict (ball x₀ (θ * R))) +
          lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (θ * R))) ≤
          C * (R ^ 2 * (lpNorm f q (volume.restrict (ball x₀ R)) / lam) +
            volume.real (ball x₀ R) ^ (q.toReal⁻¹ - p.toReal⁻¹) *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨A, hA, δ, hδ, H₁⟩ := exists_sq_mul_lpNorm_ball_mul_le (n := n) hq hq_top ratio B G
  obtain ⟨c₀, hc₀, H₂⟩ := Wkp.exists_lpNorm_gradient_ball_le (E := 𝔼) (mu := volume) hq_top
  obtain ⟨C₃, m, hC₃, hm, H₃⟩ := exists_lpNorm_value_ball_mul_le (n := n) (p := p) hq_top hθ
  obtain ⟨C, hC, H⟩ := exists_add_add_le (A₁ := A) (c := c₀) (N := finrank ℝ 𝔼 ^ 2)
    (C₃ := C₃) (m := m) hA hc₀ (by positivity) hC₃ hm hθ hθ1
  refine ⟨⟨C, hC⟩, δ, hδ, fun {lam Lam a b c x₀ R} hR hloc hell hratio hη hb hbB hc hcG {Omega}
    hball u {f} hup hf heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have hsub {τ : ℝ} (hτ : τ ≤ 1) : ball x₀ (τ * R) ⊆ ball x₀ R :=
    ball_subset_ball (mul_le_of_le_one_left hR.le hτ)
  -- The norms over `B_{σR}` are monotone in `σ`.
  have hmono {F : Type} [NormedAddCommGroup F] (g : Lp F q (volume.restrict (Omega : Set 𝔼))) :
      MonotoneOn (fun σ => lpNorm g q (volume.restrict (ball x₀ (σ * R)))) (Icc θ 1) :=
    fun σ _ τ hτ hστ => lpNorm_mono_measure
      ((Lp.memLp g).mono_measure (Measure.restrict_mono ((hsub hτ.2).trans hball) le_rfl))
      (Measure.restrict_mono (ball_subset_ball (by gcongr)) le_rfl)
  refine H (k := fun σ => R ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) q
      (volume.restrict (ball x₀ (σ * R))))
    (h := fun σ => R * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (ball x₀ (σ * R))))
    (y := fun σ => lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (σ * R))))
    (mul_nonneg (sq_nonneg R) (div_nonneg lpNorm_nonneg hlam.le))
    (mul_nonneg (by positivity) lpNorm_nonneg)
    (fun σ => mul_nonneg (sq_nonneg R) lpNorm_nonneg) (fun σ => mul_nonneg hR.le lpNorm_nonneg)
    (fun σ => lpNorm_nonneg)
    (fun σ hσ τ hτ hστ => mul_le_mul_of_nonneg_left (hmono _ hσ hτ hστ) (sq_nonneg R))
    (fun σ hσ τ hτ hστ => mul_le_mul_of_nonneg_left (hmono _ hσ hτ hστ) hR.le)
    (hmono _)
    (fun hθσ => H₁ hR hloc hell hratio hη hb hbB hc hcG hball u hf heq (hθ.trans_le hθσ)) ?_
    (H₃ hR hball u hup)
  -- The interpolation inequality for `∇u`, scaled by `R`.
  intro σ τ hθσ hστ hτ η hη
  have hσ : 0 < σ := hθ.trans_le hθσ
  refine (mul_le_mul_of_nonneg_left (H₂ u (x₀ := x₀) (mul_pos hσ hR)
    (mul_lt_mul_of_pos_right hστ hR) ((hsub hτ).trans hball) (mul_pos hη hR)) hR.le).trans_eq ?_
  rw [← sub_mul]
  field_simp

/-! ### Improvement of integrability -/

/-- **One threshold for finitely many exponents.** For a finite set `S` of finite exponents `t ≥ p`,
a small enough BMO seminorm of an everywhere elliptic `a` gives, for all `t ∈ S` at once, the
interior gain from `W^{2,p}` to `W^{2,t}` for solutions of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw = g` with `g`, `w` and
`∇w` in `Lᵗ`. -/
private theorem exists_forall_mem_finset_exists_wkp_value_ae_eq (hp : 1 < p) (hp_top : p ≠ ⊤)
    (ratio : ℝ) (S : Finset ℝ≥0∞) (hS : ∀ t ∈ S, p ≤ t ∧ t ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, ∀ [Fact (1 ≤ t)],
      ∀ {lam Lam : ℝ} {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
        bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume ≤ ENNReal.ofReal (lam * δ) →
      ∀ {V : Opens 𝔼} (w : Wkp (volume : Measure 𝔼) V p 2) {g : 𝔼 → ℝ},
        MemLp g t (volume.restrict (V : Set 𝔼)) →
        MemLp (Wkp.value 2 w) t (volume.restrict (V : Set 𝔼)) →
        MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) t (volume.restrict (V : Set 𝔼)) →
        (∀ᵐ x ∂volume.restrict (V : Set 𝔼),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = g x) →
        ∀ x ∈ V, ∃ W : Opens 𝔼, x ∈ W ∧ W ≤ V ∧ ∃ v : Wkp (volume : Measure 𝔼) W t 2,
          Wkp.value 2 v =ᵐ[volume.restrict (W : Set 𝔼)] Wkp.value 2 w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert s S _ ih =>
    obtain ⟨δ₁, hδ₁, H₁⟩ := ih fun t ht => hS t (Finset.mem_insert_of_mem ht)
    obtain ⟨hps, hs_top⟩ := hS s (Finset.mem_insert_self _ _)
    have : Fact (1 ≤ s) := ⟨hp.le.trans hps⟩
    obtain ⟨δ₂, hδ₂, H₂⟩ :=
      exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_closure_subset (n := n)
        hp hp_top (hp.trans_le hps) hs_top ratio
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht _ {lam Lam a} hloc hell hratio hbmo {V} w {g} hg
      hw hgw heq x hx => ?_⟩
    have hlam : 0 < lam := hell.pos
    rcases Finset.mem_insert.1 ht with rfl | ht
    · obtain ⟨B, hxB, hBV, hBc⟩ := Opens.exists_mem_and_isCompact_closure hx
      obtain ⟨v, hv, -⟩ := H₂ hloc hell hratio one_pos ((vmoModulus_le_bmoSeminorm _ _ _).trans
        (hbmo.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact min_le_right _ _))))
        w hg hw hgw heq hBc hBV
      exact ⟨B, hxB, subset_closure.trans hBV, v, hv⟩
    · exact H₁ t ht hloc hell hratio
        (hbmo.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact min_le_left _ _)))
        w hg hw hgw heq x hx

/-- **Interior `W^{2,q}` regularity on balls for coefficients of small mean oscillation.** Let
`1 < p < ∞`, `1 ≤ q < ∞` and `ratio ∈ ℝ`. There is `δ > 0`, depending only on `n`, `p`, `q` and
`ratio`, with the following property. Let `0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient
matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are locally
integrable, uniformly elliptic with the constants `λ, Λ` on `B(x₀, 2 R)`, and of VMO modulus
`η_a(16 R) ≤ λ δ`, `R > 0`. Let `b` and `c` be measurable and bounded on `B_R = B(x₀, R) ⊆ Ω`, and
let `f ∈ L^q(B_R)`. If
`u ∈ W^{2,p}(Ω)` solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` almost everywhere on `B_R`, then for
every `r < R` it agrees almost everywhere on `B(x₀, r)` with some `v ∈ W^{2,q}(B(x₀, r))`. -/
theorem exists_wkp_value_ae_eq_ball_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hq_top : q ≠ ⊤) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : 𝔼 → 𝔼} {c : 𝔼 → ℝ}
        {x₀ : 𝔼} {R β γ : ℝ}, 0 < R →
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) →
      ∀ {Omega : Opens 𝔼}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure 𝔼) Omega p 2) {f : 𝔼 → ℝ},
        MemLp f q (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
      ∀ {r : ℝ}, r < R →
        ∃ v : Wkp (volume : Measure 𝔼) ⟨ball x₀ r, isOpen_ball⟩ q 2,
          Wkp.value 2 v =ᵐ[volume.restrict (ball x₀ r)] Wkp.value 2 u := by
  obtain ⟨S, hS, H⟩ :=
    exists_finset_forall_exists_wkp_value_ae_eq_of_interior_gain (E := 𝔼) (p := p) (q := q) hq_top
  obtain ⟨δ, hδ, Hδ⟩ := exists_forall_mem_finset_exists_wkp_value_ae_eq (n := n) hp hp_top ratio S
    fun t ht => ⟨(hS t ht).1, ne_top_of_le_ne_top hq_top (hS t ht).2⟩
  set D : ℝ := 2 + 20 * 8 ^ finrank ℝ 𝔼 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨δ / D, div_pos hδ hD0, fun {lam Lam a b c x₀ R β γ} hR hloc hell hratio hη hb hbβ hc hcγ
    {Omega} hball u {f} hf heq {r} hr => ?_⟩
  -- A coefficient `a'` elliptic everywhere, of small mean oscillation, equal to `a` on `B_R`.
  obtain ⟨a', hloc', hell', hbmo, haa'⟩ := hell.exists_bmoSeminorm_le_and_eqOn_ball hR hloc
  have hbmo' : bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) volume ≤
      ENNReal.ofReal (lam * δ) := by
    refine (hbmo.trans (mul_le_mul_right hη _)).trans_eq ?_
    rw [show (2 + 20 * 8 ^ finrank ℝ 𝔼 : ℝ≥0∞) = ENNReal.ofReal D by
      rw [hD, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul hD0.le]
    congr 1
    field_simp
  set B : Opens 𝔼 := ⟨ball x₀ R, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hsum (w : 𝔼 → 𝔼 →L[ℝ] 𝔼) (y : 𝔼) : traceCLM ℝ 𝔼 (toEuclideanCLM (𝕜 := ℝ) (a' y) ∘L w y) =
      ∑ i, ∑ j, a' y i j * ⟪w y (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
    rw [← contraction_apply_eq_traceCLM, contraction_apply]
  obtain ⟨v, hv, -⟩ := H (Omega := B) (A := fun y => toEuclideanCLM (𝕜 := ℝ) (a' y)) (b := b)
    (c := c) (f := f) (u := Wkp.value 2 u)
    (fun t ht _ V _ _ w g hg hw hgw hw' x hx => Hδ t ht hloc' hell' hratio hbmo' w hg hw hgw
      (hw'.mono fun y hy => by rw [← hsum, hy]) x hx)
    (memLp_top_of_bound hb β ((ae_restrict_iff' measurableSet_ball).2 hbβ)).memLpLoc
    (memLp_top_of_bound hc γ ((ae_restrict_iff' measurableSet_ball).2 hcγ)).memLpLoc
    hf.memLpLoc
    (fun x hx => ⟨B, hx, Wkp.restrictL hB 2 u, Wkp.value_restrictL_ae hB 2 u, by
      have h1 := Wkp.iteratedGradient_restrictL_ae hB 0 (Wkp.lowerOrder 1 u)
      rw [← Wkp.lowerOrder_restrictL] at h1
      filter_upwards [heq, Wkp.value_restrictL_ae hB 2 u, h1,
        Wkp.iteratedGradient_restrictL_ae hB 1 u, ae_restrict_mem measurableSet_ball]
        with y hy h₀ h₁ h₂ hyB
      rw [hsum, h₀, h₁, h₂, haa' hyB, hy]⟩)
    (U := ⟨ball x₀ r, isOpen_ball⟩)
    ((isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr))
  exact ⟨v, hv⟩

/-! ### The interior estimate -/

/-- Changing the radius of the outer ball from `ρ R` to `R`, `1/2 ≤ ρ ≤ 1`, in the estimate. -/
private theorem le_of_le_mul_radius {x₀ : 𝔼} {ρ R N₂ N₁ N₀ F F' Z Z' C : ℝ} (hR : 0 < R)
    (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1) (hN₂ : 0 ≤ N₂) (hN₁ : 0 ≤ N₁) (hN₀ : 0 ≤ N₀) (hF : 0 ≤ F)
    (hZ : 0 ≤ Z) (hC : 0 ≤ C) (hF' : F ≤ F') (hZ' : Z ≤ Z')
    {e : ℝ} (he : -1 ≤ e)
    (h : (ρ * R) ^ 2 * N₂ + ρ * R * N₁ + N₀ ≤
      C * ((ρ * R) ^ 2 * F + volume.real (ball x₀ (ρ * R)) ^ e * Z)) :
    R ^ 2 * N₂ + R * N₁ + N₀ ≤
      4 * C * 2 ^ (n + 1) * (R ^ 2 * F' + volume.real (ball x₀ R) ^ e * Z') := by
  have hρ0 : 0 < ρ := by linarith
  have hvol := volume.addHaar_real_ball_div_rpow_le x₀ x₀ hR (one_le_inv₀ hρ0 |>.2 hρ1) he
  rw [div_inv_eq_mul, mul_comm R, finrank_euclideanSpace_fin] at hvol
  have hκ : (ρ⁻¹) ^ (n + 1) ≤ 2 ^ (n + 1) := by
    gcongr
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h2 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hF'0 : 0 ≤ F' := hF.trans hF'
  have b2 : R ^ 2 * N₂ ≤ 4 * ((ρ * R) ^ 2 * N₂) := by
    have : 1 ≤ 4 * ρ ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg R) hN₂]
  have b1 : R * N₁ ≤ 4 * (ρ * R * N₁) := by nlinarith [mul_nonneg hR.le hN₁]
  have b3 : (ρ * R) ^ 2 * F ≤ 2 ^ (n + 1) * (R ^ 2 * F') := by
    calc _ ≤ (1 * R) ^ 2 * F' := by gcongr
      _ = 1 * (R ^ 2 * F') := by ring
      _ ≤ _ := by gcongr
  have b4 : volume.real (ball x₀ (ρ * R)) ^ e * Z ≤
      2 ^ (n + 1) * (volume.real (ball x₀ R) ^ e * Z') := by
    rw [← mul_assoc]
    exact mul_le_mul (hvol.trans (by gcongr)) hZ' hZ (by positivity)
  calc _ ≤ 4 * ((ρ * R) ^ 2 * N₂ + ρ * R * N₁ + N₀) := by linarith
    _ ≤ 4 * (C * (2 ^ (n + 1) * (R ^ 2 * F') +
          2 ^ (n + 1) * (volume.real (ball x₀ R) ^ e * Z'))) := by
        gcongr
        exact h.trans (by gcongr)
    _ = _ := by ring

/-- **The interior `W^{2,q}` estimate for `W^{2,p}` solutions, for coefficients of small mean
oscillation.** Let `1 < p, q < ∞`, `0 < θ < 1` and `ratio, B, G ∈ ℝ`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `q`, `θ`, `ratio`, `B` and `G`, with the following property.
Let `0 < λ ≤ Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor
continuous in general, whose operators `a(x)` are locally integrable, uniformly elliptic with the
constants `λ, Λ` on `B(x₀, 2 R)`, and of VMO modulus `η_a(16 R) ≤ λ δ`, `R > 0`. Let
`b` and `c` be measurable with `R ‖b(x)‖ ≤ B λ` and `R² |c(x)| ≤ G λ` for almost every
`x ∈ B_R = B(x₀, R) ⊆ Ω`, and let `f ∈ L^q(B_R)`. If `u ∈ W^{2,p}(Ω)` solves
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` almost everywhere on `B_R`, then some `v ∈ W^{2,q}(B_{θR})` has
the value and the weak Hessian of `u` on `B_{θR}`, and

`R² ‖D²u‖_{L^q(B_{θR})} + R ‖∇u‖_{L^q(B_{θR})} + ‖u‖_{L^q(B_{θR})}
  ≤ C (R² ‖f‖_{L^q(B_R)} / λ + |B_R|^(1/q - 1/p) ‖u‖_{Lᵖ(B_R)})`. -/
theorem exists_wkp_value_ae_eq_and_lpNorm_ball_le_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) (ratio B G : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : 𝔼 → 𝔼} {c : 𝔼 → ℝ}
        {x₀ : 𝔼} {R : ℝ}, 0 < R →
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → R * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → R ^ 2 * |c x| ≤ G * lam) →
      ∀ {Omega : Opens 𝔼}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure 𝔼) Omega p 2) {f : 𝔼 → ℝ},
        MemLp f q (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
        (∃ v : Wkp (volume : Measure 𝔼) ⟨ball x₀ (θ * R), isOpen_ball⟩ q 2,
          Wkp.value 2 v =ᵐ[volume.restrict (ball x₀ (θ * R))] Wkp.value 2 u ∧
          Wkp.iteratedGradient 1 v =ᵐ[volume.restrict (ball x₀ (θ * R))]
            Wkp.iteratedGradient 1 u) ∧
        R ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) q (volume.restrict (ball x₀ (θ * R))) +
          R * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
            (volume.restrict (ball x₀ (θ * R))) +
          lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (θ * R))) ≤
          C * (R ^ 2 * (lpNorm f q (volume.restrict (ball x₀ R)) / lam) +
            volume.real (ball x₀ R) ^ (q.toReal⁻¹ - p.toReal⁻¹) *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  -- The solution is in `W^{2,q}` on the ball of radius `ρ R`, with `θ < ρ < 1`.
  obtain ⟨ρ, hρ, hρ1, hθρ⟩ : ∃ ρ : ℝ, 1 / 2 ≤ ρ ∧ ρ < 1 ∧ θ < ρ :=
    ⟨(1 + θ) / 2, by linarith, by linarith, by linarith⟩
  have hρ0 : 0 < ρ := hθ.trans hθρ
  obtain ⟨δ₁, hδ₁, H₁⟩ :=
    exists_wkp_value_ae_eq_ball_of_vmoModulus_le (n := n) (q := q) hp hp_top hq_top ratio
  obtain ⟨C, δ₂, hδ₂, H₂⟩ := exists_lpNorm_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le
    (n := n) (p := p) hq hq_top ratio B G (div_pos hθ hρ0) ((div_lt_one hρ0).2 hθρ)
  refine ⟨4 * C * 2 ^ (n + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {lam Lam a b c x₀ R} hR hloc hell
    hratio hη hb hbB hc hcG {Omega} hball u {f} hf heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have hρR : ρ * R < R := mul_lt_of_lt_one_left hR hρ1
  have hsubθ : ball x₀ (θ * R) ⊆ ball x₀ (ρ * R) := ball_subset_ball (by gcongr)
  have hsub := ball_subset_ball (x := x₀) hρR.le
  have hres : volume.restrict (ball x₀ (ρ * R)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono hsub le_rfl
  have hup : MemLp (Wkp.value 2 u) p (volume.restrict (ball x₀ R)) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono hball le_rfl)
  obtain ⟨v, hv⟩ := H₁ hR hloc hell hratio
    (hη.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact min_le_left _ _))) hb
    (hbB.mono fun x hx hxR => (le_div_iff₀' hR).2 (hx hxR)) hc
    (hcG.mono fun x hx hxR => (le_div_iff₀' (by positivity)).2 (hx hxR)) hball u hf heq hρR
  have hB : (⟨ball x₀ (ρ * R), isOpen_ball⟩ : Opens 𝔼) ≤ Omega := hsub.trans hball
  have hvg := Wkp.iteratedGradient_ae_eq_of_value_ae_eq_of_le le_rfl hB 0
    (u := Wkp.lowerOrder 1 u) (v := Wkp.lowerOrder 1 v)
    (by rwa [Wkp.value_succ 1, Wkp.value_succ 1] at hv)
  have hvH := Wkp.iteratedGradient_ae_eq_of_value_ae_eq_of_le le_rfl hB 1 hv
  have hle := H₂ (mul_pos hρ0 hR) hloc
    (hell.mono_set (ball_subset_ball (by linarith))) hratio
    ((monotone_vmoModulus _ volume (by linarith)).trans
      (hη.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact min_le_right _ _))))
    (hb.mono_measure hres) (hbB.mono fun x hx hxρ => le_trans (by gcongr) (hx (hsub hxρ)))
    (hc.mono_measure hres) (hcG.mono fun x hx hxρ => le_trans (by gcongr) (hx (hsub hxρ)))
    (Omega := ⟨ball x₀ (ρ * R), isOpen_ball⟩) subset_rfl v
    ((hup.mono_measure hres).ae_eq hv.symm) (hf.mono_measure hres) (by
      filter_upwards [ae_mono hres heq, hv, hvg, hvH] with x hx h₀ h₁ h₂
      rw [h₀, h₁, h₂, hx])
  have hθres := ae_mono (Measure.restrict_mono hsubθ (le_refl (volume : Measure 𝔼)))
  rw [← mul_assoc, div_mul_cancel₀ _ hρ0.ne', lpNorm_congr_ae (hvH.filter_mono hθres),
    lpNorm_congr_ae (hvg.filter_mono hθres), lpNorm_congr_ae (hv.filter_mono hθres),
    lpNorm_congr_ae hv] at hle
  have hW : (⟨ball x₀ (θ * R), isOpen_ball⟩ : Opens 𝔼) ≤ ⟨ball x₀ (ρ * R), isOpen_ball⟩ := hsubθ
  refine ⟨⟨Wkp.restrictL hW 2 v, (Wkp.value_restrictL_ae hW 2 v).trans (hv.filter_mono hθres),
    (Wkp.iteratedGradient_restrictL_ae hW 1 v).trans (hvH.filter_mono hθres)⟩, ?_⟩
  push_cast
  refine le_of_le_mul_radius hR hρ hρ1.le lpNorm_nonneg lpNorm_nonneg lpNorm_nonneg
    (div_nonneg lpNorm_nonneg hlam.le) lpNorm_nonneg C.coe_nonneg
    (by gcongr; exact lpNorm_mono_measure hf hres) (lpNorm_mono_measure hup hres) ?_ hle
  linarith [ENNReal.toReal_inv_sub_toReal_inv_le_one (Fact.out : 1 ≤ p) q]

/-- **The interior `W^{2,q}` estimate for `W^{2,p}` solutions, for coefficients of vanishing mean
oscillation.** Let `1 < p, q < ∞`, `0 < θ < 1` and `ratio, B, G ∈ ℝ`. There is a constant `C`,
depending only on `n`, `p`, `q`, `θ`, `ratio`, `B` and `G`, with the following property. Let `a` be
a coefficient matrix on `ℝ^{n+1}` whose operators `a(x)` have vanishing mean oscillation, and let
`0 < λ` and `Λ ≤ ratio · λ`. Then there is a radius `r₀ > 0` such that the conclusion of
`TauCeti.PDE.exists_wkp_value_ae_eq_and_lpNorm_ball_le_of_vmoModulus_le` holds on every ball
`B_R = B(x₀, R) ⊆ Ω` with `R ≤ r₀` for which `a` is uniformly elliptic with the constants `λ, Λ` on
`B(x₀, 2 R)`. The radius `r₀` depends on `a`; the constant `C` does not. -/
theorem exists_wkp_value_ae_eq_and_lpNorm_ball_le_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hq : 1 < q) (hq_top : q ≠ ⊤) (ratio B G : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ} {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume → 0 < lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {b : 𝔼 → 𝔼} {c : 𝔼 → ℝ} {x₀ : 𝔼} {R : ℝ}, 0 < R → R ≤ r₀ →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → R * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → R ^ 2 * |c x| ≤ G * lam) →
      ∀ {Omega : Opens 𝔼}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure 𝔼) Omega p 2) {f : 𝔼 → ℝ},
        MemLp f q (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
        (∃ v : Wkp (volume : Measure 𝔼) ⟨ball x₀ (θ * R), isOpen_ball⟩ q 2,
          Wkp.value 2 v =ᵐ[volume.restrict (ball x₀ (θ * R))] Wkp.value 2 u ∧
          Wkp.iteratedGradient 1 v =ᵐ[volume.restrict (ball x₀ (θ * R))]
            Wkp.iteratedGradient 1 u) ∧
        R ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) q (volume.restrict (ball x₀ (θ * R))) +
          R * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
            (volume.restrict (ball x₀ (θ * R))) +
          lpNorm (Wkp.value 2 u) q (volume.restrict (ball x₀ (θ * R))) ≤
          C * (R ^ 2 * (lpNorm f q (volume.restrict (ball x₀ R)) / lam) +
            volume.real (ball x₀ R) ^ (q.toReal⁻¹ - p.toReal⁻¹) *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, H⟩ := exists_wkp_value_ae_eq_and_lpNorm_ball_le_of_vmoModulus_le (n := n)
    hp hp_top hq hq_top ratio B G hθ hθ1
  refine ⟨C, fun {lam Lam a} hvmo hlam hratio => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hlam hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, fun hR hRr hell => H hR hvmo.memBMO.locallyIntegrable hell hratio
    ((monotone_vmoModulus _ volume (by linarith)).trans hη)⟩

end PDE

end TauCeti
