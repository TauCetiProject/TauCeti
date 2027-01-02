/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.KernelInterpolation.FillDistance
public import TauCeti.NumericalAnalysis.KernelInterpolation.InteriorCone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Indicator
import TauCeti.Analysis.MvPolynomial.Sampling
import TauCeti.Analysis.Normed.Module.Dual.Pi

/-!
# Local polynomial reproduction

Let `x j` be finitely many centres in a Euclidean space. Weights `u j` reproduce the `n`-th
derivative at `z` in the directions `v 1, …, v n` of the polynomials of total degree at most `ℓ` if
`∑ j, u j * p (x j) = Dⁿ p(z)[v 1, …, v n]` for each such polynomial `p`. The reproduction is local
if the weights vanish at the centres far from `z`, and stable if `∑ j, |u j|` is controlled.

On a set `Ω` that satisfies an interior cone condition such weights exist as soon as the fill
distance `h` of the centres in `Ω` is small: they vanish at the centres at distance more than `C₂ h`
from `z`, and `∑ j, |u j| ≤ C₁ h⁻ⁿ ∏ i, ‖v i‖`. The constants do not depend on the centres, on `z`
or on the directions. The centres need not lie in `Ω`, and `Ω` need not be bounded, but the fill
distance of finitely many centres in an unbounded set is infinite.

## Main results

* `TauCeti.exists_polynomialReproduction_of_closedBall`: reproduction from centres that are dense
  enough, relative to `σ`, in a closed ball of radius `σ > 0`, at points at distance at most `R σ`
  from its centre.
* `TauCeti.exists_localPolynomialReproduction`: local polynomial reproduction under an interior cone
  condition.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and
  Computational Mathematics 17, Cambridge University Press, 2004. Theorem 3.14, p. 33, and
  Theorem 11.8, p. 179. The proof here replaces the inequalities of Bernstein and Markov
  used there by a compactness argument on a fixed ball, without explicit constants.
-/

public section

open Metric Set

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Polynomial reproduction from a ball.** For a degree bound `ℓ`, an order `n` and `R` there are
`ε > 0` and `K` with the following property. If finitely many centres `x j` come within `ε σ` of
each point of the closed ball of radius `σ > 0` around `c`, then for each `z` at distance at most
`R σ` from `c` and all directions `v i` some weights `u j`, which vanish at the centres at distance
more than `2 σ` from `c`, satisfy `∑ j, |u j| ≤ K σ⁻ⁿ ∏ i, ‖v i‖` and
`∑ j, u j * f (x j) = Dⁿ f(z)[v]` for all polynomial functions `f` of total degree at most `ℓ`. -/
theorem exists_polynomialReproduction_of_closedBall (ℓ n : ℕ) (R : ℝ) :
    ∃ ε > 0, ∃ K : NNReal, ∀ {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ ι)
      (c : EuclideanSpace ℝ ι) {σ : ℝ}, 0 < σ →
      (∀ w ∈ closedBall c σ, ∃ j, dist w (x j) ≤ ε * σ) →
      ∀ z ∈ closedBall c (R * σ), ∀ v : Fin n → EuclideanSpace ℝ ι, ∃ u : κ → ℝ,
        (∀ f ∈ polynomialsDegLE ι ℓ, ∑ j, u j * f (x j) = iteratedFDeriv ℝ n f z v) ∧
        ∑ j, |u j| ≤ K * (σ ^ n)⁻¹ * ∏ i, ‖v i‖ ∧
        ∀ j, 2 * σ < dist (x j) c → u j = 0 := by
  obtain ⟨ε, hε, K, hK⟩ :=
    exists_norm_iteratedFDeriv_le_mul_of_mem_polynomialsDegLE (ι := ι) ℓ n R
  refine ⟨ε, hε, K, fun {κ} _ x c σ hσ hx z hz v ↦ ?_⟩
  have hsmooth (f : polynomialsDegLE ι ℓ) : ContDiffAt ℝ n (f : EuclideanSpace ℝ ι → ℝ) z :=
    (contDiff_of_mem_polynomialsDegLE f.property).contDiffAt
  -- The derivative `D` is a functional of the samples `g` at the centres near `c`.
  let D : polynomialsDegLE ι ℓ →ₗ[ℝ] ℝ :=
    { toFun f := iteratedFDeriv ℝ n f z v
      map_add' f g := by
        rw [Submodule.coe_add, iteratedFDeriv_add_apply (hsmooth f) (hsmooth g), add_apply]
      map_smul' a f := by
        rw [Submodule.coe_smul, iteratedFDeriv_const_smul_apply (hsmooth f), smul_apply,
          RingHom.id_apply] }
  let J : Set κ := {j | dist (x j) c ≤ 2 * σ}
  let g : polynomialsDegLE ι ℓ →ₗ[ℝ] κ → ℝ :=
    { toFun f := J.indicator fun j ↦ (f : EuclideanSpace ℝ ι → ℝ) (x j)
      map_add' f g := indicator_add J _ _
      map_smul' a f := indicator_const_smul J a _ }
  obtain ⟨u, hu, hrep⟩ := D.exists_sum_norm_le_forall_eq_sum_mul g
    (M := K * (σ ^ n)⁻¹ * ∏ i, ‖v i‖) (by positivity) fun f ↦ by
      have hf := hK x c hσ hx z hz f f.property ‖g f‖ fun j hj ↦ by
        simpa only [g, LinearMap.coe_mk, AddHom.coe_mk, indicator_of_mem (s := J) hj] using
          norm_le_pi_norm (g f) j
      calc ‖D f‖ ≤ ‖iteratedFDeriv ℝ n (f : EuclideanSpace ℝ ι → ℝ) z‖ * ∏ i, ‖v i‖ :=
            (iteratedFDeriv ℝ n (f : EuclideanSpace ℝ ι → ℝ) z).le_opNorm v
        _ ≤ K * (σ ^ n)⁻¹ * ‖g f‖ * ∏ i, ‖v i‖ := by gcongr
        _ = K * (σ ^ n)⁻¹ * (∏ i, ‖v i‖) * ‖g f‖ := mul_right_comm _ _ _
  refine ⟨J.indicator u, fun f hf ↦ ?_,
    (Finset.sum_le_sum fun j _ ↦ norm_indicator_le_norm_self u j).trans hu,
    fun j hj ↦ indicator_of_notMem (s := J) hj.not_ge u⟩
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (hrep ⟨f, hf⟩).symm
  exact (indicator_mul_left J u fun j ↦ f (x j)).symm.trans
    (indicator_mul_right J u fun j ↦ f (x j))

/-- **Local polynomial reproduction** (Wendland, Theorems 3.14 and 11.8). Let `Ω` satisfy an
interior cone condition. For a degree bound `ℓ` and an order `n` there are `h₀, C₁, C₂ > 0` such
that, for all finite families of centres `x j` whose fill distance `h` in `Ω` is at most `h₀`, all
`z ∈ Ω` and all directions `v i`, some weights `u j` satisfy
`∑ j, u j * p (x j) = Dⁿ p(z)[v]` for all polynomials `p` of total degree at most `ℓ`,
`∑ j, |u j| ≤ C₁ h⁻ⁿ ∏ i, ‖v i‖`, and `u j = 0` if `‖z - x j‖ > C₂ h`. -/
theorem exists_localPolynomialReproduction {Ω : Set (EuclideanSpace ℝ ι)} {θ r : ℝ}
    (hcone : InteriorConeCondition Ω θ r) (ℓ n : ℕ) :
    ∃ h₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ ι),
      fillDistance Ω (range x) ≤ ENNReal.ofReal h₀ →
      ∀ z ∈ Ω, ∀ v : Fin n → EuclideanSpace ℝ ι, ∃ u : κ → ℝ,
        (∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ ℓ →
          ∑ j, u j * MvPolynomial.eval (⇑(x j)) p =
            iteratedFDeriv ℝ n (fun w : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑w) p) z v) ∧
        ∑ j, |u j| ≤ C₁ * (fillDistance Ω (range x)).toReal ^ (-(n : ℤ)) * ∏ i, ‖v i‖ ∧
        ∀ j, C₂ * (fillDistance Ω (range x)).toReal < ‖z - x j‖ → u j = 0 := by
  obtain ⟨hθ, hθπ, hr, hΩ⟩ := interiorConeCondition_iff.1 hcone
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  set s := (Real.sin θ)⁻¹ with hs
  have : 0 < s := inv_pos.2 hsin
  obtain ⟨ε, hε, K, hK⟩ := exists_polynomialReproduction_of_closedBall (ι := ι) ℓ n s
  refine ⟨ε * r / (s + 1), by positivity, K * ε ^ n + 1, by positivity, (s + 2) / ε, by positivity,
    fun {κ} _ x hx z hz v ↦ ?_⟩
  have htop : fillDistance Ω (range x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  have hh₀ := ENNReal.toReal_le_of_le_ofReal (by positivity) hx
  set h := (fillDistance Ω (range x)).toReal with hh
  -- `Ω` is infinite, so finitely many centres are not dense in it.
  have hpos : 0 < h := by
    refine ENNReal.toReal_pos (fun h0 ↦ hcone.infinite ⟨z, hz⟩ ?_) htop
    rw [fillDistance_eq_zero_iff, (finite_range x).isClosed.closure_eq] at h0
    exact (finite_range x).subset h0
  -- The cone at `z` contains the ball of radius `σ = h / ε` around `c`.
  obtain ⟨ξ, hξ, hsub⟩ := hΩ z hz
  set σ := h / ε with hσ
  have hσ₀ : 0 < σ := by positivity
  set c := z + (s * σ) • ξ
  have hball : closedBall c σ ⊆ Ω := by
    refine (closedBall_subset_cone hξ (by positivity) ?_ ?_).trans hsub
    · rw [hs, mul_right_comm, inv_mul_cancel₀ hsin.ne', one_mul]
    · rw [le_div_iff₀ (by positivity)] at hh₀
      rw [← add_one_mul, hσ, mul_div_assoc', div_le_iff₀ hε]
      linarith
  have hzc : dist z c = s * σ := by
    rw [dist_self_add_right, norm_smul_of_nonneg (by positivity), hξ, mul_one]
  obtain ⟨u, hrep, hsum, hloc⟩ := hK x c hσ₀ (fun w hw ↦ by
    simpa only [hσ, mul_div_cancel₀ h hε.ne', exists_range_iff] using
      (finite_range x).isCompact.exists_mem_dist_le_toReal_fillDistance htop (hball hw))
    z (mem_closedBall.2 hzc.le) v
  refine ⟨u, fun p hp ↦ ?_, hsum.trans ?_, fun j hj ↦ hloc j ?_⟩
  · have hp' := hrep _ ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι ℓ p).2 hp)
    have hfun : polynomialEvalₗ ι p =
        fun w : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑w) p :=
      funext (polynomialEvalₗ_apply ι p)
    rwa [hfun] at hp'
  · have hσn : (σ ^ n)⁻¹ = ε ^ n * h ^ (-(n : ℤ)) := by
      rw [hσ, div_pow, inv_div, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [hσn, ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  · have h₂ : (s + 2) / ε * h = s * σ + 2 * σ := by rw [hσ]; ring
    rw [h₂, ← dist_eq_norm] at hj
    linarith [dist_triangle_right z (x j) c]

end TauCeti
