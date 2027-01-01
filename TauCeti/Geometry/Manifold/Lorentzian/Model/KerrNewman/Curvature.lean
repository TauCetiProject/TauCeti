/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Frame

/-!
# The Ricci tensor of the Kerr–Newman–(anti-)de Sitter metric

For the metric `g` of `TauCeti.Manifold.knadsMetric`, with cosmological constant `Λ` and charge
parameter `e`, the Ricci tensor is diagonal in the orthogonal frame `TauCeti.Manifold.knadsFrame`:

`Ric = (Λ - Ξ²e²/ρ⁴) g` on `e₀, e₁` and `Ric = (Λ + Ξ²e²/ρ⁴) g` on `e₂, e₃`.

So `g` solves the vacuum Einstein equation `G + Λg = 0` exactly when `e = 0`. In particular the
Kerr–(anti-)de Sitter metrics solve it, and the Kerr metric, with `e = Λ = 0`, is Ricci flat. For
every `e` the scalar curvature is `4Λ`. The sign of `Δ_r` plays no role: the results hold on every
open subset of `ℝ⁴` on which `ρ²`, `Δ_r` and `sin θ` do not vanish, so on both sides of a horizon.

## Main results

* `TauCeti.Manifold.ricciTensor_knadsFrameField` and
  `TauCeti.Manifold.ricciTensor_apply_of_forall_apply_eq_knadsMetric`: the Ricci tensor, in the
  frame and on arbitrary vectors.
* `TauCeti.Manifold.scalarCurvature_of_forall_apply_eq_knadsMetric`: the scalar curvature is `4Λ`.
* `TauCeti.Manifold.isVacuumEinstein_iff_of_forall_apply_eq_knadsMetric`: the vacuum Einstein
  equation holds exactly when `e = 0`.
* `TauCeti.Manifold.isVacuumEinstein_knadsLorentzianMetric`: the Kerr–(anti-)de Sitter metrics solve
  the vacuum Einstein equation with cosmological constant `Λ`.
* `TauCeti.Manifold.isRicciFlat_knadsLorentzianMetric`: the Kerr metric is Ricci flat.

## References

* P. Hintz, *Non-linear stability of the Kerr–Newman–de Sitter family of charged black holes*,
  Ann. PDE **4** (2018), §3.2.
* B. Carter, *Hamilton–Jacobi and Schrödinger separable solutions of Einstein's equations*,
  Comm. Math. Phys. **10** (1968), 280–310.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Real TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M a e Λ : ℝ}

/-! ### The Ricci tensor in the frame -/

/-- The traces `∑ᵢ Γᵢₖⁱ` of the connection coefficients. -/
private theorem sum_knadsFrameCoeff (k : Fin 4) (r θ : ℝ) :
    ∑ i, knadsFrameCoeff M a e Λ i k i r θ =
      ![0, 2 * (r / knadsRhoSq a r θ),
        cos θ / sin θ - 2 * a ^ 2 * (sin θ * cos θ / knadsRhoSq a r θ), 0] k := by
  fin_cases k <;> simp [Fin.sum_univ_four, knadsFrameCoeff] <;> ring

section Derivatives

variable {r θ : ℝ}

private theorem hasDerivAt_div_knadsRhoSq_radius (hρ : knadsRhoSq a r θ ≠ 0) (c : ℝ) :
    HasDerivAt (fun r ↦ c / knadsRhoSq a r θ) (-(c * (2 * r)) / knadsRhoSq a r θ ^ 2) r :=
  ((hasDerivAt_const r c).div (hasDerivAt_knadsRhoSq_radius a r θ) hρ).congr_deriv (by simp)

private theorem hasDerivAt_radius_div_knadsRhoSq (hρ : knadsRhoSq a r θ ≠ 0) :
    HasDerivAt (fun r ↦ r / knadsRhoSq a r θ)
      ((knadsRhoSq a r θ - 2 * r ^ 2) / knadsRhoSq a r θ ^ 2) r :=
  ((hasDerivAt_id' r).div (hasDerivAt_knadsRhoSq_radius a r θ) hρ).congr_deriv (by ring)

private theorem hasDerivAt_div_knadsRhoSq_angle (hρ : knadsRhoSq a r θ ≠ 0) :
    HasDerivAt (fun θ ↦ r / knadsRhoSq a r θ)
      (r * (2 * a ^ 2 * (sin θ * cos θ)) / knadsRhoSq a r θ ^ 2) θ :=
  ((hasDerivAt_const θ r).div (hasDerivAt_knadsRhoSq_angle a r θ) hρ).congr_deriv (by ring)

private theorem hasDerivAt_sin_mul_cos_div_knadsRhoSq (hρ : knadsRhoSq a r θ ≠ 0) :
    HasDerivAt (fun θ ↦ sin θ * cos θ / knadsRhoSq a r θ)
      (((cos θ ^ 2 - sin θ ^ 2) * knadsRhoSq a r θ + 2 * a ^ 2 * (sin θ * cos θ) ^ 2) /
        knadsRhoSq a r θ ^ 2) θ :=
  (((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).div
    (hasDerivAt_knadsRhoSq_angle a r θ) hρ).congr_deriv (by rw [Pi.mul_apply]; ring)

/-- The derivatives `∂_r Γⱼₖ¹`. -/
private theorem hasDerivAt_knadsFrameCoeff_radius (hρ : knadsRhoSq a r θ ≠ 0)
    (hΔ : knadsDeltaR M a e Λ r ≠ 0) (j k : Fin 4) :
    letI X := knadsDeltaR M a e Λ r
    letI X' := deriv (knadsDeltaR M a e Λ) r
    letI X'' := deriv (deriv (knadsDeltaR M a e Λ)) r
    letI Y := knadsDeltaTheta a Λ θ
    letI Q := knadsRhoSq a r θ
    letI u' := (Q - 2 * r ^ 2) / Q ^ 2
    letI w' := -(sin θ * cos θ * (2 * r)) / Q ^ 2
    letI v := X' * (r / Q) + X * u'
    HasDerivAt (fun r ↦ knadsFrameCoeff M a e Λ j k 1 r θ)
      (![![(X' * X' + X * X'') / 2 - (2 * X * X' * (r / Q) + X ^ 2 * u'), 0, 0,
          -(a * sin θ ^ 2 * Y * v)],
        ![0, u' - (X'' * (2 * X) - X' * (2 * X')) / (2 * X) ^ 2, -(a ^ 2 * w'), 0],
        ![0, -(a ^ 2 * w'), -(v / Y), 0],
        ![-(a * sin θ ^ 2 * Y * v), 0, 0, -(sin θ ^ 2 * Y * v)]] j k) r := by
  have hX := (hasDerivAt_knadsDeltaR M a e Λ r).differentiableAt.hasDerivAt
  have hX' := (hasDerivAt_deriv_knadsDeltaR M a e Λ r).differentiableAt.hasDerivAt
  have hu := hasDerivAt_radius_div_knadsRhoSq hρ
  have hw := hasDerivAt_div_knadsRhoSq_radius hρ (sin θ * cos θ)
  have hv := (hX.mul hu).const_mul (a * sin θ ^ 2 * knadsDeltaTheta a Λ θ)
  fin_cases j <;> fin_cases k
  · refine (((hX.mul hX').div_const 2).sub ((hX.pow 2).mul hu)).congr_deriv ?_
    simp
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hv.neg
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hu.sub (hX'.div (hX.const_mul 2) (by simpa using hΔ))
  · exact (hw.const_mul (a ^ 2)).neg
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact (hw.const_mul (a ^ 2)).neg
  · exact ((hX.mul hu).div_const _).neg
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hv.neg
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact ((hX.mul hu).const_mul (sin θ ^ 2 * knadsDeltaTheta a Λ θ)).neg

/-- The derivatives `∂_θ Γⱼₖ²`. -/
private theorem hasDerivAt_knadsFrameCoeff_angle (hρ : knadsRhoSq a r θ ≠ 0)
    (hΔθ : knadsDeltaTheta a Λ θ ≠ 0) (j k : Fin 4) :
    letI X := knadsDeltaR M a e Λ r
    letI Y := knadsDeltaTheta a Λ θ
    letI Y' := deriv (knadsDeltaTheta a Λ) θ
    letI Y'' := deriv (deriv (knadsDeltaTheta a Λ)) θ
    letI Q := knadsRhoSq a r θ
    letI S := sin θ
    letI C := cos θ
    letI w := S * C / Q
    letI u' := r * (2 * a ^ 2 * (S * C)) / Q ^ 2
    letI w' := ((C ^ 2 - S ^ 2) * Q + 2 * a ^ 2 * (S * C) ^ 2) / Q ^ 2
    letI v := Y' * w + Y * w'
    HasDerivAt (knadsFrameCoeff M a e Λ j k 2 r)
      (![![-(a ^ 2 * (X * v)), 0, 0, -(a * X * v)],
        ![0, a ^ 2 * v / X, u', 0],
        ![0, u', -((Y'' * (2 * Y) - Y' * (2 * Y')) / (2 * Y) ^ 2) - a ^ 2 * w', 0],
        ![-(a * X * v), 0, 0,
          -((C ^ 2 - S ^ 2) * Y ^ 2 + S * C * (2 * Y * Y') +
            (2 * S * C * (Y * Y') + S ^ 2 * (Y' * Y' + Y * Y'')) / 2 +
            a ^ 2 * ((2 * S * C * Y ^ 2 + S ^ 2 * (2 * Y * Y')) * w + S ^ 2 * Y ^ 2 * w'))]] j k)
      θ := by
  have hY := (hasDerivAt_knadsDeltaTheta a Λ θ).differentiableAt.hasDerivAt
  have hY' := (hasDerivAt_deriv_knadsDeltaTheta a Λ θ).differentiableAt.hasDerivAt
  have hu := hasDerivAt_div_knadsRhoSq_angle hρ
  have hw := hasDerivAt_sin_mul_cos_div_knadsRhoSq hρ
  have hS : HasDerivAt (fun θ ↦ sin θ ^ 2) (2 * sin θ * cos θ) θ := by
    exact ((hasDerivAt_sin θ).pow 2).congr_deriv (by simp)
  have hv := (hY.mul hw).const_mul (a * knadsDeltaR M a e Λ r)
  fin_cases j <;> fin_cases k
  · refine (((hY.const_mul (knadsDeltaR M a e Λ r)).mul hw).const_mul (a ^ 2)).neg.congr_deriv ?_
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    ring
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hv.neg
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact ((hY.mul hw).const_mul (a ^ 2)).div_const _
  · exact hu
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hu
  · exact (hY'.div (hY.const_mul 2) (by simpa using hΔθ)).neg.sub (hw.const_mul (a ^ 2))
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hv.neg
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hasDerivAt_const θ (0 : ℝ)
  · refine (((((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).mul (hY.pow 2)).add
      ((hS.mul (hY.mul hY')).div_const 2)).add
        (((hS.mul (hY.pow 2)).mul hw).const_mul (a ^ 2))).neg.congr_deriv ?_
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    ring

/-- The derivatives `∂_r (∑ᵢ Γᵢₖⁱ)`. -/
private theorem deriv_sum_knadsFrameCoeff_radius (hρ : knadsRhoSq a r θ ≠ 0) (k : Fin 4) :
    deriv (fun r ↦ ∑ i, knadsFrameCoeff M a e Λ i k i r θ) r =
      ![0, 2 * ((knadsRhoSq a r θ - 2 * r ^ 2) / knadsRhoSq a r θ ^ 2),
        2 * a ^ 2 * (sin θ * cos θ * (2 * r) / knadsRhoSq a r θ ^ 2), 0] k := by
  simp only [sum_knadsFrameCoeff]
  fin_cases k
  · simp
  · exact ((hasDerivAt_radius_div_knadsRhoSq hρ).const_mul 2).deriv
  · exact ((((hasDerivAt_div_knadsRhoSq_radius hρ (sin θ * cos θ)).const_mul
      (2 * a ^ 2)).const_sub _).congr_deriv (by simp; ring)).deriv
  · simp

/-- The derivatives `∂_θ (∑ᵢ Γᵢₖⁱ)`. -/
private theorem deriv_sum_knadsFrameCoeff_angle (hρ : knadsRhoSq a r θ ≠ 0) (hθ : sin θ ≠ 0)
    (k : Fin 4) :
    deriv (fun θ ↦ ∑ i, knadsFrameCoeff M a e Λ i k i r θ) θ =
      ![0, 2 * (r * (2 * a ^ 2 * (sin θ * cos θ)) / knadsRhoSq a r θ ^ 2),
        -(sin θ ^ 2 + cos θ ^ 2) / sin θ ^ 2 - 2 * a ^ 2 *
          (((cos θ ^ 2 - sin θ ^ 2) * knadsRhoSq a r θ + 2 * a ^ 2 * (sin θ * cos θ) ^ 2) /
            knadsRhoSq a r θ ^ 2), 0] k := by
  simp only [sum_knadsFrameCoeff]
  fin_cases k
  · simp
  · exact ((hasDerivAt_div_knadsRhoSq_angle hρ).const_mul 2).deriv
  · exact ((((hasDerivAt_cos θ).div (hasDerivAt_sin θ) hθ).congr_deriv (by ring)).sub
      ((hasDerivAt_sin_mul_cos_div_knadsRhoSq hρ).const_mul (2 * a ^ 2))).deriv
  · simp

/-- The coefficients are differentiable functions of `(r, θ)` where no denominator vanishes. -/
private theorem differentiableAt_knadsFrameCoeff (hρ : knadsRhoSq a r θ ≠ 0)
    (hΔ : knadsDeltaR M a e Λ r ≠ 0) (hΔθ : knadsDeltaTheta a Λ θ ≠ 0) (hθ : sin θ ≠ 0)
    (i j l : Fin 4) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ knadsFrameCoeff M a e Λ i j l p.1 p.2) (r, θ) := by
  have hX : Differentiable ℝ (knadsDeltaR M a e Λ) := fun r ↦
    (hasDerivAt_knadsDeltaR M a e Λ r).differentiableAt
  have hY : Differentiable ℝ (knadsDeltaTheta a Λ) := fun θ ↦
    (hasDerivAt_knadsDeltaTheta a Λ θ).differentiableAt
  have hQ : Differentiable ℝ (fun p : ℝ × ℝ ↦ knadsRhoSq a p.1 p.2) :=
    (contDiff_knadsRhoSq (k := 1)).differentiable (by simp)
  have hX2 : 2 * knadsDeltaR M a e Λ r ≠ 0 := by simpa
  have hY2 : 2 * knadsDeltaTheta a Λ θ ≠ 0 := by simpa
  have hSYQ : sin θ * knadsDeltaTheta a Λ θ * knadsRhoSq a r θ ≠ 0 := by simp [*]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [knadsFrameCoeff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val] <;>
    fun_prop (disch := assumption)

/-- The Ricci tensor in the frame, written with the connection coefficients. -/
private theorem knadsFrameCoeff_ricci (hρ : knadsRhoSq a r θ ≠ 0)
    (hΔ : knadsDeltaR M a e Λ r ≠ 0) (hΔθ : knadsDeltaTheta a Λ θ ≠ 0) (hθ : sin θ ≠ 0)
    (j k : Fin 4) :
    deriv (fun r ↦ knadsFrameCoeff M a e Λ j k 1 r θ) r +
          deriv (knadsFrameCoeff M a e Λ j k 2 r) θ -
          (deriv (fun r ↦ ∑ i, knadsFrameCoeff M a e Λ i k i r θ) r * (if j = 1 then 1 else 0) +
            deriv (fun θ ↦ ∑ i, knadsFrameCoeff M a e Λ i k i r θ) θ * (if j = 2 then 1 else 0)) +
        ∑ i, (∑ l, knadsFrameCoeff M a e Λ l i l r θ) * knadsFrameCoeff M a e Λ j k i r θ -
      ∑ i, ∑ l, knadsFrameCoeff M a e Λ i j l r θ * knadsFrameCoeff M a e Λ l k i r θ =
    if j = k then
      (Λ + ![-1, -1, 1, 1] j * (knadsXi a Λ ^ 2 * e ^ 2 / knadsRhoSq a r θ ^ 2)) *
        knadsFrameSq M a e Λ j r θ else 0 := by
  have hsc := sin_sq_add_cos_sq θ
  rw [(hasDerivAt_knadsFrameCoeff_radius hρ hΔ j k).deriv,
    (hasDerivAt_knadsFrameCoeff_angle hρ hΔθ j k).deriv,
    deriv_sum_knadsFrameCoeff_radius hρ, deriv_sum_knadsFrameCoeff_angle hρ hθ]
  simp only [sum_knadsFrameCoeff]
  have hQ := knadsRhoSq_def a r θ
  have hX := knadsDeltaR_def M a e Λ r
  have hX' := (hasDerivAt_knadsDeltaR M a e Λ r).deriv
  have hX'' := (hasDerivAt_deriv_knadsDeltaR M a e Λ r).deriv
  have hY := knadsDeltaTheta_def a Λ θ
  have hY' := (hasDerivAt_knadsDeltaTheta a Λ θ).deriv
  have hY'' := (hasDerivAt_deriv_knadsDeltaTheta a Λ θ).deriv
  have hsq : knadsFrameSq M a e Λ j r θ = ![-(knadsRhoSq a r θ * knadsDeltaR M a e Λ r),
      knadsRhoSq a r θ / knadsDeltaR M a e Λ r, knadsRhoSq a r θ / knadsDeltaTheta a Λ θ,
      knadsRhoSq a r θ * knadsDeltaTheta a Λ θ * sin θ ^ 2] j := by
    fin_cases j
    exacts [knadsFrameSq_zero .., knadsFrameSq_one .., knadsFrameSq_two .., knadsFrameSq_three ..]
  rw [hsq]
  clear hsq
  simp only [knadsFrameCoeff, Fin.sum_univ_four]
  generalize knadsRhoSq a r θ = Q at *
  generalize knadsDeltaR M a e Λ r = X at *
  generalize deriv (knadsDeltaR M a e Λ) r = X₁ at *
  generalize deriv (deriv (knadsDeltaR M a e Λ)) r = X₂ at *
  generalize knadsDeltaTheta a Λ θ = Y at *
  generalize deriv (knadsDeltaTheta a Λ) θ = Y₁ at *
  generalize deriv (deriv (knadsDeltaTheta a Λ)) θ = Y₂ at *
  generalize knadsXi a Λ = Ξ at *
  generalize sin θ = S at *
  generalize cos θ = C at *
  fin_cases j <;> fin_cases k <;> simp <;> field_simp
  -- The goals left are the entries `(0, 0)`, `(0, 3)`, `(1, 1)`, `(1, 2)`, `(2, 1)`, `(2, 2)`,
  -- `(3, 0)` and `(3, 3)`. The diagonal ones need `sin² θ + cos² θ = 1` and the values of `Δ_r`,
  -- `Δ_θ`, `ρ²` and the derivatives; the other ones are identities of rational functions.
  all_goals subst hX hX' hX'' hY hY' hY'' hQ
  · linear_combination
      (-4 * a ^ 2 * (C ^ 2 * a ^ 2 + r ^ 2) * (C ^ 2 * Λ * a ^ 2 - 3) *
        (-3 * Ξ ^ 2 * e ^ 2 + Λ * a ^ 2 * r ^ 2 + Λ * r ^ 4 + 6 * M * r - 3 * a ^ 2 -
          3 * r ^ 2) / 9) * hsc
  · ring
  · linear_combination
      (4 * a ^ 2 * (C ^ 2 * a ^ 2 + r ^ 2) * (C ^ 2 * Λ * a ^ 2 - 3) *
        (-3 * Ξ ^ 2 * e ^ 2 + Λ * a ^ 2 * r ^ 2 + Λ * r ^ 4 + 6 * M * r - 3 * a ^ 2 -
          3 * r ^ 2) / 9) * hsc
  · ring
  · ring
  · linear_combination (-4 * S ^ 2 * a ^ 2 * (C ^ 2 * a ^ 2 + r ^ 2) * (Λ * r ^ 2 + 3) *
      (C ^ 2 * Λ * a ^ 2 + 3) / 9) * hsc
  · ring
  · linear_combination (-4 * S ^ 2 * a ^ 2 * (C ^ 2 * a ^ 2 + r ^ 2) * (Λ * r ^ 2 + 3) *
      (C ^ 2 * Λ * a ^ 2 + 3) / 9) * hsc

end Derivatives

/-! ### The Ricci tensor -/

variable {U : Opens (EuclideanSpace ℝ (Fin 4))} {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) k}
  {cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
    (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)}

section General

variable [ContMDiffCovariantDerivative cov ∞]
  (hg : ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
    g x v w = knadsMetric M a e Λ x v w) (hcov : g.IsLeviCivitaConnection cov)

include hg hcov

/-- **The Ricci tensor is diagonal in the frame** `knadsFrame`, with eigenvalues `Λ - Ξ²e²/ρ⁴` on
`e₀` and `e₁`, and `Λ + Ξ²e²/ρ⁴` on `e₂` and `e₃`. -/
theorem ricciTensor_knadsFrameField (x : U) (i j : Fin 4) :
    cov.ricciTensor x (knadsFrameField U a Λ i x) (knadsFrameField U a Λ j x) =
      if i = j then
        (Λ + ![-1, -1, 1, 1] i * (knadsXi a Λ ^ 2 * e ^ 2 /
          knadsRhoSq a ((x : EuclideanSpace ℝ (Fin 4)) 1)
            ((x : EuclideanSpace ℝ (Fin 4)) 2) ^ 2)) *
          knadsFrameSq M a e Λ i ((x : EuclideanSpace ℝ (Fin 4)) 1)
            ((x : EuclideanSpace ℝ (Fin 4)) 2) else 0 := by
  obtain ⟨hΞ, hρ, hΔ, hΔθ, hθ⟩ := ne_zero_of_forall_apply_eq_knadsMetric hg x
  have hs := isLocalFrameOn_knadsFrameField hΞ
    fun y hy ↦ (ne_zero_of_forall_apply_eq_knadsMetric hg ⟨y, hy⟩).2.1
  have hΓ (i j l : Fin 4) : (fun y ↦ hs.coeff l y
      (cov (knadsFrameField U a Λ j) y (knadsFrameField U a Λ i y))) =
        fun y : U ↦ knadsFrameCoeff M a e Λ i j l ((y : E₄) 1) ((y : E₄) 2) := by
    funext y
    rw [cov_knadsFrameField hg hcov i j y]
    exact hs.coeff_sum_smul (Set.mem_univ y) _ l
  have hd (i j l : Fin 4) := differentiableAt_knadsFrameCoeff hρ hΔ hΔθ hθ i j l
  have h1 (i j l m : Fin 4) : mvfderiv 𝓘(ℝ, E₄) (fun y : U ↦
      knadsFrameCoeff M a e Λ i j l ((y : E₄) 1) ((y : E₄) 2)) x (knadsFrameField U a Λ m x) =
        deriv (fun r ↦ knadsFrameCoeff M a e Λ i j l r ((x : E₄) 2)) ((x : E₄) 1) *
            (if m = 1 then 1 else 0) +
          deriv (knadsFrameCoeff M a e Λ i j l ((x : E₄) 1)) ((x : E₄) 2) *
            (if m = 2 then 1 else 0) := by
    refine (mvfderiv_comp_radius_angle (hd i j l) _).trans ?_
    rw [knadsFrameField_apply, knadsFrame_apply_one, knadsFrame_apply_two]
  have h2 : mvfderiv 𝓘(ℝ, E₄) (fun y : U ↦
      ∑ l, knadsFrameCoeff M a e Λ l j l ((y : E₄) 1) ((y : E₄) 2)) x
        (knadsFrameField U a Λ i x) =
        deriv (fun r ↦ ∑ l, knadsFrameCoeff M a e Λ l j l r ((x : E₄) 2)) ((x : E₄) 1) *
            (if i = 1 then 1 else 0) +
          deriv (fun θ ↦ ∑ l, knadsFrameCoeff M a e Λ l j l ((x : E₄) 1) θ) ((x : E₄) 2) *
            (if i = 2 then 1 else 0) := by
    refine (mvfderiv_comp_radius_angle (f := fun r θ ↦ ∑ l, knadsFrameCoeff M a e Λ l j l r θ)
      (DifferentiableAt.fun_sum fun l _ ↦ hd l j l) _).trans ?_
    rw [knadsFrameField_apply, knadsFrame_apply_one, knadsFrame_apply_two]
  have hΓx (i j l : Fin 4) := congrFun (hΓ i j l) x
  have hΓs : (fun y ↦ ∑ l, hs.coeff l y
      (cov (knadsFrameField U a Λ j) y (knadsFrameField U a Λ l y))) =
        fun y : U ↦ ∑ l, knadsFrameCoeff M a e Λ l j l ((y : E₄) 1) ((y : E₄) 2) :=
    funext fun y ↦ Finset.sum_congr rfl fun l _ ↦ congrFun (hΓ l j l) y
  rw [hs.ricciTensor_apply_eq isOpen_univ hcov.isTorsionFree (Set.mem_univ x), hΓs, h2]
  simp only [hΓ, hΓx, h1]
  refine Eq.trans ?_ (knadsFrameCoeff_ricci hρ hΔ hΔθ hθ i j)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The Ricci tensor of the Kerr–Newman–(anti-)de Sitter metric.** It is `Λ g` plus `Ξ²e²/ρ⁴`
times the form that differs from `g` by the signs of the first two terms. -/
theorem ricciTensor_apply_of_forall_apply_eq_knadsMetric (x : U)
    (v w : EuclideanSpace ℝ (Fin 4)) :
    letI r := (x : EuclideanSpace ℝ (Fin 4)) 1
    letI θ := (x : EuclideanSpace ℝ (Fin 4)) 2
    cov.ricciTensor x v w = Λ * knadsMetric M a e Λ x v w +
      knadsXi a Λ ^ 2 * e ^ 2 / knadsRhoSq a r θ ^ 2 *
        (knadsDeltaR M a e Λ r / (knadsXi a Λ ^ 2 * knadsRhoSq a r θ) *
            (knadsAlpha a x v * knadsAlpha a x w) -
          knadsRhoSq a r θ / knadsDeltaR M a e Λ r * (v 1 * w 1) +
          knadsRhoSq a r θ / knadsDeltaTheta a Λ θ * (v 2 * w 2) +
          knadsDeltaTheta a Λ θ * sin θ ^ 2 / (knadsXi a Λ ^ 2 * knadsRhoSq a r θ) *
            (knadsBeta a x v * knadsBeta a x w)) := by
  obtain ⟨hΞ, hρ, hΔ, hΔθ, _⟩ := ne_zero_of_forall_apply_eq_knadsMetric hg x
  have h (v : E₄) : v =
      ∑ i, ![knadsAlpha a x v / (knadsXi a Λ * knadsRhoSq a ((x : E₄) 1) ((x : E₄) 2)), v 1, v 2,
        -knadsBeta a x v / (knadsXi a Λ * knadsRhoSq a ((x : E₄) 1) ((x : E₄) 2))] i •
          knadsFrameField U a Λ i x := by
    simp only [knadsFrameField_apply]
    exact eq_sum_smul_knadsFrame a Λ hΞ hρ v
  rw [knadsMetric_apply]
  conv_lhs => rw [h v, h w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ricciTensor_knadsFrameField hg hcov x]
  simp [Fin.sum_univ_four, knadsFrameSq_zero, knadsFrameSq_one, knadsFrameSq_two,
    knadsFrameSq_three, -knadsAlpha_apply, -knadsBeta_apply]
  field_simp
  ring

/-- **The scalar curvature is `4Λ`** for every charge parameter `e`. -/
theorem scalarCurvature_of_forall_apply_eq_knadsMetric (x : U) :
    g.scalarCurvature cov x = 4 * Λ := by
  obtain ⟨hΞ, hρ, hΔ, hΔθ, hθ⟩ := ne_zero_of_forall_apply_eq_knadsMetric hg x
  have hs := isLocalFrameOn_knadsFrameField hΞ
    fun y hy ↦ (ne_zero_of_forall_apply_eq_knadsMetric hg ⟨y, hy⟩).2.1
  have hgf (i j : Fin 4) : g x (knadsFrameField U a Λ i x) (knadsFrameField U a Λ j x) =
      if i = j then knadsFrameSq M a e Λ i ((x : E₄) 1) ((x : E₄) 2) else 0 := by
    rw [hg, knadsFrameField_apply, knadsFrameField_apply]
    exact knadsMetric_knadsFrame hΞ x i j
  have hsq (i : Fin 4) : knadsFrameSq M a e Λ i ((x : E₄) 1) ((x : E₄) 2) ≠ 0 := by
    fin_cases i <;> simp [knadsFrameSq_zero, knadsFrameSq_one, knadsFrameSq_two,
      knadsFrameSq_three, *]
  rw [g.scalarCurvature_eq_sum_div cov x (hs.toBasisAt (Set.mem_univ x)) fun i j hij ↦ by
    change g x (hs.toBasisAt (Set.mem_univ x) i) (hs.toBasisAt (Set.mem_univ x) j) = 0
    rw [hs.toBasisAt_coe, hs.toBasisAt_coe, hgf, ite_eq_right hij]]
  simp only [hs.toBasisAt_coe, hgf, ricciTensor_knadsFrameField hg hcov x, ite_true,
    mul_div_cancel_right₀ _ (hsq _)]
  simp [Fin.sum_univ_four]
  ring

/-- **The Kerr–Newman–(anti-)de Sitter metric solves the vacuum Einstein equation
`G + Λg = 0` exactly when `e = 0`**, on every nonempty open set of definition. The uncharged case is
the Kerr–(anti-)de Sitter metric. -/
theorem isVacuumEinstein_iff_of_forall_apply_eq_knadsMetric [Nonempty U] :
    g.IsVacuumEinstein cov Λ ↔ e = 0 := by
  rw [g.isVacuumEinstein_iff_ricciTensor_eq_smul cov (by simp)]
  have hc : 2 * Λ / (Module.finrank ℝ E₄ - 2) = Λ := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [hc]
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty U›
    obtain ⟨hΞ, hρ, _, hΔθ, _⟩ := ne_zero_of_forall_apply_eq_knadsMetric hg x
    have h2 := (ricciTensor_knadsFrameField hg hcov x 2 2).symm.trans
      congr($(h x) (knadsFrameField U a Λ 2 x) (knadsFrameField U a Λ 2 x))
    have hgf : g x (knadsFrameField U a Λ 2 x) (knadsFrameField U a Λ 2 x) =
        knadsFrameSq M a e Λ 2 ((x : E₄) 1) ((x : E₄) 2) := by
      rw [hg, knadsFrameField_apply]
      exact knadsMetric_knadsFrame hΞ x 2 2
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, hgf]
      at h2
    simpa [knadsFrameSq_two, add_mul, hΞ, hρ, hΔθ] using h2
  · rintro rfl x
    refine LinearMap.ext₂ fun v w ↦ ?_
    refine (ricciTensor_apply_of_forall_apply_eq_knadsMetric hg hcov x v w).trans ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, hg]
    simp

end General

/-! ### The Lorentzian metrics -/

section Lorentzian

variable {hΞ : 0 < knadsXi a Λ}
  {hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0}

/-- The values of the nondegenerate metric underlying `knadsLorentzianMetric`. -/
private theorem knadsLorentzianMetric_val_apply (x : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    (knadsLorentzianMetric U M a e Λ hΞ hU k).val x v w = knadsMetric M a e Λ x v w := by
  rw [LorentzianMetric.val_apply]
  exact knadsLorentzianMetric_apply hΞ hU x v w

/-- Every Levi-Civita connection of the Kerr–Newman–(anti-)de Sitter metric `knadsLorentzianMetric`
is smooth, whatever the class `C^k` of the metric, so its Ricci tensor is defined. -/
theorem contMDiffCovariantDerivative_of_isLeviCivitaConnection_knadsLorentzianMetric
    (hcov : (knadsLorentzianMetric U M a e Λ hΞ hU k).val.IsLeviCivitaConnection cov) :
    ContMDiffCovariantDerivative cov ∞ :=
  contMDiffCovariantDerivative_of_forall_apply_eq_knadsMetric
    knadsLorentzianMetric_val_apply hcov

variable [ContMDiffCovariantDerivative cov ∞]

/-- **The Kerr–(anti-)de Sitter metric solves the vacuum Einstein equation** `G + Λg = 0`, on every
open set on which `ρ²`, `Δ_r` and `sin θ` do not vanish. -/
theorem isVacuumEinstein_knadsLorentzianMetric
    {hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a 0 Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0}
    (hcov : (knadsLorentzianMetric U M a 0 Λ hΞ hU k).val.IsLeviCivitaConnection cov) :
    (knadsLorentzianMetric U M a 0 Λ hΞ hU k).val.IsVacuumEinstein cov Λ := by
  cases isEmpty_or_nonempty U
  · rw [ContMDiffNondegenerateMetric.isVacuumEinstein_def]
    exact fun x ↦ isEmptyElim x
  · exact (isVacuumEinstein_iff_of_forall_apply_eq_knadsMetric
      knadsLorentzianMetric_val_apply hcov).mpr rfl

/-- **The Kerr metric is Ricci flat**: the case `e = Λ = 0`. -/
theorem isRicciFlat_knadsLorentzianMetric {hΞ : 0 < knadsXi a 0}
    {hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a 0 0 (x 1) ≠ 0 ∧ sin (x 2) ≠ 0}
    (hcov : (knadsLorentzianMetric U M a 0 0 hΞ hU k).val.IsLeviCivitaConnection cov) :
    cov.IsRicciFlat :=
  (ContMDiffNondegenerateMetric.isVacuumEinstein_zero_iff _ cov (by simp)).mp
    (isVacuumEinstein_knadsLorentzianMetric hcov)

end Lorentzian

end TauCeti.Manifold
