/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.LastCoordinate
public import TauCeti.Analysis.PDE.GreenFunction.HalfSpace.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalLast
import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The Euclidean Poisson kernel on `ℝⁿ`

The **Euclidean Poisson kernel** on `ℝⁿ` at height `t` is
`P_t(x) = Γ((n + 1) / 2) / π ^ ((n + 1) / 2) · t / (t ^ 2 + ‖x‖ ^ 2) ^ ((n + 1) / 2)`.
If `t ≥ 0` and `|y - x| ≤ α t`, then `P_t(y - z) ≤ (1 + α)ⁿ⁺¹ P_t(x - z)`
(`TauCeti.euclideanPoissonKernel_sub_le_mul_of_dist_le`).
In coordinates `(x, t) ∈ ℝⁿ × ℝ ≃ ℝⁿ⁺¹`, `P_t(x - y)` is the `(n + 1)`-dimensional half-space
Poisson kernel `TauCeti.halfSpacePoissonKernel (n + 1)` with inward normal `eₙ`. Transporting
`TauCeti.integral_halfSpacePoissonKernel` along `OrthonormalBasis.orthogonalLast` gives unit mass
`∫ P_t = 1` for `t > 0`, from which integrability follows for all `t`. For `t > 0`, the integral of
`z ↦ P_t(x - z)` over `B(x, t r)` is `∫_{B(0, r)} P_1`, which does not depend on `t` or `x`
(`TauCeti.setIntegral_ball_euclideanPoissonKernel_sub`).

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Real

open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The **Euclidean Poisson kernel** on `ℝⁿ` at height `t`,
`P_t(x) = Γ((n + 1) / 2) / π ^ ((n + 1) / 2) · t / (t ^ 2 + ‖x‖ ^ 2) ^ ((n + 1) / 2)`. -/
def euclideanPoissonKernel (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * t /
    (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2)

/-- Unfolding lemma for `euclideanPoissonKernel`. -/
theorem euclideanPoissonKernel_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t x =
      Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * t /
        (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2) := by
  rw [euclideanPoissonKernel]

/-- At height `t = 0`, the Euclidean Poisson kernel vanishes identically. -/
@[simp]
theorem euclideanPoissonKernel_zero_left (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel 0 x = 0 := by
  simp [euclideanPoissonKernel_def]

/-- Negating the height negates the Euclidean Poisson kernel. -/
@[simp]
theorem euclideanPoissonKernel_neg_left (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel (-t) x = -euclideanPoissonKernel t x := by
  simp [euclideanPoissonKernel_def, neg_div]

/-- The Euclidean Poisson kernel is radial: it depends on `x` only through `‖x‖`. -/
theorem euclideanPoissonKernel_eq_of_norm_eq {t : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : ‖x‖ = ‖y‖) : euclideanPoissonKernel t x = euclideanPoissonKernel t y := by
  simp only [euclideanPoissonKernel_def, h]

/-- The Euclidean Poisson kernel is even in the spatial variable. -/
@[simp]
theorem euclideanPoissonKernel_neg_right (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t (-x) = euclideanPoissonKernel t x :=
  euclideanPoissonKernel_eq_of_norm_eq (norm_neg x)

/-- For `t ≥ 0`, the Euclidean Poisson kernel is nonnegative. -/
theorem euclideanPoissonKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ euclideanPoissonKernel t x := by
  rw [euclideanPoissonKernel_def]
  have _hΓ : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For `t > 0`, the Euclidean Poisson kernel is strictly positive everywhere. -/
theorem euclideanPoissonKernel_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 < euclideanPoissonKernel t x := by
  rw [euclideanPoissonKernel_def]
  have _hΓ : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For `t ≥ 0`, the Euclidean Poisson kernel is radially nonincreasing. -/
theorem euclideanPoissonKernel_le_of_norm_le {t : ℝ} (ht : 0 ≤ t) {x y : EuclideanSpace ℝ (Fin n)}
    (h : ‖x‖ ≤ ‖y‖) : euclideanPoissonKernel t y ≤ euclideanPoissonKernel t x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [euclideanPoissonKernel_def, euclideanPoissonKernel_def]
  exact div_le_div_of_nonneg_left (mul_nonneg (div_nonneg
    (Real.Gamma_nonneg_of_nonneg (by positivity)) (by positivity)) ht.le) (by positivity)
    (by gcongr)

/-- For `t ≠ 0`, the Euclidean Poisson kernel has no zeros. -/
theorem euclideanPoissonKernel_ne_zero {t : ℝ} (ht : t ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t x ≠ 0 := by
  rcases ht.lt_or_gt with ht | ht
  · rw [← neg_ne_zero, ← euclideanPoissonKernel_neg_left]
    exact (euclideanPoissonKernel_pos (neg_pos.2 ht) x).ne'
  · exact (euclideanPoissonKernel_pos ht x).ne'

/-- Dilation scaling of the Euclidean Poisson kernel: for `t > 0`,
`P_t(x) = (t ^ n)⁻¹ * P_1(t⁻¹ • x)`. -/
theorem euclideanPoissonKernel_eq_inv_pow_mul_inv_smul {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t x = (t ^ n)⁻¹ * euclideanPoissonKernel 1 (t⁻¹ • x) := by
  rw [euclideanPoissonKernel_def, euclideanPoissonKernel_def, one_pow, mul_one, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos ht, mul_pow, inv_pow]
  have hsq : t ^ 2 + ‖x‖ ^ 2 = t ^ 2 * (1 + (t ^ 2)⁻¹ * ‖x‖ ^ 2) := by field_simp
  rw [hsq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast t 2,
    ← Real.rpow_mul ht.le]
  have hpow : t ^ ((2 : ℕ) * (((n : ℝ) + 1) / 2)) = t * t ^ n := by
    rw [Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_add ht, Real.rpow_one,
      Real.rpow_natCast]
    ring
  rw [hpow]; field_simp

/-- For every `t`, the Euclidean Poisson kernel `P_t` is continuous on `ℝⁿ`. -/
@[fun_prop]
theorem continuous_euclideanPoissonKernel (t : ℝ) :
    Continuous (euclideanPoissonKernel t : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [funext euclideanPoissonKernel_zero_left] using continuous_const
  · have hpos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < t ^ 2 + ‖x‖ ^ 2 :=
      fun x ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)
    exact Continuous.div continuous_const
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦ Or.inl (hpos x).ne')
      fun x ↦ (Real.rpow_pos_of_pos (hpos x) _).ne'

/-- If a function `f` on `ℝⁿ` is not a.e. strongly measurable, then its Poisson integral, as a
Bochner integral, is `0` for every `t` and `x`: for `t ≠ 0` the integrand `z ↦ P_t(x - z) • f z` is
not a.e. strongly measurable either, and for `t = 0` it is `0`. -/
theorem integral_euclideanPoissonKernel_smul_of_not_aestronglyMeasurable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ¬ AEStronglyMeasurable f volume) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, euclideanPoissonKernel t (x - z) • f z = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact integral_non_aestronglyMeasurable fun hi => hf <| (aestronglyMeasurable_fun_smul_iff₀
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z => euclideanPoissonKernel_ne_zero ht (x - z))).1 hi

/-- The half-space Poisson kernel in dimension `n + 1` at pole `p` and boundary point `q` is the
Euclidean Poisson kernel at `(t, x)` whenever `⟪e, p⟫ = t` and `‖q - p‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2`. -/
private theorem halfSpacePoissonKernel_eq_euclideanPoissonKernel
    {e : {w : EuclideanSpace ℝ (Fin (n + 1)) // ‖w‖ = 1}} {p q : EuclideanSpace ℝ (Fin (n + 1))}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hinner : ⟪(e : EuclideanSpace ℝ (Fin (n + 1))), p⟫ = t)
    (hnorm : ‖q - p‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2) :
    halfSpacePoissonKernel (n + 1) e p q = euclideanPoissonKernel t x := by
  rw [halfSpacePoissonKernel_eq_Gamma, euclideanPoissonKernel_def, hinner, ← hnorm,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, Nat.cast_add, Nat.cast_one, Real.rpow_neg (norm_nonneg _),
    ← div_eq_mul_inv]

/-- The Euclidean Poisson kernel on `ℝⁿ` agrees with `TauCeti.halfSpacePoissonKernel (n + 1)`
for the upper half-space with unit inward normal `eₙ`, evaluated at
`EuclideanSpace.snocLinearIsometryEquiv n (WithLp.toLp 2 (t, x))` and
`EuclideanSpace.snocLinearIsometryEquiv n (WithLp.toLp 2 (0, y))`. -/
theorem euclideanPoissonKernel_eq_halfSpacePoissonKernel (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t (x - y) =
      halfSpacePoissonKernel (n + 1) ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
        (EuclideanSpace.snocLinearIsometryEquiv n (WithLp.toLp 2 (t, x)))
        (EuclideanSpace.snocLinearIsometryEquiv n (WithLp.toLp 2 (0, y))) := by
  have hnorm : ‖EuclideanSpace.snocLinearIsometryEquiv n (WithLp.toLp 2 (0, y)) -
      EuclideanSpace.snocLinearIsometryEquiv n (WithLp.toLp 2 (t, x))‖ ^ 2 =
        t ^ 2 + ‖x - y‖ ^ 2 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_sub_rev]
  exact (halfSpacePoissonKernel_eq_euclideanPoissonKernel
    (EuclideanSpace.inner_single_last_snocLinearIsometryEquiv (WithLp.toLp 2 (t, x))) hnorm).symm

/-- **Comparison of Euclidean Poisson kernels.** If `t ≥ 0` and `|y - x| ≤ α t`, then
`P_t(y - z) ≤ (1 + α)ⁿ⁺¹ P_t(x - z)` for every `z`. -/
theorem euclideanPoissonKernel_sub_le_mul_of_dist_le {α t : ℝ} (ht : 0 ≤ t)
    {x y : EuclideanSpace ℝ (Fin n)} (h : dist y x ≤ α * t) (z : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t (y - z) ≤ (1 + α) ^ (n + 1) * euclideanPoissonKernel t (x - z) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hα : 0 ≤ α := (mul_nonneg_iff_of_pos_right ht).1 (dist_nonneg.trans h)
  -- The poles `(t, y)`, `(t, x)` are at distance `|y - x|`, and `(0, z)`, `(t, y)` at least `t`.
  have hpole : ‖WithLp.toLp 2 (t, y) - WithLp.toLp 2 (t, x)‖ = dist y x := by
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_snd, dist_eq_norm]
  have hheight : t ≤ ‖WithLp.toLp 2 ((0 : ℝ), z) - WithLp.toLp 2 (t, y)‖ := by
    simpa [abs_of_pos ht] using
      WithLp.norm_fst_le ℝ (WithLp.toLp 2 ((0 : ℝ), z) - WithLp.toLp 2 (t, y))
  have hcomp := halfSpacePoissonKernel_le_mul (n := n + 1)
    ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩ (A := 1 + α)
    (EuclideanSpace.inner_single_last_snocLinearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), z)))
    (by rw [EuclideanSpace.inner_single_last_snocLinearIsometryEquiv (WithLp.toLp 2 (t, y))]
        exact ht.le)
    (by rw [EuclideanSpace.inner_single_last_snocLinearIsometryEquiv (WithLp.toLp 2 (t, x))]
        exact ht)
    (by
      rw [← map_sub, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      linarith [norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 ((0 : ℝ), z))
        (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (t, x)), mul_le_mul_of_nonneg_left hheight hα])
  simpa only [EuclideanSpace.inner_single_last_snocLinearIsometryEquiv, WithLp.toLp_fst,
    div_self ht.ne', one_mul, ← euclideanPoissonKernel_eq_halfSpacePoissonKernel] using hcomp

/-- For every `t > 0`, the Euclidean Poisson kernel has total mass `1`. -/
@[simp]
theorem integral_euclideanPoissonKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), euclideanPoissonKernel t x = 1 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let e : {w : EuclideanSpace ℝ (Fin (n + 1)) // ‖w‖ = 1} := ⟨b (Fin.last n), b.orthonormal.left _⟩
  let L := b.orthogonalLast.repr.symm
  let p : EuclideanSpace ℝ (Fin (n + 1)) := t • (e : EuclideanSpace ℝ (Fin (n + 1)))
  have hinner : ⟪(e : EuclideanSpace ℝ (Fin (n + 1))), p⟫ = t := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, e.property, one_pow, mul_one]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ euclideanPoissonKernel t y) =
      fun y ↦ halfSpacePoissonKernel (n + 1) e p (L y : EuclideanSpace ℝ (Fin (n + 1))) := by
    ext y
    have horth : ⟪(L y : EuclideanSpace ℝ (Fin (n + 1))), p⟫ = 0 := by
      rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.1 (L y).property,
        mul_zero]
    have hnorm : ‖(L y : EuclideanSpace ℝ (Fin (n + 1))) - p‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, horth, norm_smul, Real.norm_eq_abs, e.property, mul_one, sq_abs,
        Submodule.norm_coe, L.norm_map]; ring
    exact (halfSpacePoissonKernel_eq_euclideanPoissonKernel hinner hnorm).symm
  rw [heq, L.measurePreserving.integral_comp L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : (ℝ ∙ (e : EuclideanSpace ℝ (Fin (n + 1))))ᗮ ↦ halfSpacePoissonKernel (n + 1) e p z),
    integral_halfSpacePoissonKernel e (hinner.symm ▸ ht)]

/-- For every `t`, the Euclidean Poisson kernel `P_t` is integrable on `ℝⁿ`. -/
@[simp, fun_prop]
theorem integrable_euclideanPoissonKernel (t : ℝ) :
    Integrable (euclideanPoissonKernel t : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa [funext (euclideanPoissonKernel_neg_left t)] using
      (Integrable.of_integral_ne_zero (f := euclideanPoissonKernel (-t))
        (by rw [integral_euclideanPoissonKernel (neg_pos.2 ht)]; exact one_ne_zero)).neg
  · simp [funext euclideanPoissonKernel_zero_left]
  · exact Integrable.of_integral_ne_zero (by simp [integral_euclideanPoissonKernel ht])

/-- For every height `t > 0`, center `x` and real `r`, the integral of `z ↦ P_t(x - z)` over the
ball `B(x, t r)` is the integral of `P_1` over the ball `B(0, r)`. -/
theorem setIntegral_ball_euclideanPoissonKernel_sub {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∫ z in ball x (t * r), euclideanPoissonKernel t (x - z) =
      ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) r, euclideanPoissonKernel 1 w := by
  have hscale (w : EuclideanSpace ℝ (Fin n)) :
      euclideanPoissonKernel t (x - (x + t • w)) = (t ^ n)⁻¹ * euclideanPoissonKernel 1 w := by
    rw [sub_add_cancel_left, euclideanPoissonKernel_neg_right,
      euclideanPoissonKernel_eq_inv_pow_mul_inv_smul ht, inv_smul_smul₀ ht.ne']
  have h := Measure.setIntegral_ball_comp_add_smul volume
    (fun z => euclideanPoissonKernel t (x - z)) x ht r
  simp only [hscale, integral_const_mul, finrank_euclideanSpace_fin, smul_eq_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n ht.ne')) h).symm

end TauCeti
