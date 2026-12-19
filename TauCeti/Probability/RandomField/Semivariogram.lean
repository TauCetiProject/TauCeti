/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PositiveDefinite.CondNegDef
public import TauCeti.Probability.RandomField.Stationary
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# Properties of semivariograms

Let `Z : G → Ω → ℝ` be an intrinsically stationary field on an additive commutative group `G`,
with semivariogram `γ(h) = Var(Z h - Z 0) / 2` (`TauCeti.semivariogram`). The increments
`Z s - Z t` are centred and square integrable with `E (Z s - Z t)² = 2 γ(s - t)`, so
`v : s ↦ Z s - Z 0` maps `G` into `L²` with `‖v s - v t‖² = 2 γ(s - t)`. It follows from this
map that `γ` is even and conditionally negative definite and that `√γ` is subadditive.

Subadditivity of `√γ` has two separate consequences:

* on a topological additive group, if `γ` is continuous at `0` then it is continuous;
* `γ(n • h) ≤ n² γ(h)` for every natural number `n`; hence on a real normed space, if `γ` is
  bounded on a ball around `0`, then `γ(h) ≤ a ‖h‖² + b` for some constants `a`, `b`.

The statements above hold over any measure. The variance identity for contrasts
`∑ aᵢ Z(sᵢ)`, `∑ aᵢ = 0`, is proved instead by polarization of variances, and needs a finite
measure.

## Main results

* `TauCeti.IsIntrinsicallyStationary.semivariogram_neg`: `γ(-h) = γ(h)`.
* `TauCeti.IsIntrinsicallyStationary.exists_norm_sub_sq_eq`: there is `v : G → L²(P)` with
  `‖v s - v t‖² = 2 γ(s - t)`.
* `TauCeti.IsIntrinsicallyStationary.variance_sum_mul`: over a finite measure,
  `Var(∑ aᵢ Z(sᵢ)) = -∑ᵢ ∑ⱼ aᵢ aⱼ γ(sᵢ - sⱼ)` whenever `∑ aᵢ = 0`.
* `TauCeti.IsIntrinsicallyStationary.isCondNegDef_semivariogram`: `γ` is conditionally negative
  definite.
* `TauCeti.IsIntrinsicallyStationary.semivariogram_properties`: `γ(0) = 0`, evenness,
  nonnegativity, the contrast-variance identity and conditional negative definiteness, over a
  finite measure.
* `TauCeti.IsIntrinsicallyStationary.sqrt_semivariogram_add_le`: `√γ(s + t) ≤ √γ(s) + √γ(t)`.
* `TauCeti.IsIntrinsicallyStationary.abs_semivariogram_add_sub_le`:
  `|γ(s + h) - γ(s)| ≤ √γ(h) (√γ(s) + √γ(s + h))`, and
  `TauCeti.IsIntrinsicallyStationary.continuous_semivariogram`: on a topological group, `γ` is
  continuous if it is continuous at `0`; both together in
  `TauCeti.IsIntrinsicallyStationary.abs_semivariogram_sub_le`.
* `TauCeti.IsIntrinsicallyStationary.semivariogram_nsmul_le`: `γ(n • h) ≤ n² γ(h)`, and
  `TauCeti.IsIntrinsicallyStationary.semivariogram_le_of_forall_norm_lt`: on a real normed space,
  `γ(h) ≤ M` for `‖h‖ < δ` gives `γ(h) ≤ (2M / δ²) ‖h‖² + 2M` for all `h`; both together in
  `TauCeti.IsIntrinsicallyStationary.semivariogram_growth`.
* `TauCeti.exists_isGaussianProcess_semivariogram`: conversely, every even conditionally negative
  definite `γ` with `γ 0 = 0` is the semivariogram of an intrinsically stationary Gaussian field,
  realized as the coordinate process on `G → ℝ`.

The realization is adapted from `exists_isGaussianProcess_semivariogram` in B. Braams,
`lean-MSSS`, file `MSSS/RandomFields/Variogram.lean` (<https://github.com/bjbraams/lean-MSSS>).

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, Proposition 1.2, pp. 8–9.
* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, p. 59 and (2.9)–(2.11), pp. 63–64.
* N. Cressie, *Statistics for Spatial Data*, revised ed., Wiley, 1993, §2.5.2, pp. 86–87.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] {Z : G → Ω → ℝ} {P : Measure Ω}

namespace IsIntrinsicallyStationary

/-- The mean squared increment of an intrinsically stationary field is twice the semivariogram:
`E (Z s - Z t)² = 2 γ(s - t)`. -/
theorem integral_sub_sq (hZ : IsIntrinsicallyStationary Z P) (s t : G) :
    ∫ ω, (Z s ω - Z t ω) ^ 2 ∂P = 2 * semivariogram Z P (s - t) := by
  rw [← hZ.variance_sub', variance_of_integral_eq_zero (hZ.memLp_sub' s t).aemeasurable
    (hZ.integral_sub_eq_zero' s t)]

/-- The semivariogram of an intrinsically stationary field is even: `γ(-h) = γ(h)`. -/
theorem semivariogram_neg (hZ : IsIntrinsicallyStationary Z P) (h : G) :
    semivariogram Z P (-h) = semivariogram Z P h := by
  have h1 := hZ.variance_sub' 0 (-h)
  have h2 := hZ.variance_sub' (-h) 0
  rw [zero_sub, neg_neg] at h1
  rw [sub_zero, ← variance_fun_neg] at h2
  simp only [neg_sub] at h2
  linarith

/-- **The semivariogram as a squared distance**: an intrinsically stationary field gives a map
`v : G → L²(P)`, namely `s ↦ Z s - Z 0`, with `‖v s - v t‖² = 2 γ(s - t)`. -/
theorem exists_norm_sub_sq_eq (hZ : IsIntrinsicallyStationary Z P) :
    ∃ v : G → Lp ℝ 2 P, ∀ s t, ‖v s - v t‖ ^ 2 = 2 * semivariogram Z P (s - t) := by
  refine ⟨fun s ↦ (hZ.memLp_sub' s 0).toLp _, fun s t ↦ ?_⟩
  rw [← MemLp.toLp_sub, MemLp.norm_toLp_sq]
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right, Real.norm_eq_abs, sq_abs]
  exact hZ.integral_sub_sq s t

/-- **Variance of contrasts**: over a finite measure, for an intrinsically stationary field and
coefficients with `∑ aᵢ = 0`, `Var(∑ aᵢ Z(sᵢ)) = -∑ᵢ ∑ⱼ aᵢ aⱼ γ(sᵢ - sⱼ)`. -/
theorem variance_sum_mul [IsFiniteMeasure P] (hZ : IsIntrinsicallyStationary Z P) {ι : Type*}
    [Fintype ι] (a : ι → ℝ) (s : ι → G) (ha : ∑ i, a i = 0) :
    Var[fun ω ↦ ∑ i, a i * Z (s i) ω; P] =
      -∑ i, ∑ j, a i * a j * semivariogram Z P (s i - s j) := by
  set Y : ι → Ω → ℝ := fun i ω ↦ Z (s i) ω - Z 0 ω
  have hY i : MemLp (Y i) 2 P := hZ.memLp_sub' _ _
  -- Since `∑ aᵢ = 0`, the contrast only sees the increments `Z(sᵢ) - Z 0`.
  have hfun : (fun ω ↦ ∑ i, a i * Z (s i) ω) = fun ω ↦ ∑ i, a i * Y i ω := by
    funext ω
    simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha, zero_mul, sub_zero]
  -- Polarization: `2 cov(Yᵢ, Yⱼ) = Var Yᵢ + Var Yⱼ - Var(Yᵢ - Yⱼ)`.
  have hcov i j : cov[Y i, Y j; P] =
      semivariogram Z P (s i) + semivariogram Z P (s j) - semivariogram Z P (s i - s j) := by
    have h := variance_fun_sub (hY i) (hY j)
    simp only [Y, sub_sub_sub_cancel_right, hZ.variance_sub', sub_zero] at h
    linarith
  have h1 : ∑ i, ∑ j, a i * semivariogram Z P (s i) * a j = 0 := by
    rw [← Finset.sum_mul_sum, ha, mul_zero]
  have h2 : ∑ i, ∑ j, a i * (a j * semivariogram Z P (s j)) = 0 := by
    rw [← Finset.sum_mul_sum, ha, zero_mul]
  rw [hfun, variance_fun_sum_mul hY a]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, hcov, Finset.mul_sum]
  -- Expand; the two sums with a single `γ` factor vanish.
  have e i j : a i * ((semivariogram Z P (s i) + semivariogram Z P (s j) -
      semivariogram Z P (s i - s j)) * a j) = a i * semivariogram Z P (s i) * a j +
        a i * (a j * semivariogram Z P (s j)) - a i * a j * semivariogram Z P (s i - s j) := by
    ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, zero_add, zero_sub]

/-- **Conditional negative definiteness**: the semivariogram of an intrinsically stationary field
satisfies `∑ᵢ ∑ⱼ cᵢ cⱼ γ(xᵢ - xⱼ) ≤ 0` whenever `∑ cᵢ = 0`, over any measure. -/
theorem isCondNegDef_semivariogram (hZ : IsIntrinsicallyStationary Z P) :
    IsCondNegDef (semivariogram Z P) := by
  obtain ⟨v, hv⟩ := hZ.exists_norm_sub_sq_eq
  rw [isCondNegDef_iff_forall_sum_nonpos]
  intro n c x hc
  have h := (isCondNegDef_norm_rpow (E := Lp ℝ 2 P) zero_le_two le_rfl).sum_nonpos c (v ∘ x) hc
  simp only [Function.comp_apply, Real.rpow_two, hv] at h
  have e i j : c i * c j * (2 * semivariogram Z P (x i - x j)) =
      2 * (c i * c j * semivariogram Z P (x i - x j)) := by
    ring
  simp only [e, ← Finset.mul_sum] at h
  linarith

/-- **Properties of the semivariogram** of an intrinsically stationary field over a finite
measure: `γ(0) = 0`, `γ(-h) = γ(h) ≥ 0`, and `Var(∑ aᵢ Z(sᵢ)) = -∑ᵢ ∑ⱼ aᵢ aⱼ γ(sᵢ - sⱼ)` for
coefficients with `∑ aᵢ = 0`; hence `γ` is conditionally negative definite. -/
theorem semivariogram_properties [IsFiniteMeasure P] (hZ : IsIntrinsicallyStationary Z P) :
    semivariogram Z P 0 = 0 ∧ (∀ h, semivariogram Z P (-h) = semivariogram Z P h) ∧
      (∀ h, 0 ≤ semivariogram Z P h) ∧
      (∀ (n : ℕ) (a : Fin n → ℝ) (s : Fin n → G), ∑ i, a i = 0 →
        Var[fun ω ↦ ∑ i, a i * Z (s i) ω; P] =
          -∑ i, ∑ j, a i * a j * semivariogram Z P (s i - s j)) ∧
      IsCondNegDef (semivariogram Z P) :=
  ⟨semivariogram_zero, hZ.semivariogram_neg, semivariogram_nonneg,
    fun _ a s ha ↦ hZ.variance_sum_mul a s ha, hZ.isCondNegDef_semivariogram⟩

/-- **Subadditivity of `√γ`**: for an intrinsically stationary field,
`√γ(s + t) ≤ √γ(s) + √γ(t)`, the triangle inequality for the `L²` norm of increments. -/
theorem sqrt_semivariogram_add_le (hZ : IsIntrinsicallyStationary Z P) (s t : G) :
    √(semivariogram Z P (s + t)) ≤ √(semivariogram Z P s) + √(semivariogram Z P t) := by
  obtain ⟨v, hv⟩ := hZ.exists_norm_sub_sq_eq
  have key a b : √(semivariogram Z P (a - b)) = ‖v a - v b‖ / √2 := by
    have h : semivariogram Z P (a - b) = ‖v a - v b‖ ^ 2 / 2 := by
      rw [hv]
      ring
    rw [h, Real.sqrt_div' _ zero_le_two, Real.sqrt_sq (norm_nonneg _)]
  have h1 := key (s + t) 0
  have h2 := key (s + t) s
  have h3 := key s 0
  rw [sub_zero] at h1 h3
  rw [add_sub_cancel_left] at h2
  rw [h1, h2, h3, ← add_div]
  gcongr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v s) _).trans_eq (add_comm _ _)

/-- For an intrinsically stationary field, `|√γ(s + h) - √γ(s)| ≤ √γ(h)`. -/
theorem abs_sqrt_semivariogram_add_sub_le (hZ : IsIntrinsicallyStationary Z P) (s h : G) :
    |√(semivariogram Z P (s + h)) - √(semivariogram Z P s)| ≤ √(semivariogram Z P h) := by
  have h1 := hZ.sqrt_semivariogram_add_le s h
  have h2 := hZ.sqrt_semivariogram_add_le (s + h) (-h)
  rw [add_neg_cancel_right, hZ.semivariogram_neg] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Continuity estimate for semivariograms**: for an intrinsically stationary field,
`|γ(s + h) - γ(s)| ≤ √γ(h) (√γ(s) + √γ(s + h))`. -/
theorem abs_semivariogram_add_sub_le (hZ : IsIntrinsicallyStationary Z P) (s h : G) :
    |semivariogram Z P (s + h) - semivariogram Z P s| ≤
      √(semivariogram Z P h) * (√(semivariogram Z P s) + √(semivariogram Z P (s + h))) := by
  have key := hZ.abs_sqrt_semivariogram_add_sub_le s h
  have ha := Real.sq_sqrt (semivariogram_nonneg (Z := Z) (P := P) (s + h))
  have hb := Real.sq_sqrt (semivariogram_nonneg (Z := Z) (P := P) s)
  set a := √(semivariogram Z P (s + h))
  set b := √(semivariogram Z P s)
  calc |semivariogram Z P (s + h) - semivariogram Z P s| = |a - b| * (b + a) := by
        rw [← ha, ← hb, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a + b), add_comm,
          mul_comm]
    _ ≤ √(semivariogram Z P h) * (b + a) := by gcongr

/-- **Continuity of semivariograms**: on a topological additive group, the semivariogram of an
intrinsically stationary field is continuous if it is continuous at `0`. -/
theorem continuous_semivariogram [TopologicalSpace G] [IsTopologicalAddGroup G]
    (hZ : IsIntrinsicallyStationary Z P) (h0 : ContinuousAt (semivariogram Z P) 0) :
    Continuous (semivariogram Z P) := by
  have hγ : Tendsto (semivariogram Z P) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, semivariogram_zero] using h0
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  rw [ContinuousAt, ← map_add_left_nhds_zero s, tendsto_map'_iff]
  have hb : Tendsto (fun h ↦ √(semivariogram Z P h) *
      (2 * √(semivariogram Z P s) + √(semivariogram Z P h))) (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, add_zero, zero_mul] using
      hγ.sqrt.mul (tendsto_const_nhds.add hγ.sqrt)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun h ↦ ?_) hb)
  rw [Function.comp_apply, Real.dist_eq]
  have := hZ.sqrt_semivariogram_add_le s h
  exact (hZ.abs_semivariogram_add_sub_le s h).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))

/-- **Continuity of semivariograms**: for an intrinsically stationary field on a topological
additive group, `|γ(s + h) - γ(s)| ≤ √γ(h) (√γ(s) + √γ(s + h))`, so `γ` is continuous if it is
continuous at `0`. -/
theorem abs_semivariogram_sub_le [TopologicalSpace G] [IsTopologicalAddGroup G]
    (hZ : IsIntrinsicallyStationary Z P) :
    (∀ s h, |semivariogram Z P (s + h) - semivariogram Z P s| ≤
      √(semivariogram Z P h) * (√(semivariogram Z P s) + √(semivariogram Z P (s + h)))) ∧
    (ContinuousAt (semivariogram Z P) 0 → Continuous (semivariogram Z P)) :=
  ⟨hZ.abs_semivariogram_add_sub_le, hZ.continuous_semivariogram⟩

/-- For an intrinsically stationary field, `√γ(n • h) ≤ n √γ(h)`. -/
theorem sqrt_semivariogram_nsmul_le (hZ : IsIntrinsicallyStationary Z P) (n : ℕ) (h : G) :
    √(semivariogram Z P (n • h)) ≤ n * √(semivariogram Z P h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_one_mul]
    exact (hZ.sqrt_semivariogram_add_le _ _).trans (by gcongr)

/-- **Growth along multiples**: for an intrinsically stationary field, `γ(n • h) ≤ n² γ(h)`. -/
theorem semivariogram_nsmul_le (hZ : IsIntrinsicallyStationary Z P) (n : ℕ) (h : G) :
    semivariogram Z P (n • h) ≤ (n : ℝ) ^ 2 * semivariogram Z P h := by
  have key := hZ.sqrt_semivariogram_nsmul_le n h
  rwa [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (semivariogram_nonneg h)] at key

end IsIntrinsicallyStationary

section Growth

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {Z : E → Ω → ℝ}

namespace IsIntrinsicallyStationary

/-- **Quadratic growth of semivariograms**: on a real normed space, if the semivariogram of an
intrinsically stationary field is at most `M` on the ball `‖h‖ < δ`, `δ > 0`, then
`γ(h) ≤ (2M / δ²) ‖h‖² + 2M` for every `h`. -/
theorem semivariogram_le_of_forall_norm_lt (hZ : IsIntrinsicallyStationary Z P) {δ M : ℝ}
    (hδ : 0 < δ) (hM : ∀ h, ‖h‖ < δ → semivariogram Z P h ≤ M) (h : E) :
    semivariogram Z P h ≤ 2 * M / δ ^ 2 * ‖h‖ ^ 2 + 2 * M := by
  have hM0 : 0 ≤ M := by simpa using hM 0 (by simpa using hδ)
  -- Write `h = n • (n⁻¹ • h)` with `n = ⌊‖h‖ / δ⌋₊ + 1 > ‖h‖ / δ`.
  set n := ⌊‖h‖ / δ⌋₊ + 1
  have hn0 : (0 : ℝ) < n := by positivity
  have hlt : ‖h‖ / δ < n := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (‖h‖ / δ)
  have hle : (n : ℝ) ≤ ‖h‖ / δ + 1 := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le (by positivity)
  have hsmall : ‖(n : ℝ)⁻¹ • h‖ < δ := by
    rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ hn0]
    rwa [div_lt_iff₀ hδ] at hlt
  have heq : n • ((n : ℝ)⁻¹ • h) = h := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  have hsq : (‖h‖ / δ + 1) ^ 2 ≤ 2 * (‖h‖ / δ) ^ 2 + 2 := by
    nlinarith [sq_nonneg (‖h‖ / δ - 1)]
  calc semivariogram Z P h = semivariogram Z P (n • ((n : ℝ)⁻¹ • h)) := by rw [heq]
    _ ≤ (n : ℝ) ^ 2 * semivariogram Z P ((n : ℝ)⁻¹ • h) := hZ.semivariogram_nsmul_le _ _
    _ ≤ (‖h‖ / δ + 1) ^ 2 * M :=
      mul_le_mul (by gcongr) (hM _ hsmall) (semivariogram_nonneg _) (by positivity)
    _ ≤ (2 * (‖h‖ / δ) ^ 2 + 2) * M := by gcongr
    _ = 2 * M / δ ^ 2 * ‖h‖ ^ 2 + 2 * M := by ring

/-- **Growth of semivariograms**: for an intrinsically stationary field on a real normed space,
`γ(n • h) ≤ n² γ(h)`, and if `γ` is bounded on a ball around `0` then there are `a, b ≥ 0`
with `γ(h) ≤ a ‖h‖² + b` for every `h`. -/
theorem semivariogram_growth (hZ : IsIntrinsicallyStationary Z P) :
    (∀ (n : ℕ) h, semivariogram Z P (n • h) ≤ (n : ℝ) ^ 2 * semivariogram Z P h) ∧
    ((∃ δ > 0, ∃ M, ∀ h, ‖h‖ < δ → semivariogram Z P h ≤ M) →
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ h, semivariogram Z P h ≤ a * ‖h‖ ^ 2 + b) := by
  refine ⟨hZ.semivariogram_nsmul_le, fun ⟨δ, hδ, M, hM⟩ ↦ ?_⟩
  have hM0 : 0 ≤ M := by simpa using hM 0 (by simpa using hδ)
  exact ⟨2 * M / δ ^ 2, 2 * M, by positivity, by positivity,
    hZ.semivariogram_le_of_forall_norm_lt hδ hM⟩

end IsIntrinsicallyStationary

end Growth

/-- **Realization of semivariograms**: every even conditionally negative definite `γ` on an
additive commutative group `G` with `γ 0 = 0` is a semivariogram. Under some probability measure
on `G → ℝ` the coordinate process is a Gaussian, intrinsically stationary field with
semivariogram `γ`; it is the centred Gaussian field with covariance `γ s + γ t - γ (s - t)`. -/
theorem exists_isGaussianProcess_semivariogram {γ : G → ℝ} (h0 : γ 0 = 0)
    (hcnd : IsCondNegDef γ) (heven : Function.Even γ) :
    ∃ P : Measure (G → ℝ), IsProbabilityMeasure P ∧
      IsGaussianProcess (fun x (ω : G → ℝ) ↦ ω x) P ∧
      IsIntrinsicallyStationary (fun x (ω : G → ℝ) ↦ ω x) P ∧
      semivariogram (fun x (ω : G → ℝ) ↦ ω x) P = γ := by
  obtain ⟨P, hP, hG, hmean, hcov⟩ :=
    exists_isGaussianProcess_coord 0 _ ((isCondNegDef_iff_posSemidef_centered heven).1 hcnd)
  have hLp := hG.isSecondOrderField.memLp
  -- `Var(Z s - Z t) = C(s, s) - 2 C(s, t) + C(t, t) = 2 γ(s - t)`.
  have hvar (s t : G) : Var[fun ω : G → ℝ ↦ ω s - ω t; P] = 2 * γ (s - t) := by
    rw [variance_fun_sub (hLp s) (hLp t), ← covariance_self (hLp s).aemeasurable,
      ← covariance_self (hLp t).aemeasurable, hcov, hcov, hcov]
    simp only [sub_self, h0]
    ring
  refine ⟨P, hP, hG, isIntrinsicallyStationary_iff.2
    ⟨fun s h ↦ (hLp _).sub (hLp s), fun s h ↦ ?_, fun s t h ↦ ?_⟩, funext fun h ↦ ?_⟩
  · rw [integral_sub ((hLp _).integrable one_le_two) ((hLp s).integrable one_le_two), hmean,
      hmean, Pi.zero_apply, Pi.zero_apply, sub_self]
  · simp only [hvar, add_sub_cancel_left]
  · rw [semivariogram_def, hvar, sub_zero, mul_div_cancel_left₀ _ two_ne_zero]

end TauCeti
