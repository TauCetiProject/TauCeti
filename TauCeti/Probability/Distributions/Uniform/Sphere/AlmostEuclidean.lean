/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Normed.Module.Seminorm.Basic
import TauCeti.Analysis.Normed.Module.Seminorm.Net
import TauCeti.Probability.Distributions.Uniform.Sphere.Concentration

/-!
# Almost Euclidean subspaces from random rotations

Let `Y` be a real inner product space of dimension `m`, and let `p` be a seminorm on `Y` with
`p ≤ L ‖·‖`. Write `θ = ∫ p dσ` for the mean of `p` over the Euclidean unit sphere. If `F` is a
real inner product space of dimension `k` with

`k ≤ m θ² η² / (10⁶ L² log (3 / η))`, where `0 < η ≤ 1`,

then some linear isometry `V : F → Y` satisfies `(1 - η) θ ‖x‖ ≤ p (V x) ≤ (1 + η) θ ‖x‖` for every
`x`. In other words, on the `k`-dimensional subspace `V(F)` the seminorm `p` is a multiple of the
Euclidean norm up to a factor `1 ± η`.

This is the random-subspace step in the proof of Dvoretzky's theorem. When `p` is a norm in
John's position, `L = 1` and `θ` is at least a multiple of `√(log m / m)` on a subspace of half
the dimension, so the subspace dimension `k` can be taken of order `log m`.

The proof is probabilistic. Fix an isometry `V₀ : F → Y` and an `η / 4`-net `N` of the unit sphere
of `F` with at most `(1 + 8 / η) ^ k` points. For a Haar-random rotation `U` of `Y` and each
`z ∈ N`, the vector `U (V₀ z)` is uniformly distributed on the sphere of `Y`, so by concentration
of measure `|p (U (V₀ z)) - θ| < η θ / 4` fails with probability at most
`2 exp (-m η² θ² / (256 π² L²))`. The dimension bound makes the union of these failure events over
`N` have probability less than one, so some rotation `U` satisfies all the estimates on `N`. The
estimates on the net then spread to the whole of `F`.

## Main results

* `Seminorm.exists_linearIsometry_abs_sub_integral_mul_norm_le`: a seminorm on `Y` is within a
  factor `1 ± η` of `θ ‖·‖` on the image of some linear isometry from any inner product space of
  dimension at most `m θ² η² / (10⁶ L² log (3 / η))`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §13.3.
* V. D. Milman and G. Schechtman, *Asymptotic Theory of Finite Dimensional Normed Spaces*,
  Lecture Notes in Mathematics 1200, Springer, 1986, §§2 and 4.
-/

public section

open MeasureTheory Metric Module Real
open scoped NNReal ENNReal

namespace Seminorm

open TauCeti TauCeti.Probability

variable {Y F : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The spherical mean of a seminorm bounded by `L ‖·‖` is at most `L`. -/
private theorem integral_apply_le (p : Seminorm ℝ Y) {L : ℝ≥0} (hp : ∀ y, p y ≤ L * ‖y‖) :
    ∫ u, p (u : Y) ∂uniformSphereMeasure Y ≤ L := by
  rcases subsingleton_or_nontrivial Y with hY | hY
  · simp [uniformSphereMeasure_of_subsingleton]
  calc ∫ u, p (u : Y) ∂uniformSphereMeasure Y ≤ ∫ _u, (L : ℝ) ∂uniformSphereMeasure Y :=
        integral_mono_of_nonneg (.of_forall fun u ↦ apply_nonneg p (u : Y)) (integrable_const _)
          (.of_forall fun u ↦ by simpa [mem_sphere_zero_iff_norm.1 u.property] using hp (u : Y))
    _ = L := by simp

omit [FiniteDimensional ℝ F] in
/-- **Union bound for a Haar-random rotation.** If `N` is a finite subset of the unit sphere of
`F`, `V : F → Y` is a linear isometry, and `#N` times the concentration bound at `t` is less than
one, then some rotation `U` of `Y` moves every `V z`, `z ∈ N`, to a point where `p` is within `t`
of its spherical mean. -/
private theorem exists_unitary_forall_abs_sub_lt (p : Seminorm ℝ Y) {L : ℝ≥0}
    (hp : ∀ y, p y ≤ L * ‖y‖) (V : F →ₗᵢ[ℝ] Y) {N : Finset F} (hN : (N : Set F) ⊆ sphere 0 1)
    {t : ℝ} (ht : 0 ≤ t)
    (hcard : N.card * (2 * exp (-(finrank ℝ Y) * t ^ 2 / (16 * π ^ 2 * L ^ 2))) < 1) :
    ∃ U : unitary (Y →L[ℝ] Y), ∀ z ∈ N,
      |p ((U : Y →L[ℝ] Y) (V z)) - ∫ u, p (u : Y) ∂uniformSphereMeasure Y| < t := by
  set θ := ∫ u, p (u : Y) ∂uniformSphereMeasure Y
  set c := 2 * exp (-(finrank ℝ Y) * t ^ 2 / (16 * π ^ 2 * L ^ 2))
  set μ := haarProb (unitary (Y →L[ℝ] Y))
  set S : Set (sphere (0 : Y) 1) := {u | t ≤ |p (u : Y) - θ|}
  set B : F → Set (unitary (Y →L[ℝ] Y)) := fun z ↦ {U | t ≤ |p ((U : Y →L[ℝ] Y) (V z)) - θ|}
  -- Each failure event has probability at most `c`, by concentration on the sphere.
  have hB (z : F) (hz : z ∈ N) : μ (B z) ≤ ENNReal.ofReal c := by
    let w : sphere (0 : Y) 1 := ⟨V z, by simpa using hN hz⟩
    have hpre : B z = (· • w) ⁻¹' S := by
      ext U
      simp only [B, S, Set.mem_ofPred_eq, Set.mem_preimage,
        TauCeti.Sphere.coe_smul_of_isIsometricSMul, Submonoid.smul_def,
        ContinuousLinearMap.smul_def, w]
    have hlip : LipschitzWith L fun u : sphere (0 : Y) 1 ↦ p (u : Y) :=
      (p.lipschitzWith_of_le_mul_norm hp).restrict _
    have hS := hlip.measureReal_uniformSphereMeasure_setOf_le_abs_sub_integral_le ht
    calc μ (B z) ≤ μ.map (· • w) S :=
          hpre ▸ Measure.le_map_apply (measurable_smul_const w).aemeasurable _
      _ = ENNReal.ofReal ((uniformSphereMeasure Y).real S) := by
          rw [map_smul_haarProb, ofReal_measureReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hS
  -- The failure events cannot cover the rotation group.
  by_contra! h
  have hcov : (Set.univ : Set (unitary (Y →L[ℝ] Y))) ⊆ ⋃ z ∈ N, B z := fun U _ ↦ by
    obtain ⟨z, hz, hU⟩ := h U
    exact Set.mem_biUnion hz hU
  have : (1 : ℝ≥0∞) < 1 :=
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ z ∈ N, B z) := measure_mono hcov
      _ ≤ ∑ z ∈ N, μ (B z) := measure_biUnion_finset_le N B
      _ ≤ ∑ _z ∈ N, ENNReal.ofReal c := Finset.sum_le_sum hB
      _ = ENNReal.ofReal (N.card * c) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hcard
  exact lt_irrefl _ this

/-- For `0 < η ≤ 1`, `log (3 / η) > 1`, since `3 / η ≥ 3 > e`. -/
private theorem one_lt_log_three_div {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) : 1 < log (3 / η) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  linarith [Real.exp_one_lt_d9, le_div_self (by norm_num : (0 : ℝ) ≤ 3) hη₀ hη₁]

/-- The numerical condition of the union bound: under the dimension bound, a net of size
`(1 + 8 / η) ^ k` times the concentration bound at `t = η θ / 4` is less than one. -/
private theorem one_add_pow_mul_two_mul_exp_lt_one {k m : ℕ} {θ η : ℝ} {L : ℝ≥0} (hk : 1 ≤ k)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hkF : (k : ℝ) ≤ m * θ ^ 2 * η ^ 2 / (10 ^ 6 * L ^ 2 * log (3 / η))) :
    (1 + 8 / η) ^ k * (2 * exp (-(m : ℝ) * (η * θ / 4) ^ 2 / (16 * π ^ 2 * L ^ 2))) < 1 := by
  have hk1 : (1 : ℝ) ≤ k := mod_cast hk
  rcases hη₀.eq_or_lt with rfl | hη₀
  · -- For `η = 0` the dimension bound is `k ≤ 0`, which is excluded.
    have : (k : ℝ) ≤ 0 := by simpa using hkF
    linarith
  have hℓ := one_lt_log_three_div hη₀ hη₁
  have hL : (L : ℝ) ≠ 0 := by
    rintro hL
    have : (k : ℝ) ≤ 0 := by simpa [hL] using hkF
    linarith
  have hL2 : 0 < (L : ℝ) ^ 2 := by positivity
  -- Write `Z = m θ² η² / L²`; the dimension bound says `k log (3 / η) ≤ Z / 10⁶`.
  set Z := m * θ ^ 2 * η ^ 2 / L ^ 2
  have hkZ : k * log (3 / η) ≤ Z / 10 ^ 6 := by
    rw [le_div_iff₀ (by positivity)] at hkF
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  have hkℓ : 1 ≤ k * log (3 / η) := by nlinarith
  -- The net size: `log (1 + 8 / η) ≤ 2 log (3 / η)` since `η ≤ 1`.
  have hlog : log (1 + 8 / η) ≤ 2 * log (3 / η) := by
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have h : 9 / η ^ 2 - (1 + 8 / η) = (9 - η ^ 2 - 8 * η) / η ^ 2 := by
      field_simp
      ring
    have h9 : 0 ≤ (9 - η ^ 2 - 8 * η) / η ^ 2 := div_nonneg (by nlinarith) (by positivity)
    rw [show (3 / η) ^ (2 : ℝ) = 9 / η ^ 2 by norm_num [div_pow]]
    linarith
  have hexp : (m : ℝ) * (η * θ / 4) ^ 2 / (16 * π ^ 2 * L ^ 2) = Z / (256 * π ^ 2) := by
    simp only [Z]
    field_simp
    ring
  have hπ : 256 * π ^ 2 < 2541 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hZ : 0 ≤ Z := by linarith
  have hZπ : Z / 2541 ≤ Z / (256 * π ^ 2) :=
    div_le_div_of_nonneg_left hZ (by positivity) hπ.le
  rw [show (1 + 8 / η) ^ k = exp (k * log (1 + 8 / η)) by
      rw [← Real.log_pow, Real.exp_log (by positivity)],
    show (2 : ℝ) = exp (log 2) by rw [Real.exp_log two_pos], neg_mul, neg_div, hexp,
    ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
  nlinarith [Real.log_two_lt_d9]

omit [FiniteDimensional ℝ F] in
/-- The dimension bound forces `dim F ≤ dim Y`, since `θ ≤ L`. -/
private theorem finrank_le_finrank_of_le_div (p : Seminorm ℝ Y) {L : ℝ≥0}
    (hp : ∀ y, p y ≤ L * ‖y‖) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hF : (finrank ℝ F : ℝ) ≤ finrank ℝ Y * (∫ u, p (u : Y) ∂uniformSphereMeasure Y) ^ 2 * η ^ 2 /
      (10 ^ 6 * L ^ 2 * log (3 / η))) :
    finrank ℝ F ≤ finrank ℝ Y := by
  rcases hη₀.eq_or_lt with rfl | hη₀
  · -- For `η = 0` the bound is `dim F ≤ 0`.
    have : (finrank ℝ F : ℝ) ≤ 0 := by simpa using hF
    exact (Nat.cast_nonpos.1 this).trans_le (Nat.zero_le _)
  set θ := ∫ u, p (u : Y) ∂uniformSphereMeasure Y
  have hℓ := (one_lt_log_three_div hη₀ hη₁).le
  have hθη : θ ^ 2 * η ^ 2 ≤ L ^ 2 * log (3 / η) :=
    calc θ ^ 2 * η ^ 2 ≤ L ^ 2 * 1 := by
          gcongr
          · exact integral_apply_le p hp
          · exact pow_le_one₀ hη₀.le hη₁
      _ ≤ L ^ 2 * log (3 / η) := by gcongr
  have : (finrank ℝ F : ℝ) ≤ finrank ℝ Y := by
    refine hF.trans ?_
    rcases eq_or_ne (L : ℝ) 0 with hL | hL
    · simp [hL]
    rw [div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hθη (Nat.cast_nonneg (finrank ℝ Y))
    have h₂ : 0 ≤ (finrank ℝ Y : ℝ) * (L ^ 2 * log (3 / η)) := by positivity
    linarith
  exact_mod_cast this

/-- The constants of the net argument: with `t = η θ / 4` and a net of radius `δ = η / 4`, the
bounds `(θ + t) / (1 - δ)` and `θ - t - δ (θ + t) / (1 - δ)` lie within `η θ` of `θ`. -/
private theorem net_constants {θ η : ℝ} (hθ : 0 ≤ θ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    (θ + η * θ / 4) / (1 - η / 4) ≤ (1 + η) * θ ∧
      (1 - η) * θ ≤ θ - η * θ / 4 - η / 4 * ((θ + η * θ / 4) / (1 - η / 4)) := by
  have h : 0 < 1 - η / 4 := by linarith
  have hθη : 0 ≤ θ * η := mul_nonneg hθ hη₀
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ h]
    nlinarith [mul_nonneg hθη (by linarith : (0 : ℝ) ≤ 2 - η)]
  · have h3 : (θ + η * θ / 4) / (1 - η / 4) ≤ 3 * θ := by
      rw [div_le_iff₀ h]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ η / 4)]

omit [FiniteDimensional ℝ F] in
/-- The net step: if a seminorm `q ≤ C ‖·‖` on `F` is within `η θ / 4` of `θ` on an `η / 4`-net
of the unit sphere, then `|q x - θ ‖x‖| ≤ η θ ‖x‖` for every `x`. -/
private theorem abs_sub_mul_norm_le_of_isCover_sphere (q : Seminorm ℝ F) {C θ η : ℝ}
    (hqC : ∀ x, q x ≤ C * ‖x‖) (hθ : 0 ≤ θ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) {δ : ℝ≥0}
    (hδ : (δ : ℝ) = η / 4) {N : Set F} (hN : IsCover δ (sphere (0 : F) 1) N)
    (hq : ∀ z ∈ N, |q z - θ| < η * θ / 4) (x : F) :
    |q x - θ * ‖x‖| ≤ η * θ * ‖x‖ := by
  have hδ1 : δ < 1 := by
    rw [← NNReal.coe_lt_coe, hδ, NNReal.coe_one]
    linarith
  have ha : ∀ z ∈ N, q z ≤ θ + η * θ / 4 := fun z hz ↦ by linarith [(abs_lt.1 (hq z hz)).2]
  have hb : ∀ z ∈ N, θ - η * θ / 4 ≤ q z := fun z hz ↦ by linarith [(abs_lt.1 (hq z hz)).1]
  have hup := q.apply_le_div_mul_norm_of_isCover_sphere hqC hN hδ1 ha x
  have hlow := q.mul_norm_le_apply_of_isCover_sphere hqC hN hδ1 ha hb x
  rw [hδ] at hup hlow
  obtain ⟨hc₁, hc₂⟩ := net_constants hθ hη₀ hη₁
  have h₁ := hup.trans (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg x))
  have h₂ := (mul_le_mul_of_nonneg_right hc₂ (norm_nonneg x)).trans hlow
  rw [abs_le]
  constructor <;> linarith

/-- **Almost Euclidean subspaces from random rotations.** Let `p` be a seminorm on a real inner
product space `Y` of dimension `m` with `p ≤ L ‖·‖`, and let `θ = ∫ p dσ` be its mean over the unit
sphere. If `0 < η ≤ 1` and `F` is a real inner product space of dimension
`k ≤ m θ² η² / (10⁶ L² log (3 / η))`, then some linear isometry `V : F → Y` satisfies
`|p (V x) - θ ‖x‖| ≤ η θ ‖x‖` for all `x`, that is,
`(1 - η) θ ‖x‖ ≤ p (V x) ≤ (1 + η) θ ‖x‖`. -/
theorem exists_linearIsometry_abs_sub_integral_mul_norm_le (p : Seminorm ℝ Y) {L : ℝ≥0}
    (hp : ∀ y, p y ≤ L * ‖y‖) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hF : (finrank ℝ F : ℝ) ≤ finrank ℝ Y * (∫ u, p (u : Y) ∂uniformSphereMeasure Y) ^ 2 * η ^ 2 /
      (10 ^ 6 * L ^ 2 * log (3 / η))) :
    ∃ V : F →ₗᵢ[ℝ] Y, ∀ x, |p (V x) - (∫ u, p (u : Y) ∂uniformSphereMeasure Y) * ‖x‖| ≤
      η * (∫ u, p (u : Y) ∂uniformSphereMeasure Y) * ‖x‖ := by
  set θ := ∫ u, p (u : Y) ∂uniformSphereMeasure Y
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with hk | hk
  · -- A zero-dimensional `F` embeds by the zero map, and both sides vanish.
    have : Subsingleton F := finrank_zero_iff.1 hk
    exact ⟨⟨0, fun x ↦ by simp [Subsingleton.elim x 0]⟩, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  -- For `dim F ≥ 1` the dimension bound forces `η > 0` and `dim F ≤ dim Y`.
  have hη : 0 < η := hη₀.lt_of_ne fun h ↦ by
    have : (finrank ℝ F : ℝ) ≤ 0 := by simpa [← h] using hF
    exact (Nat.cast_pos.2 hk).not_ge this
  obtain ⟨V₀⟩ : Nonempty (F →ₗᵢ[ℝ] Y) := by
    obtain ⟨V₁⟩ := (EuclideanSpace.nonempty_linearIsometry_iff_finrank_le
      (ι := Fin (finrank ℝ Y)) (𝕜 := ℝ) (E := F)).2
      (by simpa using finrank_le_finrank_of_le_div p hp hη₀ hη₁ hF)
    exact ⟨(stdOrthonormalBasis ℝ Y).repr.symm.toLinearIsometry.comp V₁⟩
  have hθ0 : 0 ≤ θ := integral_nonneg fun u ↦ apply_nonneg p (u : Y)
  -- Choose an `η / 4`-net of the sphere of `F` and a rotation that is good on it.
  set δ : ℝ≥0 := ⟨η / 4, by positivity⟩
  have hδ : (δ : ℝ) = η / 4 := NNReal.coe_mk _ _
  obtain ⟨N, hNs, hN, hcard⟩ := TauCeti.exists_finset_isCover_sphere (E := F) (η := δ)
    (by rw [← NNReal.coe_ne_zero, hδ]; positivity)
  rw [hδ, div_div_eq_mul_div, show (2 : ℝ) * 4 = 8 by norm_num] at hcard
  obtain ⟨U, hU⟩ := exists_unitary_forall_abs_sub_lt p hp V₀ hNs (t := η * θ / 4)
    (by positivity) <| (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_lt <|
      one_add_pow_mul_two_mul_exp_lt_one hk hη₀ hη₁ hF
  -- The seminorm `q = p ∘ W` for the isometry `W = U ∘ V₀` is controlled on the net.
  set W : F →ₗᵢ[ℝ] Y := (Unitary.linearIsometryEquiv U).toLinearIsometry.comp V₀
  have hW (x : F) : W x = (U : Y →L[ℝ] Y) (V₀ x) :=
    congr($(Unitary.coe_linearIsometryEquiv_apply U) (V₀ x))
  set q : Seminorm ℝ F := p.comp W.toLinearMap
  have hq (x : F) : q x = p (W x) := by simp [q]
  have hqC (x : F) : q x ≤ L * ‖x‖ := by
    rw [hq, ← W.norm_map x]
    exact hp _
  refine ⟨W, fun x ↦ ?_⟩
  rw [← hq]
  exact abs_sub_mul_norm_le_of_isCover_sphere q hqC hθ0 hη₀ hη₁ hδ hN
    (fun z hz ↦ by simpa [hq, hW] using hU z hz) x

end Seminorm
