/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogConcave
public import TauCeti.Probability.Moments.ThinShell.Basic
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.ReverseHolder
import TauCeti.Probability.Moments.ThinShell.Exponential

/-!
# The largest thin-shell widths in a given dimension

For each `n`, `TauCeti.supThinShellWidth n` and `TauCeti.supDirectionalThinShellWidth n` are the
suprema `σ_n` and `τ_n` of the thin-shell width and of the directional thin-shell width over all
isotropic log-concave probability measures on `ℝⁿ`; Eldan and Klartag write `τ_n` as an underlined
`σ_n`. They bound the isotropic constant of every convex body in `ℝⁿ` by a universal multiple of
`τ_n`. The *thin-shell conjecture* (`TauCeti.ThinShellConjecture`) says that `σ_n` is bounded
uniformly in `n`.

Both suprema are finite: `σ_n ≤ √(2 n)` holds for every isotropic measure, and the reverse Hölder
inequality for log-concave measures gives `τ_n ≤ C √n`. So they are real numbers, characterized as
least upper bounds by `TauCeti.supThinShellWidth_le_iff` and
`TauCeti.supDirectionalThinShellWidth_le_iff`. Measures on any Euclidean space of dimension `n` are
covered, by isometry invariance. Independent centred exponential coordinates give `2 ≤ τ_n` for
`n ≥ 1`, which improves the bound `1 ≤ τ_n`.

## Main definitions

* `TauCeti.supThinShellWidth`, `TauCeti.supDirectionalThinShellWidth`: the suprema `σ_n`, `τ_n`.
* `TauCeti.ThinShellConjecture`: the thin-shell conjecture, `∃ C, ∀ n, σ_n ≤ C`.

## Main results

* `MeasureTheory.Measure.HasLogConcaveDensity.thinShellVar_le`: the thin-shell variance of an
  isotropic log-concave probability measure is at most a universal multiple of `n²`.
* `TauCeti.two_le_supDirectionalThinShellWidth`: `2 ≤ τ_n` for `n ≥ 1`.
* `TauCeti.supThinShellWidth_le_sqrt_of_thinShellVar_le` and
  `TauCeti.supDirectionalThinShellWidth_le_sqrt_of_thinShellVar_le`: a bound `C n` for the
  thin-shell variance of all isotropic log-concave probability measures on `ℝⁿ` bounds `σ_n` and
  `τ_n` by `√C`.
* `TauCeti.thinShellConjecture_of_thinShellVar_le`: such a bound in every dimension, with the same
  `C`, implies the thin-shell conjecture.
* `TauCeti.thinShellConjecture_iff`: the thin-shell conjecture is a uniform bound for the thin-shell
  widths of the individual isotropic log-concave probability measures.

## References

* R. Eldan and B. Klartag, *Approximately Gaussian marginals and the hyperplane conjecture*,
  Contemp. Math. 545 (2011), 55–68, §1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal RealInnerProductSpace

section Bound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

open TauCeti

namespace MeasureTheory.Measure.HasLogConcaveDensity

/-- The thin-shell variance of an isotropic log-concave probability measure in dimension `n` is at
most `(8 e^{7/2})⁴ n²`. -/
theorem thinShellVar_le (hμ : μ.HasLogConcaveDensity volume)
    (h : IsCenteredWithCovariance id LinearMap.id μ) :
    μ.thinShellVar ≤ (8 * Real.exp (7 / 2)) ^ 4 * (finrank ℝ E : ℝ) ^ 2 := by
  have h4 : MemLp id 4 μ := hμ.memLp_id 4 (by norm_num)
  have hmean : ∫ x, ‖x‖ ^ 2 ∂μ = finrank ℝ E := by simpa using h.integral_norm_sq
  have hrev := (LinearMap.id : E →ₗ[ℝ] E).eLpNorm_le_ofReal_mul_eLpNorm (μ := μ)
    (fun _ h0 h1 ↦ hμ.hasPrekopaLeindler h0 h1 (hasPrekopaLeindler_of_isAddHaarMeasure _ h0 h1))
    one_le_two (show (2 : ℝ≥0∞) ≤ 4 by norm_num) (by norm_num)
  have h2r : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have h4r : (4 : ℝ≥0∞).toReal = (4 : ℕ) := by norm_num
  rw [LinearMap.id_coe, h4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    h.memLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hrev
  simp only [h2r, h4r, Real.rpow_natCast, id_eq, hmean] at hrev
  have hI : 0 ≤ ∫ x, ‖x‖ ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  calc μ.thinShellVar = variance (fun x ↦ ‖x‖ ^ 2) μ := h.thinShellVar_eq_variance
    _ ≤ ∫ x, (‖x‖ ^ 2) ^ 2 ∂μ := variance_le_expectation_sq (by fun_prop)
    _ = ((∫ x, ‖x‖ ^ 4 ∂μ) ^ (((4 : ℕ) : ℝ)⁻¹)) ^ 4 := by
        rw [Real.rpow_inv_natCast_pow hI (by norm_num)]
        simp only [← pow_mul]
    _ ≤ (4 * Real.exp (7 / 2) * (((4 : ℕ) : ℝ) / (2 : ℕ)) *
          (finrank ℝ E : ℝ) ^ (((2 : ℕ) : ℝ)⁻¹)) ^ 4 := by gcongr
    _ = (8 * Real.exp (7 / 2)) ^ 4 * (((finrank ℝ E : ℝ) ^ (((2 : ℕ) : ℝ)⁻¹)) ^ 2) ^ 2 := by
        push_cast
        ring
    _ = _ := by rw [Real.rpow_inv_natCast_pow (by positivity) two_ne_zero]

/-- The squared norm is square integrable under a log-concave probability measure. -/
private theorem memLp_norm_sq (hμ : μ.HasLogConcaveDensity volume) :
    MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 <|
    ((hμ.memLp_id 4 (by norm_num)).integrable_norm_pow four_ne_zero).congr <|
      .of_forall fun x ↦ by simp [← pow_mul]

/-- The directional thin-shell width of an isotropic log-concave probability measure in
dimension `n` is at most `(8 e^{7/2})² √n`. -/
theorem directionalThinShellWidth_le (hμ : μ.HasLogConcaveDensity volume)
    (h : IsCenteredWithCovariance id LinearMap.id μ) :
    μ.directionalThinShellWidth ≤ (8 * Real.exp (7 / 2)) ^ 2 * √(finrank ℝ E) := by
  refine (h.directionalThinShellWidth_le hμ.memLp_norm_sq).trans ?_
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ((hμ.thinShellVar_le h).trans_eq ?_)
  ring

end MeasureTheory.Measure.HasLogConcaveDensity

end Bound

namespace TauCeti

/-- The isotropic log-concave probability measures on `ℝⁿ`. -/
private abbrev IsotropicLogConcave (n : ℕ) : Type :=
  {μ : Measure (EuclideanSpace ℝ (Fin n)) // IsProbabilityMeasure μ ∧
    μ.HasLogConcaveDensity volume ∧ IsCenteredWithCovariance id LinearMap.id μ}

private instance (n : ℕ) : Nonempty (IsotropicLogConcave n) :=
  ⟨centeredExpProduct (Fin n), inferInstance, hasLogConcaveDensity_centeredExpProduct _,
    isCenteredWithCovariance_centeredExpProduct _⟩

/-- The largest thin-shell width `σ_n`: the supremum of `(𝔼 (‖X‖ - √n)²)^{1/2}` over the isotropic
log-concave random vectors `X` in `ℝⁿ`. It is a least upper bound: see
`TauCeti.supThinShellWidth_le_iff`. -/
def supThinShellWidth (n : ℕ) : ℝ :=
  ⨆ μ : IsotropicLogConcave n, μ.val.thinShellWidth

/-- The largest directional thin-shell width `τ_n`: the supremum of `n^{-1/2} 𝔼 ⟪X, θ⟫ ‖X‖²` over
the isotropic log-concave random vectors `X` in `ℝⁿ` and the unit vectors `θ`. It is a least upper
bound: see `TauCeti.supDirectionalThinShellWidth_le_iff`. -/
def supDirectionalThinShellWidth (n : ℕ) : ℝ :=
  ⨆ μ : IsotropicLogConcave n, μ.val.directionalThinShellWidth

end TauCeti

section Measure

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

/-- The image of an isotropic log-concave probability measure under coordinates in an orthonormal
basis. -/
private def TauCeti.toIsotropicLogConcave (hμ : μ.HasLogConcaveDensity volume)
    (h : IsCenteredWithCovariance id LinearMap.id μ) : IsotropicLogConcave (finrank ℝ E) :=
  ⟨μ.map (stdOrthonormalBasis ℝ E).repr, inferInstance,
    hμ.map_linearEquiv (stdOrthonormalBasis ℝ E).repr.toLinearEquiv _, by
      rw [← one_smul ℝ LinearMap.id] at h ⊢
      exact (isCenteredWithCovariance_id_map_iff (by fun_prop)).2
        (h.comp_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr)⟩

namespace MeasureTheory.Measure.HasLogConcaveDensity

/-- The thin-shell width of an isotropic log-concave probability measure on a Euclidean space of
dimension `n` is at most `σ_n`. -/
theorem thinShellWidth_le_supThinShellWidth
    (hμ : μ.HasLogConcaveDensity volume) (h : IsCenteredWithCovariance id LinearMap.id μ) :
    μ.thinShellWidth ≤ supThinShellWidth (finrank ℝ E) := by
  have hbdd : BddAbove (Set.range fun ν : IsotropicLogConcave (finrank ℝ E) ↦
      ν.val.thinShellWidth) := by
    refine ⟨√(2 * finrank ℝ E), ?_⟩
    rintro _ ⟨⟨ν, hν, -, hi⟩, rfl⟩
    simpa using hi.thinShellWidth_le_sqrt
  rw [supThinShellWidth]
  exact le_ciSup_of_le hbdd (toIsotropicLogConcave hμ h) (by simp [toIsotropicLogConcave])

/-- The directional thin-shell width of an isotropic log-concave probability measure on a Euclidean
space of dimension `n` is at most `τ_n`. -/
theorem directionalThinShellWidth_le_supDirectionalThinShellWidth
    (hμ : μ.HasLogConcaveDensity volume) (h : IsCenteredWithCovariance id LinearMap.id μ) :
    μ.directionalThinShellWidth ≤ supDirectionalThinShellWidth (finrank ℝ E) := by
  have hbdd : BddAbove (Set.range fun ν : IsotropicLogConcave (finrank ℝ E) ↦
      ν.val.directionalThinShellWidth) := by
    refine ⟨(8 * Real.exp (7 / 2)) ^ 2 * √(finrank ℝ E), ?_⟩
    rintro _ ⟨⟨ν, hν, hc, hi⟩, rfl⟩
    simpa using hc.directionalThinShellWidth_le hi
  rw [supDirectionalThinShellWidth]
  exact le_ciSup_of_le hbdd (toIsotropicLogConcave hμ h) (by simp [toIsotropicLogConcave])

end MeasureTheory.Measure.HasLogConcaveDensity

end Measure

namespace TauCeti

variable {n : ℕ} {C : ℝ}

/-- `σ_n` is the least upper bound of the thin-shell widths of the isotropic log-concave probability
measures on `ℝⁿ`. -/
theorem supThinShellWidth_le_iff :
    supThinShellWidth n ≤ C ↔ ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
      μ.HasLogConcaveDensity volume → IsCenteredWithCovariance id LinearMap.id μ →
        μ.thinShellWidth ≤ C := by
  refine ⟨fun hC μ _ hμ h ↦ ?_, fun hC ↦ ciSup_le fun ⟨μ, _, hμ, h⟩ ↦ hC μ hμ h⟩
  have := hμ.thinShellWidth_le_supThinShellWidth h
  rw [finrank_euclideanSpace_fin] at this
  exact this.trans hC

/-- `τ_n` is the least upper bound of the directional thin-shell widths of the isotropic
log-concave probability measures on `ℝⁿ`. -/
theorem supDirectionalThinShellWidth_le_iff :
    supDirectionalThinShellWidth n ≤ C ↔
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
        μ.HasLogConcaveDensity volume → IsCenteredWithCovariance id LinearMap.id μ →
          μ.directionalThinShellWidth ≤ C := by
  refine ⟨fun hC μ _ hμ h ↦ ?_, fun hC ↦ ciSup_le fun ⟨μ, _, hμ, h⟩ ↦ hC μ hμ h⟩
  have := hμ.directionalThinShellWidth_le_supDirectionalThinShellWidth h
  rw [finrank_euclideanSpace_fin] at this
  exact this.trans hC

@[simp] theorem supThinShellWidth_nonneg (n : ℕ) : 0 ≤ supThinShellWidth n :=
  Real.iSup_nonneg fun μ ↦ μ.val.thinShellWidth_nonneg

@[simp] theorem supDirectionalThinShellWidth_nonneg (n : ℕ) :
    0 ≤ supDirectionalThinShellWidth n :=
  Real.iSup_nonneg fun μ ↦ μ.val.directionalThinShellWidth_nonneg

/-- The elementary bound `σ_n ≤ √(2 n)`. -/
theorem supThinShellWidth_le_sqrt (n : ℕ) : supThinShellWidth n ≤ √(2 * n) :=
  supThinShellWidth_le_iff.2 fun μ _ _ h ↦ by simpa using h.thinShellWidth_le_sqrt

/-- The bound `τ_n ≤ C √n`, with a universal constant, from the reverse Hölder inequality for
log-concave measures. -/
theorem supDirectionalThinShellWidth_le_mul_sqrt (n : ℕ) :
    supDirectionalThinShellWidth n ≤ (8 * Real.exp (7 / 2)) ^ 2 * √n :=
  supDirectionalThinShellWidth_le_iff.2 fun μ _ hμ h ↦ by
    simpa using hμ.directionalThinShellWidth_le h

/-- `τ_n ≥ 2` in every positive dimension, by the example of independent centred exponential
coordinates. In particular `τ_n ≥ 1`. -/
theorem two_le_supDirectionalThinShellWidth (hn : n ≠ 0) : 2 ≤ supDirectionalThinShellWidth n := by
  have : NeZero n := ⟨hn⟩
  simpa using supDirectionalThinShellWidth_le_iff.1 le_rfl (centeredExpProduct (Fin n))
    (hasLogConcaveDensity_centeredExpProduct _) (isCenteredWithCovariance_centeredExpProduct _)

/-- If the thin-shell variance of every isotropic log-concave probability measure on `ℝⁿ` is at most
`C n`, then `σ_n ≤ √C`. -/
theorem supThinShellWidth_le_sqrt_of_thinShellVar_le
    (hC : ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
      μ.HasLogConcaveDensity volume → IsCenteredWithCovariance id LinearMap.id μ →
        μ.thinShellVar ≤ C * n) :
    supThinShellWidth n ≤ √C := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact (supThinShellWidth_le_sqrt 0).trans (by simp)
  refine supThinShellWidth_le_iff.2 fun μ _ hμ h ↦ Real.le_sqrt_of_sq_le ?_
  have hle := μ.thinShellWidth_sq_le (by simpa using hn) hμ.memLp_norm_sq
  rw [finrank_euclideanSpace_fin] at hle
  exact hle.trans ((div_le_iff₀ (by positivity)).2 (hC μ hμ h))

/-- If the thin-shell variance of every isotropic log-concave probability measure on `ℝⁿ` is at most
`C n`, then `τ_n ≤ √C`. -/
theorem supDirectionalThinShellWidth_le_sqrt_of_thinShellVar_le
    (hC : ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
      μ.HasLogConcaveDensity volume → IsCenteredWithCovariance id LinearMap.id μ →
        μ.thinShellVar ≤ C * n) :
    supDirectionalThinShellWidth n ≤ √C := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact (supDirectionalThinShellWidth_le_mul_sqrt 0).trans (by simp)
  refine supDirectionalThinShellWidth_le_iff.2 fun μ _ hμ h ↦
    (h.directionalThinShellWidth_le hμ.memLp_norm_sq).trans (Real.sqrt_le_sqrt ?_)
  rw [finrank_euclideanSpace_fin]
  exact (div_le_iff₀ (by positivity)).2 (hC μ hμ h)

/-- **The thin-shell conjecture**, as a proposition: the largest thin-shell width `σ_n` of an
isotropic log-concave probability measure on `ℝⁿ` is bounded uniformly in the dimension `n`. -/
def ThinShellConjecture : Prop :=
  ∃ C : ℝ, ∀ n, supThinShellWidth n ≤ C

/-- The thin-shell conjecture says that one constant bounds the thin-shell width of every isotropic
log-concave probability measure on `ℝⁿ`, for all `n`. -/
theorem thinShellConjecture_iff :
    ThinShellConjecture ↔
      ∃ C : ℝ, ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
        μ.HasLogConcaveDensity volume → IsCenteredWithCovariance id LinearMap.id μ →
          μ.thinShellWidth ≤ C :=
  exists_congr fun _ ↦ forall_congr' fun _ ↦ supThinShellWidth_le_iff

/-- The thin-shell conjecture follows from a bound `Var ‖X‖² ≤ C n` for all isotropic log-concave
random vectors `X` in `ℝⁿ`, with `C` independent of `n`. -/
theorem thinShellConjecture_of_thinShellVar_le
    (hC : ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
      μ.HasLogConcaveDensity volume → IsCenteredWithCovariance id LinearMap.id μ →
        μ.thinShellVar ≤ C * n) :
    ThinShellConjecture :=
  ⟨√C, fun n ↦ supThinShellWidth_le_sqrt_of_thinShellVar_le (hC n)⟩

end TauCeti
