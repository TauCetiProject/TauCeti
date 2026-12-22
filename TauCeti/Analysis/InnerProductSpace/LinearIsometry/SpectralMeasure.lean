/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Bochner.Herglotz
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.Pow
public import TauCeti.Analysis.Normed.Operator.LinearIsometry.Eigenspace
public import TauCeti.Analysis.Normed.Operator.LinearIsometry.Pow
import TauCeti.Analysis.InnerProductSpace.MeanErgodic.Atoms
import TauCeti.MeasureTheory.Group.Circle

/-!
# Spectral measures of a linear isometry

Let `U` be a linear isometry of a complex inner product space `H` and `f : H`. The correlations
`⟪Uᵐ f, Uⁿ f⟫` depend only on `n - m`, and the sequence `n ↦ ⟪f, Uⁿ f⟫`, extended to negative `n`
by `⟪U^|n| f, f⟫ = conj ⟪f, U^|n| f⟫`, is positive definite on `ℤ`
(`LinearIsometry.isPositiveDefiniteSub_inner_pow_apply`). By Herglotz's theorem it is the moment
sequence of a finite measure on the unit circle, the *spectral measure* `σ_f` of `f`
(`LinearIsometry.spectralMeasure`):

`⟪f, Uⁿ f⟫ = ∫ zⁿ dσ_f(z)` for `n : ℕ`.

The spectral measure is the unique finite measure with these moments
(`LinearIsometry.eq_spectralMeasure_iff`), so its properties follow by comparing moments: it has
total mass `‖f‖²`, it scales by `|c|²` when `f` is scaled by `c`, it is unchanged when `f` is
replaced by `U f`, it is preserved by isometries intertwining two isometries, and it satisfies the
parallelogram law `σ_(f + g) + σ_(f - g) = 2 (σ_f + σ_g)`. For an
eigenvector `U f = a f` it is the point mass `‖f‖² δ_a`, and in general on a Hilbert space its mass
at a point `a` of the circle is the squared norm of the projection of `f` onto the eigenspace of
`U` for `a`. For the Koopman isometry of a measure-preserving map these are the spectral measures
through which weak mixing and mixing are read off the spectrum.

## Main declarations

* `LinearIsometry.isPositiveDefiniteSub_inner_pow_apply`: the correlation sequence is positive
  definite.
* `LinearIsometry.spectralMeasure`: the spectral measure of a vector for a linear isometry.
* `LinearIsometry.integral_pow_spectralMeasure`, `LinearIsometry.integral_zpow_spectralMeasure`,
  `LinearIsometry.inner_pow_apply_pow_apply_eq_integral`: its moments.
* `LinearIsometry.eq_spectralMeasure_iff`: its characterization by the moments, and
  `LinearIsometry.exists_isFiniteMeasure_integral_pow_eq_and_iff`, the same for properties of it.
* `LinearIsometry.spectralMeasure_univ`: its total mass is `‖f‖²`, so it vanishes exactly when
  `f = 0` (`LinearIsometry.spectralMeasure_eq_zero_iff`).
* `LinearIsometry.spectralMeasure_map`, `LinearIsometry.spectralMeasure_pow_apply`: invariance
  along the orbit of `f`.
* `LinearIsometry.spectralMeasure_map_of_comp_eq_comp`: invariance under intertwining isometries.
* `LinearIsometry.spectralMeasure_add_of_forall_inner_pow_apply_eq_zero`: additivity on vectors
  with mutually orthogonal orbits.
* `LinearIsometry.spectralMeasure_add_add_spectralMeasure_sub`,
  `LinearIsometry.spectralMeasure_add_le`: the parallelogram law and the bound
  `σ_(f + g) ≤ 2 (σ_f + σ_g)`.
* `LinearIsometry.spectralMeasure_eq_smul_dirac`: the spectral measure of an eigenvector.
* `LinearIsometry.norm_starProjection_eigenspace_sq_eq_measureReal_spectralMeasure_singleton`: the
  atoms of the spectral measure.

## References

* O. Sarig, *Lecture notes on ergodic theory* (2023), §3.2, for the spectral measures of the
  Koopman operator.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press
  (2004), Chapter I, §7, for Herglotz's theorem.
-/

public section

open ComplexConjugate MeasureTheory Module.End
open scoped InnerProductSpace

namespace LinearIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H) (f : H)

/-- The correlation sequence of a vector `f` for a linear isometry `U`, `n ↦ ⟪f, Uⁿ f⟫` for
`n ≥ 0` and `n ↦ ⟪U^|n| f, f⟫` for `n < 0`, is positive definite on `ℤ`. -/
theorem isPositiveDefiniteSub_inner_pow_apply :
    TauCeti.IsPositiveDefiniteSub fun n : ℤ ↦ ⟪(U ^ (-n).toNat) f, (U ^ n.toNat) f⟫_ℂ := by
  -- The quadratic form `∑ᵢ ∑ⱼ cᵢ conj(cⱼ) φ(vᵢ - vⱼ)` is the squared norm of
  -- `∑ᵢ cᵢ U^(vᵢ + K) f` for a large shift `K`.
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro k c v
  -- Shift the points `v i` by `K` to nonnegative exponents `w i`.
  set K : ℤ := ∑ i, |v i|
  set w : Fin k → ℕ := fun i ↦ (v i + K).toNat
  have hw (i : Fin k) : (w i : ℤ) = v i + K := by
    refine Int.toNat_of_nonneg ?_
    have := Finset.single_le_sum (f := fun i ↦ |v i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have := neg_abs_le (v i)
    linarith
  have hcorr (i j : Fin k) :
      ⟪(U ^ (-(v i - v j)).toNat) f, (U ^ (v i - v j).toNat) f⟫_ℂ =
        ⟪(U ^ w j) f, (U ^ w i) f⟫_ℂ := by
    rw [U.inner_pow_apply_pow_apply_eq_toNat f f (w j) (w i), hw, hw, add_sub_add_right_eq_sub]
  -- The quadratic form is the squared norm of `∑ i, c i • U ^ w i f`.
  have hform : ∑ i, ∑ j, c i * conj (c j) * ⟪(U ^ w j) f, (U ^ w i) f⟫_ℂ =
      ⟪∑ j, c j • (U ^ w j) f, ∑ i, c i • (U ^ w i) f⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [hcorr, hform, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact RCLike.ofReal_nonneg.2 (sq_nonneg _)

/-- The **spectral measure** `σ_f` of a vector `f` for a linear isometry `U` of a complex inner
product space: the finite measure on the unit circle whose moments are the correlations of `f`,
`∫ zⁿ dσ_f(z) = ⟪f, Uⁿ f⟫` for `n : ℕ` (`LinearIsometry.integral_pow_spectralMeasure`). It exists
by Herglotz's theorem and is unique (`LinearIsometry.eq_spectralMeasure_iff`). -/
noncomputable def spectralMeasure : Measure Circle :=
  (TauCeti.exists_isFiniteMeasure_integral_zpow_eq _
    (U.isPositiveDefiniteSub_inner_pow_apply f)).choose

instance isFiniteMeasure_spectralMeasure : IsFiniteMeasure (U.spectralMeasure f) :=
  (TauCeti.exists_isFiniteMeasure_integral_zpow_eq _
    (U.isPositiveDefiniteSub_inner_pow_apply f)).choose_spec.1

/-- The moments of the spectral measure of all integer orders: `∫ zⁿ dσ_f(z)` is `⟪f, Uⁿ f⟫` for
`n ≥ 0` and `⟪U^|n| f, f⟫` for `n < 0`. -/
theorem integral_zpow_spectralMeasure (n : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂U.spectralMeasure f = ⟪(U ^ (-n).toNat) f, (U ^ n.toNat) f⟫_ℂ :=
  ((TauCeti.exists_isFiniteMeasure_integral_zpow_eq _
    (U.isPositiveDefiniteSub_inner_pow_apply f)).choose_spec.2 n).symm

/-- The moments of the spectral measure are the correlations: `∫ zⁿ dσ_f(z) = ⟪f, Uⁿ f⟫`. -/
@[simp]
theorem integral_pow_spectralMeasure (n : ℕ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂U.spectralMeasure f = ⟪f, (U ^ n) f⟫_ℂ := by
  simpa using U.integral_zpow_spectralMeasure f n

/-- The correlations of the orbit of `f` are moments of its spectral measure:
`⟪Uᵐ f, Uⁿ f⟫ = ∫ z^(n - m) dσ_f(z)`. -/
theorem inner_pow_apply_pow_apply_eq_integral (m n : ℕ) :
    ⟪(U ^ m) f, (U ^ n) f⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ ((n : ℤ) - m) ∂U.spectralMeasure f := by
  rw [integral_zpow_spectralMeasure, U.inner_pow_apply_pow_apply_eq_toNat]

/-- The spectral measure is the unique finite measure on the circle whose moments are the
correlations `⟪f, Uⁿ f⟫`, `n : ℕ`. -/
theorem eq_spectralMeasure_iff {σ : Measure Circle} [IsFiniteMeasure σ] :
    σ = U.spectralMeasure f ↔ ∀ n : ℕ, ∫ z : Circle, (z : ℂ) ^ n ∂σ = ⟪f, (U ^ n) f⟫_ℂ :=
  ⟨by rintro rfl; simp, fun h ↦ Measure.ext_of_forall_integral_circle_pow_eq fun n ↦ by simp [h]⟩

/-- A property holds for some finite measure on the circle whose moments are the correlations
`⟪f, Uⁿ f⟫` exactly when it holds for the spectral measure of `f`. -/
theorem exists_isFiniteMeasure_integral_pow_eq_and_iff (P : Measure Circle → Prop) :
    (∃ σ : Measure Circle, IsFiniteMeasure σ ∧
      (∀ n : ℕ, ∫ z : Circle, (z : ℂ) ^ n ∂σ = ⟪f, (U ^ n) f⟫_ℂ) ∧ P σ) ↔
      P (U.spectralMeasure f) :=
  ⟨fun ⟨_, _, hmom, hP⟩ ↦ (U.eq_spectralMeasure_iff f).2 hmom ▸ hP,
    fun hP ↦ ⟨_, inferInstance, U.integral_pow_spectralMeasure f, hP⟩⟩

/-- The total mass of the spectral measure of `f` is `‖f‖²`. -/
@[simp]
theorem measureReal_spectralMeasure_univ : (U.spectralMeasure f).real Set.univ = ‖f‖ ^ 2 := by
  have h := U.integral_pow_spectralMeasure f 0
  simp only [pow_zero, integral_const, Complex.real_smul, mul_one, LinearIsometry.coe_one, id_eq,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  exact RCLike.ofReal_injective h

/-- The total mass of the spectral measure of `f` is `‖f‖²`. -/
@[simp]
theorem spectralMeasure_univ : U.spectralMeasure f Set.univ = ‖f‖ₑ ^ 2 := by
  rw [← ofReal_measureReal (measure_ne_top _ _), measureReal_spectralMeasure_univ,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Scaling `f` by `c` scales its spectral measure by `|c|²`. -/
@[simp]
theorem spectralMeasure_smul (c : ℂ) :
    U.spectralMeasure (c • f) = ‖c‖₊ ^ 2 • U.spectralMeasure f := by
  refine ((U.eq_spectralMeasure_iff (c • f)).2 fun n ↦ ?_).symm
  rw [integral_smul_nnreal_measure, integral_pow_spectralMeasure]
  simp [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.mul_conj', NNReal.smul_def]

/-- The spectral measure of the zero vector is zero. -/
@[simp]
theorem spectralMeasure_zero : U.spectralMeasure 0 = 0 :=
  ((U.eq_spectralMeasure_iff 0).2 fun n ↦ by simp).symm

/-- The spectral measure of `f` vanishes exactly when `f = 0`. -/
@[simp]
theorem spectralMeasure_eq_zero_iff : U.spectralMeasure f = 0 ↔ f = 0 := by
  rw [← Measure.measure_univ_eq_zero, spectralMeasure_univ, pow_eq_zero_iff two_ne_zero,
    eNorm_eq_zero]

/-- The spectral measure of `-f` is that of `f`. -/
@[simp]
theorem spectralMeasure_neg : U.spectralMeasure (-f) = U.spectralMeasure f := by
  simpa using U.spectralMeasure_smul f (-1)

/-- **Additivity on orthogonal orbits.** If the orbit of `g` is orthogonal to `f` and the orbit of
`f` is orthogonal to `g`, that is `⟪f, Uⁿ g⟫ = ⟪g, Uⁿ f⟫ = 0` for all `n`, then the spectral measure
of `f + g` is `σ_f + σ_g`. -/
theorem spectralMeasure_add_of_forall_inner_pow_apply_eq_zero {g : H}
    (hfg : ∀ n : ℕ, ⟪f, (U ^ n) g⟫_ℂ = 0) (hgf : ∀ n : ℕ, ⟪g, (U ^ n) f⟫_ℂ = 0) :
    U.spectralMeasure (f + g) = U.spectralMeasure f + U.spectralMeasure g := by
  refine ((U.eq_spectralMeasure_iff (f + g)).2 fun n ↦ ?_).symm
  rw [integral_add_measure (Measure.integrable_coe_pow _ n) (Measure.integrable_coe_pow _ n),
    integral_pow_spectralMeasure, integral_pow_spectralMeasure, map_add, inner_add_left,
    inner_add_right, inner_add_right, hfg, hgf]
  ring

/-- **The parallelogram law for spectral measures.** `σ_(f + g) + σ_(f - g) = 2 (σ_f + σ_g)`. -/
theorem spectralMeasure_add_add_spectralMeasure_sub (g : H) :
    U.spectralMeasure (f + g) + U.spectralMeasure (f - g) =
      2 • (U.spectralMeasure f + U.spectralMeasure g) := by
  refine Measure.ext_of_forall_integral_circle_pow_eq fun n ↦ ?_
  have hi (h : H) := Measure.integrable_coe_pow (U.spectralMeasure h) n
  rw [two_smul, integral_add_measure (hi _) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) ((hi _).add_measure (hi _)),
    integral_add_measure (hi _) (hi _)]
  simp only [integral_pow_spectralMeasure, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  ring

/-- The spectral measure of a sum is at most twice the sum of the spectral measures:
`σ_(f + g) ≤ 2 (σ_f + σ_g)`. -/
theorem spectralMeasure_add_le (g : H) :
    U.spectralMeasure (f + g) ≤ 2 • (U.spectralMeasure f + U.spectralMeasure g) :=
  (U.spectralMeasure_add_add_spectralMeasure_sub f g).le.trans' (Measure.le_add_right le_rfl)

/-- **Invariance under intertwining isometries.** If a linear isometry `V : H → K` intertwines
`U` with a linear isometry `U'` of `K`, that is `V ∘ U = U' ∘ V`, then the spectral measure of
`V f` for `U'` is the spectral measure of `f` for `U`. -/
theorem spectralMeasure_map_of_comp_eq_comp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {U' : K →ₗᵢ[ℂ] K} {V : H →ₗᵢ[ℂ] K} (hV : V.comp U = U'.comp V) :
    U'.spectralMeasure (V f) = U.spectralMeasure f := by
  have hsemi : Function.Semiconj V U U' := fun x ↦ by
    simpa [coe_comp] using DFunLike.congr_fun hV x
  refine ((U'.eq_spectralMeasure_iff (V f)).2 fun n ↦ ?_).symm
  rw [integral_pow_spectralMeasure, coe_pow, coe_pow, ← hsemi.iterate_right n f, inner_map_map]

/-- The spectral measure of `f` does not change when `f` is replaced by `U f`: `σ_(U f) = σ_f`. -/
@[simp]
theorem spectralMeasure_map : U.spectralMeasure (U f) = U.spectralMeasure f :=
  U.spectralMeasure_map_of_comp_eq_comp f rfl

/-- The spectral measure of `f` does not change along the orbit of `f`: `σ_(Uᵏ f) = σ_f`. -/
@[simp]
theorem spectralMeasure_pow_apply (k : ℕ) : U.spectralMeasure ((U ^ k) f) = U.spectralMeasure f :=
  U.spectralMeasure_map_of_comp_eq_comp f (by rw [← mul_def, ← mul_def, pow_mul_comm'])

/-- The spectral measure of an eigenvector `U f = a f` with eigenvalue `a` on the unit circle is
the point mass `‖f‖² δ_a`. -/
theorem spectralMeasure_eq_smul_dirac {a : Circle} (h : U f = (a : ℂ) • f) :
    U.spectralMeasure f = ‖f‖₊ ^ 2 • Measure.dirac a := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hv : HasEigenvector U.toLinearMap (a : ℂ) f := ⟨mem_eigenspace_iff.2 h, hf⟩
  refine ((U.eq_spectralMeasure_iff f).2 fun n ↦ ?_).symm
  rw [integral_smul_nnreal_measure, integral_dirac, ← coe_toLinearMap, toLinearMap_pow,
    hv.pow_apply]
  simp [inner_smul_right, inner_self_eq_norm_sq_to_K, NNReal.smul_def, mul_comm]

/-- The moments of the spectral measure, in terms of the powers of `U` as a continuous linear
endomorphism: `⟪f, Uⁿ f⟫ = ∫ zⁿ dσ_f(z)`. -/
theorem inner_toContinuousLinearMap_pow_apply_eq_integral (n : ℕ) :
    ⟪f, (U.toContinuousLinearMap ^ n) f⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ n ∂U.spectralMeasure f := by
  rw [← toContinuousLinearMap_pow, coe_toContinuousLinearMap, integral_pow_spectralMeasure]

/-- **Atoms of the spectral measure.** On a complex Hilbert space, the mass of the spectral measure
of `f` at a point `a` of the circle is the squared norm of the orthogonal projection of `f` onto the
eigenspace of `U` for `a`. -/
theorem norm_starProjection_eigenspace_sq_eq_measureReal_spectralMeasure_singleton
    [CompleteSpace H] (a : Circle) :
    ‖(eigenspace U.toLinearMap a).starProjection f‖ ^ 2 = (U.spectralMeasure f).real {a} :=
  U.toContinuousLinearMap.norm_starProjection_eigenspace_sq_eq_measureReal_singleton
    U.norm_toContinuousLinearMap_le (U.inner_toContinuousLinearMap_pow_apply_eq_integral f) a

/-- On a complex Hilbert space, the spectral measure of `f` has no atom at a point `a` of the
circle if and only if `f` is orthogonal to the eigenspace of `U` for `a`. -/
theorem spectralMeasure_singleton_eq_zero_iff [CompleteSpace H] (a : Circle) :
    U.spectralMeasure f {a} = 0 ↔ f ∈ (eigenspace U.toLinearMap a)ᗮ :=
  U.toContinuousLinearMap.measure_singleton_eq_zero_iff_mem_orthogonal_eigenspace
    U.norm_toContinuousLinearMap_le (U.inner_toContinuousLinearMap_pow_apply_eq_integral f) a

end LinearIsometry
