/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion
public import TauCeti.MeasureTheory.Group.Circle
-- Proof-only: differentiability of polynomials, the mean value property, the values of polynomials
-- on the circle, the zeros of the orthogonal polynomials, and the determination and convergence of
-- measures on the circle by their moments.
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.MeanValue
import TauCeti.Analysis.Bochner.Herglotz
import TauCeti.Analysis.Complex.Polynomial.Circle
import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Uniqueness
import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Zeros

/-!
# Bernstein-Szegő measures on the unit circle

Let `m` be normalized arc length on the unit circle. A Bernstein-Szegő measure is a measure
`c |P|⁻² dm` with `c > 0` and a polynomial `P` whose zeros all lie in the open unit disc. Its
orthogonal polynomials are explicit: if `P` is monic of degree `n`, then `Φₙ₊ₖ = zᵏ P` for all `k`,
so the Verblunsky coefficients vanish from the index `n` on.

This follows from one integral. Write `q* = reversedPoly n q`. On the circle `conj q = z⁻ⁿ q*`, so
for `q` of degree at most `n = deg P`
`∫ conj q P c |P|⁻² dm = c ∫ q* / P* dm = c q*(0) / P*(0)`,
by the mean value property: `P*` has no zero in the closed disc. For monic `P` the value is
`c conj qₙ`, with `qₙ` the coefficient of `zⁿ` in `q`.

For a nontrivial finite measure `μ` with monic orthogonal polynomials `Φₙ` the zeros of `Φₙ` lie in
the open disc, and the `n`-th Bernstein-Szegő approximation of `μ` is `‖Φₙ‖² |Φₙ|⁻² dm`. The formula
above shows that `⟨q, Φₙ⟩` is the same for the approximation and for `μ` if `deg q ≤ n`. These
inner products determine the moments of order `|k| ≤ n`, by
`TauCeti.circleMoment_eq_of_forall_polyInner_eq`, so the two measures have the same moments of
these orders. Hence the Verblunsky coefficients of the approximation are
`α₀, ..., αₙ₋₁, 0, 0, ...`, and the approximations converge weakly to `μ`.

## Main definitions

* `TauCeti.bernsteinSzegoMeasure c P`: the measure `c |P|⁻² dm`.
* `TauCeti.bernsteinSzego μ n`: the Bernstein-Szegő approximation `‖Φₙ‖² |Φₙ|⁻² dm` of `μ`.

## Main statements

* `TauCeti.polyInner_bernsteinSzegoMeasure`: `⟨q, P⟩ = c conj (qₙ / Pₙ)` in `L²(c |P|⁻² dm)` for
  `c ≥ 0`, `P` of degree `n` with all zeros in the open disc and `q` of degree at most `n`.
* `TauCeti.monicOP_bernsteinSzegoMeasure`: if moreover `c > 0` and `P` is monic, then `zᵏ P` is the
  monic orthogonal polynomial of degree `n + k`.
* `TauCeti.verblunsky_bernsteinSzegoMeasure_eq_zero` and
  `TauCeti.verblunskyProd_bernsteinSzegoMeasure`: for such `P` and every `c` the Verblunsky
  coefficients vanish from the index `n` on, and `c = ∏_{j<n} (1 - |αⱼ|²)` if `c |P|⁻² dm` is a
  probability measure.
* `TauCeti.circleMoment_bernsteinSzego`: for a nontrivial measure `μ`, `bernsteinSzego μ n`
  has the moments of `μ` of order `|k| ≤ n`.
* `TauCeti.verblunsky_bernsteinSzego`: for such `μ` its Verblunsky coefficients are
  `α₀, ..., αₙ₋₁, 0, 0, ...`.
* `TauCeti.tendsto_bernsteinSzego` and `TauCeti.tendsto_integral_bernsteinSzego`: for a
  nontrivial finite measure `μ`, `bernsteinSzego μ n` converges weakly to `μ`.
* `MeasureTheory.Measure.circleMoment_normalizedCircleArcLength`: the moments of normalized arc
  length.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), Proposition 4.2 and Theorem 4.3
  in §4 of the preprint arXiv:math/0502485v1.
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; Theorem 9.2.2, p. 203.
* S. Khrushchev, *Orthogonal Polynomials and Continued Fractions: From Euler's Point of View*,
  Encyclopedia of Mathematics and its Applications 122, Cambridge University Press, 2008,
  Lemma 8.35 and Corollaries 8.36 and 8.37, pp. 344-345.
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate Metric Filter Real
open scoped Topology

namespace TauCeti

/-- The Bernstein-Szegő measure `c |P(z)|⁻² dm(z)` of a polynomial `P`, where `m` is normalized arc
length on the unit circle. For `c ≤ 0` it is `0`. -/
def bernsteinSzegoMeasure (c : ℝ) (P : ℂ[X]) : Measure Circle :=
  circleDensityMeasure fun z ↦ c / ‖P.eval z‖ ^ 2

/-- The Bernstein-Szegő approximation `‖Φₙ‖² |Φₙ(z)|⁻² dm(z)` of a measure `μ` on the unit circle,
where `Φₙ = monicOP μ n`, the norm is that of `L²(μ)` and `m` is normalized arc length. For a
measure `μ` of infinite mass it is `0`, since then `polyInner μ Φₙ Φₙ = 0`. -/
def bernsteinSzego (μ : Measure Circle) (n : ℕ) : Measure Circle :=
  bernsteinSzegoMeasure (polyInner μ (monicOP μ n) (monicOP μ n)).re (monicOP μ n)

variable {μ : Measure Circle} {c : ℝ} {P : ℂ[X]} {n : ℕ}

/-! ## The measures `c |P|⁻² dm` -/

section BernsteinSzegoMeasure

theorem bernsteinSzegoMeasure_def (c : ℝ) (P : ℂ[X]) :
    bernsteinSzegoMeasure c P = circleDensityMeasure fun z ↦ c / ‖P.eval z‖ ^ 2 := (rfl)

/-- The Bernstein-Szegő measure `c |P|⁻² dm` has the density `c |P|⁻²` with respect to normalized
arc length `m`, truncated to `0` if `c < 0`. -/
theorem bernsteinSzegoMeasure_eq_withDensity (c : ℝ) (P : ℂ[X]) :
    bernsteinSzegoMeasure c P = normalizedCircleArcLength.withDensity fun z ↦
      ENNReal.ofReal (c / ‖P.eval (z : ℂ)‖ ^ 2) :=
  (bernsteinSzegoMeasure_def c P).trans
    (circleDensityMeasure_eq_withDensity (φ := fun z ↦ c / ‖P.eval z‖ ^ 2) (by fun_prop))

/-- The Bernstein-Szegő measure of the constant `1` is normalized arc length. -/
@[simp]
theorem bernsteinSzegoMeasure_one_one : bernsteinSzegoMeasure 1 1 = normalizedCircleArcLength := by
  simp [bernsteinSzegoMeasure_eq_withDensity]

/-- A factor `zᵏ` of `P` does not change `c |P|⁻² dm`. -/
@[simp]
theorem bernsteinSzegoMeasure_X_pow_mul (c : ℝ) (k : ℕ) (P : ℂ[X]) :
    bernsteinSzegoMeasure c (X ^ k * P) = bernsteinSzegoMeasure c P := by
  simp [bernsteinSzegoMeasure_eq_withDensity]

/-- Multiplying `c` by `a ≥ 0` multiplies `c |P|⁻² dm` by `a`. -/
theorem bernsteinSzegoMeasure_mul {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (P : ℂ[X]) :
    bernsteinSzegoMeasure (a * c) P = ENNReal.ofReal a • bernsteinSzegoMeasure c P := by
  simp only [bernsteinSzegoMeasure_eq_withDensity, mul_div_assoc, ENNReal.ofReal_mul ha,
    ← smul_eq_mul (a := ENNReal.ofReal a)]
  exact withDensity_smul' _ _ ENNReal.ofReal_ne_top

/-- For `c ≤ 0` the measure `c |P|⁻² dm` is `0`, since negative densities are truncated. -/
theorem bernsteinSzegoMeasure_of_nonpos (hc : c ≤ 0) (P : ℂ[X]) :
    bernsteinSzegoMeasure c P = 0 := by
  have h (z : Circle) : ENNReal.ofReal (c / ‖P.eval (z : ℂ)‖ ^ 2) = 0 :=
    ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc (by positivity))
  simp [bernsteinSzegoMeasure_eq_withDensity, h]

/-- The measure `c |P|⁻² dm` assigns zero mass to every singleton, including the zeros of `P`. -/
instance nullSingletonClass_bernsteinSzegoMeasure (c : ℝ) (P : ℂ[X]) :
    NullSingletonClass (bernsteinSzegoMeasure c P) := by
  rw [bernsteinSzegoMeasure_def]
  infer_instance

/-- If `P` has no zero on the unit circle, then `c |P|⁻² dm` is finite. -/
theorem isFiniteMeasure_bernsteinSzegoMeasure (c : ℝ) (hP : ∀ z, P.IsRoot z → ‖z‖ ≠ 1) :
    IsFiniteMeasure (bernsteinSzegoMeasure c P) := by
  rw [bernsteinSzegoMeasure_def]
  refine isFiniteMeasure_circleDensityMeasure (ContinuousOn.circleIntegrable zero_le_one ?_)
  refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
  exact pow_ne_zero _ (norm_ne_zero_iff.2 fun h ↦ hP z (IsRoot.def.2 h) (by simpa using hz))

/-- **The inner products with `P` in `L²(c |P|⁻² dm)`.** If `c ≥ 0`, all zeros of `P` lie in the
open unit disc and `q` has degree at most `n = deg P`, then `⟨q, P⟩ = c conj (qₙ / Pₙ)`, where `qₙ`
and `Pₙ` are the coefficients of `zⁿ`. In particular `P` is orthogonal to the polynomials of lower
degree. -/
theorem polyInner_bernsteinSzegoMeasure (hc : 0 ≤ c) (hP : ∀ z, P.IsRoot z → ‖z‖ < 1) {q : ℂ[X]}
    (hq : q.natDegree ≤ P.natDegree) :
    polyInner (bernsteinSzegoMeasure c P) q P =
      c * conj (q.coeff P.natDegree / P.leadingCoeff) := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, (reversedPoly P.natDegree P).eval z ≠ 0 := fun z hz ↦
    eval_reversedPoly_natDegree_ne_zero hP (by simpa using hz)
  -- On the circle the integrand is `c q* / P*`, which is holomorphic on the closed disc.
  let F : ℂ → ℂ := fun z ↦
    c * ((reversedPoly P.natDegree q).eval z / (reversedPoly P.natDegree P).eval z)
  have hF : DiffContOnCl ℂ F (ball 0 |1|) := by
    rw [abs_one]
    refine DifferentiableOn.diffContOnCl_ball (U := closedBall 0 1) ?_ subset_rfl
    exact (DifferentiableOn.div (by fun_prop) (by fun_prop) hne).const_mul _
  have hmeas : Measurable fun z : ℂ ↦ c / ‖P.eval z‖ ^ 2 := by fun_prop
  rw [polyInner_def, bernsteinSzegoMeasure_def, integral_circleDensityMeasure
    (hmeas.comp (continuous_circleMap 0 1).measurable).aestronglyMeasurable
    (fun _ _ ↦ by positivity) fun z ↦ conj (q.eval z) * P.eval z,
    circleAverage_congr_sphere (f₂ := F), hF.circleAverage]
  · simp [F, ← coeff_zero_eq_eval_zero]
  · intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    obtain ⟨z, rfl⟩ : ∃ w : Circle, (w : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, rfl⟩
    have hPz : P.eval (z : ℂ) ≠ 0 := fun h ↦ (hP z (IsRoot.def.2 h)).ne hz1
    have hz0 := Circle.coe_ne_zero z
    have hPz' := (_root_.map_ne_zero (starRingEnd ℂ)).2 hPz
    simp only [F, eval_reversedPoly hq, eval_reversedPoly le_rfl, Complex.real_smul]
    push_cast
    rw [← Complex.mul_conj']
    field_simp

/-- For `c ≥ 0` and `P ≠ 0`, the squared norm of `P` in `L²(c |P|⁻² dm)` is `c`. The zeros of `P`
may lie anywhere: those on the circle form a set of measure zero. -/
theorem polyInner_bernsteinSzegoMeasure_self (hc : 0 ≤ c) (hP : P ≠ 0) :
    polyInner (bernsteinSzegoMeasure c P) P P = c := by
  have hfin : Set.Finite {z : Circle | P.eval (z : ℂ) = 0} :=
    (finite_setOfPred_isRoot hP).preimage Circle.coe_injective.injOn
  have hne : ∀ᵐ z : Circle ∂normalizedCircleArcLength, P.eval (z : ℂ) ≠ 0 := by
    simpa [ae_iff] using hfin.measure_zero normalizedCircleArcLength
  rw [polyInner_self_eq_integral_norm_sq, bernsteinSzegoMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
    integral_congr_ae (g := fun _ ↦ c)]
  · simp
  · filter_upwards [hne] with z hz
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp

/-- If `c > 0` and `P ≠ 0`, then `c |P|⁻² dm` is not the zero measure: its density is positive
outside the finitely many zeros of `P`. -/
theorem bernsteinSzegoMeasure_ne_zero (hc : 0 < c) (hP : P ≠ 0) :
    bernsteinSzegoMeasure c P ≠ 0 := by
  intro h
  -- In the zero measure the squared norm of `P` is `0`, not `c`.
  have hself := polyInner_bernsteinSzegoMeasure_self hc.le hP
  rw [h, polyInner_def, integral_zero_measure] at hself
  exact hc.ne (Complex.ofReal_eq_zero.1 hself.symm).symm

/-- If `c > 0` and `P ≠ 0`, then `c |P|⁻² dm` is nontrivial: it is nonzero and vanishes on
singletons. -/
theorem isNontrivial_bernsteinSzegoMeasure (hc : 0 < c) (hP : P ≠ 0) :
    IsNontrivial (bernsteinSzegoMeasure c P) :=
  have : NeZero (bernsteinSzegoMeasure c P) := ⟨bernsteinSzegoMeasure_ne_zero hc hP⟩
  .of_nullSingletonClass

/-- **The orthogonal polynomials of a Bernstein-Szegő measure.** Let `c > 0` and let `P` be a monic
polynomial of degree `n` with all zeros in the open unit disc. Then the monic orthogonal polynomial
of degree `n + k` of `c |P|⁻² dm` is `zᵏ P`. -/
theorem monicOP_bernsteinSzegoMeasure (hc : 0 < c) (hPm : P.Monic)
    (hP : ∀ z, P.IsRoot z → ‖z‖ < 1) (k : ℕ) :
    monicOP (bernsteinSzegoMeasure c P) (P.natDegree + k) = X ^ k * P := by
  have := isFiniteMeasure_bernsteinSzegoMeasure c fun z hz ↦ (hP z hz).ne
  have hdeg : (X ^ k * P).natDegree = P.natDegree + k := natDegree_X_pow_mul k hPm.ne_zero
  have hP' : ∀ z, (X ^ k * P).IsRoot z → ‖z‖ < 1 := fun z hz ↦ by
    rcases root_mul.1 hz with h | h
    · rw [IsRoot.def, eval_pow, eval_X] at h
      simp [eq_zero_of_pow_eq_zero h]
    · exact hP z h
  refine monicOP_eq_of_forall_polyInner_X_pow_eq_zero
    (fun _ _ ↦ (isNontrivial_bernsteinSzegoMeasure hc hPm.ne_zero).polyInner_self_eq_zero_iff.1)
    ((monic_X_pow k).mul hPm) hdeg fun j hj ↦ ?_
  rw [← bernsteinSzegoMeasure_X_pow_mul c k, polyInner_bernsteinSzegoMeasure hc.le hP'
    (by simpa [hdeg] using hj.le), hdeg]
  simp [coeff_X_pow, hj.ne']

/-- The Verblunsky coefficients of `c |P|⁻² dm` vanish from the index `n = deg P` on, for a monic
polynomial `P` with all zeros in the open unit disc. For `c ≤ 0` the measure is `0`, and all its
Verblunsky coefficients vanish. -/
theorem verblunsky_bernsteinSzegoMeasure_eq_zero (c : ℝ) (hPm : P.Monic)
    (hP : ∀ z, P.IsRoot z → ‖z‖ < 1) {j : ℕ} (hj : P.natDegree ≤ j) :
    verblunsky (bernsteinSzegoMeasure c P) j = 0 := by
  rcases le_or_gt c 0 with hc | hc
  · rw [bernsteinSzegoMeasure_of_nonpos hc, verblunsky_def,
      monicOP_eq_X_pow_of_measureReal_univ_eq_zero (by simp)]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [verblunsky_def, add_assoc, monicOP_bernsteinSzegoMeasure hc hPm hP]
  simp [coeff_zero_eq_eval_zero]

/-- For `c ≥ 0` and a monic polynomial `P` of degree `n` with all zeros in the open unit disc, `c`
is the product of the total mass of `c |P|⁻² dm` and `∏_{j<n} (1 - |αⱼ|²)`. -/
theorem measureReal_univ_mul_verblunskyProd_bernsteinSzegoMeasure (hc : 0 ≤ c) (hPm : P.Monic)
    (hP : ∀ z, P.IsRoot z → ‖z‖ < 1) :
    (bernsteinSzegoMeasure c P).real Set.univ *
      verblunskyProd (bernsteinSzegoMeasure c P) P.natDegree = c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [bernsteinSzegoMeasure_of_nonpos le_rfl]
  have h := polyInner_monicOP_self (isNontrivial_bernsteinSzegoMeasure hc hPm.ne_zero) P.natDegree
  have hΦ := monicOP_bernsteinSzegoMeasure hc hPm hP 0
  rw [add_zero, pow_zero, one_mul] at hΦ
  rw [hΦ, polyInner_bernsteinSzegoMeasure_self hc.le hPm.ne_zero] at h
  exact_mod_cast h.symm

/-- If `c |P|⁻² dm` is a probability measure, for a monic polynomial `P` of degree `n` with all
zeros in the open unit disc, then `c = ∏_{j<n} (1 - |αⱼ|²)` for its Verblunsky coefficients. -/
theorem verblunskyProd_bernsteinSzegoMeasure [IsProbabilityMeasure (bernsteinSzegoMeasure c P)]
    (hPm : P.Monic) (hP : ∀ z, P.IsRoot z → ‖z‖ < 1) :
    verblunskyProd (bernsteinSzegoMeasure c P) P.natDegree = c := by
  have hc : 0 ≤ c := by
    by_contra! hc
    exact IsProbabilityMeasure.ne_zero _ (bernsteinSzegoMeasure_of_nonpos hc.le P)
  simpa using measureReal_univ_mul_verblunskyProd_bernsteinSzegoMeasure hc hPm hP

/-- For a polynomial `P` with no zero on the unit circle there is `c > 0` such that `c |P|⁻² dm` is
a probability measure. -/
theorem exists_isProbabilityMeasure_bernsteinSzegoMeasure (hP : ∀ z, P.IsRoot z → ‖z‖ ≠ 1) :
    ∃ c > 0, IsProbabilityMeasure (bernsteinSzegoMeasure c P) := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simpa using hP 1 (by simp)
  have := isFiniteMeasure_bernsteinSzegoMeasure 1 hP
  have hne := bernsteinSzegoMeasure_ne_zero one_pos hP0
  have hpos : 0 < (bernsteinSzegoMeasure 1 P).real Set.univ :=
    ENNReal.toReal_pos (by simpa using hne) (measure_ne_top _ _)
  refine ⟨((bernsteinSzegoMeasure 1 P).real Set.univ)⁻¹, inv_pos.2 hpos, ⟨?_⟩⟩
  rw [← mul_one (_)⁻¹, bernsteinSzegoMeasure_mul (by positivity), smul_apply, smul_eq_mul,
    ENNReal.ofReal_inv_of_pos hpos, ofReal_measureReal,
    ENNReal.inv_mul_cancel (by simpa using hne) (measure_ne_top _ _)]

end BernsteinSzegoMeasure

/-! ## The Bernstein-Szegő approximations of a measure -/

section BernsteinSzego

theorem bernsteinSzego_def (μ : Measure Circle) (n : ℕ) :
    bernsteinSzego μ n =
      bernsteinSzegoMeasure (polyInner μ (monicOP μ n) (monicOP μ n)).re (monicOP μ n) := (rfl)

/-- For a measure `μ` of infinite mass the Bernstein-Szegő approximations are `0`, since then
`polyInner μ Φₙ Φₙ = 0`. -/
theorem bernsteinSzego_eq_zero_of_not_isFiniteMeasure (h : ¬IsFiniteMeasure μ) (n : ℕ) :
    bernsteinSzego μ n = 0 := by
  rw [bernsteinSzego_def, monicOP_eq_X_pow_of_not_isFiniteMeasure h,
    polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure h, Complex.zero_re,
    bernsteinSzegoMeasure_of_nonpos le_rfl]

/-- For a nontrivial measure `μ`, the Bernstein-Szegő approximation has the density
`M ∏_{j<n} (1 - |αⱼ|²) |Φₙ|⁻²` with respect to normalized arc length, where `M` is the total mass of
`μ` as a real number (`0` if the mass is infinite). For a probability measure `M = 1`. -/
theorem bernsteinSzego_eq_withDensity (hμ : IsNontrivial μ) (n : ℕ) :
    bernsteinSzego μ n = normalizedCircleArcLength.withDensity fun z ↦ ENNReal.ofReal
      (μ.real Set.univ * verblunskyProd μ n / ‖(monicOP μ n).eval (z : ℂ)‖ ^ 2) := by
  rw [bernsteinSzego_def, bernsteinSzegoMeasure_eq_withDensity, polyInner_monicOP_self hμ,
    Complex.ofReal_re]

/-- The Bernstein-Szegő approximations of a nontrivial measure are finite measures. -/
theorem isFiniteMeasure_bernsteinSzego (hμ : IsNontrivial μ) (n : ℕ) :
    IsFiniteMeasure (bernsteinSzego μ n) := by
  rw [bernsteinSzego_def]
  exact isFiniteMeasure_bernsteinSzegoMeasure _ fun _ hz ↦
    (μ.norm_lt_one_of_isRoot_monicOP hμ hz).ne

/-- **The moments of the Bernstein-Szegő approximation.** For a nontrivial measure `μ`, the
moments of order `|k| ≤ n` of `bernsteinSzego μ n` are those of `μ`. For a measure `μ` of infinite
mass they are all `0`. -/
theorem circleMoment_bernsteinSzego (hμ : IsNontrivial μ) {k : ℤ} (hk : |k| ≤ n) :
    (bernsteinSzego μ n).circleMoment k = μ.circleMoment k := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · rw [bernsteinSzego_eq_zero_of_not_isFiniteMeasure hfin,
      Measure.circleMoment_eq_zero_of_not_isFiniteMeasure hfin,
      Measure.circleMoment_eq_zero_of_measureReal_univ_eq_zero (by simp)]
  have := isFiniteMeasure_bernsteinSzego hμ n
  refine circleMoment_eq_of_forall_polyInner_eq (P := monicOP μ n)
    (isCoprime_reversedPoly_natDegree fun _ ↦ μ.norm_lt_one_of_isRoot_monicOP hμ)
    (fun q hq ↦ ?_) (by rwa [natDegree_monicOP])
  rw [bernsteinSzego_def, polyInner_bernsteinSzegoMeasure (polyInner_self_nonneg μ _)
    (fun _ ↦ μ.norm_lt_one_of_isRoot_monicOP hμ) hq, (monicOP_monic μ n).leadingCoeff, div_one,
    natDegree_monicOP, polyInner_monicOP_of_natDegree_le (hq.trans_eq (natDegree_monicOP μ n)),
    mul_comm, polyInner_self_eq_integral_norm_sq, Complex.ofReal_re]

/-- For a nontrivial measure `μ`, the monic orthogonal polynomials of `bernsteinSzego μ n` up to the
degree `n` are those of `μ`. -/
theorem monicOP_bernsteinSzego_of_le (hμ : IsNontrivial μ) {k : ℕ} (hk : k ≤ n) :
    monicOP (bernsteinSzego μ n) k = monicOP μ k :=
  monicOP_eq_of_circleMoment_eq fun j hj ↦
    circleMoment_bernsteinSzego hμ (by simpa using hj.trans hk)

/-- For a nontrivial measure `μ`, the monic orthogonal polynomials of `bernsteinSzego μ n` from the
degree `n` on are `Φₙ, z Φₙ, z² Φₙ, ...` with `Φₙ = monicOP μ n`. -/
theorem monicOP_bernsteinSzego_add (hμ : IsNontrivial μ) (n k : ℕ) :
    monicOP (bernsteinSzego μ n) (n + k) = X ^ k * monicOP μ n := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · rw [bernsteinSzego_eq_zero_of_not_isFiniteMeasure hfin,
      monicOP_eq_X_pow_of_not_isFiniteMeasure hfin,
      monicOP_eq_X_pow_of_measureReal_univ_eq_zero (by simp), add_comm, pow_add]
  have h := monicOP_bernsteinSzegoMeasure
    (hμ.re_polyInner_self_pos (monicOP_monic μ n).ne_zero) (monicOP_monic μ n)
    (fun _ ↦ μ.norm_lt_one_of_isRoot_monicOP hμ) k
  rwa [natDegree_monicOP, ← bernsteinSzego_def] at h

/-- **The Verblunsky coefficients of the Bernstein-Szegő approximation.** For a nontrivial
measure `μ` with Verblunsky coefficients `αⱼ`, those of `bernsteinSzego μ n` are
`α₀, ..., αₙ₋₁, 0, 0, ...`. -/
theorem verblunsky_bernsteinSzego (hμ : IsNontrivial μ) (n j : ℕ) :
    verblunsky (bernsteinSzego μ n) j = if j < n then verblunsky μ j else 0 := by
  split_ifs with hj
  · rw [verblunsky_def, verblunsky_def, monicOP_bernsteinSzego_of_le hμ hj]
  · rw [bernsteinSzego_def]
    exact verblunsky_bernsteinSzegoMeasure_eq_zero _ (monicOP_monic μ n)
      (fun _ ↦ μ.norm_lt_one_of_isRoot_monicOP hμ) (by simpa using hj)

variable [IsFiniteMeasure μ]

/-- The Bernstein-Szegő approximations of a nontrivial finite measure are nontrivial. -/
theorem isNontrivial_bernsteinSzego (hμ : IsNontrivial μ) (n : ℕ) :
    IsNontrivial (bernsteinSzego μ n) := by
  rw [bernsteinSzego_def]
  exact isNontrivial_bernsteinSzegoMeasure (hμ.re_polyInner_self_pos (monicOP_monic μ n).ne_zero)
    (monicOP_monic μ n).ne_zero

/-- The Bernstein-Szegő approximations of a nontrivial finite measure `μ` have the total mass of
`μ`. -/
@[simp]
theorem bernsteinSzego_univ (hμ : IsNontrivial μ) (n : ℕ) :
    bernsteinSzego μ n Set.univ = μ Set.univ := by
  have := isFiniteMeasure_bernsteinSzego hμ n
  have h := circleMoment_bernsteinSzego (n := n) hμ (k := 0) (by simp)
  simp only [Measure.circleMoment_zero, Complex.ofReal_inj] at h
  exact (measureReal_eq_measureReal_iff).1 h

omit [IsFiniteMeasure μ] in
/-- The Bernstein-Szegő approximations of a nontrivial probability measure are probability
measures. -/
theorem isProbabilityMeasure_bernsteinSzego [IsProbabilityMeasure μ] (hμ : IsNontrivial μ)
    (n : ℕ) : IsProbabilityMeasure (bernsteinSzego μ n) :=
  ⟨by rw [bernsteinSzego_univ hμ, measure_univ]⟩

/-- **Weak convergence of the Bernstein-Szegő approximations.** For a nontrivial finite measure `μ`
on the unit circle, `bernsteinSzego μ n` converges weakly to `μ`. -/
theorem tendsto_bernsteinSzego (hμ : IsNontrivial μ) :
    Tendsto (β := FiniteMeasure Circle)
      (fun n ↦ ⟨bernsteinSzego μ n, isFiniteMeasure_bernsteinSzego hμ n⟩) atTop (𝓝 ⟨μ, ‹_›⟩) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_circle_pow_tendsto.2 fun k ↦ ?_
  -- The moment of order `k` is that of `μ` from the index `k` on.
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun n hn ↦ ?_)
  simpa [Measure.circleMoment_def] using
    (circleMoment_bernsteinSzego (n := n) hμ (k := k) (by simpa using hn)).symm

/-- For a nontrivial finite measure `μ` on the unit circle, the integrals of every continuous
function with values in a real normed space against `bernsteinSzego μ n` converge to its integral
against `μ`. -/
theorem tendsto_integral_bernsteinSzego {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : IsNontrivial μ) (g : C(Circle, E)) :
    Tendsto (fun n ↦ ∫ z, g z ∂bernsteinSzego μ n) atTop (𝓝 (∫ z, g z ∂μ)) := by
  simpa only [FiniteMeasure.toMeasure_mk] using
    FiniteMeasure.tendsto_integral_of_compactSpace g (tendsto_bernsteinSzego hμ)

end BernsteinSzego

/-! ## Normalized arc length -/

/-- The moments of normalized arc length are `1` in order `0` and `0` in every other order. -/
@[simp]
theorem _root_.MeasureTheory.Measure.circleMoment_normalizedCircleArcLength (k : ℤ) :
    normalizedCircleArcLength.circleMoment k = if k = 0 then 1 else 0 := by
  have h := integral_circleDensityMeasure (φ := 1) aestronglyMeasurable_const
    (fun _ _ ↦ zero_le_one) fun z : ℂ ↦ z ^ k
  have h' := circleAverage_sub_zpow (c := 0) (R := 1) k
  simp only [sub_zero] at h'
  simpa [Measure.circleMoment_def, circleDensityMeasure_one, h'] using h

/-- The monic orthogonal polynomials of normalized arc length are the monomials. -/
@[simp]
theorem monicOP_normalizedCircleArcLength (n : ℕ) :
    monicOP normalizedCircleArcLength n = X ^ n := by
  simpa using monicOP_bernsteinSzegoMeasure one_pos monic_one (by simp) n

/-- Normalized arc length is its own Bernstein-Szegő approximation, for every `n`. -/
@[simp]
theorem bernsteinSzego_normalizedCircleArcLength (n : ℕ) :
    bernsteinSzego normalizedCircleArcLength n = normalizedCircleArcLength := by
  have h := bernsteinSzegoMeasure_X_pow_mul 1 n 1
  rw [mul_one, bernsteinSzegoMeasure_one_one] at h
  rw [bernsteinSzego_def, monicOP_normalizedCircleArcLength, polyInner_X_pow_X_pow]
  simpa using h

end TauCeti
