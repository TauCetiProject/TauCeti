/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Moments.ComplexMGF
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Cramér's decomposition theorem

If `X` and `Y` are independent real random variables, then `X + Y` is normal if and only if `X`
and `Y` are both normal (`TauCeti.hasGaussianLaw_add_iff_of_indepFun`). There is no moment or
nondegeneracy assumption, and a point mass counts as normal, as in Mathlib. The backward direction
is Mathlib's `ProbabilityTheory.iIndepFun.hasGaussianLaw_add`; this file proves the forward one
(H. Cramér, 1936). Theorems characterizing the normal law by independence properties, such as
Pólya's theorem and the Darmois–Skitovich theorem, reduce to it.

Two statements about a single real random variable `X` along the way are of independent use, for
instance in Marcinkiewicz's theorem on characteristic functions of the form `exp ∘ Q`:

* `TauCeti.exists_complexMGF_eq_cexp_eval_of_integrable_exp_mul_sq`: if `exp (a X²)` is
  integrable for some `a > 0` and the complex moment-generating function of `X` has no zeros,
  then it is `exp ∘ p` for a complex polynomial `p` of degree at most two.
* `TauCeti.hasGaussianLaw_of_complexMGF_eq_cexp_eval`: if the complex moment-generating function
  of `X` is `exp ∘ p` on `ℂ` with `p` of degree at most two, then `X` is normal.

## Main results

* `ProbabilityTheory.IndepFun.hasGaussianLaw_left_of_hasGaussianLaw_add` and
  `ProbabilityTheory.IndepFun.hasGaussianLaw_right_of_hasGaussianLaw_add`: an independent
  summand of a normal random variable is normal.
* `TauCeti.hasGaussianLaw_add_iff_of_indepFun`: **Cramér's decomposition theorem**.

## Implementation notes

Let `X + Y` be normal. By Fernique's theorem `exp (b (X + Y)²)` is integrable for some `b > 0`,
so `exp (b X² / 2)` is integrable by independence
(`ProbabilityTheory.IndepFun.integrable_exp_mul_sq_left_of_add`), and all exponential moments of
`X` are finite. The complex moment-generating functions multiply
(`ProbabilityTheory.IndepFun.complexMGF_add`), and that of `X + Y` is an exponential, so
`complexMGF X P` is entire without zeros. It therefore has a holomorphic logarithm `g` on the
simply connected plane, and `Re g z = log ‖complexMGF X P z‖ ≤ log (mgf X P (Re z))` grows at
most like `‖z‖²`; by the Borel–Carathéodory theorem `g` is a polynomial of degree at most two. On
the real line `mgf X P x = exp (Re g(x))`, the values at `± i` force the coefficient of `x²` to be
nonnegative, and the law of `X` is identified from its moment-generating function.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995 (revised 2008), Theorem 2.5.2.
* H. Cramér, *Über eine Eigenschaft der normalen Verteilungsfunktion*, Math. Z. 41 (1936),
  405–414.
-/

public section

open Complex MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}

/-- A polynomial of degree at most two is evaluated by its first three coefficients. -/
private theorem eval_eq_of_natDegree_le_two {p : Polynomial ℂ} (hp : p.natDegree ≤ 2) (z : ℂ) :
    p.eval z = p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 := by
  rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

/-- **A complex moment-generating function that is the exponential of a quadratic polynomial is
Gaussian.** If `complexMGF X P = exp ∘ p` on all of `ℂ` for a polynomial `p` of degree at most
two, then `X` has a Gaussian law. -/
theorem hasGaussianLaw_of_complexMGF_eq_cexp_eval [IsProbabilityMeasure P] {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 2) (h : ∀ z, complexMGF X P z = cexp (p.eval z)) :
    HasGaussianLaw X P := by
  have hX : AEMeasurable X P :=
    aemeasurable_of_complexMGF_ne_zero (z := 1) one_ne_zero (h 1 ▸ exp_ne_zero _)
  set b := (p.coeff 1).re
  set c := (p.coeff 2).re
  -- On the real line, `mgf X P x = ‖exp (p x)‖ = exp (Re p(x))`.
  have hmgf (x : ℝ) : mgf X P x = Real.exp ((p.coeff 0).re + b * x + c * x ^ 2) := by
    have hx := congrArg norm (h x)
    rw [complexMGF_ofReal, norm_real, Real.norm_of_nonneg mgf_nonneg, norm_exp,
      eval_eq_of_natDegree_le_two hp] at hx
    rw [hx]
    congr 1
    simp [b, c, sq]
  have h0 : (p.coeff 0).re = 0 := by
    simpa [mgf_zero] using (hmgf 0).symm
  -- At `± i` the norm of `complexMGF X P` is at most `mgf X P 0 = 1`, which forces `c ≥ 0`.
  have hI (w : ℂ) (hw : w.re = 0) : ‖cexp (p.eval w)‖ ≤ 1 := by
    simpa [← h, hw, mgf_zero] using norm_complexMGF_le_mgf (X := X) (μ := P) (z := w)
  have hc : 0 ≤ c := by
    have h₁ := hI I (by simp)
    have h₂ := hI (-I) (by simp)
    rw [norm_exp, Real.exp_le_one_iff, eval_eq_of_natDegree_le_two hp] at h₁ h₂
    simp only [add_re, mul_re, I_re, I_im, neg_re, neg_im, sq, mul_im] at h₁ h₂
    simp only [c]
    linarith
  -- The moment-generating function is that of `gaussianReal b (2 c)`.
  have hlaw : P.map X = gaussianReal b (2 * c).toNNReal := by
    refine (Measure.ext_of_mgf (by simp [integrableExpSet_id_gaussianReal])
      (.of_forall fun x ↦ ?_)).symm
    rw [mgf_id_map hX, hmgf, h0, mgf_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    ring_nf
  exact (HasLaw.mk hX hlaw).hasGaussianLaw

/-- **An entire complex moment-generating function without zeros, under a square-exponential
moment, is the exponential of a quadratic polynomial.** If `exp (a X²)` is integrable for some
`a > 0` and `complexMGF X P` has no zeros, then `complexMGF X P = exp ∘ p` for a complex
polynomial `p` of degree at most two. -/
theorem exists_complexMGF_eq_cexp_eval_of_integrable_exp_mul_sq {a : ℝ} (ha : 0 < a)
    (hint : Integrable (fun ω ↦ Real.exp (a * X ω ^ 2)) P) (hne : ∀ z, complexMGF X P z ≠ 0) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2 ∧ ∀ z, complexMGF X P z = cexp (p.eval z) := by
  have hX : AEMeasurable X P := aemeasurable_of_complexMGF_ne_zero (z := 1) one_ne_zero (hne 1)
  -- `complexMGF X P` is entire and has no zeros, so it has an entire logarithm `g`.
  have hdiff : Differentiable ℂ (complexMGF X P) := by
    have := differentiableOn_complexMGF (X := X) (μ := P)
    rw [integrableExpSet_eq_univ_of_integrable_exp_mul_sq ha hX hint] at this
    exact differentiableOn_univ.1 (by simpa using this)
  obtain ⟨g, hg, hgeq⟩ := exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hdiff.differentiableOn
    (by simpa using hne)
  have hgz (z : ℂ) : cexp (g z) = complexMGF X P z := hgeq (Set.mem_univ z)
  -- `Re g z = log ‖complexMGF X P z‖ ≤ log K + ‖z‖² / (4 a)`, with `K = ∫ exp (a X²)`.
  set K := ∫ ω, Real.exp (a * X ω ^ 2) ∂P
  have hbound (z : ℂ) : Real.exp (g z).re ≤ Real.exp (‖z‖ ^ 2 / (4 * a)) * K := by
    rw [← norm_exp, hgz]
    refine norm_complexMGF_le_mgf.trans
      ((mgf_le_exp_mul_integral_exp_mul_sq ha hint z.re).trans ?_)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    gcongr ?_ / _
    exact sq_le_sq.2 ((abs_re_le_norm z).trans (le_abs_self _))
  have hK : 0 < K := by
    have := (Real.exp_pos _).trans_le (hbound 0)
    simpa using this
  have hre (z : ℂ) : (g z).re ≤ Real.log K + ‖z‖ ^ 2 / (4 * a) := by
    have := Real.log_le_log (Real.exp_pos _) (hbound z)
    rwa [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hK.ne', Real.log_exp, add_comm] at this
  -- By the Borel–Carathéodory theorem, `g` is a polynomial of degree at most two.
  have hfreq : ∃ᶠ R in atTop, ∀ z ∈ Metric.sphere (0 : ℂ) R,
      (g z).re ≤ (|Real.log K| + 1 / (4 * a)) * R ^ (2 : ℝ) := by
    refine ((eventually_ge_atTop 1).mono fun R hR z hz ↦ ?_).frequently
    rw [mem_sphere_zero_iff_norm] at hz
    have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
    refine (hre z).trans ?_
    rw [Real.rpow_two, hz, add_mul, one_div_mul_eq_div]
    nlinarith [le_abs_self (Real.log K), abs_nonneg (Real.log K)]
  obtain ⟨p, hp, rfl⟩ :=
    (differentiableOn_univ.1 hg).exists_eq_polynomial_eval_of_frequently_re_le_rpow hfreq
  exact ⟨p, by simpa using hp, fun z ↦ (hgz z).symm⟩

end TauCeti

namespace ProbabilityTheory.IndepFun

open TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

/-- **An independent summand of a normal random variable is normal.** If `X` and `Y` are
independent, `X` is a.e.-measurable and `X + Y` has a Gaussian law, then `X` has a Gaussian law.
-/
theorem hasGaussianLaw_left_of_hasGaussianLaw_add (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P)
    (h : HasGaussianLaw (X + Y) P) : HasGaussianLaw X P := by
  have hY : AEMeasurable Y P := by simpa using h.aemeasurable.sub hX
  have := h.isProbabilityMeasure
  have := h.isGaussian_map
  -- Fernique's theorem gives a square-exponential moment of `X + Y`, which passes to `X`.
  obtain ⟨b, hb, hbint⟩ := IsGaussian.exists_integrable_exp_sq (P.map (X + Y))
  have hS : Integrable (fun ω ↦ Real.exp (b * (X ω + Y ω) ^ 2)) P := by
    simpa [Function.comp_def] using
      (integrable_map_measure (by fun_prop) h.aemeasurable).1 hbint
  have hXint := hXY.integrable_exp_mul_sq_left_of_add hX hY hS (half_lt_self hb)
  -- `complexMGF X P` divides the complex moment-generating function of a Gaussian law, an
  -- exponential, so it has no zeros.
  have hne (z : ℂ) : complexMGF X P z ≠ 0 := fun hz ↦ by
    have := hXY.complexMGF_add hX hY z
    rw [hz, zero_mul, complexMGF_gaussianReal ⟨h.aemeasurable, h.map_eq_gaussianReal⟩] at this
    exact exp_ne_zero _ this
  obtain ⟨p, hp, hpX⟩ :=
    exists_complexMGF_eq_cexp_eval_of_integrable_exp_mul_sq (half_pos hb) hXint hne
  exact hasGaussianLaw_of_complexMGF_eq_cexp_eval hp hpX

/-- **An independent summand of a normal random variable is normal.** If `X` and `Y` are
independent, `Y` is a.e.-measurable and `X + Y` has a Gaussian law, then `Y` has a Gaussian law.
-/
theorem hasGaussianLaw_right_of_hasGaussianLaw_add (hXY : X ⟂ᵢ[P] Y) (hY : AEMeasurable Y P)
    (h : HasGaussianLaw (X + Y) P) : HasGaussianLaw Y P :=
  hXY.symm.hasGaussianLaw_left_of_hasGaussianLaw_add hY (add_comm X Y ▸ h)

end ProbabilityTheory.IndepFun

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

/-- **Cramér's decomposition theorem.** For independent real random variables `X` and `Y`, the
sum `X + Y` has a Gaussian law if and only if both `X` and `Y` do. Point masses count as Gaussian
laws. Only `X` is assumed a.e.-measurable; `Y = (X + Y) - X` is then a.e.-measurable as soon as
`X + Y` is Gaussian. -/
theorem hasGaussianLaw_add_iff_of_indepFun (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) :
    HasGaussianLaw (X + Y) P ↔ HasGaussianLaw X P ∧ HasGaussianLaw Y P :=
  ⟨fun h ↦ ⟨hXY.hasGaussianLaw_left_of_hasGaussianLaw_add hX h,
      hXY.hasGaussianLaw_right_of_hasGaussianLaw_add (by simpa using h.aemeasurable.sub hX) h⟩,
    fun h ↦ iIndepFun.hasGaussianLaw_add h.1 h.2 hXY⟩

end TauCeti
