/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Algebra.Polynomial.Eval.Degree
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Moments.ComplexMGF
import TauCeti.Probability.Moments.Determinacy

/-!
# Cramér's decomposition theorem

If `X` and `Y` are independent real random variables, then `X + Y` is normal if and only if `X`
and `Y` are both normal (`ProbabilityTheory.IndepFun.hasGaussianLaw_add_iff`). There is no moment
or nondegeneracy assumption, and a point mass counts as normal, as in Mathlib. The backward
direction is Mathlib's `ProbabilityTheory.iIndepFun.hasGaussianLaw_add`; this file proves the
forward one (H. Cramér, 1936). Theorems characterizing the normal law by independence properties,
such as Pólya's theorem and the Darmois–Skitovich theorem, reduce to it.

Two statements about a single real random variable `X` used along the way are of independent use;
the second also identifies the law in Marcinkiewicz's theorem on characteristic functions of the
form `exp ∘ Q` (`TauCeti.eq_gaussianReal_of_charFun_eventuallyEq_cexp_eval`):

* `TauCeti.exists_complexMGF_eq_cexp_eval_of_integrable_exp_mul_sq` (in
  `TauCeti.Probability.Moments.ComplexMGF`): if `exp (a X²)` is integrable for some `a > 0` and
  the complex moment-generating function of `X` has no zeros, then it is `exp ∘ p` for a complex
  polynomial `p` of degree at most two.
* `TauCeti.hasLaw_gaussianReal_of_complexMGF_eq_cexp_eval`: under a probability measure `P`, if the
  complex moment-generating function of `X` is `exp ∘ p` on `ℂ` for a complex polynomial `p`, then
  `X` is normal, with mean and variance read off from the coefficients of `p`.

## Main results

* `ProbabilityTheory.IndepFun.hasGaussianLaw_left_of_hasGaussianLaw_add` and
  `ProbabilityTheory.IndepFun.hasGaussianLaw_right_of_hasGaussianLaw_add`: an independent
  summand of a normal random variable is normal.
* `ProbabilityTheory.IndepFun.hasGaussianLaw_add_iff`: **Cramér's decomposition theorem**.
* `ProbabilityTheory.iIndepFun.hasGaussianLaw_finsetSum_iff`: the same for finite sums.

## Implementation notes

Let `X + Y` be normal. By Fernique's theorem `exp (b (X + Y)²)` is integrable for some `b > 0`,
so `exp (b X² / 2)` is integrable by independence
(`ProbabilityTheory.IndepFun.integrable_exp_mul_sq_left_of_add`), and all exponential moments of
`X` are finite. The complex moment-generating functions multiply
(`ProbabilityTheory.IndepFun.complexMGF_add`), and that of `X + Y` is an exponential, so
`complexMGF X P` is entire without zeros. Since `‖complexMGF X P z‖ ≤ mgf X P (Re z)` grows at
most like `exp (C ‖z‖²)`, it has order at most two, so by the classification of zero-free entire
functions of finite order (`TauCeti.OrderLE.exists_eq_cexp_polynomial_eval_of_forall_ne_zero`) it
is `exp ∘ g` for a polynomial `g` of degree at most two. On the real line
`mgf X P x = exp (Re g(x))`, the values at `± i` force the coefficient of `x²` to be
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

/-- **A complex moment-generating function that is the exponential of a polynomial is Gaussian.**
If `P` is a probability measure and `complexMGF X P = exp ∘ p` on all of `ℂ` for a complex
polynomial `p`, then `X` is normal with mean `Re p₁` and variance `2 Re p₂`, where `pₖ` is the
coefficient of `p` of degree `k`. -/
theorem hasLaw_gaussianReal_of_complexMGF_eq_cexp_eval [IsProbabilityMeasure P]
    {p : Polynomial ℂ} (h : ∀ z, complexMGF X P z = cexp (p.eval z)) :
    HasLaw X (gaussianReal (p.coeff 1).re (2 * (p.coeff 2).re).toNNReal) P := by
  have hp := natDegree_le_two_of_complexMGF_eq_cexp_eval h
  have hX : AEMeasurable X P :=
    aemeasurable_of_complexMGF_ne_zero (z := 1) one_ne_zero (h 1 ▸ exp_ne_zero _)
  set b := (p.coeff 1).re
  set c := (p.coeff 2).re
  -- On the real line, `mgf X P x = ‖exp (p x)‖ = exp (Re p(x))`.
  have hmgf (x : ℝ) : mgf X P x = Real.exp ((p.coeff 0).re + b * x + c * x ^ 2) := by
    have hx := congrArg norm (h x)
    rw [complexMGF_ofReal, norm_real, Real.norm_of_nonneg mgf_nonneg, norm_exp,
      Polynomial.eval_eq_of_natDegree_le_two hp] at hx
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
    rw [norm_exp, Real.exp_le_one_iff, Polynomial.eval_eq_of_natDegree_le_two hp] at h₁ h₂
    simp only [add_re, mul_re, I_re, I_im, neg_re, neg_im, sq, mul_im] at h₁ h₂
    simp only [c]
    linarith
  -- The moment-generating function is that of `gaussianReal b (2 c)`.
  have hlaw : P.map X = gaussianReal b (2 * c).toNNReal := by
    refine (Measure.ext_of_mgf (by simp [integrableExpSet_id_gaussianReal])
      (.of_forall fun x ↦ ?_)).symm
    rw [mgf_id_map hX, hmgf, h0, mgf_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    ring_nf
  exact ⟨hX, hlaw⟩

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
  obtain ⟨p, -, hpX⟩ :=
    exists_complexMGF_eq_cexp_eval_of_integrable_exp_mul_sq (half_pos hb) hXint hne
  exact (hasLaw_gaussianReal_of_complexMGF_eq_cexp_eval hpX).hasGaussianLaw

/-- **An independent summand of a normal random variable is normal.** If `X` and `Y` are
independent, `Y` is a.e.-measurable and `X + Y` has a Gaussian law, then `Y` has a Gaussian law.
-/
theorem hasGaussianLaw_right_of_hasGaussianLaw_add (hXY : X ⟂ᵢ[P] Y) (hY : AEMeasurable Y P)
    (h : HasGaussianLaw (X + Y) P) : HasGaussianLaw Y P :=
  hXY.symm.hasGaussianLaw_left_of_hasGaussianLaw_add hY (add_comm X Y ▸ h)

/-- **Cramér's decomposition theorem.** For independent real random variables `X` and `Y`, the
sum `X + Y` has a Gaussian law if and only if both `X` and `Y` do. Point masses count as Gaussian
laws. Only `X` is assumed a.e.-measurable; `Y = (X + Y) - X` is then a.e.-measurable as soon as
`X + Y` is Gaussian. -/
theorem hasGaussianLaw_add_iff (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) :
    HasGaussianLaw (X + Y) P ↔ HasGaussianLaw X P ∧ HasGaussianLaw Y P :=
  ⟨fun h ↦ ⟨hXY.hasGaussianLaw_left_of_hasGaussianLaw_add hX h,
      hXY.hasGaussianLaw_right_of_hasGaussianLaw_add (by simpa using h.aemeasurable.sub hX) h⟩,
    fun h ↦ iIndepFun.hasGaussianLaw_add h.1 h.2 hXY⟩

end ProbabilityTheory.IndepFun

/-- **Cramér's decomposition theorem for finite sums.** A finite sum of independent
a.e.-measurable real random variables has a Gaussian law if and only if every summand does. Point
masses count as Gaussian laws. -/
theorem ProbabilityTheory.iIndepFun.hasGaussianLaw_finsetSum_iff {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : iIndepFun (s.restrict X) P) (hXm : ∀ i ∈ s, AEMeasurable (X i) P) :
    HasGaussianLaw (∑ i ∈ s, X i) P ↔ ∀ i ∈ s, HasGaussianLaw (X i) P := by
  classical
  have hsum : ∑ i, s.restrict X i = ∑ i ∈ s, X i := Finset.sum_coe_sort s X
  refine ⟨fun h i hi ↦ ?_, fun h ↦ hsum ▸ hX.hasGaussianLaw_sum fun i ↦ h i i.property⟩
  -- The `i`-th summand is independent of the sum of the others.
  have hind := (hX.indepFun_finsetSum_of_notMem₀ (fun j ↦ hXm j j.property)
    (Finset.notMem_erase ⟨i, hi⟩ Finset.univ)).symm
  refine hind.hasGaussianLaw_left_of_hasGaussianLaw_add (hXm i hi) ?_
  rwa [Finset.add_sum_erase _ _ (Finset.mem_univ _), hsum]
