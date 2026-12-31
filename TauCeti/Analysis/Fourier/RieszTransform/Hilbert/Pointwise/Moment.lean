/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The moment formula for the pointwise Hilbert transform

If the principal value `H f (x) = L` exists and `t ↦ tᵐ f(t)` is integrable for every `m < n`,
then the principal value of `t ↦ tⁿ f(t)` at `x` exists and

`H(tⁿ f)(x) = xⁿ L - π⁻¹ ∑_{k < n} xᵏ ∫ t^{n-1-k} f(t) dt`.

The integrability of `tⁿ f` itself is not needed. More generally, suppose that a multiplier `p`
satisfies `p(t) - p(x) = (t - x) q(t)`, as a polynomial does with a polynomial `q`, that `q f` is
integrable, and that the truncated integrals of `f` at `x` converge absolutely for all small
`ε > 0`. Then

`H(p f)(x) = p(x) L - π⁻¹ ∫ q(t) f(t) dt`.

This rests on the identity of truncations
`H^{(ε)}(p f)(x) = p(x) H^{(ε)} f (x) - π⁻¹ ∫_{|x - t| > ε} q f`, obtained from
`p(t) / (x - t) = p(x) / (x - t) - q(t)`, and on the convergence of the integrals of `q f` over the
truncation sets to `∫ q f`; the moment formula follows by induction from the case `p(t) = t`.

## Main results

* `TauCeti.integrableOn_inv_sub_smul_smul_of_sub_eq`, `TauCeti.hilbertTruncated_smul_of_sub_eq`,
  `TauCeti.HasHilbertTransformAt.smul_of_sub_eq`: the absolute convergence of the truncations, the
  truncations and the principal value of `p f`, for a multiplier `p` with
  `p(t) - p(x) = (t - x) q(t)`.
* `TauCeti.HasHilbertTransformAt.of_three_term`: the principal value of `a t f(t) - b g(t)`, the
  form of a three-term recurrence for orthogonal polynomials.
* `MeasureTheory.IntegrableOn.hilbertTruncated_id_smul`: the truncations of `t ↦ t • f t`,
  for `f` integrable on the truncation set.
* `TauCeti.HasHilbertTransformAt.pow_smul`: the moment formula for `f : ℝ → E`.
* `TauCeti.HasHilbertTransformAt.pow_mul`: the moment formula for `f : ℝ → ℂ`, with complex
  powers of `t`.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (4.111), p. 160,
  and (4.113), p. 161.
* B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Hilbert/Basic/PrincipalValue.lean` (`hilbertTruncated_smul_id`,
  `HasHilbertTransformAt.smul_id`,
  `HasHilbertTransformAt.pow_smul`), from which the proofs here are adapted.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {L : E} {x : ℝ}

/-- Away from `x`, the integrand of the truncations of `p f` is a combination of that of `f` and of
`q f`, for a multiplier `p` with `p y - p x = (y - x) q y`. -/
private theorem inv_sub_smul_smul_eq {p q : ℝ → ℝ} (hpq : ∀ y, p y - p x = (y - x) * q y) {y : ℝ}
    (hxy : x - y ≠ 0) :
    (x - y)⁻¹ • p y • f y = p x • ((x - y)⁻¹ • f y) - q y • f y := by
  have hc : (x - y)⁻¹ * p y = p x * (x - y)⁻¹ - q y := by
    field_simp
    linear_combination hpq y
  rw [smul_smul, smul_smul, hc, sub_smul]

/-- If the multiplier `p` satisfies `p y - p x = (y - x) q y` for all `y`, then the truncated
integral of `p f` at `x` converges absolutely when those of `f` and `∫_{|x - y| > ε} q f` do. -/
theorem integrableOn_inv_sub_smul_smul_of_sub_eq {p q : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hpq : ∀ y, p y - p x = (y - x) * q y)
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hq : IntegrableOn (fun y ↦ q y • f y) {y : ℝ | ε < |x - y|}) :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • p y • f y) {y : ℝ | ε < |x - y|} :=
  IntegrableOn.congr_fun ((hf.smul (p x)).sub hq)
    (fun _ hy ↦ (inv_sub_smul_smul_eq hpq (abs_pos.1 (hε.trans_lt hy))).symm)
    (measurableSet_lt measurable_const (by fun_prop))

/-- **The truncations of a multiple.** If the multiplier `p` satisfies
`p y - p x = (y - x) q y` for all `y`, then `H^{(ε)}(p f)(x) = p(x) H^{(ε)} f (x) -
π⁻¹ ∫_{|x - y| > ε} q f`, for `ε ≥ 0` and absolutely convergent integrals on the right. -/
theorem hilbertTruncated_smul_of_sub_eq {p q : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hpq : ∀ y, p y - p x = (y - x) * q y)
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hq : IntegrableOn (fun y ↦ q y • f y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated (fun y ↦ p y • f y) ε x =
      p x • hilbertTruncated f ε x - Real.pi⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, q y • f y := by
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt measurable_const (by fun_prop)
  have hpf : IntegrableOn (fun y ↦ p x • ((x - y)⁻¹ • f y)) {y : ℝ | ε < |x - y|} := hf.smul (p x)
  rw [hilbertTruncated_def, hilbertTruncated_def, setIntegral_congr_fun hS fun y hy ↦
      inv_sub_smul_smul_eq hpq (abs_pos.1 (hε.trans_lt hy)), integral_sub hpf hq, integral_smul,
    smul_sub, smul_comm (p x) Real.pi⁻¹]

/-- The integrals of an integrable function over the Hilbert truncation sets tend to its
integral over the line. -/
theorem _root_.MeasureTheory.Integrable.tendsto_integral_hilbertTruncation
    (hf : Integrable f) (x : ℝ) :
    Tendsto (fun ε ↦ ∫ y in {y : ℝ | ε < |x - y|}, f y) (𝓝[>] 0) (𝓝 (∫ y, f y)) := by
  have hlim := (integrableOn_univ.mpr hf).tendsto_integral_sdiff_closedBall_nhdsGT
    (measure_singleton x)
  have hset (ε : ℝ) : univ \ Metric.closedBall x ε = {y : ℝ | ε < |x - y|} := by
    ext y
    simp [Real.dist_eq, abs_sub_comm y x]
  simp only [hset, setIntegral_univ] at hlim
  exact hlim

/-- **The Hilbert transform of a multiple.** If the multiplier `p` satisfies
`p y - p x = (y - x) q y` for all `y`, as a polynomial does with a polynomial `q`, if the truncated
integrals of `f` at `x` converge absolutely for all small `ε > 0`, if `q f` is integrable, and if
`H f (x) = L`, then `H(p f)(x) = p(x) L - π⁻¹ ∫ q f`. -/
theorem HasHilbertTransformAt.smul_of_sub_eq {p q : ℝ → ℝ} (h : HasHilbertTransformAt f L x)
    (hpq : ∀ y, p y - p x = (y - x) * q y)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hq : Integrable fun y ↦ q y • f y) :
    HasHilbertTransformAt (fun y ↦ p y • f y)
      (p x • L - Real.pi⁻¹ • ∫ y, q y • f y) x := by
  rw [hasHilbertTransformAt_iff_tendsto] at h ⊢
  have hlim := hq.tendsto_integral_hilbertTruncation x
  refine ((h.const_smul (p x)).sub (hlim.const_smul Real.pi⁻¹)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hf] with ε (hε : 0 < ε) hfε
  exact (hilbertTruncated_smul_of_sub_eq hε.le hpq hfε hq.integrableOn).symm

/-- **The Hilbert transform along a three-term recurrence.** If `h(y) = a y f(y) - b g(y)`, with
`f` and `g` integrable, `H f (x) = L` and `H g (x) = M`, then
`H h (x) = a (x L - π⁻¹ ∫ f) - b M`. -/
theorem HasHilbertTransformAt.of_three_term {g h : ℝ → E} {M : E} {a b : ℝ}
    (hL : HasHilbertTransformAt f L x) (hM : HasHilbertTransformAt g M x)
    (hf : Integrable f) (hg : Integrable g) (hh : ∀ y, h y = a • y • f y - b • g y) :
    HasHilbertTransformAt h (a • (x • L - Real.pi⁻¹ • ∫ y, f y) - b • M) x := by
  have hf₀ := hf.eventually_integrableOn_inv_sub_smul x
  have hf₁ : Integrable fun y ↦ (1 : ℝ) • f y := by simpa using hf
  have hpq (y : ℝ) : y - x = (y - x) * 1 := (mul_one _).symm
  have hstep := hL.smul_of_sub_eq (p := fun y ↦ y) (q := fun _ ↦ 1) hpq hf₀ hf₁
  simp only [one_smul] at hstep
  rw [show h = a • (fun y ↦ y • f y) - b • g from funext hh]
  refine (hstep.const_smul a).sub (hM.const_smul b) ?_
    ((hg.smul b).eventually_integrableOn_inv_sub_smul x)
  filter_upwards [self_mem_nhdsWithin, hf₀] with ε (hε : 0 < ε) hfε
  have hfε₁ : IntegrableOn (fun y ↦ a • ((x - y)⁻¹ • y • f y)) {y : ℝ | ε < |x - y|} :=
    (integrableOn_inv_sub_smul_smul_of_sub_eq (p := fun y ↦ y) hε.le hpq hfε
      hf₁.integrableOn).smul a
  simpa only [Pi.smul_apply, smul_comm _ a] using hfε₁

/-- The Hilbert kernel preserves integrability on a positive truncation set. -/
theorem _root_.MeasureTheory.IntegrableOn.inv_sub_smul_of_pos {ε : ℝ}
    (hf : IntegrableOn f {y : ℝ | ε < |x - y|}) (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} := by
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt measurable_const (by fun_prop)
  -- On the truncation set the kernel `(x - y)⁻¹` is bounded by `ε⁻¹`.
  exact hf.bdd_smul ε⁻¹ (by fun_prop : Measurable fun y : ℝ ↦ (x - y)⁻¹).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun y (hy : ε < |x - y|) ↦ by
        rw [norm_inv, Real.norm_eq_abs]
        exact inv_anti₀ hε hy.le)

/-- The truncations of `t ↦ t • f t`: for `ε > 0` and `f` integrable on `{y | ε < |x - y|}`,
`H^{(ε)}(t f)(x) = x H^{(ε)} f (x) - π⁻¹ ∫_{|x - t| > ε} f`. -/
theorem _root_.MeasureTheory.IntegrableOn.hilbertTruncated_id_smul {ε : ℝ}
    (hf : IntegrableOn f {y : ℝ | ε < |x - y|}) (hε : 0 < ε) :
    hilbertTruncated (fun t ↦ t • f t) ε x =
      x • hilbertTruncated f ε x - Real.pi⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, f y := by
  have h₀ := hf.inv_sub_smul_of_pos hε
  simpa using hilbertTruncated_smul_of_sub_eq (p := fun y ↦ y) (q := fun _ ↦ 1) hε.le
    (fun y ↦ (mul_one _).symm) h₀ (by simpa using hf)

/-- **The moment formula** (King (4.113)). If `t ↦ tᵐ • f t` is integrable for every `m < n`
and `H f (x) = L`, then `H(tⁿ f)(x) = xⁿ L - π⁻¹ ∑_{k < n} xᵏ ∫ t^{n-1-k} f(t) dt`. No
integrability of `tⁿ f` itself is assumed. -/
theorem HasHilbertTransformAt.pow_smul {n : ℕ} (hmom : ∀ m < n, Integrable fun t ↦ t ^ m • f t)
    (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (fun t ↦ t ^ n • f t)
      (x ^ n • L - Real.pi⁻¹ • ∑ k ∈ Finset.range n, x ^ k • ∫ t, t ^ (n - 1 - k) • f t) x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hn := hmom n n.lt_succ_self
    -- The first moment rule applied to `g t = tⁿ • f t`.
    have hstep : HasHilbertTransformAt (fun t ↦ t • t ^ n • f t)
        (x • (x ^ n • L - Real.pi⁻¹ • ∑ k ∈ Finset.range n, x ^ k • ∫ t, t ^ (n - 1 - k) • f t) -
          Real.pi⁻¹ • ∫ t, t ^ n • f t) x := by
      simpa using (ih fun m hm ↦ hmom m (hm.trans n.lt_succ_self)).smul_of_sub_eq
        (p := fun t ↦ t) (q := fun _ ↦ 1) (fun y ↦ (mul_one _).symm)
        (hn.eventually_integrableOn_inv_sub_smul x) (by simpa using hn)
    have hfun : (fun t : ℝ ↦ t • t ^ n • f t) = fun t ↦ t ^ (n + 1) • f t := by
      funext t
      rw [smul_smul, pow_succ']
    rw [hfun] at hstep
    have hsum : ∑ k ∈ Finset.range (n + 1), x ^ k • ∫ t, t ^ (n + 1 - 1 - k) • f t =
        x • (∑ k ∈ Finset.range n, x ^ k • ∫ t, t ^ (n - 1 - k) • f t) +
          ∫ t, t ^ n • f t := by
      rw [Finset.sum_range_succ', Finset.smul_sum, pow_zero, one_smul, Nat.add_sub_cancel,
        Nat.sub_zero]
      refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [smul_smul, pow_succ', Nat.sub_sub, add_comm 1 k]
    convert hstep using 1
    rw [hsum, pow_succ']
    module

/-- **The moment formula** for complex-valued `f` (King (4.111) and (4.113)). If
`t ↦ tᵐ f(t)` is integrable for every `m < n` and `H f (x) = L`, then
`H(tⁿ f)(x) = xⁿ L - π⁻¹ ∑_{k < n} xᵏ ∫ t^{n-1-k} f(t) dt`. No integrability of `tⁿ f` itself is
assumed. -/
theorem HasHilbertTransformAt.pow_mul {f : ℝ → ℂ} {n : ℕ}
    (hmom : ∀ m < n, Integrable fun t : ℝ ↦ (t : ℂ) ^ m * f t) {x : ℝ} {L : ℂ}
    (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (fun t : ℝ ↦ (t : ℂ) ^ n * f t)
      ((x : ℂ) ^ n * L - (Real.pi : ℂ)⁻¹ * ∑ k ∈ Finset.range n,
        (x : ℂ) ^ k * ∫ t : ℝ, (t : ℂ) ^ (n - 1 - k) * f t) x := by
  have hsmul (m : ℕ) (t : ℝ) (z : ℂ) : (t : ℂ) ^ m * z = t ^ m • z := by
    rw [Complex.real_smul, Complex.ofReal_pow]
  simp only [hsmul] at hmom ⊢
  convert h.pow_smul hmom using 2
  simp only [← Complex.ofReal_inv, Complex.real_smul]

end TauCeti
