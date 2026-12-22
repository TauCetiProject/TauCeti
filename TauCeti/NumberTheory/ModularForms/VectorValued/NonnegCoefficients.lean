/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative
import TauCeti.NumberTheory.ModularForms.ResToImagAxis

/-!
# Rigidity of vector-valued forms with nonnegative coefficients

Let `F : ℍ → ℂ^ι` be a function whose components have complete expansions
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with real nonnegative coefficients `a_j(n)` and
positive widths `N_j`, and suppose that `F` transforms under `S = ![![0, -1], ![1, 0]]` in integral
weight `k` by some complex matrix `M`, that is `F_j ∣[k] S = (M F)_j` for every component. No
unitarity, congruence kernel, or independence of the components is assumed: for a representation
`ρ` of `SL₂(ℤ)` one takes `M = ρ(S)`.

* If every constant coefficient `a_j(0)` vanishes, then every coefficient vanishes and `F = 0`
  (`TauCeti.VectorValuedModularForm.eq_zero_of_nonneg_coeff`).
* In weight `0`, without that premise, `F` is the constant `(a_j(0))_j`
  (`TauCeti.VectorValuedModularForm.eq_const_of_nonneg_coeff`), and this constant is fixed by the
  matrix of every `γ ∈ SL₂(ℤ)` under which `F` transforms
  (`TauCeti.VectorValuedModularForm.mulVec_coeff_zero_eq_of_nonneg_coeff`), so it lies in the
  invariants of the representation.

On the imaginary axis the series `F_j(it) = ∑ a_j(n) exp(-2π n t / N_j)` is a sum of nonnegative
terms. When `a_j(0) = 0` it decays exponentially as `t → ∞`, and the `S`-transformation turns this
into decay as `t → 0⁺`; since every term is bounded by the sum, every coefficient vanishes. In
weight `0` the same argument applies to the normalized derivative `D F`, which transforms in weight
`2` under the same matrix and has nonnegative coefficients `(n / N_j) a_j(n)` with zero constant
terms.

## Main declarations

* `TauCeti.VectorValuedModularForm.coeff_eq_zero_of_nonneg_coeff`: nonnegative coefficients with
  zero constant terms vanish identically.
* `TauCeti.VectorValuedModularForm.eq_zero_of_nonneg_coeff`: such a form is zero.
* `TauCeti.VectorValuedModularForm.eq_const_of_nonneg_coeff`: in weight `0` such a form is
  constant.
* `TauCeti.VectorValuedModularForm.mulVec_coeff_zero_eq_of_nonneg_coeff`: its value is invariant.

## References

* M. Knopp and G. Mason, *On vector-valued modular forms and their Fourier coefficients*,
  Acta Arith. 110 (2003), 117–124, Lemma 4.2.
-/

public section

open UpperHalfPlane Complex Filter Topology Matrix ModularGroup ModularForm Derivative
open scoped MatrixGroups Manifold Real

namespace TauCeti.VectorValuedModularForm

/-! ### Nonnegative series on the imaginary axis -/

section AxisSeries

variable {a : ℕ → ℝ} {N : ℝ}

/-- The restriction `t ↦ ∑ a(n) exp(-2π n t / N)` of the series `∑ a(n) exp(2πi n τ / N)` to the
imaginary axis `τ = it`. -/
private noncomputable def axisSum (a : ℕ → ℝ) (N t : ℝ) : ℝ :=
  ∑' n : ℕ, a n * Real.exp (-(2 * π * n * t / N))

private lemma axisSum_nonneg (ha : ∀ n, 0 ≤ a n) (t : ℝ) : 0 ≤ axisSum a N t :=
  tsum_nonneg fun n ↦ mul_nonneg (ha n) (Real.exp_pos _).le

private lemma cexp_two_pi_I_mul_I_mul (n : ℕ) (N t : ℝ) :
    cexp (2 * π * I * n * (I * t) / N) = (Real.exp (-(2 * π * n * t / N)) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (2 * π * n * t / N : ℂ) * I_mul_I

/-- On the imaginary axis a series `∑ a(n) exp(2πi n τ / N)` with real coefficients is the real
series `axisSum`. -/
private lemma hasSum_axisSum {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * cexp (2 * π * I * n * τ / N)) (f τ))
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ a n * Real.exp (-(2 * π * n * t / N))) (axisSum a N t) ∧
      resToImagAxis f t = axisSum a N t := by
  have h := hf ⟨I * t, by simpa using ht⟩
  simp only [cexp_two_pi_I_mul_I_mul, ← Complex.ofReal_mul] at h
  have hs := (Complex.summable_ofReal.mp h.summable).hasSum
  exact ⟨hs, by rw [resToImagAxis_of_pos _ ht]; exact h.unique (Complex.hasSum_ofReal.mpr hs)⟩

/-- With vanishing constant coefficient, the axis series decays exponentially at `i∞`, faster than
every power of `t`. -/
private lemma tendsto_rpow_mul_axisSum (hN : 0 < N) (ha : ∀ n, 0 ≤ a n) (ha0 : a 0 = 0)
    (hs : ∀ t, 0 < t → Summable fun n : ℕ ↦ a n * Real.exp (-(2 * π * n * t / N))) (s : ℝ) :
    Tendsto (fun t ↦ t ^ s * axisSum a N t) atTop (𝓝 0) := by
  set C := Real.exp (2 * π / N) * axisSum a N 1
  have hbound : ∀ t, 1 ≤ t → axisSum a N t ≤ C * Real.exp (-(2 * π / N) * t) := by
    intro t ht
    have hterm : ∀ n : ℕ, a n * Real.exp (-(2 * π * n * t / N)) ≤
        Real.exp (2 * π / N) * Real.exp (-(2 * π / N) * t) *
          (a n * Real.exp (-(2 * π * n * 1 / N))) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ha0]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have key : 0 ≤ 2 * π / N * (((n : ℝ) - 1) * (t - 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      have he : Real.exp (-(2 * π * n * t / N)) ≤ Real.exp (2 * π / N) *
          Real.exp (-(2 * π / N) * t) * Real.exp (-(2 * π * n * 1 / N)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have : -(2 * π * n * t / N) = 2 * π / N + -(2 * π / N) * t + -(2 * π * n * 1 / N) -
            2 * π / N * (((n : ℝ) - 1) * (t - 1)) := by ring
        linarith
      calc a n * Real.exp (-(2 * π * n * t / N)) ≤ a n * (Real.exp (2 * π / N) *
            Real.exp (-(2 * π / N) * t) * Real.exp (-(2 * π * n * 1 / N))) :=
            mul_le_mul_of_nonneg_left he (ha n)
        _ = _ := by ring
    calc axisSum a N t ≤ ∑' n : ℕ, Real.exp (2 * π / N) * Real.exp (-(2 * π / N) * t) *
          (a n * Real.exp (-(2 * π * n * 1 / N))) :=
          Summable.tsum_le_tsum hterm (hs t (by linarith)) ((hs 1 one_pos).mul_left _)
      _ = C * Real.exp (-(2 * π / N) * t) := by
          rw [tsum_mul_left]
          simp only [C, axisSum]
          ring
  have hlim : Tendsto (fun t ↦ C * (t ^ s * Real.exp (-(2 * π / N) * t))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s _ (by positivity)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le s) (axisSum_nonneg ha t)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    calc t ^ s * axisSum a N t ≤ t ^ s * (C * Real.exp (-(2 * π / N) * t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (Real.rpow_nonneg (by linarith) s)
      _ = C * (t ^ s * Real.exp (-(2 * π / N) * t)) := by ring

/-- If the axis series of nonnegative coefficients tends to `0` as `t → 0⁺`, every coefficient
vanishes: each term is bounded by the sum. -/
private lemma eq_zero_of_tendsto_axisSum (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ t, 0 < t → Summable fun n : ℕ ↦ a n * Real.exp (-(2 * π * n * t / N)))
    (h : Tendsto (axisSum a N) (𝓝[>] 0) (𝓝 0)) (n : ℕ) : a n = 0 := by
  refine le_antisymm ?_ (ha n)
  have hc : Tendsto (fun t : ℝ ↦ a n * Real.exp (-(2 * π * n * t / N))) (𝓝[>] 0) (𝓝 (a n)) := by
    have : Continuous fun t : ℝ ↦ a n * Real.exp (-(2 * π * n * t / N)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hc h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hs t ht).le_tsum n fun m _ ↦ mul_nonneg (ha m) (Real.exp_pos _).le

/-- A series `∑ a(n) exp(2πi n τ / N)` with real `a(n) ≥ 0` is holomorphic, and its normalized
derivative is `∑ (n / N) a(n) exp(2πi n τ / N)`. -/
private lemma mdifferentiable_and_hasSum_normalizedDeriv {f : ℍ → ℂ} (hN : 0 < N)
    (ha : ∀ n, 0 ≤ a n)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * cexp (2 * π * I * n * τ / N)) (f τ)) :
    MDiff f ∧ ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ ((n / N * a n : ℝ) : ℂ) * cexp (2 * π * I * n * τ / N)) (D f τ) := by
  have habs : ∀ t, 0 < t →
      Summable fun n : ℕ ↦ ‖(a n : ℂ)‖ * Real.exp (-(2 * π * n * t / N)) := fun t ht ↦ by
    simpa only [Complex.norm_of_nonneg (ha _)] using (hasSum_axisSum hf ht).1.summable
  refine ⟨UpperHalfPlane.mdifferentiable_of_hasSum_cexp hN habs hf, fun τ ↦ ?_⟩
  simpa using UpperHalfPlane.hasSum_normalizedDerivOfComplex_of_hasSum_cexp hN habs hf τ

end AxisSeries

/-! ### Vanishing of cuspidal forms with nonnegative coefficients -/

variable {ι : Type*} [Fintype ι]

/-- **Nonnegative coefficients with zero constant terms vanish.** Let `F : ℍ → ℂ^ι` satisfy
`F_j ∣[k] S = (M F)_j` for a complex matrix `M`, and let each component have a complete expansion
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with `N_j > 0` and real `a_j(n) ≥ 0`. If every
`a_j(0)` vanishes, then every coefficient `a_j(n)` vanishes. -/
theorem coeff_eq_zero_of_nonneg_coeff {k : ℤ} {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[k] S) τ = (M *ᵥ F τ) j) {N : ι → ℝ} (hN : ∀ j, 0 < N j)
    {a : ι → ℕ → ℝ} (ha : ∀ j n, 0 ≤ a j n)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (h0 : ∀ j, a j 0 = 0) (j : ι) (n : ℕ) : a j n = 0 := by
  have hax := fun l {t : ℝ} (ht : 0 < t) ↦ hasSum_axisSum (hexp l) ht
  have hs : ∀ l t, 0 < t → Summable fun n : ℕ ↦ a l n * Real.exp (-(2 * π * n * t / N l)) :=
    fun l t ht ↦ (hax l ht).1.summable
  -- The `S`-transformation bounds the axis series at `t` by the axis series at `t⁻¹`.
  have hrel : ∀ t, 0 < t → axisSum (a j) (N j) t ≤
      ∑ l, ‖M j l‖ * (t⁻¹ ^ (k : ℝ) * axisSum (a l) (N l) t⁻¹) := by
    intro t ht
    have hti : 0 < t⁻¹ := inv_pos.mpr ht
    have h := resToImagAxis_slash_S (fun z ↦ F z j) k t⁻¹
    rw [one_div, inv_inv, (hax j ht).2, resToImagAxis_of_pos _ hti, hS] at h
    have hM : (M *ᵥ F ⟨I * t⁻¹, by simpa using hti⟩) j =
        ∑ l, M j l * (axisSum (a l) (N l) t⁻¹ : ℂ) := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← (hax l hti).2, resToImagAxis_of_pos _ hti]
    have hnorm := congrArg norm h
    rw [hM, norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_I, _root_.one_zpow, one_mul,
      Complex.norm_of_nonneg hti.le, Complex.norm_of_nonneg (axisSum_nonneg (ha j) t)] at hnorm
    have hle : ‖∑ l, M j l * (axisSum (a l) (N l) t⁻¹ : ℂ)‖ ≤
        ∑ l, ‖M j l‖ * axisSum (a l) (N l) t⁻¹ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, Complex.norm_of_nonneg (axisSum_nonneg (ha l) _)]
    have hpow : t⁻¹ ^ (k : ℝ) * t⁻¹ ^ (-k) = 1 := by
      rw [Real.rpow_intCast, ← zpow_add₀ hti.ne', add_neg_cancel, zpow_zero]
    calc axisSum (a j) (N j) t = t⁻¹ ^ (k : ℝ) * (t⁻¹ ^ (-k) * axisSum (a j) (N j) t) := by
          rw [← mul_assoc, hpow, one_mul]
      _ ≤ t⁻¹ ^ (k : ℝ) * ∑ l, ‖M j l‖ * axisSum (a l) (N l) t⁻¹ :=
          mul_le_mul_of_nonneg_left (hnorm ▸ hle) (Real.rpow_nonneg hti.le _)
      _ = ∑ l, ‖M j l‖ * (t⁻¹ ^ (k : ℝ) * axisSum (a l) (N l) t⁻¹) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hlim : Tendsto (fun t ↦ ∑ l, ‖M j l‖ * (t⁻¹ ^ (k : ℝ) * axisSum (a l) (N l) t⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun l _ ↦
      (((tendsto_rpow_mul_axisSum (hN l) (ha l) (h0 l) (hs l) k).comp
        tendsto_inv_nhdsGT_zero).const_mul ‖M j l‖)
  refine eq_zero_of_tendsto_axisSum (ha j) (hs j)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_) n
  · exact Eventually.of_forall (axisSum_nonneg (ha j))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hrel t ht

/-- **A cuspidal form with nonnegative coefficients is zero.** Let `F : ℍ → ℂ^ι` satisfy
`F_j ∣[k] S = (M F)_j` for a complex matrix `M`, and let each component have a complete expansion
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with `N_j > 0` and real `a_j(n) ≥ 0`. If every
`a_j(0)` vanishes, then `F = 0`. -/
theorem eq_zero_of_nonneg_coeff {k : ℤ} {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[k] S) τ = (M *ᵥ F τ) j) {N : ι → ℝ} (hN : ∀ j, 0 < N j)
    {a : ι → ℕ → ℝ} (ha : ∀ j n, 0 ≤ a j n)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (h0 : ∀ j, a j 0 = 0) : F = 0 := by
  funext τ j
  refine (hexp j τ).unique ?_
  simp [coeff_eq_zero_of_nonneg_coeff hS hN ha hexp h0 j]

/-! ### Weight zero: constancy and invariance -/

/-- **A weight-zero form with nonnegative coefficients is constant.** Let `F : ℍ → ℂ^ι` satisfy
`F_j ∣[0] S = (M F)_j` for a complex matrix `M`, and let each component have a complete expansion
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with `N_j > 0` and real `a_j(n) ≥ 0`. Then `F` is
the constant function with value `(a_j(0))_j`. -/
theorem eq_const_of_nonneg_coeff {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[(0 : ℤ)] S) τ = (M *ᵥ F τ) j) {N : ι → ℝ}
    (hN : ∀ j, 0 < N j) {a : ι → ℕ → ℝ} (ha : ∀ j n, 0 ≤ a j n)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (τ : ℍ) : F τ = fun j ↦ (a j 0 : ℂ) := by
  have hD := fun j ↦ mdifferentiable_and_hasSum_normalizedDeriv (hN j) (ha j) (hexp j)
  -- The normalized derivative transforms in weight `2` under the same matrix.
  have hS' : ∀ τ j, ((D fun w ↦ F w j) ∣[(2 : ℤ)] S) τ =
      (M *ᵥ fun l ↦ D (fun w ↦ F w l) τ) j := by
    intro τ j
    have h := normalizedDerivOfComplex_SL_slash (k := 0) (hD j).1 (γ := S)
    have h' : D ((fun z ↦ F z j) ∣[(0 : ℤ)] S) = (D fun w ↦ F w j) ∣[(2 : ℤ)] S := by
      rw [h]
      ext z
      simp
    have hfun : (fun z ↦ F z j) ∣[(0 : ℤ)] S = fun z ↦ ∑ l, M j l * F z l :=
      funext fun z ↦ hS z j
    have hdl : ∀ l, HasDerivAt ((fun z ↦ F z l) ∘ ofComplex)
        (deriv ((fun z ↦ F z l) ∘ ofComplex) τ) τ := fun l ↦
      (UpperHalfPlane.mdifferentiableAt_iff.mp ((hD l).1 τ)).hasDerivAt
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ (hdl l).const_mul (M j l)
    rw [← h', hfun, normalizedDerivOfComplex, Function.comp_def]
    simp only [Function.comp_def] at hsum
    rw [hsum.deriv, Finset.mul_sum]
    simp only [mulVec, dotProduct, normalizedDerivOfComplex, Function.comp_def]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hb' : ∀ j n, 0 ≤ n / N j * a j n := fun j n ↦
    mul_nonneg (div_nonneg n.cast_nonneg (hN j).le) (ha j n)
  have hb := coeff_eq_zero_of_nonneg_coeff hS' hN hb' (fun j ↦ (hD j).2) (fun j ↦ by simp)
  funext j
  refine (hexp j τ).unique ?_
  convert hasSum_single (f := fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) 0
    fun n hn ↦ ?_ using 1
  · simp
  · have h := hb j n
    rw [mul_eq_zero, div_eq_zero_iff] at h
    simp [h.resolve_left (by simp [hn, (hN j).ne'])]

/-- **The constant value is invariant.** Under the hypotheses of `eq_const_of_nonneg_coeff`, if
moreover `F_j ∣[0] γ = (A F)_j` for some `γ ∈ SL₂(ℤ)` and complex matrix `A`, then `A` fixes the
constant value `(a_j(0))_j` of `F`. For a representation `ρ` of `SL₂(ℤ)` under which `F`
transforms, this value therefore lies in the invariants of `ρ`. -/
theorem mulVec_coeff_zero_eq_of_nonneg_coeff {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[(0 : ℤ)] S) τ = (M *ᵥ F τ) j) {N : ι → ℝ}
    (hN : ∀ j, 0 < N j) {a : ι → ℕ → ℝ} (ha : ∀ j n, 0 ≤ a j n)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) (F τ j))
    {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ}
    (hγ : ∀ τ j, ((fun z ↦ F z j) ∣[(0 : ℤ)] γ) τ = (A *ᵥ F τ) j) :
    A *ᵥ (fun j ↦ (a j 0 : ℂ)) = fun j ↦ (a j 0 : ℂ) := by
  have hF := eq_const_of_nonneg_coeff hS hN ha hexp
  funext j
  have h := hγ UpperHalfPlane.I j
  rw [SL_slash_apply, hF, hF] at h
  simpa using h.symm

end TauCeti.VectorValuedModularForm
