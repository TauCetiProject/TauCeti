/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.Probability.BrownianMotion.Integral.Ito.Deterministic
import TauCeti.Probability.BrownianMotion.Integral.Ito.L2
import TauCeti.Probability.BrownianMotion.Integral.Ito.ProductRule
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.SDE.MatrixLinear

/-!
# An explicit linear system of stochastic differential equations

For Brownian motions `A` and `B` relative to a common filtration, the system

`dX = (X + Y) dt + t dA + dB`, `dY = Y dt - t dB`, `(X 0, Y 0) = (ξ, η)`

is solved in closed form:

`Y t = eᵗ (η - ∫₀ᵗ s e⁻ˢ dB s)`,
`X t = eᵗ (ξ + t η + ∫₀ᵗ s e⁻ˢ dA s + ∫₀ᵗ (1 - s (t - s)) e⁻ˢ dB s)`.

This is the variation of constants formula of `TauCeti/Probability/SDE/MatrixLinear.lean` for the
matrix `((1, 1), (0, 1))`; the exponential of `t` times this matrix is `eᵗ ((1, t), (0, 1))`. The
last integrand depends on `t`. As a process in `t` the integral is `L t - t K t`, for `L` and `K`
the integrals of `(1 + s²) e⁻ˢ` and `s e⁻ˢ`.

The initial values may be random, and no relation between `A` and `B` is assumed except for the
variance of `X t`, where they are independent. No continuity of the paths of `A` is assumed. If
there is a solution, then almost every path of `B` is continuous
(`TauCeti.Examples.LinearSystem.IsSolution.ae_continuous_driver`); the equivalence with the formulas
and the existence theorem assume this.

## Main definitions

* `TauCeti.Examples.LinearSystem.IsSolution`: the solutions of the system.

## Main results

`A` and `B` are pre-Brownian motions relative to the filtration.

* `TauCeti.Examples.LinearSystem.isSolution_iff`: the system is equivalent to the explicit formulas,
  if `B` has almost surely continuous paths.
* `TauCeti.Examples.LinearSystem.exists_isSolution`: there is a progressive solution, if `B` has
  almost surely continuous paths and the initial values are measurable at time `0`.
* `TauCeti.Examples.LinearSystem.IsSolution.fst_ae_eq` and
  `TauCeti.Examples.LinearSystem.IsSolution.snd_ae_eq`: the formulas above for `X` at a fixed time
  and for `Y` at all times.
* `TauCeti.Examples.LinearSystem.IsSolution.integral_exp_neg_mul_snd_ae_eq`:
  `∫₀ᵗ e⁻ᵘ Y u du = t η - ∫₀ᵗ (t - s) s e⁻ˢ dB s`.
* `TauCeti.Examples.LinearSystem.IsSolution.integrable_and_integral_fst` and
  `TauCeti.Examples.LinearSystem.IsSolution.integrable_and_integral_snd`: the means are
  `eᵗ (E ξ + t E η)` and `eᵗ E η`, for integrable initial values.
* `TauCeti.Examples.LinearSystem.IsSolution.memLp_fst` and
  `TauCeti.Examples.LinearSystem.IsSolution.memLp_snd`: `X t` and `Y t` are in `Lᵖ` for finite
  `p`, if the initial values are.
* `TauCeti.Examples.LinearSystem.IsSolution.variance_fst` and
  `TauCeti.Examples.LinearSystem.IsSolution.variance_snd`: the variance of `X t` for a
  deterministic start and independent `A` and `B`, and that of `Y t` for a deterministic start of
  `Y`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6.
-/

public section

noncomputable section

open MeasureTheory NormedSpace ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.LinearSystem

/-- The linear map `(x, y) ↦ (y, 0)`. -/
private def shift : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![0, 1; 0, 0])

/-- The values of `shift`. -/
private theorem shift_apply (x y : ℝ) : shift ![x, y] = ![y, 0] := by
  ext i
  fin_cases i <;> simp [shift, Matrix.vecHead, Matrix.vecTail]

/-- The exponential of the matrix `t ((1, 1), (0, 1))`. -/
private theorem exp_smul_apply (t x y : ℝ) :
    exp (t • (1 + shift)) ![x, y] = ![Real.exp t * (x + t * y), Real.exp t * y] := by
  have hN : (t • shift) ^ 2 = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [pow_two, shift, Matrix.vecHead, Matrix.vecTail]
  rw [smul_add, add_comm, exp_add_real_smul_one, exp_eq_one_add_of_sq_eq_zero ℝ hN]
  ext i
  fin_cases i <;> simp [shift_apply, mul_add, mul_left_comm]

/-- The inverse of the exponential of the matrix `t ((1, 1), (0, 1))`. -/
private theorem exp_neg_smul_apply (t x y : ℝ) :
    exp (-(t • (1 + shift))) ![x, y] = ![Real.exp (-t) * (x - t * y), Real.exp (-t) * y] := by
  have h : -(t • (1 + shift)) = (-t) • (1 + shift) := (neg_smul _ _).symm
  rw [h, exp_smul_apply, neg_mul, ← sub_eq_add_neg]

/-- For continuous paths, the vector equation is the pair of the equations of the system. -/
private theorem vector_eq_iff {x y : ℝ≥0 → ℝ} (hx : Continuous x) (hy : Continuous y)
    (c₁ c₂ m b n : ℝ) (t : ℝ≥0) :
    ![x t, y t] = ![c₁, c₂] + (∫ u in (0 : ℝ)..t, ((1 + shift) ![x u.toNNReal, y u.toNNReal] +
        (0 : ℝ → Fin 2 → ℝ) u)) + (![m, 0] + ![b, -n]) ↔
      x t = c₁ + (∫ u in (0 : ℝ)..t, (x u.toNNReal + y u.toNNReal)) + m + b ∧
        y t = c₂ + (∫ u in (0 : ℝ)..t, y u.toNNReal) - n := by
  have hc : Continuous fun u : ℝ ↦ (1 + shift) ![x u.toNNReal, y u.toNNReal] := by
    fun_prop
  have hint : (∫ u in (0 : ℝ)..t, ((1 + shift) ![x u.toNNReal, y u.toNNReal] +
      (0 : ℝ → Fin 2 → ℝ) u)) = ![∫ u in (0 : ℝ)..t, (x u.toNNReal + y u.toNNReal),
        ∫ u in (0 : ℝ)..t, y u.toNNReal] := by
    ext i
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      i).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    simp only [Pi.zero_apply, add_zero]
    refine h.symm.trans ?_
    fin_cases i <;> simp [shift_apply]
  rw [hint]
  simp [funext_iff, Fin.forall_fin_two, add_assoc, sub_eq_add_neg]

/-- The vector formula is the pair of the explicit formulas. -/
private theorem vector_formula_iff (x y c₁ c₂ j k l t : ℝ) :
    ![x, y] = exp (t • (1 + shift)) (![c₁, c₂] +
        (∫ u in (0 : ℝ)..t, exp (-(u • (1 + shift))) ((0 : ℝ → Fin 2 → ℝ) u)) +
          (![j, 0] + ![l, -k])) ↔
      x = Real.exp t * (c₁ + t * c₂ + j + (l - t * k)) ∧ y = Real.exp t * (c₂ - k) := by
  simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero,
    Matrix.cons_add_cons, Matrix.empty_add_empty, zero_add, exp_smul_apply, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {A B : ℝ≥0 → Ω → ℝ}

/-- The pair `(X, Y)` solves `dX = (X + Y) dt + t dA + dB`, `dY = Y dt - t dB`, started from `ξ` and
`η`: almost every path of `X` and `Y` is continuous, and the integral equations hold for the Itô
integrals `M` and `N` of `t` against `A` and `B`. The equations give `X 0 = ξ + B 0` and `Y 0 = η`
almost surely, so `ξ` is the initial value of `X` if `B 0 = 0` almost surely, as for a pre-Brownian
motion. Neither `X` nor `Y` is required to be adapted. -/
structure IsSolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (A B : ℝ≥0 → Ω → ℝ) (ξ η : Ω → ℝ)
    (X Y : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Almost every path of `X` is continuous. -/
  ae_continuous_fst : ∀ᵐ ω ∂P, Continuous (X · ω)
  /-- Almost every path of `Y` is continuous. -/
  ae_continuous_snd : ∀ᵐ ω ∂P, Continuous (Y · ω)
  /-- The integral equations hold at all times. -/
  exists_isItoIntegral : ∃ M N : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P A (fun t _ ↦ t) M ∧
    IsItoIntegral ℱ P B (fun t _ ↦ t) N ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = ξ ω + (∫ u in (0 : ℝ)..t, (X u.toNNReal ω + Y u.toNNReal ω)) + M t ω + B t ω ∧
      Y t ω = η ω + (∫ u in (0 : ℝ)..t, Y u.toNNReal ω) - N t ω

variable {M N J K L X Y : ℝ≥0 → Ω → ℝ} {ξ η : Ω → ℝ}

/-- The noise terms of the system, coordinate by coordinate. -/
private theorem isItoIntegral_noise (hB : IsFilteredPreBrownianReal ℱ B P)
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) (hM : IsItoIntegral ℱ P A (fun t _ ↦ t) M)
    (hN : IsItoIntegral ℱ P B (fun t _ ↦ t) N) (k i : Fin 2) :
    IsItoIntegral ℱ P (![A, B] k)
      (fun t ω ↦ (![fun t _ ↦ ![(t : ℝ), 0], fun t _ ↦ ![1, -(t : ℝ)]] :
        Fin 2 → ℝ≥0 → Ω → Fin 2 → ℝ) k t ω i)
      fun t ω ↦ (![fun t ω ↦ ![M t ω, 0], fun t ω ↦ ![B t ω, -N t ω]] :
        Fin 2 → ℝ≥0 → Ω → Fin 2 → ℝ) k t ω i := by
  fin_cases k <;> fin_cases i
  · exact hM
  · exact (.zero : IsItoIntegral ℱ P A (fun _ _ ↦ 0) fun _ _ ↦ 0)
  · exact .one hBc hB.eval_zero_ae_eq_zero
  · exact hN.neg

/-- The noise terms of the system after multiplication by the inverse exponential. -/
private theorem isItoIntegral_exp_neg_noise
    (hJ : IsItoIntegral ℱ P A (fun t _ ↦ t * Real.exp (-t)) J)
    (hK : IsItoIntegral ℱ P B (fun t _ ↦ t * Real.exp (-t)) K)
    (hL : IsItoIntegral ℱ P B (fun t _ ↦ (1 + t ^ 2) * Real.exp (-t)) L) (k i : Fin 2) :
    IsItoIntegral ℱ P (![A, B] k)
      (fun t ω ↦ exp (-((t : ℝ) • (1 + shift)))
        ((![fun t _ ↦ ![(t : ℝ), 0], fun t _ ↦ ![1, -(t : ℝ)]] :
          Fin 2 → ℝ≥0 → Ω → Fin 2 → ℝ) k t ω) i)
      fun t ω ↦ (![fun t ω ↦ ![J t ω, 0], fun t ω ↦ ![L t ω, -K t ω]] :
        Fin 2 → ℝ≥0 → Ω → Fin 2 → ℝ) k t ω i := by
  fin_cases k <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      exp_neg_smul_apply]
  · simpa [mul_comm] using hJ
  · have h : IsItoIntegral ℱ P A (fun _ _ ↦ 0) fun _ _ ↦ 0 := .zero
    simpa only [mul_zero] using h
  · simpa [mul_comm, pow_two] using hL
  · simpa [mul_comm, Pi.neg_def] using hK.neg

/-- **The explicit solution.** Let `A` and `B` be pre-Brownian motions relative to `ℱ`, and let `B`
have almost surely continuous paths. Let `J` and `K` be the Itô integrals of `s e⁻ˢ` against `A` and
`B`, and `L` that of `(1 + s²) e⁻ˢ` against `B`. Processes `X` and `Y` solve the system if and only
if, almost surely, `X t = eᵗ (ξ + t η + J t + (L t - t K t))` and `Y t = eᵗ (η - K t)` for all `t`.
In particular the solution is unique up to indistinguishability. -/
theorem isSolution_iff (hA : IsFilteredPreBrownianReal ℱ A P) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hJ : IsItoIntegral ℱ P A (fun t _ ↦ t * Real.exp (-t)) J)
    (hK : IsItoIntegral ℱ P B (fun t _ ↦ t * Real.exp (-t)) K)
    (hL : IsItoIntegral ℱ P B (fun t _ ↦ (1 + t ^ 2) * Real.exp (-t)) L) :
    IsSolution ℱ P A B ξ η X Y ↔ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = Real.exp t * (ξ ω + t * η ω + J t ω + (L t ω - t * K t ω)) ∧
      Y t ω = Real.exp t * (η ω - K t ω) := by
  -- The integrals against `A` are also those against a continuous modification.
  obtain ⟨A', -, hA'c, hA', hAA'⟩ := hA.exists_isStronglyPredictable_isBrownianReal_ae_eq
  have key {M N : ℝ≥0 → Ω → ℝ} (hM : IsItoIntegral ℱ P A (fun t _ ↦ t) M)
      (hN : IsItoIntegral ℱ P B (fun t _ ↦ t) N) (hX : ∀ᵐ ω ∂P, Continuous (X · ω))
      (hY : ∀ᵐ ω ∂P, Continuous (Y · ω)) :=
    LinearSDE.ae_forall_eq_add_integral_add_iff_eq_exp_apply (W := ![A', B])
      (fun k ↦ by fin_cases k <;> assumption)
      (fun k ↦ by fin_cases k <;> [exact hA'c.cont; exact hBc]) (1 + shift)
      (a := 0) (fun T ↦ integrableOn_zero)
      (isItoIntegral_noise hB hBc (hM.congr_integrator fun t ↦ (hAA' t).symm) hN)
      (isItoIntegral_exp_neg_noise (hJ.congr_integrator fun t ↦ (hAA' t).symm) hK hL)
      (fun ω ↦ ![ξ ω, η ω]) (X := fun t ω ↦ ![X t ω, Y t ω]) (by
        filter_upwards [hX, hY] with ω h1 h2
        fun_prop)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, vector_formula_iff]
    at key
  constructor
  · rintro ⟨hX, hY, M, N, hM, hN, h⟩
    filter_upwards [h, key hM hN hX hY, hX, hY] with ω h1 h2 h3 h4
    exact h2.1 fun t ↦ (vector_eq_iff h3 h4 _ _ _ _ _ t).2 (h1 t)
  · intro h
    obtain ⟨M, hM⟩ := hA.exists_isItoIntegral_of_continuous NNReal.continuous_coe
    obtain ⟨N, hN⟩ := hB.exists_isItoIntegral_of_continuous NNReal.continuous_coe
    have hX : ∀ᵐ ω ∂P, Continuous (X · ω) := by
      filter_upwards [h, hJ.ae_continuous, hK.ae_continuous, hL.ae_continuous] with ω h1 h2 h3 h4
      simp only [fun t ↦ (h1 t).1]
      fun_prop
    have hY : ∀ᵐ ω ∂P, Continuous (Y · ω) := by
      filter_upwards [h, hK.ae_continuous] with ω h1 h2
      simp only [fun t ↦ (h1 t).2]
      fun_prop
    refine ⟨hX, hY, M, N, hM, hN, ?_⟩
    filter_upwards [h, key hM hN hX hY, hX, hY] with ω h1 h2 h3 h4 t
    exact (vector_eq_iff h3 h4 _ _ _ _ _ t).1 (h2.2 h1 t)

namespace IsSolution

/-- If the system has a solution, then almost every path of `B` is continuous. -/
theorem ae_continuous_driver (h : IsSolution ℱ P A B ξ η X Y) :
    ∀ᵐ ω ∂P, Continuous (B · ω) := by
  obtain ⟨M, N, hM, -, he⟩ := h.exists_isItoIntegral
  filter_upwards [he, h.ae_continuous_fst, h.ae_continuous_snd, hM.ae_continuous]
    with ω h1 hX hY hMc
  have hi : Continuous fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (X u.toNNReal ω + Y u.toNNReal ω) :=
    intervalIntegral.continuous_primitive (fun a b ↦ ((hX.add hY).comp
      continuous_real_toNNReal).intervalIntegrable a b) 0
  have hBω : (B · ω) = fun t : ℝ≥0 ↦ X t ω - ξ ω -
      (∫ u in (0 : ℝ)..t, (X u.toNNReal ω + Y u.toNNReal ω)) - M t ω := by
    ext t
    linarith [(h1 t).1]
  rw [hBω]
  exact ((hX.sub continuous_const).sub (hi.comp NNReal.continuous_coe)).sub hMc

/-- **The first coordinate at a fixed time.** If `J` is the Itô integral of `s e⁻ˢ` against `A` and
`G` that of the kernel `s ↦ (1 - s (t - s)) e⁻ˢ` against `B`, then almost surely
`X t = eᵗ (ξ + t η + J t + G t)`. The kernel depends on `t`. -/
theorem fst_ae_eq (h : IsSolution ℱ P A B ξ η X Y)
    (hA : IsFilteredPreBrownianReal ℱ A P) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hJ : IsItoIntegral ℱ P A (fun s _ ↦ s * Real.exp (-s)) J) (t : ℝ≥0) {G : ℝ≥0 → Ω → ℝ}
    (hG : IsItoIntegral ℱ P B (fun s _ ↦ (1 - s * (t - s)) * Real.exp (-s)) G) :
    ∀ᵐ ω ∂P, X t ω = Real.exp t * (ξ ω + t * η ω + J t ω + G t ω) := by
  obtain ⟨K, hK⟩ := hB.exists_isItoIntegral_of_continuous
    (h := fun s : ℝ≥0 ↦ (s : ℝ) * Real.exp (-s)) (by fun_prop)
  obtain ⟨L, hL⟩ := hB.exists_isItoIntegral_of_continuous
    (h := fun s : ℝ≥0 ↦ (1 + (s : ℝ) ^ 2) * Real.exp (-s)) (by fun_prop)
  have hf := (isSolution_iff hA hB h.ae_continuous_driver hJ hK hL).1 h
  have hG' : IsItoIntegral ℱ P B (fun s _ ↦ (1 - s * (t - s)) * Real.exp (-s))
      fun s ω ↦ L s ω - t * K s ω := by
    convert hL.sub (hK.smul t) using 1
    ext s ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  filter_upwards [hf, isItoIntegral_unique hB hG hG'] with ω h1 h2
  rw [(h1 t).1, h2 t]

/-- **The second coordinate.** If `K` is the Itô integral of `s e⁻ˢ` against `B`, then almost surely
`Y t = eᵗ (η - K t)` for all `t`. -/
theorem snd_ae_eq (h : IsSolution ℱ P A B ξ η X Y) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hK : IsItoIntegral ℱ P B (fun s _ ↦ s * Real.exp (-s)) K) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = Real.exp t * (η ω - K t ω) := by
  obtain ⟨_, N, -, hN, he⟩ := h.exists_isItoIntegral
  have hexp (s : ℝ) : exp (-(s • (1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)))) = Real.exp (-s) • 1 := by
    rw [← exp_real_smul_one]
    exact congrArg exp (neg_smul _ _).symm
  -- The equation for `Y` is a linear equation in dimension one.
  have key := LinearSDE.ae_forall_eq_add_integral_add_iff_eq_exp_apply (W := fun _ : Fin 1 ↦ B)
    (fun _ ↦ hB) (fun _ ↦ h.ae_continuous_driver) (1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))
    (a := 0) (fun T ↦ integrableOn_zero) (H := fun _ t _ _ ↦ -t) (N := fun _ t ω _ ↦ -N t ω)
    (J := fun _ t ω _ ↦ -K t ω) (fun _ _ ↦ hN.neg)
    (fun _ _ ↦ by
      simp only [hexp]
      simpa [mul_comm, Pi.neg_def] using hK.neg)
    (fun ω _ ↦ η ω) (X := fun t ω _ ↦ Y t ω)
    (h.ae_continuous_snd.mono fun ω hω ↦ continuous_pi fun _ ↦ hω)
  filter_upwards [key, he, h.ae_continuous_snd] with ω h1 h2 h3 t
  have h4 := congrFun (h1.1 (fun s ↦ funext fun i ↦ ?_) t) 0
  · simpa [← sub_eq_add_neg] using h4
  · have hi : (∫ u in (0 : ℝ)..s, fun _ : Fin 1 ↦ Y u.toNNReal ω) i =
        ∫ u in (0 : ℝ)..s, Y u.toNNReal ω :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).intervalIntegral_comp_comm
        (Continuous.intervalIntegrable (by fun_prop) 0 (s : ℝ))).symm
    simpa [sub_eq_add_neg, hi] using (h2 s).2

/-- **The iterated integral.** If `G` is the Itô integral of `(t - s) s e⁻ˢ` against `B`, then
almost surely `∫₀ᵗ e⁻ᵘ Y u du = t η - G t`. This is the exchange of the integrals in `u` and
against `B`, since `e⁻ᵘ Y u = η - ∫₀ᵘ s e⁻ˢ dB s`. -/
theorem integral_exp_neg_mul_snd_ae_eq (h : IsSolution ℱ P A B ξ η X Y)
    (hB : IsFilteredPreBrownianReal ℱ B P) (t : ℝ≥0) {G : ℝ≥0 → Ω → ℝ}
    (hG : IsItoIntegral ℱ P B (fun s _ ↦ (t - s) * (s * Real.exp (-s))) G) :
    ∀ᵐ ω ∂P, ∫ u in (0 : ℝ)..t, Real.exp (-u) * Y u.toNNReal ω = t * η ω - G t ω := by
  obtain ⟨K, hK⟩ := hB.exists_isItoIntegral_of_continuous
    (h := fun s : ℝ≥0 ↦ (s : ℝ) * Real.exp (-s)) (by fun_prop)
  filter_upwards [h.snd_ae_eq hB hK, hK.integral_timeMeasure_ae_eq hB hG, hK.ae_continuous]
    with ω h1 h2 h3
  have he : ∀ u ∈ Set.uIcc (0 : ℝ) t, Real.exp (-u) * Y u.toNNReal ω = η ω - K u.toNNReal ω := by
    intro u hu
    rw [Set.uIcc_of_le t.coe_nonneg] at hu
    simp [h1, hu.1, ← mul_assoc, ← Real.exp_add]
  have hi : IntervalIntegrable (fun u : ℝ ↦ K u.toNNReal ω) volume 0 t :=
    (h3.comp continuous_real_toNNReal).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_sub (by simp) hi,
    ← integral_timeMeasure t fun u ↦ K u ω, h2]
  simp

/-- The formula for `X t`, with some integrals of the two kernels that have all moments at time
`t`. -/
private theorem exists_fst_ae_eq (h : IsSolution ℱ P A B ξ η X Y)
    (hA : IsFilteredPreBrownianReal ℱ A P) (hB : IsFilteredPreBrownianReal ℱ B P) (t : ℝ≥0) :
    ∃ J G, IsItoIntegral ℱ P A (fun s _ ↦ s * Real.exp (-s)) J ∧
      IsItoIntegral ℱ P B (fun s _ ↦ (1 - s * (t - s)) * Real.exp (-s)) G ∧
      (∀ p ≠ ∞, MemLp (J t) p P) ∧ (∀ p ≠ ∞, MemLp (G t) p P) ∧
      X t =ᵐ[P] fun ω ↦ Real.exp t * (ξ ω + t * η ω + J t ω + G t ω) := by
  obtain ⟨J, hJ⟩ := hA.exists_isItoIntegral_of_continuous
    (h := fun s : ℝ≥0 ↦ (s : ℝ) * Real.exp (-s)) (by fun_prop)
  obtain ⟨G, hG⟩ := hB.exists_isItoIntegral_of_continuous
    (h := fun s : ℝ≥0 ↦ (1 - (s : ℝ) * (t - s)) * Real.exp (-s)) (by fun_prop)
  exact ⟨J, G, hJ, hG, fun _ hp ↦ hA.memLp_of_isItoIntegral hJ hp t,
    fun _ hp ↦ hB.memLp_of_isItoIntegral hG hp t, h.fst_ae_eq hA hB hJ t hG⟩

/-- The formula for `Y t`, with some integral of the kernel that has all moments. -/
private theorem exists_snd_ae_eq (h : IsSolution ℱ P A B ξ η X Y)
    (hB : IsFilteredPreBrownianReal ℱ B P) :
    ∃ K, IsItoIntegral ℱ P B (fun s _ ↦ s * Real.exp (-s)) K ∧
      (∀ t, ∀ p ≠ ∞, MemLp (K t) p P) ∧
        ∀ t : ℝ≥0, Y t =ᵐ[P] fun ω ↦ Real.exp t * (η ω - K t ω) := by
  obtain ⟨K, hK⟩ := hB.exists_isItoIntegral_of_continuous
    (h := fun s : ℝ≥0 ↦ (s : ℝ) * Real.exp (-s)) (by fun_prop)
  exact ⟨K, hK, fun t _ hp ↦ hB.memLp_of_isItoIntegral hK hp t,
    fun t ↦ (h.snd_ae_eq hB hK).mono fun ω hω ↦ hω t⟩

/-- If the initial values are integrable, then so is `X t`, with mean `eᵗ (E ξ + t E η)`. -/
theorem integrable_and_integral_fst (h : IsSolution ℱ P A B ξ η X Y)
    (hA : IsFilteredPreBrownianReal ℱ A P) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hξ : Integrable ξ P) (hη : Integrable η P) (t : ℝ≥0) :
    Integrable (X t) P ∧ ∫ ω, X t ω ∂P = Real.exp t * (∫ ω, ξ ω ∂P + t * ∫ ω, η ω ∂P) := by
  have := (hA.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨J, G, hJ, hG, hJL, hGL, he⟩ := h.exists_fst_ae_eq hA hB t
  have hJi := memLp_one_iff_integrable.1 (hJL 1 (by simp))
  have hGi := memLp_one_iff_integrable.1 (hGL 1 (by simp))
  have h1 : Integrable (fun ω ↦ ξ ω + t * η ω) P := hξ.add (hη.const_mul _)
  have h2 : Integrable (fun ω ↦ ξ ω + t * η ω + J t ω) P := h1.add hJi
  refine ⟨((h2.add hGi).const_mul _).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_add h2 hGi, integral_add h1 hJi,
    integral_add hξ (hη.const_mul _), integral_const_mul,
    hJ.integral_eq_zero hA (hA.brownianIntegrable_of_isItoIntegral hJ),
    hG.integral_eq_zero hB (hB.brownianIntegrable_of_isItoIntegral hG), add_zero, add_zero]

/-- If `η` is integrable, then so is `Y t`, with mean `eᵗ E η`. -/
theorem integrable_and_integral_snd (h : IsSolution ℱ P A B ξ η X Y)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hη : Integrable η P) (t : ℝ≥0) :
    Integrable (Y t) P ∧ ∫ ω, Y t ω ∂P = Real.exp t * ∫ ω, η ω ∂P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, hK, hKL, he⟩ := h.exists_snd_ae_eq hB
  have hKi := memLp_one_iff_integrable.1 (hKL t 1 (by simp))
  refine ⟨((hη.sub hKi).const_mul _).congr (he t).symm, ?_⟩
  rw [integral_congr_ae (he t), integral_const_mul, integral_sub hη hKi,
    hK.integral_eq_zero hB (hB.brownianIntegrable_of_isItoIntegral hK), sub_zero]

/-- If the initial values are in `Lᵖ` for a finite `p`, then so is `X t`. -/
theorem memLp_fst (h : IsSolution ℱ P A B ξ η X Y)
    (hA : IsFilteredPreBrownianReal ℱ A P) (hB : IsFilteredPreBrownianReal ℱ B P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (hξ : MemLp ξ p P) (hη : MemLp η p P) (t : ℝ≥0) :
    MemLp (X t) p P := by
  obtain ⟨J, G, -, -, hJ, hG, he⟩ := h.exists_fst_ae_eq hA hB t
  exact (((hξ.add (hη.const_mul _)).add (hJ p hp)).add (hG p hp)).const_mul (Real.exp t)
    |>.ae_eq he.symm

/-- If `η` is in `Lᵖ` for a finite `p`, then so is `Y t`. -/
theorem memLp_snd (h : IsSolution ℱ P A B ξ η X Y) (hB : IsFilteredPreBrownianReal ℱ B P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (hη : MemLp η p P) (t : ℝ≥0) : MemLp (Y t) p P := by
  obtain ⟨K, -, hK, he⟩ := h.exists_snd_ae_eq hB
  exact ((hη.sub (hK t p hp)).const_mul (Real.exp t)).ae_eq (he t).symm

/-- **The variance of the first coordinate.** Let `A` and `B` be independent, and let the solution
start at a deterministic point. The variance of `X t` is
`e²ᵗ (∫₀ᵗ (s e⁻ˢ)² ds + ∫₀ᵗ ((1 - s (t - s)) e⁻ˢ)² ds)`. -/
theorem variance_fst {c₁ c₂ : ℝ} (h : IsSolution ℱ P A B (fun _ ↦ c₁) (fun _ ↦ c₂) X Y)
    (hA : IsFilteredPreBrownianReal ℱ A P) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hAB : IndepFun (fun ω t ↦ A t ω) (fun ω t ↦ B t ω) P) (t : ℝ≥0) :
    Var[X t; P] = Real.exp t ^ 2 * ((∫ s in (0 : ℝ)..t, (s * Real.exp (-s)) ^ 2) +
      ∫ s in (0 : ℝ)..t, ((1 - s * (t - s)) * Real.exp (-s)) ^ 2) := by
  have := (hA.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨J, G, hJ, hG, hJL, hGL, he⟩ := h.exists_fst_ae_eq hA hB t
  have hJL := hJL 2 (by simp)
  have hGL := hGL 2 (by simp)
  have he : X t =ᵐ[P] fun ω ↦ Real.exp t * (c₁ + t * c₂ + (J t + G t) ω) :=
    he.mono fun ω hω ↦ by simp [hω, add_assoc]
  rw [variance_congr he, variance_const_mul,
    variance_const_add (hJL.add hGL).aestronglyMeasurable,
    (hA.indepFun_of_isItoIntegral hB hAB hJ hG t t).variance_add hJL hGL,
    ← covariance_self hJL.aemeasurable, ← covariance_self hGL.aemeasurable,
    hA.covariance_of_isItoIntegral hJ hJ, hB.covariance_of_isItoIntegral hG hG, min_self,
    ← integral_coe_timeMeasure, ← integral_coe_timeMeasure]
  simp only [pow_two]

/-- **The variance of the second coordinate.** If `Y` starts at a deterministic point, the
variance of `Y t` is `(e²ᵗ - 2 t² - 2 t - 1) / 4`. -/
theorem variance_snd {c₂ : ℝ} (h : IsSolution ℱ P A B ξ (fun _ ↦ c₂) X Y)
    (hB : IsFilteredPreBrownianReal ℱ B P) (t : ℝ≥0) :
    Var[Y t; P] = (Real.exp (2 * t) - 2 * t ^ 2 - 2 * t - 1) / 4 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, hK, hKL, he⟩ := h.exists_snd_ae_eq hB
  have hKL := hKL t 2 (by simp)
  have he2 (s : ℝ) : (s * Real.exp (-s)) ^ 2 = 4⁻¹ * ((2 * s) ^ 2 * Real.exp (-(2 * s))) := by
    rw [two_mul s, neg_add, Real.exp_add]
    ring
  have hi : ∫ s in (0 : ℝ)..t, (s * Real.exp (-s)) ^ 2 =
      (1 - Real.exp (-(2 * t)) * (2 * t ^ 2 + 2 * t + 1)) / 4 := by
    simp_rw [he2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
      (fun s ↦ s ^ 2 * Real.exp (-s)) two_ne_zero, mul_zero, integral_pow_mul_exp_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, smul_eq_mul]
    push_cast
    ring
  rw [← integral_coe_timeMeasure] at hi
  rw [variance_congr (he t), variance_const_mul, variance_const_sub hKL.aestronglyMeasurable,
    ← covariance_self hKL.aemeasurable, hB.covariance_of_isItoIntegral hK hK, min_self]
  simp only [← pow_two]
  rw [hi, Real.exp_neg, two_mul (t : ℝ), Real.exp_add]
  field_simp
  ring

end IsSolution

/-- **Existence.** Let `A` and `B` be pre-Brownian motions relative to `ℱ`, and let `B` have almost
surely continuous paths. For initial values that are measurable at time `0` there is a solution
whose coordinates are progressive. No moments of the initial values are needed. -/
theorem exists_isSolution (hA : IsFilteredPreBrownianReal ℱ A P)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hη : StronglyMeasurable[ℱ 0] η) :
    ∃ X Y : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ X ∧ IsStronglyProgressive ℱ Y ∧
      IsSolution ℱ P A B ξ η X Y := by
  obtain ⟨A', -, hA'c, hA', hAA'⟩ := hA.exists_isStronglyPredictable_isBrownianReal_ae_eq
  obtain ⟨M, hM⟩ := hA.exists_isItoIntegral_of_continuous NNReal.continuous_coe
  obtain ⟨N, hN⟩ := hB.exists_isItoIntegral_of_continuous NNReal.continuous_coe
  obtain ⟨X, hXp, hXc, hX⟩ := LinearSDE.exists_isStronglyProgressive (W := ![A', B])
    (fun k ↦ by fin_cases k <;> assumption)
    (fun k ↦ by fin_cases k <;> [exact hA'c.cont; exact hBc]) (A := fun _ ↦ 1 + shift)
    (fun _ ↦ continuousOn_const.integrableOn_Icc) (a := 0) (fun T ↦ integrableOn_zero)
    (isItoIntegral_noise hB hBc (hM.congr_integrator fun t ↦ (hAA' t).symm) hN)
    (ξ := fun ω ↦ ![ξ ω, η ω]) (.of_eval fun i ↦ by fin_cases i <;> assumption)
  have hc (i : Fin 2) : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω i :=
    hXc.mono fun ω h ↦ (continuous_apply i).comp h
  refine ⟨fun t ω ↦ X t ω 0, fun t ω ↦ X t ω 1,
    fun T ↦ (continuous_apply 0).comp_stronglyMeasurable (hXp T),
    fun T ↦ (continuous_apply 1).comp_stronglyMeasurable (hXp T), hc 0, hc 1, M, N, hM, hN, ?_⟩
  have hv (v : Fin 2 → ℝ) : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  filter_upwards [hc 0, hc 1, hX] with ω h0 h1 h t
  refine (vector_eq_iff h0 h1 _ _ _ _ _ t).1 ?_
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← hv] using h t

end TauCeti.Examples.LinearSystem
