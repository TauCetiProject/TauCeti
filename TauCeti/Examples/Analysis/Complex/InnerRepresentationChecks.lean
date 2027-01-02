/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Blaschke
public import TauCeti.Analysis.Complex.DeBranges.Phase
public import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct.BoundaryDeriv
import TauCeti.Examples.Analysis.Complex.DeBrangesChecks

/-!
# Checks for the representation of meromorphic inner functions

A meromorphic inner function is `θ = α e^{icz} B(z)` on the upper half-plane, with
`|θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²` at each real `x` at which `θ` is differentiable
(`TauCeti.IsMeromorphicInner.exists_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct`,
`TauCeti.hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct`).

* For `t ≥ 0`, `θ = e^{2itz}`, from `E = e^{-itz}`, has no zeros and `|θ'(x)| = 2t`
  (`TauCeti.Examples.InnerRepresentation.norm_deriv_cexp`).
* For `E = e^{-itz}` and `E = z + i` the derivative `π K(x, x) / |E(x)|²` of the phase is `t` and
  `1 / (1 + x²)` (`TauCeti.Examples.InnerRepresentation.pi_mul_re_deBrangesKernel_cexp_div_norm_sq`,
  `TauCeti.Examples.InnerRepresentation.hasDerivAt_phase_add_I`).
* `θ = b_i b_{2i}`, with `b_l(z) = (z - l) / (z - conj l)`, has
  `|θ'(x)| = 2 / (1 + x²) + 4 / (4 + x²)`
  (`TauCeti.Examples.InnerRepresentation.norm_deriv_sub_I_div_mul_sub_two_mul_I_div`). Here
  `B = -θ`: the normalizing constant of the factor with zero `2i` is `-1`.
* The normalized Blaschke factor with zero `1 + i` has the value `1 / √5 > 0` at `i`
  (`TauCeti.Examples.InnerRepresentation.upperHalfPlaneBlaschkeFactor_one_add_I_I`). So
  `θ = b_{1 + i}` has `c = 0` and `α = (1 + 2i) / √5`, and `|θ'(x)| = 2 / ((x - 1)² + 1)`
  (`TauCeti.Examples.InnerRepresentation.norm_deriv_sub_one_add_I_div_sub_one_sub_I`).
* The Blaschke product `B` with the zeros `√n + i / n`, `n ≥ 1`, is meromorphic inner, with
  `|B'(x)| = ∑ (2 / n) / |x - √n - i / n|²`
  (`TauCeti.Examples.InnerRepresentation.isMeromorphicInner_upperHalfPlaneBlaschkeProduct_sqrtZero`,
  `TauCeti.Examples.InnerRepresentation.hasSum_norm_deriv_upperHalfPlaneBlaschkeProduct_sqrtZero`).
  The sum of the `|√n + i / n|⁻²` diverges
  (`TauCeti.Examples.InnerRepresentation.not_summable_inv_norm_sqrtZero_sq`), but it converges for
  the zeros of an entire function of order at most one. So `B` is not `E# / E` for a
  Hermite–Biehler `E` of order at most one
  (`TauCeti.Examples.InnerRepresentation.not_exists_isHermiteBiehler_orderLE_one_sqrtZero`).
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate Real

namespace TauCeti.Examples.InnerRepresentation

/-- For `θ = e^{2itz}` with `t ≥ 0`, `|θ'(x)| = 2t`. There are no zeros, so `2t` is the constant
`c`. -/
theorem norm_deriv_cexp {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖deriv (fun z ↦ cexp (I * (2 * t : ℝ) * z)) x‖ = 2 * t := by
  have h := hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct
    (a := (Empty.elim : Empty → ℂ)) (α := 1) (c := 2 * t)
    (θ := fun z ↦ cexp (I * (2 * t : ℝ) * z)) (by simp) .of_finite norm_one (by positivity)
    (fun z _ ↦ by simp) (x := x)
    (by rw [range_eq_empty, closure_empty]; exact notMem_empty _) (by fun_prop)
  linarith [h.unique hasSum_empty]

/-- For `E = e^{-itz}`, with phase `ψ(x) = tx`, `ψ'(x) = π K(x, x) / |E(x)|² = t`. For `t ≥ 0`
this is half of `|θ'(x)| = 2t` (`TauCeti.Examples.InnerRepresentation.norm_deriv_cexp`). -/
theorem pi_mul_re_deBrangesKernel_cexp_div_norm_sq (t x : ℝ) :
    π * (deBrangesKernel (fun z ↦ cexp (-I * t * z)) x x).re / ‖cexp (-I * t * x)‖ ^ 2 = t := by
  have h (y : ℝ) : ‖cexp (-I * t * y)‖ = 1 := by simp [norm_exp]
  refine (hasDerivAt_phase (E := fun z ↦ cexp (-I * t * z)) (ψ := fun y ↦ t * y) (by fun_prop)
    (exp_ne_zero _) (by fun_prop) (.of_forall fun y ↦ ?_)).unique
      (by simpa using (hasDerivAt_id x).const_mul t)
  rw [h, ofReal_one, one_mul, ofReal_mul]
  ring_nf

/-- For `E = z + i`, `ψ'(x) = π K(x, x) / |E(x)|² = 1 / (1 + x²)` for every phase `ψ` of `E`. This
is half of `|θ'(x)| = 2 / (1 + x²)`, for `θ = b_i`. -/
theorem hasDerivAt_phase_add_I {ψ : ℝ → ℝ} {x : ℝ} (hψ : ContinuousAt ψ x)
    (h : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) + I = ‖(y : ℂ) + I‖ * cexp (-(I * ψ y))) :
    HasDerivAt ψ (1 / (1 + x ^ 2)) x := by
  have hx : (x : ℂ) + I ≠ 0 := fun h ↦ by simpa using congrArg im h
  have h1 := hasDerivAt_phase (E := fun z ↦ z + I) (by fun_prop) hx hψ h
  have h2 : ‖(x : ℂ) + I‖ ^ 2 = 1 + x ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have h3 : (1 / π : ℂ).re = 1 / π := by rw [← ofReal_one, ← ofReal_div, ofReal_re]
  rwa [DeBranges.deBrangesKernel_add_I, h2, h3, mul_one_div_cancel Real.pi_ne_zero] at h1

/-- For `θ = b_i b_{2i}`, `|θ'(x)| = 2 / (1 + x²) + 4 / (4 + x²)`. -/
theorem norm_deriv_sub_I_div_mul_sub_two_mul_I_div (x : ℝ) :
    ‖deriv (fun z : ℂ ↦ (z - I) / (z + I) * ((z - 2 * I) / (z + 2 * I))) x‖ =
      2 / (1 + x ^ 2) + 4 / (4 + x ^ 2) := by
  set a : Fin 2 → ℂ := ![I, 2 * I]
  have ha (i : Fin 2) : 0 < (a i).im := by fin_cases i <;> simp [a]
  have h2 : 2 * I ≠ I := fun h ↦ by simpa using congrArg im h
  have h3 : (‖(2 * I) ^ 2 + 1‖ : ℂ) / ((2 * I) ^ 2 + 1) = -1 := by
    have h4 : (2 * I) ^ 2 + 1 = -3 := by rw [mul_pow, I_sq]; norm_num
    rw [h4, norm_neg, norm_ofNat]
    norm_num
  have h1 (y : ℝ) (hy : 0 < y) : (x : ℂ) + y * I ≠ 0 := fun h ↦
    hy.ne' (by simpa using congrArg im h)
  have hx1 : (x : ℂ) + I ≠ 0 := by simpa using h1 1 one_pos
  have hx2 : (x : ℂ) + 2 * I ≠ 0 := by simpa using h1 2 two_pos
  have h := hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct
    (a := a) (α := -1) (c := 0)
    (θ := fun z : ℂ ↦ (z - I) / (z + I) * ((z - 2 * I) / (z + 2 * I))) ha .of_finite (by simp)
    le_rfl (fun z _ ↦ ?_) (x := x) ?_ ?_
  · rw [sub_zero] at h
    rw [h.unique (hasSum_fintype _), Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, ← normSq_eq_norm_sq, normSq_apply,
      sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, I_re, I_im]
    ring
  · beta_reduce
    rw [upperHalfPlaneBlaschkeProduct_def, tprod_fintype, Fin.prod_univ_two]
    simp [a, upperHalfPlaneBlaschkeFactor_def, h2, h3, conj_ofNat]
  · rw [(finite_range _).isClosed.closure_eq]
    rintro ⟨i, hi⟩
    exact (ha i).ne' (by simpa using congrArg im hi)
  · fun_prop (disch := assumption)

/-- The normalized Blaschke factor with zero `1 + i` has the value `1 / √5` at `i`. -/
theorem upperHalfPlaneBlaschkeFactor_one_add_I_I :
    upperHalfPlaneBlaschkeFactor (1 + I) I = (1 / √5 : ℝ) := by
  have h : ‖(1 : ℂ) + I + I‖ = √5 := by
    rw [norm_def, normSq_apply]
    norm_num
  rw [upperHalfPlaneBlaschkeFactor_I (by simp), h, add_sub_cancel_right, norm_one]

/-- `b_{1 + i} = α B` with `α = (1 + 2i) / √5` and `B` the normalized Blaschke factor with zero
`1 + i`. -/
theorem sub_div_sub_eq_const_mul_upperHalfPlaneBlaschkeFactor_one_add_I (z : ℂ) :
    (z - (1 + I)) / (z - (1 - I)) =
      (1 + 2 * I) / (√5 : ℝ) * upperHalfPlaneBlaschkeFactor (1 + I) z := by
  have h1 : (1 + I) ^ 2 + 1 = 1 + 2 * I := by linear_combination I_sq
  have h2 : ‖(1 : ℂ) + 2 * I‖ = √5 := by
    rw [norm_def, normSq_apply]
    norm_num
  have h3 : (1 : ℂ) + 2 * I ≠ 0 := norm_ne_zero_iff.1 (by rw [h2]; positivity)
  have h4 : ((√5 : ℝ) : ℂ) ≠ 0 := by norm_num
  rw [upperHalfPlaneBlaschkeFactor_def, ite_eq_right (by simp), h1, h2, map_add, map_one, conj_I,
    ← sub_eq_add_neg]
  by_cases h5 : z - (1 - I) = 0
  · simp [h5]
  · field_simp
    rw [mul_comm I, mul_div_cancel_right₀ _ h3]

/-- For `θ = b_{1 + i}`, `|θ'(x)| = 2 / ((x - 1)² + 1)`. -/
theorem norm_deriv_sub_one_add_I_div_sub_one_sub_I (x : ℝ) :
    ‖deriv (fun z : ℂ ↦ (z - (1 + I)) / (z - (1 - I))) x‖ = 2 / ((x - 1) ^ 2 + 1) := by
  have hx : (x : ℂ) - (1 - I) ≠ 0 := fun h ↦ by simpa using congrArg im h
  have h := hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct
    (a := fun _ : Unit ↦ 1 + I)
    (α := (1 + 2 * I) / (√5 : ℝ)) (c := 0) (θ := fun z : ℂ ↦ (z - (1 + I)) / (z - (1 - I)))
    (by simp) .of_finite ?_ le_rfl (fun z _ ↦ ?_) (x := x) ?_ ?_
  · rw [sub_zero] at h
    rw [h.unique (hasSum_fintype _), Fintype.sum_unique, ← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, one_re, one_im, I_re, I_im]
    ring
  · rw [norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5), norm_def, normSq_apply]
    norm_num
  · simp [sub_div_sub_eq_const_mul_upperHalfPlaneBlaschkeFactor_one_add_I,
      upperHalfPlaneBlaschkeProduct_def]
  · rw [(finite_range _).isClosed.closure_eq]
    rintro ⟨i, hi⟩
    simpa using congrArg im hi
  · fun_prop (disch := assumption)

/-- The points `√(n + 1) + i / (n + 1)`, for `n = 0, 1, 2, …`. -/
noncomputable def sqrtZero (n : ℕ) : ℂ := (√(n + 1) : ℝ) + (1 / (n + 1) : ℝ) * I

/-- The defining formula of the points `√(n + 1) + i / (n + 1)`. -/
theorem sqrtZero_def (n : ℕ) : sqrtZero n = (√(n + 1) : ℝ) + (1 / (n + 1) : ℝ) * I := (rfl)

/-- The real part of the `n`-th point is `√(n + 1)`. -/
@[simp]
theorem sqrtZero_re (n : ℕ) : (sqrtZero n).re = √(n + 1) := by
  rw [sqrtZero_def, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- The imaginary part of the `n`-th point is `1 / (n + 1)`. -/
@[simp]
theorem sqrtZero_im (n : ℕ) : (sqrtZero n).im = 1 / (n + 1) := by
  rw [sqrtZero_def, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

/-- The points `√(n + 1) + i / (n + 1)` are in the upper half-plane. -/
theorem sqrtZero_im_pos (n : ℕ) : 0 < (sqrtZero n).im := by
  rw [sqrtZero_im]
  positivity

/-- `|√(n + 1) + i / (n + 1)|² = n + 1 + 1 / (n + 1)²`. -/
theorem norm_sqrtZero_sq (n : ℕ) : ‖sqrtZero n‖ ^ 2 = n + 1 + (1 / (n + 1)) ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, sqrtZero_re, sqrtZero_im,
    Real.mul_self_sqrt (by positivity)]
  ring

/-- The points `√n + i / n` satisfy the Blaschke condition. -/
theorem summable_im_div_sqrtZero : Summable fun n ↦ (sqrtZero n).im / (1 + ‖sqrtZero n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (sqrtZero_im_pos n).le (by positivity))
    (fun n ↦ ?_) ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))
  rw [norm_sqrtZero_sq, sqrtZero_im, div_div]
  push_cast
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) (sq_nonneg (1 / ((n : ℝ) + 1)))]

/-- The points `√n + i / n` tend to infinity. -/
theorem tendsto_sqrtZero : Tendsto sqrtZero cofinite (cocompact ℂ) := by
  rw [Nat.cofinite_eq_atTop, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun n ↦ ?_) (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using abs_re_le_norm (sqrtZero n)

/-- The Blaschke product with the zeros `√n + i / n`, `n ≥ 1`, is meromorphic inner. -/
theorem isMeromorphicInner_upperHalfPlaneBlaschkeProduct_sqrtZero :
    IsMeromorphicInner (upperHalfPlaneBlaschkeProduct sqrtZero) :=
  isMeromorphicInner_upperHalfPlaneBlaschkeProduct sqrtZero_im_pos summable_im_div_sqrtZero
    tendsto_sqrtZero

/-- For the Blaschke product `B` with the zeros `aₙ = √n + i / n`, `n ≥ 1`, the sum
`∑ 2 Im aₙ / |x - aₙ|²` converges to `|B'(x)|` at every real `x`: the constant `c` is `0`. -/
theorem hasSum_norm_deriv_upperHalfPlaneBlaschkeProduct_sqrtZero (x : ℝ) :
    HasSum (fun n ↦ 2 * (sqrtZero n).im / ‖(x : ℂ) - sqrtZero n‖ ^ 2)
      ‖deriv (upperHalfPlaneBlaschkeProduct sqrtZero) x‖ := by
  have hx : (x : ℂ) ∉ closure (range fun n ↦ conj (sqrtZero n)) :=
    ofReal_notMem_closure_range_conj_of_tendsto_cofinite_cocompact
      (fun n ↦ (sqrtZero_im_pos n).ne') tendsto_sqrtZero x
  simpa using
    hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct
    sqrtZero_im_pos summable_im_div_sqrtZero (α := 1) (c := 0)
    (θ := upperHalfPlaneBlaschkeProduct sqrtZero) norm_one le_rfl (fun z _ ↦ by simp) hx
    (analyticAt_upperHalfPlaneBlaschkeProduct sqrtZero_im_pos summable_im_div_sqrtZero
      hx).differentiableAt

/-- For the points `aₙ = √n + i / n`, `n ≥ 1`, the sum of the `|aₙ|⁻²` diverges. -/
theorem not_summable_inv_norm_sqrtZero_sq : ¬ Summable fun n ↦ (‖sqrtZero n‖ ^ 2)⁻¹ := by
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1
    (h.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_))
  rw [norm_sqrtZero_sq, one_div]
  push_cast
  refine inv_anti₀ (by positivity) ?_
  have h1 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
  linarith

/-- The Blaschke product with the zeros `√n + i / n`, `n ≥ 1`, is not `E# / E` for a Hermite–Biehler
function `E` of order at most one: the `√n - i / n` would be zeros of `E`, and the sum of the
`|a|⁻²` over the zeros `a ≠ 0` of `E` converges. -/
theorem not_exists_isHermiteBiehler_orderLE_one_sqrtZero :
    ¬ ∃ E : ℂ → ℂ, IsHermiteBiehler E ∧ OrderLE E 1 ∧
      EqOn (fun z ↦ conj (E (conj z)) / E z) (upperHalfPlaneBlaschkeProduct sqrtZero)
        UpperHalfPlane.upperHalfPlaneSet := by
  rintro ⟨E, hE, hE1, h⟩
  have h0 (n : ℕ) : E (conj (sqrtZero n)) = 0 := by
    have hn := sqrtZero_im_pos n
    have h1 := h hn
    have h2 := notMem_closure_range_conj_of_im_nonneg (fun i ↦ (sqrtZero_im_pos i).le) hn
    rw [(upperHalfPlaneBlaschkeProduct_eq_zero_iff sqrtZero_im_pos summable_im_div_sqrtZero h2).2
      ⟨n, rfl⟩] at h1
    simpa [hE.ne_zero hn] using h1
  have hord (n : ℕ) : 1 ≤ analyticOrderNatAt E (conj (sqrtZero n)) := by
    have ha : AnalyticOnNhd ℂ E univ := fun z _ ↦ hE.differentiable.analyticAt z
    have htop : analyticOrderAt E (conj (sqrtZero n)) ≠ ⊤ :=
      ha.analyticOrderAt_ne_top_of_exists_ne_zero isPreconnected_univ
        ⟨I, mem_univ _, hE.ne_zero (by simp)⟩ (mem_univ _)
    rw [← ENat.natCast_le_natCast, Nat.cast_analyticOrderNatAt htop, Nat.cast_one,
      Order.one_le_iff_pos, pos_iff_ne_zero, (ha _ (mem_univ _)).analyticOrderAt_ne_zero]
    exact h0 n
  have hne (n : ℕ) : conj (sqrtZero n) ≠ 0 := fun h ↦
    (sqrtZero_im_pos n).ne' (by simpa using congrArg im h)
  have hinj : Function.Injective fun n ↦ (⟨conj (sqrtZero n), hne n⟩ : {a : ℂ // a ≠ 0}) := by
    intro m n hmn
    have h2 := congrArg im ((starRingEnd ℂ).injective (congrArg Subtype.val hmn))
    simpa using h2
  refine not_summable_inv_norm_sqrtZero_sq (((hE1.summable_analyticOrderNatAt_mul_norm_inv_rpow
    hE.differentiable one_lt_two).comp_injective hinj).of_nonneg_of_le (fun n ↦ by positivity)
      fun n ↦ ?_)
  simp only [Function.comp_apply, Real.rpow_two, inv_pow, norm_conj]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hord n)

end TauCeti.Examples.InnerRepresentation
