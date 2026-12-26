/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.NumericalAnalysis.FiniteDifference.Stencil
import Mathlib.Topology.ContinuousMap.Units
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Von Neumann's criterion on `ℓ²(ℤ)`

A two-level finite difference scheme `b uᵏ⁺¹ = a uᵏ` on the line, with stencils
`a b : ℤ →₀ ℂ` acting by `TauCeti.stencilApply a u = j ↦ ∑ₘ aₘ u (j + m)`, is analysed on
square-summable grid functions through the Fourier series isometry `ℓ²(ℤ) ≃ L²(ℝ / 2πℤ)`
(Mathlib's `AddCircle.fourierBasis`). Under it the stencil `a` becomes multiplication by the
continuous function `TauCeti.stencilSymbolCircle a`, the trigonometric polynomial
`x ↦ ∑ₘ aₘ e^(-imx)`, whose value at `x` is the symbol `ρ_a(-x)`. If `ρ_b` has no zero, the step
operator is multiplication by `ρ_a / ρ_b`: it is a contraction when `|ρ_a| ≤ |ρ_b|`, and its powers
grow geometrically on the indicator of an arc where `|ρ_a / ρ_b| > 1` otherwise.

## Main definitions

* `TauCeti.stencilApply a u`: the stencil `a` acting on a grid function `u : ℤ → ℂ`.
* `TauCeti.stencilSymbolCircle a`: the symbol of `a` as a continuous function on `ℝ / Tℤ`.

## Main results

* `TauCeti.fourierBasis_repr_continuousMapMultiplication_stencilSymbolCircle` and
  `TauCeti.stencilApply_eq_fourierBasis_repr`: in the Fourier basis, multiplication by the circle
  symbol of `a` is the stencil `a`.
* `TauCeti.existsUnique_memℓp_stencilApply_eq`: if `ρ_b` has no zero, then `b w = a v` has exactly
  one square-summable solution `w` for each square-summable `v`.
* `TauCeti.tsum_norm_sq_le_of_forall_norm_le`: if moreover `|ρ_a| ≤ |ρ_b|` everywhere, the
  square-summable solutions of the scheme do not increase in `ℓ²` norm.
* `TauCeti.exists_lt_tsum_norm_sq_of_norm_lt`: if `|ρ_b(θ)| < |ρ_a(θ)|` at one `θ`, no bound
  `‖uᵏ‖₂² ≤ K ‖u⁰‖₂²` holds for all square-summable solutions.
* `TauCeti.exists_forall_tsum_le_iff`: **von Neumann's criterion on `ℓ²(ℤ)`**, combining the
  three previous results.

The periodic form of the criterion, on the grid `ZMod N`, is
`TauCeti.exists_forall_norm_pow_le_iff`.

## References

* A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, second
  edition, Cambridge University Press, 2008, Theorem 16.11, p. 375.
-/

public section

open MeasureTheory Real

namespace TauCeti

/-! ### Stencils acting on grid functions on `ℤ` -/

/-- The stencil `a` acting on a grid function `u` on `ℤ`: `j ↦ ∑ₘ aₘ u (j + m)`. -/
def stencilApply (a : ℤ →₀ ℂ) (u : ℤ → ℂ) : ℤ → ℂ :=
  fun j => a.sum fun m c => c * u (j + m)

/-- The value of `stencilApply a u` at `j` is `∑ₘ aₘ u (j + m)`. -/
theorem stencilApply_apply (a : ℤ →₀ ℂ) (u : ℤ → ℂ) (j : ℤ) :
    stencilApply a u j = a.sum fun m c => c * u (j + m) := by
  rw [stencilApply]

/-- The zero stencil sends every grid function to zero. -/
@[simp]
theorem stencilApply_zero_left (u : ℤ → ℂ) : stencilApply 0 u = 0 := by
  ext j
  rw [stencilApply_apply, Finsupp.sum_zero_index, Pi.zero_apply]

/-- The one-point stencil `c δₘ` sends `u` to `j ↦ c u (j + m)`. -/
@[simp]
theorem stencilApply_single (m : ℤ) (c : ℂ) (u : ℤ → ℂ) (j : ℤ) :
    stencilApply (Finsupp.single m c) u j = c * u (j + m) := by
  rw [stencilApply_apply, Finsupp.sum_single_index (zero_mul _)]

/-- `stencilApply` is additive in the stencil. -/
@[simp]
theorem stencilApply_add_left (a b : ℤ →₀ ℂ) (u : ℤ → ℂ) :
    stencilApply (a + b) u = stencilApply a u + stencilApply b u := by
  ext j
  simp only [stencilApply_apply, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-! ### The symbol on the circle -/

variable {T : ℝ}

/-- The symbol of the stencil `a` as a continuous function on the circle `ℝ / Tℤ`: the
trigonometric polynomial `x ↦ ∑ₘ aₘ e^(-2πimx/T)`, whose value at `x` is `ρ_a(-2πx/T)`
(`TauCeti.stencilSymbolCircle_coe`). -/
noncomputable def stencilSymbolCircle (a : ℤ →₀ ℂ) : C(AddCircle T, ℂ) :=
  a.sum fun m c => c • AddCircle.fourier (-m)

/-- The value of the circle symbol of `a` at `x` is `∑ₘ aₘ e_(-m)(x)`. -/
theorem stencilSymbolCircle_apply (a : ℤ →₀ ℂ) (x : AddCircle T) :
    stencilSymbolCircle a x = a.sum fun m c => c * AddCircle.fourier (-m) x := by
  simp [stencilSymbolCircle, Finsupp.sum]

/-- The circle symbol of `a` at the class of `x : ℝ` is the symbol of `a` at `-2πx/T`. -/
@[simp]
theorem stencilSymbolCircle_coe (a : ℤ →₀ ℂ) (x : ℝ) :
    stencilSymbolCircle a (x : AddCircle T) = stencilSymbol a (-(2 * π * x / T)) := by
  rw [stencilSymbolCircle_apply, stencilSymbol_eq_linearCombination,
    Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  rw [AddCircle.fourier_coe_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The circle symbol of the zero stencil is zero. -/
@[simp]
theorem stencilSymbolCircle_zero : stencilSymbolCircle (T := T) 0 = 0 := by
  rw [stencilSymbolCircle, Finsupp.sum_zero_index]

/-- The circle symbol of the one-point stencil `c δₘ` is the Fourier monomial `c e_(-m)`. -/
@[simp]
theorem stencilSymbolCircle_single (m : ℤ) (c : ℂ) :
    stencilSymbolCircle (T := T) (Finsupp.single m c) = c • AddCircle.fourier (-m) := by
  rw [stencilSymbolCircle, Finsupp.sum_single_index (by ext; simp)]

/-- The circle symbol is additive in the stencil. -/
@[simp]
theorem stencilSymbolCircle_add (a b : ℤ →₀ ℂ) :
    stencilSymbolCircle (T := T) (a + b) = stencilSymbolCircle a + stencilSymbolCircle b := by
  ext x
  simp only [FunLike.coe_add, Pi.add_apply, stencilSymbolCircle_apply]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

variable [Fact (0 < T)]

/-- In the Fourier basis of `L²(ℝ / Tℤ)`, multiplication by the circle symbol of `a` acts on the
coefficient sequence as the stencil `a`. -/
theorem fourierBasis_repr_continuousMapMultiplication_stencilSymbolCircle (a : ℤ →₀ ℂ)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) :
    ⇑(AddCircle.fourierBasis.repr
        (continuousMapMultiplication AddCircle.haarAddCircle (stencilSymbolCircle a) f)) =
      stencilApply a ⇑(AddCircle.fourierBasis.repr f) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, stencilApply_add_left]
  | single m c =>
    ext j
    -- Multiplying by `e_(-m)` shifts the Fourier coefficients by `m`.
    rw [stencilApply_single, stencilSymbolCircle_single, map_smul, smul_apply, map_smul,
      smul_apply, AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
      continuousMapMultiplication_apply, Lp.multiplicationOperator_apply,
      fourierCoeff_fourierLp_smul, sub_neg_eq_add, smul_eq_mul]

/-- Under the Fourier series isometry `L²(ℝ / Tℤ) ≃ ℓ²(ℤ)`, the stencil `a` acting on a
square-summable grid function is multiplication by the circle symbol of `a`. -/
theorem stencilApply_eq_fourierBasis_repr (a : ℤ →₀ ℂ) (u : lp (fun _ : ℤ => ℂ) 2) :
    stencilApply a ⇑u = ⇑(AddCircle.fourierBasis.repr
      (continuousMapMultiplication AddCircle.haarAddCircle (stencilSymbolCircle (T := T) a)
        (AddCircle.fourierBasis.repr.symm u))) := by
  rw [fourierBasis_repr_continuousMapMultiplication_stencilSymbolCircle,
    LinearIsometryEquiv.apply_symm_apply]

/-- Two stencil equations `b w = a v` between square-summable grid functions are the same
equation between the corresponding multiplication operators on `L²(ℝ / Tℤ)`. -/
private theorem continuousMapMultiplication_eq_of_stencilApply_eq {a b : ℤ →₀ ℂ}
    {v w : lp (fun _ : ℤ => ℂ) 2} (h : stencilApply b ⇑w = stencilApply a ⇑v) :
    continuousMapMultiplication AddCircle.haarAddCircle (stencilSymbolCircle (T := T) b)
        (AddCircle.fourierBasis.repr.symm w) =
      continuousMapMultiplication AddCircle.haarAddCircle (stencilSymbolCircle (T := T) a)
        (AddCircle.fourierBasis.repr.symm v) := by
  rw [stencilApply_eq_fourierBasis_repr (T := T), stencilApply_eq_fourierBasis_repr (T := T)] at h
  exact AddCircle.fourierBasis.repr.injective (lp.ext h)

/-! ### Von Neumann's criterion -/

section TwoPi

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- On the circle `ℝ / 2πℤ` the circle symbol of `a` at `x` is the symbol of `a` at `-x`. -/
theorem stencilSymbolCircle_coe_two_pi (a : ℤ →₀ ℂ) (x : ℝ) :
    stencilSymbolCircle (T := 2 * π) a (x : AddCircle (2 * π)) = stencilSymbol a (-x) := by
  rw [stencilSymbolCircle_coe, mul_div_cancel_left₀ _ two_pi_pos.ne']

/-- If the symbol of `b` has no zero, the amplification factor `ρ_a / ρ_b` on the circle
`ℝ / 2πℤ` relates the multiplication operators of `a` and `b`, and that of `b` is injective. -/
private theorem exists_stepSymbol (a b : ℤ →₀ ℂ) (hb : ∀ θ : ℝ, stencilSymbol b θ ≠ 0) :
    ∃ r : C(AddCircle (2 * π), ℂ),
      stencilSymbolCircle b * r = stencilSymbolCircle a ∧
      (∀ x : ℝ, ‖r x‖ = ‖stencilSymbol a (-x)‖ / ‖stencilSymbol b (-x)‖) ∧
      Function.Injective (continuousMapMultiplication (E := ℂ)
        (AddCircle.haarAddCircle (T := 2 * π)) (stencilSymbolCircle b)) := by
  have hb' (x : AddCircle (2 * π)) : stencilSymbolCircle b x ≠ 0 := by
    induction x using QuotientAddGroup.induction_on with
    | H θ => simpa only [stencilSymbolCircle_coe_two_pi] using hb (-θ)
  let r : C(AddCircle (2 * π), ℂ) :=
    ⟨fun x => stencilSymbolCircle a x / stencilSymbolCircle b x, by fun_prop (disch := exact hb')⟩
  obtain ⟨β, hβ⟩ := (ContinuousMap.isUnit_iff_forall_ne_zero _).2 hb'
  refine ⟨r, ?_, fun x => ?_, fun f g hfg => ?_⟩
  · ext x
    simp [r, mul_div_cancel₀ _ (hb' x)]
  · simp only [r, ContinuousMap.coe_mk, norm_div, stencilSymbolCircle_coe_two_pi]
  · have h := congrArg (continuousMapMultiplication (E := ℂ)
      (AddCircle.haarAddCircle (T := 2 * π)) (↑β⁻¹ : C(AddCircle (2 * π), ℂ))) hfg
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← hβ, Units.inv_mul, map_one,
      one_apply_eq_self, one_apply_eq_self] at h

/-- **The implicit step on `ℓ²(ℤ)`.** If the symbol of `b` has no zero on the circle, then for
every square-summable `v` there is exactly one square-summable `w` with `b w = a v`. -/
theorem existsUnique_memℓp_stencilApply_eq (a b : ℤ →₀ ℂ) (hb : ∀ θ : ℝ, stencilSymbol b θ ≠ 0)
    (v : ℤ → ℂ) (hv : Memℓp v 2) :
    ∃! w : ℤ → ℂ, Memℓp w 2 ∧ stencilApply b w = stencilApply a v := by
  obtain ⟨r, hr, -, hinj⟩ := exists_stepSymbol a b hb
  let U := (AddCircle.fourierBasis (T := 2 * π)).repr
  let u : lp (fun _ : ℤ => ℂ) 2 := ⟨v, hv⟩
  -- The coercion of the subtype element `u` is `v` by definition.
  have hu : ⇑u = v := rfl
  let w := U (continuousMapMultiplication AddCircle.haarAddCircle r (U.symm u))
  have hw : stencilApply b ⇑w = stencilApply a v := by
    rw [← hu, stencilApply_eq_fourierBasis_repr (T := 2 * π),
      stencilApply_eq_fourierBasis_repr (T := 2 * π), LinearIsometryEquiv.symm_apply_apply,
      ← mul_apply_eq_comp, ← map_mul, hr]
  refine ⟨⇑w, ⟨lp.memℓp w, hw⟩, fun w' ⟨hw', h⟩ => ?_⟩
  let u' : lp (fun _ : ℤ => ℂ) 2 := ⟨w', hw'⟩
  -- As for `u`, the coercion of `u'` is `w'` by definition.
  have hu' : ⇑u' = w' := rfl
  rw [← hu', ← hw] at h
  rw [← hu',
    U.symm.injective (hinj (continuousMapMultiplication_eq_of_stencilApply_eq (T := 2 * π) h))]

/-- **Stability on `ℓ²(ℤ)` under von Neumann's condition.** If the symbol of `b` has no zero and
`|ρ_a| ≤ |ρ_b|` everywhere, then every square-summable solution of `b uᵏ⁺¹ = a uᵏ` has
`‖uᵏ‖₂ ≤ ‖u⁰‖₂` for all `k`. -/
theorem tsum_norm_sq_le_of_forall_norm_le (a b : ℤ →₀ ℂ) (hb : ∀ θ : ℝ, stencilSymbol b θ ≠ 0)
    (hab : ∀ θ : ℝ, ‖stencilSymbol a θ‖ ≤ ‖stencilSymbol b θ‖) {u : ℕ → ℤ → ℂ}
    (hu : ∀ k, Memℓp (u k) 2) (hrec : ∀ k, stencilApply b (u (k + 1)) = stencilApply a (u k))
    (k : ℕ) : ∑' j, ‖u k j‖ ^ 2 ≤ ∑' j, ‖u 0 j‖ ^ 2 := by
  obtain ⟨r, hr, hnorm, hinj⟩ := exists_stepSymbol a b hb
  let U := (AddCircle.fourierBasis (T := 2 * π)).repr
  let v (k : ℕ) : lp (fun _ : ℤ => ℂ) 2 := ⟨u k, hu k⟩
  -- The coercion of the subtype element `v k` is `u k` by definition.
  have hv (k : ℕ) : ⇑(v k) = u k := rfl
  have hr1 (x : AddCircle (2 * π)) : ‖r x‖ ≤ 1 := by
    induction x using QuotientAddGroup.induction_on with
    | H θ => exact (hnorm θ).trans_le (div_le_one_of_le₀ (hab _) (norm_nonneg _))
  have hstep (k : ℕ) : U.symm (v (k + 1)) =
      continuousMapMultiplication AddCircle.haarAddCircle r (U.symm (v k)) := by
    refine hinj ?_
    rw [← mul_apply_eq_comp, ← map_mul, hr]
    exact continuousMapMultiplication_eq_of_stencilApply_eq (by rw [hv, hv, hrec])
  have hle (k : ℕ) : ‖v (k + 1)‖ ≤ ‖v k‖ := by
    rw [← U.symm.norm_map, ← U.symm.norm_map (v k), hstep]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_continuousMapMultiplication _ r (U.symm (v k))] with x hx
    rw [hx, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr1 x)
  have htsum (k : ℕ) : ∑' j, ‖u k j‖ ^ 2 = ‖v k‖ ^ 2 := (lp.hasSum_norm_sq (v k)).tsum_eq
  rw [htsum, htsum]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (antitone_nat_of_succ_le (f := fun k => ‖v k‖) hle (Nat.zero_le k)) 2

/-- **Instability on `ℓ²(ℤ)` beyond von Neumann's condition.** If the symbol of `b` has no zero
and `|ρ_b(θ)| < |ρ_a(θ)|` at some `θ`, then for every `K` the scheme `b uᵏ⁺¹ = a uᵏ` has a
square-summable solution with `‖uᵏ‖₂² > K ‖u⁰‖₂²` for some `k`. -/
theorem exists_lt_tsum_norm_sq_of_norm_lt (a b : ℤ →₀ ℂ) (hb : ∀ θ : ℝ, stencilSymbol b θ ≠ 0)
    {θ : ℝ} (hθ : ‖stencilSymbol b θ‖ < ‖stencilSymbol a θ‖) (K : ℝ) :
    ∃ u : ℕ → ℤ → ℂ, (∀ k, Memℓp (u k) 2) ∧
      (∀ k, stencilApply b (u (k + 1)) = stencilApply a (u k)) ∧
      ∃ k, K * ∑' j, ‖u 0 j‖ ^ 2 < ∑' j, ‖u k j‖ ^ 2 := by
  obtain ⟨r, hr, hnorm, -⟩ := exists_stepSymbol a b hb
  let U := (AddCircle.fourierBasis (T := 2 * π)).repr
  have h1 : 1 < ‖r ((-θ : ℝ) : AddCircle (2 * π))‖ := by
    rw [hnorm, neg_neg]
    exact (one_lt_div (norm_pos_iff.2 (hb θ))).2 hθ
  obtain ⟨q, hq1, hq⟩ := exists_between h1
  -- The initial level is the indicator of the open arc where `|ρ_a / ρ_b| > q`.
  let S := {x : AddCircle (2 * π) | q < ‖r x‖}
  have hSo : IsOpen S := isOpen_lt continuous_const (by fun_prop)
  have hS : AddCircle.haarAddCircle S ≠ 0 := (hSo.measure_pos _ ⟨_, hq⟩).ne'
  let F₀ := indicatorConstLp 2 hSo.measurableSet (measure_ne_top AddCircle.haarAddCircle S) (1 : ℂ)
  let F (k : ℕ) := continuousMapMultiplication AddCircle.haarAddCircle (r ^ k) F₀
  refine ⟨fun k => ⇑(U (F k)), fun k => lp.memℓp (U (F k)), fun k => ?_, ?_⟩
  · rw [stencilApply_eq_fourierBasis_repr (T := 2 * π),
      stencilApply_eq_fourierBasis_repr (T := 2 * π), LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
    simp only [F, ← mul_apply_eq_comp, ← map_mul, pow_succ', ← mul_assoc, hr]
  have hF₀ : 0 < ‖F₀‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hS (measure_ne_top AddCircle.haarAddCircle S)) _
  have hlow (k : ℕ) : q ^ k * ‖F₀‖ ≤ ‖F k‖ := by
    rw [← abs_of_nonneg (pow_nonneg (one_pos.trans hq1).le k), ← Real.norm_eq_abs, ← norm_smul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_smul (q ^ k) F₀, coeFn_continuousMapMultiplication _ (r ^ k) F₀,
      indicatorConstLp_coeFn (p := 2) (hs := hSo.measurableSet) (c := (1 : ℂ))] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, h₃, norm_smul, norm_smul]
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, norm_one, mul_one, Real.norm_eq_abs,
        pow_apply, norm_pow]
      exact pow_le_pow_left₀ (abs_nonneg q) ((abs_of_pos (one_pos.trans hq1)).trans_le hx.le) k
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K (one_lt_pow₀ hq1 two_ne_zero)
  refine ⟨k, ?_⟩
  have hF_zero : F 0 = F₀ := by simp [F]
  simp only [(lp.hasSum_norm_sq _).tsum_eq, LinearIsometryEquiv.norm_map, hF_zero]
  calc K * ‖F₀‖ ^ 2 < (q ^ 2) ^ k * ‖F₀‖ ^ 2 := by gcongr
    _ = (q ^ k * ‖F₀‖) ^ 2 := by ring
    _ ≤ ‖F k‖ ^ 2 := by gcongr; exact hlow k

/-- **Von Neumann's criterion on `ℓ²(ℤ)`.** If the symbol of `b` has no zero on the circle, the
two-level scheme `b uᵏ⁺¹ = a uᵏ` has exactly one square-summable next level for each
square-summable old level, and its square-summable solutions satisfy `‖uᵏ‖₂² ≤ K ‖u⁰‖₂²` for one
`K` and all `k` if and only if `|ρ_a| ≤ |ρ_b|` everywhere; then `K = 1` works. -/
theorem exists_forall_tsum_le_iff (a b : ℤ →₀ ℂ) (hb : ∀ θ : ℝ, stencilSymbol b θ ≠ 0) :
    (∀ v : ℤ → ℂ, Memℓp v 2 → ∃! w : ℤ → ℂ, Memℓp w 2 ∧ stencilApply b w = stencilApply a v) ∧
    ((∃ K : ℝ, ∀ u : ℕ → ℤ → ℂ, (∀ k, Memℓp (u k) 2) →
        (∀ k, stencilApply b (u (k + 1)) = stencilApply a (u k)) →
        ∀ k, ∑' j, ‖u k j‖ ^ 2 ≤ K * ∑' j, ‖u 0 j‖ ^ 2) ↔
      ∀ θ : ℝ, ‖stencilSymbol a θ‖ ≤ ‖stencilSymbol b θ‖) := by
  refine ⟨existsUnique_memℓp_stencilApply_eq a b hb, ⟨fun ⟨K, hK⟩ θ => ?_, fun hab => ?_⟩⟩
  · by_contra! hθ
    obtain ⟨u, hu, hrec, k, hk⟩ := exists_lt_tsum_norm_sq_of_norm_lt a b hb hθ K
    exact (hK u hu hrec k).not_gt hk
  · refine ⟨1, fun u hu hrec k => ?_⟩
    rw [one_mul]
    exact tsum_norm_sq_le_of_forall_norm_le a b hb hab hu hrec k

end TwoPi

end TauCeti
