/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Kernel
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Analysis.SpecialFunctions.Log.DivSub
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
public import Mathlib.Basic.Real.Sign

/-!
# The Hilbert transform

On the real line the Riesz transform in the direction `v`, `R_v = rieszTransform F v`, is `v`
times the **Hilbert transform** `H = R_1`. Its symbol is `ξ ↦ -i v sign ξ`
(`TauCeti.rieszSymbol_real`) and its kernel is `v / (π z)` (`TauCeti.rieszKernel_real`), so off
the support of its argument

`R_v f (x) = (v / π) ∫ f(y) / (x - y) dy`.

The Hilbert transform is the model Calderón–Zygmund operator. This file computes its exact `L²`
norm and its best kernel constant, shows on explicit examples that it is not bounded on `L¹` or on
`L^∞` and that its commutator with `x` is unbounded, and shows that its products with
multiplication operators are not Calderón–Zygmund operators:

* The symbol `-i v sign ξ` is locally constant away from the origin
  (`TauCeti.rieszSymbol_real_eventuallyEq`), so it satisfies Mihlin's condition of every order
  with constant `|v|` (`TauCeti.norm_iteratedFDeriv_rieszSymbol_real_le`); indeed all its
  derivatives of positive order vanish (`TauCeti.iteratedFDeriv_rieszSymbol_real`). On the line the
  Mihlin–Hörmander theorem asks for one derivative, so it applies to `H` directly.
* `H` is an isometry of `L²(ℝ)`, and more generally `‖R_v f‖ = |v| ‖f‖`
  (`TauCeti.norm_rieszTransform_real_apply`). In higher dimensions a single Riesz transform is
  not a multiple of an isometry: only the operator norm `‖R_v‖ = ‖v‖`
  (`TauCeti.norm_rieszTransform`) and the sum `∑ⱼ ‖Rⱼ f‖² = ‖f‖²` survive.
* Two Riesz transforms on the line compose to a scalar, `R_v R_w = -v w`
  (`TauCeti.rieszTransform_real_compL_rieszTransform`), since `R_v = v H`
  (`TauCeti.rieszTransform_real_eq_smul`). In particular `H² = -I`
  (`TauCeti.rieszTransform_one_rieszTransform_one_apply`), which is the one-dimensional case of
  `∑ⱼ Rⱼ² = -I`. It checks the sign conventions: on `ℝ` the identity `∂_v ∂_w u = -R_v R_w Δu`
  of `SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_neg_rieszTransform` reads
  `u'' = -H² u'' = u''`, as it must.
* With smoothness exponent `1`, the kernel `v / (π (x - y))` is a standard kernel with constant `C`
  exactly when `4 |v| / π ≤ C` (`TauCeti.hasStandardKernel_rieszTransform_real_iff`), so the best
  Calderón–Zygmund constant of `H` is `4 / π`
  (`TauCeti.isLeast_hasStandardKernel_rieszTransform_real`). The size estimate alone holds with
  `1 / π`; the smoothness estimate, which bounds the sum of the differences in both variables
  whenever `2 |y - y'| < |x - y|`, forces `4 / π`, approached as `y'` moves towards `x` up to
  distance `|x - y| / 2` from `y`.
* The Hilbert transform of the indicator of an interval `[a, b]` is
  `H 1_{[a, b]} (x) = π⁻¹ log |(x - a) / (x - b)|` off `[a, b]`
  (`TauCeti.ae_rieszTransform_indicatorConstLp_eq_log_smul`). This decays like
  `(b - a) / (π |x|)` at infinity, so it is not integrable
  (`TauCeti.not_integrable_rieszTransform_indicatorConstLp`).
* Hence `R_v` is not bounded on `L¹` for `v ≠ 0`: no estimate `‖R_v f‖₁ ≤ C ‖f‖₁` holds on
  `L² ∩ L¹` (`TauCeti.not_exists_eLpNorm_one_rieszTransform_real_le`). At `p = 1` the weak type
  `(1, 1)` bound, `TauCeti.HasStandardKernel.exists_mul_volume_lt_enorm_le` applied to
  `TauCeti.hasStandardKernel_rieszTransform`, cannot be upgraded to a strong type bound.
  Since `L¹` bounds of multipliers pass to dilation limits of their symbols, neither is any
  multiplier on the line whose symbol tends to `sign ξ` under dilation, for instance the smooth
  symbol `ξ (1 + ξ²)^{-1/2}`
  (`TauCeti.not_exists_eLpNorm_one_fourierMultiplierCLM_le_of_tendsto_sign`).
* Near the endpoint `b` the same logarithm blows up, so `R_v (c 1_{[a, b]})` is not essentially
  bounded for `v ≠ 0`, `a < b` and `c ≠ 0`
  (`TauCeti.eLpNorm_top_rieszTransform_indicatorConstLp_eq_top`), and `R_v` is not bounded on
  `L^∞`: no estimate `‖R_v f‖_∞ ≤ C ‖f‖_∞` holds on `L² ∩ L^∞`
  (`TauCeti.not_exists_eLpNorm_top_rieszTransform_real_le`). At `p = ∞` the substitute is the
  bound into the functions of bounded mean oscillation, `TauCeti.HasStandardKernel.bmoSeminorm_le`
  applied to `TauCeti.hasStandardKernel_rieszTransform`.
* The commutator of `R_v` with multiplication by `x` is constant off the support of its argument:
  if `f` vanishes off a compact set `s`, then `x • R_v f (x) - R_v (x • f) (x) = (v / π) • ∫ f`
  for almost every `x ∉ s`
  (`TauCeti.ae_smul_rieszTransform_sub_rieszTransform_eq_smul_integral`). Hence this commutator
  is not bounded on any `Lᵖ`, `0 < p < ∞`
  (`TauCeti.not_exists_eLpNorm_smul_rieszTransform_sub_rieszTransform_le`). The
  Coifman–Rochberg–Weiss theorem bounds the commutator `[b, R_v]` for `b` of bounded mean
  oscillation, and `x` is not of bounded mean oscillation
  (`ContinuousLinearMap.bmoSeminorm_eq_top`), so the hypothesis on `b` cannot be dropped.

* Multiplying the Hilbert transform by a bounded function leaves the Calderón–Zygmund operators
  unless the function is constant: for `v ≠ 0` and `a ∈ L^∞(ℝ)`, the operator `M_a R_v`,
  `f ↦ a · R_v f`, has a standard kernel if and only if `a` is almost everywhere constant
  (`TauCeti.exists_hasStandardKernel_multiplicationOperator_comp_rieszTransform_iff`), and so has
  `R_v M_a`, `f ↦ R_v (a · f)`, the adjoint of `-M_{conj a} R_v`
  (`TauCeti.exists_hasStandardKernel_rieszTransform_comp_multiplicationOperator_iff`). The kernel
  `a(x) v / (π (x - y))` that `M_a R_v` would have off the diagonal fails the smoothness estimate
  in `x` at large distances unless `a` is constant. So the Calderón–Zygmund operators are closed
  under adjoints and linear combinations, but not under composition with multiplication
  operators.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter II,
  §1 and Chapter III, §1.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 5.1.
* R. R. Coifman, R. Rochberg and G. Weiss, *Factorization theorems for Hardy spaces in several
  variables*, Ann. of Math. **103** (1976), 611–635 (the commutator theorem).
-/

public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory Set

namespace TauCeti

/-! ### The symbol and the kernel on the real line -/

/-- On the real line the constant of the Riesz kernel is `c₁ = Γ(1) / π = π⁻¹`. -/
@[simp]
theorem rieszConst_real : rieszConst ℝ = π⁻¹ := by
  simp [rieszConst_def]

/-- On the real line the Riesz symbol in the direction `v` is `ξ ↦ -i v sign ξ`. For `v = 1` this
is the symbol of the Hilbert transform. -/
@[simp]
theorem rieszSymbol_real (v ξ : ℝ) :
    rieszSymbol v ξ = -Complex.I * ((v * Real.sign ξ : ℝ) : ℂ) := by
  rw [rieszSymbol_apply]
  congr 2
  rcases lt_trichotomy ξ 0 with h | rfl | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
    field_simp [h.ne]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]
    field_simp [h.ne']

/-- Off the origin the indicator of the positive half-line, the symbol of the projection onto
positive frequencies, is `(1 + i (-i sign ξ)) / 2`: half of one plus `i` times the symbol of the
Hilbert transform. -/
theorem indicator_Ioi_eq_inv_two_mul_one_add_I_mul_rieszSymbol {ξ : ℝ} (hξ : ξ ≠ 0) :
    (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) ξ =
      2⁻¹ * (1 + Complex.I * rieszSymbol (1 : ℝ) ξ) := by
  rw [rieszSymbol_real]
  rcases hξ.lt_or_gt with hξ | hξ
  · simp [indicator_of_notMem (notMem_Ioi.2 hξ.le), Real.sign_of_neg hξ]
  · simp [indicator_of_mem (mem_Ioi.2 hξ), Real.sign_of_pos hξ]
    norm_num

/-- On the real line the Riesz kernel in the direction `v` is `z ↦ v / (π z)`. For `v = 1` this is
the kernel of the Hilbert transform. -/
@[simp]
theorem rieszKernel_real (v z : ℝ) : rieszKernel v z = v / (π * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [rieszKernel_apply, rieszConst_real]
  simp
  field_simp

open Filter Topology in
/-- Away from the origin the Riesz symbol on the real line, `ξ ↦ -i v sign ξ`, is locally
constant. -/
theorem rieszSymbol_real_eventuallyEq (v : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    rieszSymbol v =ᶠ[𝓝 ξ] fun _ ↦ rieszSymbol v ξ := by
  rcases hξ.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with η hη
    simp [Real.sign_of_neg hη, Real.sign_of_neg h]
  · filter_upwards [Ioi_mem_nhds h] with η hη
    simp [Real.sign_of_pos hη, Real.sign_of_pos h]

open Filter Topology in
/-- The Riesz symbol on the real line has derivative zero everywhere: away from the origin it is
locally constant, and at the origin it is not differentiable unless `v = 0`, since it jumps from
`i v` to `-i v`. -/
theorem fderiv_rieszSymbol_real (v ξ : ℝ) : fderiv ℝ (rieszSymbol v) ξ = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [funext (rieszSymbol_zero_left (E := ℝ))]
    refine fderiv_zero_of_not_differentiableAt fun hd ↦ hv ?_
    -- On `(0, ∞)` the symbol is the constant `-i v`; continuity at `0` forces `-i v = 0`.
    have hconst : Tendsto (rieszSymbol v) (𝓝[>] 0) (𝓝 (-Complex.I * (v : ℂ))) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by
        simp [Real.sign_of_pos hη])
    have h0 := tendsto_nhds_unique hconst
      (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using h0
  · rw [(rieszSymbol_real_eventuallyEq v hξ).fderiv_eq, fderiv_const_apply]

/-- Every derivative of positive order of the Riesz symbol on the real line vanishes. -/
theorem iteratedFDeriv_rieszSymbol_real (v : ℝ) {k : ℕ} (hk : k ≠ 0) :
    iteratedFDeriv ℝ k (rieszSymbol v) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  ext1 ξ
  rw [iteratedFDeriv_succ_eq_comp_right, funext (fderiv_rieszSymbol_real v),
    Function.comp_apply]
  simpa using (continuousMultilinearCurryRightEquiv' ℝ j ℝ ℂ).symm.map_zero

/-- **Mihlin's condition for the Hilbert transform.** The symbol `ξ ↦ -i v sign ξ` of `R_v` on the
real line satisfies Mihlin's condition of every order with constant `|v|`:
`‖D^k m ξ‖ ≤ |v| / |ξ| ^ k` for every `k` and every `ξ`. On the line the Mihlin–Hörmander theorem
`TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le` needs these bounds only
up to order `⌊1/2⌋ + 1 = 1`, and the symbol `sign ξ` meets them because it is locally constant
away from the origin. The symbol `ξ` fails them already at order `0`, being unbounded, matching
that `d/dx` is bounded on no `Lᵖ` (`TauCeti.not_exists_eLpNorm_deriv_le_const_mul_eLpNorm`). -/
theorem norm_iteratedFDeriv_rieszSymbol_real_le (v : ℝ) (k : ℕ) (ξ : ℝ) :
    ‖iteratedFDeriv ℝ k (rieszSymbol v) ξ‖ ≤ ‖v‖ / ‖ξ‖ ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [norm_iteratedFDeriv_zero, pow_zero, div_one]
    exact norm_rieszSymbol_le v ξ
  · rw [iteratedFDeriv_rieszSymbol_real v hk, Pi.zero_apply, norm_zero]
    positivity

/-! ### The Hilbert transform is an isometry of `L²` -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- On the real line the direction `v` is the scalar multiple `v • 1` of the unit direction, so
`R_v = v H` with `H = R_1` the Hilbert transform. -/
theorem rieszTransform_real_eq_smul (v : ℝ) :
    rieszTransform F v = (v : ℂ) • rieszTransform F (1 : ℝ) := by
  simpa using rieszTransform_smul (F := F) v (1 : ℝ)

/-- On the real line the Riesz transform in the direction `v` scales the `L²` norm by `|v|`:
`‖R_v f‖ = |v| ‖f‖`. In particular the Hilbert transform `R_1` is an isometry of `L²(ℝ)`. -/
@[simp]
theorem norm_rieszTransform_real_apply (v : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    ‖rieszTransform F v f‖ = |v| * ‖f‖ := by
  have h1 : ‖rieszTransform F (1 : ℝ) f‖ = ‖f‖ := by
    have := sum_norm_rieszTransform_apply_sq (F := F) (OrthonormalBasis.singleton (Fin 1) ℝ) f
    simp only [Finset.univ_unique, Finset.sum_singleton, OrthonormalBasis.singleton_apply] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  rw [rieszTransform_real_eq_smul, smul_apply, norm_smul, h1]
  simp

/-! ### The square of the Hilbert transform -/

/-- **Riesz transforms on the line compose to a scalar.** On the real line
`R_v R_w = -v w`, the one-dimensional case of `R_v R_w = -∂_v ∂_w Δ⁻¹`
(`TauCeti.rieszTransform_compL_rieszTransform`), where `∂_v ∂_w Δ⁻¹` has symbol
`v w ξ² / ξ² = v w` for `ξ ≠ 0`. -/
@[simp]
theorem rieszTransform_real_compL_rieszTransform (v w : ℝ) :
    rieszTransform F v ∘L rieszTransform F w =
      -((v * w) • ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ))) := by
  have h1 : rieszTransform F (1 : ℝ) ∘L rieszTransform F (1 : ℝ) =
      -ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) := by
    simpa using sum_rieszTransform_compL_rieszTransform (F := F)
      (OrthonormalBasis.singleton (Fin 1) ℝ)
  simp only [rieszTransform_real_eq_smul v, rieszTransform_real_eq_smul w,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h1, smul_neg]
  module

/-- On the real line `R_v (R_w f) = -v w f`. -/
@[simp]
theorem rieszTransform_real_rieszTransform_apply (v w : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    rieszTransform F v (rieszTransform F w f) = -((v * w) • f) := by
  rw [← ContinuousLinearMap.comp_apply, rieszTransform_real_compL_rieszTransform]
  simp

/-- **The square of the Hilbert transform is `-I`.** On the real line the Hilbert transform
`H = R_1` satisfies `H (H f) = -f` for every `f ∈ L²(ℝ)`. -/
theorem rieszTransform_one_rieszTransform_one_apply (f : Lp F 2 (volume : Measure ℝ)) :
    rieszTransform F (1 : ℝ) (rieszTransform F (1 : ℝ) f) = -f := by
  simp

/-! ### The sharp kernel constant -/

/-- The two smoothness differences of the kernel `v / (π (x - y))` of `R_v` have the same size, and
their sum is `2 |v| |y - y'| / (π |x - y| |x - y'|)`. -/
private theorem norm_rieszKernel_real_sub_add_norm_rieszKernel_real_sub (v : ℝ) {x y y' : ℝ}
    (hy : x ≠ y) (hy' : x ≠ y') :
    ‖(rieszKernel v (x - y) : ℂ) - (rieszKernel v (x - y') : ℂ)‖ +
        ‖(rieszKernel v (y - x) : ℂ) - (rieszKernel v (y' - x) : ℂ)‖ =
      2 * |v| * |y - y'| / (π * (|x - y| * |x - y'|)) := by
  have h₁ : x - y ≠ 0 := sub_ne_zero.2 hy
  have h₂ : x - y' ≠ 0 := sub_ne_zero.2 hy'
  have h₃ : y - x ≠ 0 := sub_ne_zero.2 hy.symm
  have h₄ : y' - x ≠ 0 := sub_ne_zero.2 hy'.symm
  have e₁ : v / (π * (x - y)) - v / (π * (x - y')) = v * (y - y') / (π * ((x - y) * (x - y'))) := by
    field_simp
    ring
  have e₂ : v / (π * (y - x)) - v / (π * (y' - x)) =
      -(v * (y - y') / (π * ((x - y) * (x - y')))) := by
    field_simp
    ring
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, rieszKernel_real]
  rw [e₁, e₂]
  simp [abs_div, abs_mul, abs_of_pos Real.pi_pos]
  ring

/-- The smoothness estimate for the kernel `v / (π (x - y))` of `R_v`: the sum of the two
differences is at most `(4 |v| / π) |y - y'| / |x - y| ^ 2` whenever `2 |y - y'| < |x - y|`. -/
private theorem norm_rieszKernel_real_sub_add_norm_rieszKernel_real_sub_le (v : ℝ) {x y y' : ℝ}
    (hy : 2 * |y - y'| < |x - y|) :
    ‖(rieszKernel v (x - y) : ℂ) - (rieszKernel v (x - y') : ℂ)‖ +
        ‖(rieszKernel v (y - x) : ℂ) - (rieszKernel v (y' - x) : ℂ)‖ ≤
      4 * |v| / π * |y - y'| / |x - y| ^ 2 := by
  have hπ := Real.pi_pos
  have hd : 0 < |x - y| := (by positivity : (0 : ℝ) ≤ 2 * |y - y'|).trans_lt hy
  -- `|x - y'| ≥ |x - y| - |y - y'| > |x - y| / 2`.
  have hd' : |x - y| < 2 * |x - y'| := by
    have := abs_sub_le x y' y
    rw [abs_sub_comm y' y] at this
    linarith
  rw [norm_rieszKernel_real_sub_add_norm_rieszKernel_real_sub v
      (sub_ne_zero.1 (abs_pos.1 hd)) (sub_ne_zero.1 (abs_pos.1 (by linarith))),
    div_le_div_iff₀ (mul_pos hπ (mul_pos hd (by linarith))) (pow_pos hd 2)]
  calc 2 * |v| * |y - y'| * |x - y| ^ 2 = |y - y'| * |x - y| * (2 * |v| * |x - y|) := by ring
    _ ≤ |y - y'| * |x - y| * (4 * |v| * |x - y'|) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hd'.le (abs_nonneg v)])
        (by positivity)
    _ = 4 * |v| / π * |y - y'| * (π * (|x - y| * |x - y'|)) := by field_simp

open Filter Topology in
/-- The constant `4 |v| / π` in the smoothness estimate for the kernel `v / (π (x - y))` cannot be
lowered: at `x = 0`, `y = 1` and `y' = 1 - t` the estimate reads `2 |v| / π ≤ C (1 - t)` for
`0 < t < 1 / 2`, and `t` can tend to `1 / 2`. -/
private theorem le_of_forall_norm_rieszKernel_real_sub_add_norm_rieszKernel_real_sub_le (v : ℝ)
    {C : ℝ} (h : ∀ x y y' : ℝ, 2 * |y - y'| < |x - y| →
      ‖(rieszKernel v (x - y) : ℂ) - (rieszKernel v (x - y') : ℂ)‖ +
          ‖(rieszKernel v (y - x) : ℂ) - (rieszKernel v (y' - x) : ℂ)‖ ≤
        C * |y - y'| / |x - y| ^ 2) :
    4 * |v| / π ≤ C := by
  have hπ := Real.pi_pos
  have key : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), 2 * |v| / π ≤ C * (1 - t) := by
    rintro t ⟨ht₀, ht₁⟩
    have hle := h 0 1 (1 - t) (by norm_num [abs_of_pos ht₀]; linarith)
    rw [norm_rieszKernel_real_sub_add_norm_rieszKernel_real_sub v (by norm_num) (by linarith)]
      at hle
    norm_num [abs_of_pos ht₀, abs_of_neg (by linarith : t - 1 < 0)] at hle
    rw [div_le_iff₀ hπ]
    rw [div_le_iff₀ (mul_pos hπ (by linarith))] at hle
    nlinarith
  have hlim : Tendsto (fun t : ℝ ↦ C * (1 - t)) (𝓝[<] (1 / 2)) (𝓝 (C * (1 - 1 / 2))) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto _)
  have := ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num)) key)
  linarith [show 4 * |v| / π = 2 * (2 * |v| / π) by ring]

/-- **The Calderón–Zygmund constant of the Hilbert transform.** With smoothness exponent `1`, the
kernel `v / (π (x - y))` of the Riesz transform `R_v` on the real line is a standard kernel with
constant `C` exactly when `4 |v| / π ≤ C`. For the Hilbert transform `H = R_1` the best constant is
`4 / π`.

The size estimate alone, `|v| / (π |x - y|) ≤ C / |x - y|`, only needs `|v| / π ≤ C`. The
smoothness estimate needs `4 |v| / π`: the sum of the two differences is
`2 |v| |y - y'| / (π |x - y| |x - y'|)`, and as `y'` approaches the point between `y` and `x` at
distance `|x - y| / 2` from `y`, the factor `|x - y'|` approaches `|x - y| / 2`. -/
theorem hasStandardKernel_rieszTransform_real_iff (v : ℝ) {C : ℝ≥0} :
    HasStandardKernel (rieszTransform F v) (fun x y ↦ (rieszKernel v (x - y) : ℂ)) C 1 ↔
      4 * |v| / π ≤ C := by
  -- On the line the right side of the smoothness estimate is `C |y - y'| / |x - y| ^ 2`.
  have hdim : ∀ x y y' : ℝ, (C : ℝ) * dist y y' ^ (1 : ℝ) /
      dist x y ^ ((Module.finrank ℝ ℝ : ℝ) + 1) = C * |y - y'| / |x - y| ^ 2 := by
    intro x y y'
    norm_num [Real.dist_eq]
  refine ⟨fun h ↦ le_of_forall_norm_rieszKernel_real_sub_add_norm_rieszKernel_real_sub_le v
    fun x y y' hy ↦ ?_, fun hC ↦ ⟨⟨one_pos, fun x y _ ↦ ?_, fun x y y' hy ↦ ?_⟩,
      (hasStandardKernel_rieszTransform (F := F) v).ae_apply_eq_integral⟩⟩
  · rw [← hdim]
    exact h.norm_sub_add_norm_sub_le x y y' (by rwa [Real.dist_eq, Real.dist_eq])
  · -- The size estimate holds with `|v| / π ≤ 4 |v| / π`.
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one, Real.dist_eq, Complex.norm_real,
      Real.norm_eq_abs,
      rieszKernel_real, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    have hv : |v| / π ≤ C := le_trans (by gcongr; linarith [abs_nonneg v]) hC
    calc |v| / (π * |x - y|) = |v| / π / |x - y| := by ring
      _ ≤ C / |x - y| := by gcongr
  · rw [Real.dist_eq, Real.dist_eq] at hy
    rw [hdim]
    refine (norm_rieszKernel_real_sub_add_norm_rieszKernel_real_sub_le v hy).trans ?_
    gcongr

/-- The best Calderón–Zygmund constant of the Riesz transform `R_v` on the real line with
smoothness exponent `1` is `4 |v| / π`; for the Hilbert transform it is `4 / π`. -/
theorem isLeast_hasStandardKernel_rieszTransform_real (v : ℝ) :
    IsLeast {C : ℝ≥0 |
        HasStandardKernel (rieszTransform F v) (fun x y ↦ (rieszKernel v (x - y) : ℂ)) C 1}
      (4 * |v| / π).toNNReal :=
  ⟨(hasStandardKernel_rieszTransform_real_iff v).2 (Real.le_coe_toNNReal _),
    fun _ hC ↦ Real.toNNReal_le_iff_le_coe.2 ((hasStandardKernel_rieszTransform_real_iff v).1 hC)⟩

/-! ### The Hilbert transform of an interval -/

/-- **The Hilbert transform of an interval.** On the real line, the Riesz transform in the
direction `v` of `c` times the indicator of `[a, b]` is

`R_v (c 1_{[a, b]}) (x) = (v / π) log |(x - a) / (x - b)| · c`

for almost every `x ∉ [a, b]`. (`Real.log` takes the logarithm of the absolute value.) -/
theorem ae_rieszTransform_indicatorConstLp_eq_log_smul (v : ℝ) {a b : ℝ} (hab : a ≤ b)
    (c : F) :
    ∀ᵐ x, x ∉ Icc a b →
      rieszTransform F v
          (indicatorConstLp (s := Icc a b) 2 measurableSet_Icc measure_Icc_lt_top.ne c) x =
        (v / π * Real.log ((x - a) / (x - b))) • c := by
  set f : Lp F 2 (volume : Measure ℝ) :=
    indicatorConstLp (s := Icc a b) 2 measurableSet_Icc measure_Icc_lt_top.ne c
  have hf : (f : ℝ → F) =ᵐ[volume] (Icc a b).indicator fun _ ↦ c := indicatorConstLp_coeFn
  have hf0 : ∀ᵐ x, x ∉ Icc a b → f x = 0 := by
    filter_upwards [hf] with x hx hxs
    rw [hx, indicator_of_notMem hxs]
  filter_upwards [ae_rieszTransform_eq_integral v f isCompact_Icc hf0] with x hx hxs
  rw [hx hxs, integral_congr_ae (hf.mono fun y hy ↦ by rw [hy])]
  rw [← indicator_smul (Icc a b) (fun y ↦ rieszKernel v (x - y)) fun _ ↦ c,
    integral_indicator measurableSet_Icc, integral_smul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  congr 1
  simp_rw [rieszKernel_real, div_eq_mul_inv v, mul_inv, ← mul_assoc]
  -- `∫_a^b (x - y)⁻¹ dy = ∫_{x - b}^{x - a} u⁻¹ du`, and `0 ∉ [x - b, x - a]` since `x ∉ [a, b]`.
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (·⁻¹),
    integral_inv]
  rw [uIcc_of_le (by linarith)]
  exact fun h ↦ hxs ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **The Hilbert transform of an interval is not integrable.** On the real line, for `v ≠ 0`,
`a < b` and `c ≠ 0`, the Riesz transform `R_v (c 1_{[a, b]})` is not integrable: for large `x` its
norm is at least `|v| (b - a) ‖c‖ / (2 π x)`. -/
theorem not_integrable_rieszTransform_indicatorConstLp {v : ℝ} (hv : v ≠ 0) {a b : ℝ}
    (hab : a < b) {c : F} (hc : c ≠ 0) :
    ¬ Integrable (rieszTransform F v
      (indicatorConstLp (s := Icc a b) 2 measurableSet_Icc measure_Icc_lt_top.ne c)) := by
  intro hint
  set g := rieszTransform F v
    (indicatorConstLp (s := Icc a b) 2 measurableSet_Icc measure_Icc_lt_top.ne c)
  set m := max b |a|
  set C := |v| * (b - a) * ‖c‖ / (2 * π)
  have hC : 0 < C := by
    have := norm_pos_iff.2 hc
    have := abs_pos.2 hv
    have : 0 < b - a := sub_pos.2 hab
    positivity
  refine not_integrableOn_Ioi_inv (a := m) ((hint.norm.const_mul C⁻¹).integrableOn.mono'
    measurable_inv.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_of_ae
      (ae_rieszTransform_indicatorConstLp_eq_log_smul (F := F) v hab.le c),
    ae_restrict_mem measurableSet_Ioi] with x hx hxm
  have hxm : m < x := hxm
  have hxb : b < x := (le_max_left _ _).trans_lt hxm
  have hax : |a| < x := (le_max_right _ _).trans_lt hxm
  have hx0 : 0 < x := (abs_nonneg a).trans_lt hax
  have hxs : x ∉ Icc a b := fun h ↦ hxb.not_ge h.2
  -- For `x > max b |a|`, `log ((x - a) / (x - b)) ≥ (b - a) / (x - a) ≥ (b - a) / (2 x)`.
  have hlog : (b - a) / (2 * x) ≤ Real.log ((x - a) / (x - b)) :=
    calc (b - a) / (2 * x) ≤ (b - a) / (x - a) := by gcongr <;> linarith [neg_abs_le a]
      _ ≤ _ := Real.sub_div_sub_le_log_div_sub (by linarith [neg_abs_le a]) hxb
  have hlog0 : 0 ≤ Real.log ((x - a) / (x - b)) :=
    (div_nonneg (by linarith) (by linarith)).trans hlog
  have hg : ‖g x‖ = |v| / π * Real.log ((x - a) / (x - b)) * ‖c‖ := by
    rw [hx hxs, norm_smul]
    simp [abs_of_nonneg hlog0, abs_of_pos Real.pi_pos]
  rw [hg, norm_inv, Real.norm_of_nonneg hx0.le, le_inv_mul_iff₀ hC]
  calc C * x⁻¹ = |v| / π * ((b - a) / (2 * x)) * ‖c‖ := by
        simp only [C]; field_simp
    _ ≤ |v| / π * Real.log ((x - a) / (x - b)) * ‖c‖ := by gcongr

/-- **The Hilbert transform is not bounded on `L¹`.** On the real line, for `v ≠ 0` and nonzero
`F`, there is no constant `C` with `‖R_v f‖₁ ≤ C ‖f‖₁` for every `f ∈ L²`: the indicator of
`[0, 1]` is integrable while its Riesz transform is not. The weak type `(1, 1)` bound
(`TauCeti.HasStandardKernel.exists_mul_volume_lt_enorm_le` applied to
`TauCeti.hasStandardKernel_rieszTransform`) is the substitute at this endpoint. -/
theorem not_exists_eLpNorm_one_rieszTransform_real_le [Nontrivial F] {v : ℝ} (hv : v ≠ 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (rieszTransform F v f) 1 volume ≤ C * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  set f : Lp F 2 (volume : Measure ℝ) :=
    indicatorConstLp (s := Icc 0 1) 2 measurableSet_Icc measure_Icc_lt_top.ne c
  have hf : eLpNorm f 1 volume < ∞ := by
    rw [eLpNorm_congr_ae indicatorConstLp_coeFn]
    exact (memLp_indicator_const 1 measurableSet_Icc.nullMeasurableSet c
      (Or.inr measure_Icc_lt_top.ne)).eLpNorm_lt_top
  exact not_integrable_rieszTransform_indicatorConstLp hv zero_lt_one hc
    (memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      ((hC f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf))))

open Filter Topology in
/-- **Multipliers asymptotic to the Hilbert transform are not bounded on `L¹`.** On the real line
let `m = ψ` almost everywhere, and let the dilated symbols `ψ (c n • ·)`, `c n > 0`, converge almost
everywhere to `sign`, the symbol of `i H`. Then there is no constant `C` with
`‖T_m f‖₁ ≤ C ‖f‖₁` for every `f ∈ L²`, for nonzero `F`: such a bound would pass to the limit
symbol (`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul`) and bound the
Hilbert transform on `L¹`. This applies to smooth symbols such as `ξ (1 + ξ²)^{-1/2}`, which agree
with `sign ξ` only asymptotically as `|ξ| → ∞`. -/
theorem not_exists_eLpNorm_one_fourierMultiplierCLM_le_of_tendsto_sign [Nontrivial F]
    {m : Lp ℂ ∞ (volume : Measure ℝ)} {ψ : ℝ → ℂ} (hψ : m =ᵐ[volume] ψ) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n)
    (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ ψ (c n • ξ)) atTop (𝓝 (Real.sign ξ : ℂ))) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (Lp.fourierMultiplierCLM F m f) 1 volume ≤ C * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  refine not_exists_eLpNorm_one_rieszTransform_real_le (F := F) one_ne_zero ⟨C, fun f ↦ ?_⟩
  -- The limit symbol `sign ξ = i (-i sign ξ)` is `i` times the symbol of `H`.
  have h := Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul
    (m₀ := Complex.I • rieszSymbolLp (1 : ℝ)) hψ hc (by
      filter_upwards [hlim, Lp.coeFn_smul Complex.I (rieszSymbolLp (1 : ℝ)),
        coeFn_rieszSymbolLp (1 : ℝ)] with ξ h₁ h₂ h₃
      simp only [h₂, h₃, Pi.smul_apply, rieszSymbol_real, smul_eq_mul]
      convert h₁ using 2
      push_cast
      linear_combination (-(Real.sign ξ : ℂ)) * Complex.I_sq) hC f
  -- `‖i g‖₁ = ‖g‖₁`.
  simpa [Lp.fourierMultiplierCLM_smul, ← rieszTransform_def,
    eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, eNorm_eq_nnNorm] using h

open Filter Topology in
/-- **The Hilbert transform of an interval is unbounded.** On the real line, for `v ≠ 0`, `a < b`
and `c ≠ 0`, the Riesz transform `R_v (c 1_{[a, b]})` is not essentially bounded: just to the
right of `b` its norm is `(|v| / π) log ((x - a) / (x - b)) ‖c‖`, which tends to `∞` as `x → b`. -/
theorem eLpNorm_top_rieszTransform_indicatorConstLp_eq_top {v : ℝ} (hv : v ≠ 0) {a b : ℝ}
    (hab : a < b) {c : F} (hc : c ≠ 0) :
    eLpNorm (rieszTransform F v
      (indicatorConstLp (s := Icc a b) 2 measurableSet_Icc measure_Icc_lt_top.ne c)) ∞ volume =
      ∞ := by
  set g := rieszTransform F v
    (indicatorConstLp (s := Icc a b) 2 measurableSet_Icc measure_Icc_lt_top.ne c)
  -- The logarithm `log ((x - a) / (x - b))` tends to `∞` as `x → b⁺`, hence so does the norm of
  -- `(v / π * log ((x - a) / (x - b))) • c`, which agrees with `g` almost everywhere on `(b, ∞)`.
  have hnorm : Tendsto (fun x ↦ ‖(v / π * Real.log ((x - a) / (x - b))) • c‖) (𝓝[>] b) atTop := by
    simp_rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact ((tendsto_abs_atTop_atTop.comp
      (Real.tendsto_log_div_sub_nhdsGT_atTop hab)).const_mul_atTop (by positivity)).atTop_mul_const
        (norm_pos_iff.2 hc)
  have hg : ¬ MemLp g ∞ volume := fun hg ↦
    not_memLp_top_of_tendsto_norm_nhdsWithin_atTop isOpen_Ioi (by simp) hnorm <|
      (hg.mono_measure Measure.restrict_le_self).ae_eq <| by
        filter_upwards [ae_restrict_of_ae
            (ae_rieszTransform_indicatorConstLp_eq_log_smul (F := F) v hab.le c),
          ae_restrict_mem measurableSet_Ioi] with x hx hxb
        exact hx fun h ↦ (not_le.2 hxb) h.2
  exact not_lt_top_iff.1 fun h ↦ hg ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 h)

/-- **The Hilbert transform is not bounded on `L^∞`.** On the real line, for `v ≠ 0` and nonzero
`F`, there is no constant `C` with `‖R_v f‖_∞ ≤ C ‖f‖_∞` for every `f ∈ L²`: the indicator of
`[0, 1]` is bounded while its Riesz transform is not. The substitute at this endpoint is the bound
from `L^∞` into the functions of bounded mean oscillation
(`TauCeti.HasStandardKernel.bmoSeminorm_le` applied to `TauCeti.hasStandardKernel_rieszTransform`).
-/
theorem not_exists_eLpNorm_top_rieszTransform_real_le [Nontrivial F] {v : ℝ} (hv : v ≠ 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (rieszTransform F v f) ∞ volume ≤ C * eLpNorm f ∞ volume := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  set f : Lp F 2 (volume : Measure ℝ) :=
    indicatorConstLp (s := Icc 0 1) 2 measurableSet_Icc measure_Icc_lt_top.ne c
  have hf : eLpNorm f ∞ volume < ∞ := by
    rw [eLpNorm_congr_ae indicatorConstLp_coeFn]
    exact (memLp_indicator_const ∞ measurableSet_Icc.nullMeasurableSet c
      (Or.inr measure_Icc_lt_top.ne)).eLpNorm_lt_top
  have h := (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  rw [eLpNorm_top_rieszTransform_indicatorConstLp_eq_top hv zero_lt_one hc] at h
  exact lt_irrefl _ h

/-! ### The commutator with multiplication by `x` -/

/-- **The commutator of the Hilbert transform with `x`.** On the real line let `f ∈ L²` vanish
almost everywhere off a compact set `s`, and let `g ∈ L²` be `x • f`. Off `s` the commutator of
the Riesz transform `R_v` with multiplication by `x` is the constant

`x • R_v f (x) - R_v g (x) = (v / π) • ∫ f`

for almost every `x ∉ s`. -/
theorem ae_smul_rieszTransform_sub_rieszTransform_eq_smul_integral (v : ℝ)
    {f g : Lp F 2 (volume : Measure ℝ)} {s : Set ℝ} (hs : IsCompact s)
    (hf : ∀ᵐ x, x ∉ s → f x = 0) (hg : ∀ᵐ x, g x = x • f x) :
    ∀ᵐ x, x ∉ s → x • rieszTransform F v f x - rieszTransform F v g x = (v / π) • ∫ y, f y := by
  have hg0 : ∀ᵐ x, x ∉ s → g x = 0 := by
    filter_upwards [hf, hg] with x hfx hgx hxs
    rw [hgx, hfx hxs, smul_zero]
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
  have hfi : Integrable f :=
    IntegrableOn.integrable_of_ae_notMem_eq_zero (s := s)
      (((Lp.memLp f).restrict s).integrable one_le_two) hf
  filter_upwards [ae_rieszTransform_eq_integral v f hs hf,
    ae_rieszTransform_eq_integral v g hs hg0] with x hRf hRg hxs
  rw [hRf hxs, hRg hxs]
  have hKf : Integrable fun y ↦ rieszKernel v (x - y) • f y :=
    integrable_rieszKernel_sub_smul_of_notMem v one_le_two (Lp.memLp f) hs hf hxs
  -- Almost everywhere `K(x - y) • g y = x • (K(x - y) • f y) - (v / π) • f y`.
  have hpt : (fun y ↦ rieszKernel v (x - y) • g y) =ᵐ[volume]
      fun y ↦ x • (rieszKernel v (x - y) • f y) - (v / π) • f y := by
    filter_upwards [hf, hg] with y hfy hgy
    rw [hgy]
    by_cases hys : y ∈ s
    · have hxy : x - y ≠ 0 := sub_ne_zero.2 fun h ↦ hxs (h ▸ hys)
      rw [smul_smul, smul_smul, ← sub_smul, rieszKernel_real]
      congr 1
      field_simp
      ring
    · simp [hfy hys]
  have h₁ : Integrable fun y ↦ x • (rieszKernel v (x - y) • f y) := hKf.smul x
  have h₂ : Integrable fun y ↦ (v / π) • f y := hfi.smul (v / π)
  rw [integral_congr_ae hpt, integral_sub h₁ h₂, integral_smul, integral_smul, sub_sub_cancel]

/-- **The commutator of the Hilbert transform with `x` is unbounded.** On the real line, for
`v ≠ 0`, nonzero `F` and `0 < p < ∞`, there is no constant `C` with

`‖x • R_v f - R_v (x • f)‖_p ≤ C ‖f‖_p`

for all `f ∈ L²` with `x • f ∈ L²`. This is consistent with the
Coifman–Rochberg–Weiss theorem `TauCeti.exists_eLpNorm_smul_sub_le_of_norm_sub_le_mul_rpow`, which
bounds `[b, T]` for `b` of bounded mean oscillation, since `x` does not have bounded mean
oscillation (`ContinuousLinearMap.bmoSeminorm_eq_top`). -/
theorem not_exists_eLpNorm_smul_rieszTransform_sub_rieszTransform_le [Nontrivial F] {v : ℝ}
    (hv : v ≠ 0) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ¬ ∃ C : ℝ≥0, ∀ f g : Lp F 2 (volume : Measure ℝ), (∀ᵐ x, g x = x • f x) →
      eLpNorm (fun x ↦ x • rieszTransform F v f x - rieszTransform F v g x) p volume ≤
        C * eLpNorm f p volume := by
  -- Test against `f`, the indicator of `[0, 1]` times `c ≠ 0`: by
  -- `ae_smul_rieszTransform_sub_rieszTransform_eq_smul_integral`, the commutator is the nonzero
  -- constant `(v / π) • c` on `(1, ∞)`, so its `Lᵖ` norm is infinite while `‖f‖_p` is finite.
  rintro ⟨C, hC⟩
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  set f : Lp F 2 (volume : Measure ℝ) :=
    indicatorConstLp (s := Icc 0 1) 2 measurableSet_Icc measure_Icc_lt_top.ne c
  have hf : (f : ℝ → F) =ᵐ[volume] (Icc 0 1).indicator fun _ ↦ c := indicatorConstLp_coeFn
  -- The function `x • f`, bounded by `‖c‖` and supported in `[0, 1]`, is in `L²`.
  have hg : MemLp ((Icc (0 : ℝ) 1).indicator fun x ↦ x • c) 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
    refine MemLp.of_bound (continuous_id.smul continuous_const).aestronglyMeasurable ‖c‖
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg c) hx.2
  have hgf : ∀ᵐ x, hg.toLp _ x = x • f x := by
    filter_upwards [hg.coeFn_toLp, hf] with x hgx hfx
    rw [hgx, hfx]
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  have hint : ∫ y, f y = c := by
    rw [integral_indicatorConstLp, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  set w : F := (v / π) • c
  have hw : w ≠ 0 := smul_ne_zero (div_ne_zero hv Real.pi_ne_zero) hc
  -- On `(1, ∞)` the commutator is the nonzero constant `w`, so its `Lᵖ` norm is infinite.
  have hcomm : ∀ᵐ x ∂volume.restrict (Ioi 1),
      x • rieszTransform F v f x - rieszTransform F v (hg.toLp _) x = w := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_smul_rieszTransform_sub_rieszTransform_eq_smul_integral v isCompact_Icc
      (hf.mono fun x hx hxs ↦ by rw [hx, indicator_of_notMem hxs]) hgf] with x hx hx1
    rw [hx fun h ↦ (not_le.2 (mem_Ioi.1 hx1)) h.2, hint]
  have htop : eLpNorm (fun x ↦ x • rieszTransform F v f x - rieszTransform F v (hg.toLp _) x) p
      volume = ∞ := by
    refine top_le_iff.1 ((le_of_eq ?_).trans
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := Ioi 1))))
    rw [eLpNorm_congr_ae hcomm, eLpNorm_const' w hp0 hp, Measure.restrict_apply_univ,
      Real.volume_Ioi, ENNReal.top_rpow_of_pos (by simp [ENNReal.toReal_pos hp0 hp]),
      ENNReal.mul_top (by simpa using hw)]
  have hfp : eLpNorm f p volume ≠ ∞ := by
    rw [eLpNorm_congr_ae hf]
    exact (memLp_indicator_const p measurableSet_Icc.nullMeasurableSet c
      (Or.inr measure_Icc_lt_top.ne)).eLpNorm_ne_top
  exact (ENNReal.mul_ne_top ENNReal.coe_ne_top hfp) (top_le_iff.1 (htop ▸ hC f _ hgf))

/-! ### Multiplying the Hilbert transform by a bounded function

The Calderón–Zygmund operators are closed under adjoints and linear combinations, but not under
composition with multiplication operators: for `v ≠ 0` and `a ∈ L^∞(ℝ)` the operators `M_a R_v`
and `R_v M_a` have a standard kernel only when `a` is almost everywhere constant. Off the support
of `f = 1_{[2N, 3N]} e`, the operator `M_a R_v` takes the value
`a(x) (v / π) log |(x - 2N) / (x - 3N)| e`, whose logarithm tends to `log (2 / 3)` as `N → ∞`. A
standard kernel `K` of `M_a R_v` would give the value `(∫_{[2N, 3N]} K x y dy) e`, and by the
smoothness estimate in the first variable these integrals at two points `x₁` and `x₂` differ by
`O(N^{-δ})`. So `a(x₁) = a(x₂)`. -/

section Multiplication

open Filter Topology

omit [CompleteSpace F] in
/-- Integrals of a standard kernel on the real line over `[2N, 3N]` in the second variable become
independent of the first variable as `N → ∞`. -/
private theorem HasStandardKernel.tendsto_setIntegral_Icc_sub_setIntegral_Icc
    {T : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ)} {K : ℝ → ℝ → ℂ}
    {C : ℝ≥0} {δ : ℝ} (h : HasStandardKernel T K C δ) (x₁ x₂ : ℝ) :
    Tendsto (fun N : ℝ ↦ (∫ y in Icc (2 * N) (3 * N), K x₁ y) - ∫ y in Icc (2 * N) (3 * N), K x₂ y)
      atTop (𝓝 0) := by
  set m := max |x₁| |x₂|
  have hm₁ : |x₁| ≤ m := le_max_left _ _
  have hm₂ : |x₂| ≤ m := le_max_right _ _
  have hδ := h.exponent_pos
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := C * dist x₁ x₂ ^ δ)).div_atTop (tendsto_rpow_atTop hδ))
  filter_upwards [eventually_gt_atTop (4 * m), eventually_gt_atTop 0] with N hNm hN
  -- Every point of `[2N, 3N]` is at distance at least `N` from `x₁` and from `x₂`.
  have hfar (x : ℝ) (hx : |x| ≤ m) (y : ℝ) (hy : y ∈ Icc (2 * N) (3 * N)) : N ≤ dist y x := by
    rw [Real.dist_eq]
    linarith [hy.1, le_abs_self x, le_abs_self (y - x), abs_nonneg x]
  have hint (x : ℝ) (hx : |x| ≤ m) : IntegrableOn (K x) (Icc (2 * N) (3 * N)) :=
    (h.continuousOn_of_notMem fun hmem ↦ by
      linarith [hfar x hx x hmem, dist_self x]).integrableOn_compact isCompact_Icc
  rw [← integral_sub (hint x₁ hm₁) (hint x₂ hm₂)]
  calc ‖∫ y in Icc (2 * N) (3 * N), (K x₁ y - K x₂ y)‖
      ≤ C * dist x₁ x₂ ^ δ / N ^ (1 + δ) * volume.real (Icc (2 * N) (3 * N)) := by
        refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun y hy ↦ ?_
        have hd := hfar x₁ hm₁ y hy
        have hsep : 2 * dist x₁ x₂ < dist y x₁ := by
          have : dist x₁ x₂ ≤ |x₁| + |x₂| := by rw [Real.dist_eq]; exact abs_sub _ _
          linarith
        have hK := h.norm_sub_add_norm_sub_le y x₁ x₂ hsep
        rw [Module.finrank_self, Nat.cast_one] at hK
        refine (le_add_of_nonneg_left (norm_nonneg _)).trans (hK.trans ?_)
        gcongr
      _ = C * dist x₁ x₂ ^ δ / N ^ δ := by
        rw [Real.volume_real_Icc_of_le (by linarith), Real.rpow_add hN, Real.rpow_one]
        have := (Real.rpow_pos_of_pos hN δ).ne'
        field_simp
        ring

/-- The ratio `(x - 2N) / (x - 3N)` tends to `2 / 3` as `N → ∞`, and so does its logarithm to
`log (2 / 3)`. -/
private theorem tendsto_log_sub_two_mul_div_sub_three_mul (x : ℝ) :
    Tendsto (fun N : ℝ ↦ Real.log ((x - 2 * N) / (x - 3 * N))) atTop (𝓝 (Real.log (2 / 3))) := by
  have h : Tendsto (fun N : ℝ ↦ (x * N⁻¹ - 2) / (x * N⁻¹ - 3)) atTop
      (𝓝 ((x * 0 - 2) / (x * 0 - 3))) :=
    ((tendsto_inv_atTop_zero.const_mul x).sub_const 2).div
      ((tendsto_inv_atTop_zero.const_mul x).sub_const 3) (by norm_num)
  rw [show (x * 0 - 2) / (x * 0 - 3) = (2 / 3 : ℝ) by norm_num] at h
  refine ((Real.continuousAt_log (by norm_num)).tendsto.comp h).congr' ?_
  filter_upwards [eventually_gt_atTop |x|, eventually_gt_atTop 0] with N hx hN
  have : x - 3 * N ≠ 0 := by linarith [le_abs_self x]
  rw [Function.comp_apply]
  congr 1
  field_simp

/-- Off `[2N, 3N]`, an operator `M_a R_v` with a standard kernel `K` acts on `1_{[2N, 3N]} e` both
through the Hilbert transform of the interval and through the kernel. -/
private theorem ae_mul_log_eq_setIntegral_of_hasStandardKernel [Nontrivial F] {v : ℝ}
    {a : Lp ℂ ∞ (volume : Measure ℝ)} {K : ℝ → ℝ → ℂ} {C : ℝ≥0} {δ : ℝ}
    (h : HasStandardKernel ((Lp.multiplicationOperator a).comp (rieszTransform F v)) K C δ)
    {N : ℝ} (hN : 0 ≤ N) :
    ∀ᵐ x, x ∉ Icc (2 * N) (3 * N) →
      a x * ((v / π * Real.log ((x - 2 * N) / (x - 3 * N)) : ℝ) : ℂ) =
        ∫ y in Icc (2 * N) (3 * N), K x y := by
  obtain ⟨e, he⟩ := exists_ne (0 : F)
  set f : Lp F 2 (volume : Measure ℝ) :=
    indicatorConstLp (s := Icc (2 * N) (3 * N)) 2 measurableSet_Icc measure_Icc_lt_top.ne e
  have hf : (f : ℝ → F) =ᵐ[volume] (Icc (2 * N) (3 * N)).indicator fun _ ↦ e :=
    indicatorConstLp_coeFn
  have hf0 : ∀ᵐ y, y ∉ Icc (2 * N) (3 * N) → f y = 0 := by
    filter_upwards [hf] with y hy hys
    rw [hy, indicator_of_notMem hys]
  filter_upwards [h.ae_apply_eq_integral f _ isCompact_Icc hf0,
    ae_rieszTransform_indicatorConstLp_eq_log_smul v (by linarith : 2 * N ≤ 3 * N) e,
    Lp.multiplicationOperator_ae a (rieszTransform F v f)] with x hK hR hM hx
  refine smul_left_injective ℂ he ?_
  -- Both sides are applied to `e`: the Hilbert transform of the interval against the kernel.
  calc (a x * ((v / π * Real.log ((x - 2 * N) / (x - 3 * N)) : ℝ) : ℂ)) • e
      = a x • rieszTransform F v f x := by rw [hR hx, mul_smul, Complex.coe_smul]
    _ = ((Lp.multiplicationOperator a).comp (rieszTransform F v)) f x := hM.symm
    _ = ∫ y, K x y • f y := hK hx
    _ = ∫ y, (Icc (2 * N) (3 * N)).indicator (K x) y • e := by
      refine integral_congr_ae ?_
      filter_upwards [hf] with y hy
      by_cases hmem : y ∈ Icc (2 * N) (3 * N) <;> simp [hy, hmem]
    _ = (∫ y in Icc (2 * N) (3 * N), K x y) • e := by
      rw [integral_smul_const, integral_indicator measurableSet_Icc]

/-- **Multiples of the Hilbert transform by bounded functions.** On the real line, for `v ≠ 0` and
`a ∈ L^∞(ℝ)`, the operator `M_a R_v`, `f ↦ a · R_v f`, has a standard kernel if and only if `a` is
almost everywhere constant. So the Calderón–Zygmund operators are not closed under composition with
multiplication operators. -/
theorem exists_hasStandardKernel_multiplicationOperator_comp_rieszTransform_iff [Nontrivial F]
    {v : ℝ} (hv : v ≠ 0) (a : Lp ℂ ∞ (volume : Measure ℝ)) :
    (∃ (K : ℝ → ℝ → ℂ) (C : ℝ≥0) (δ : ℝ),
        HasStandardKernel ((Lp.multiplicationOperator a).comp (rieszTransform F v)) K C δ) ↔
      ∃ c : ℂ, a =ᵐ[volume] fun _ ↦ c := by
  refine ⟨fun ⟨K, C, δ, h⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · set ℓ : ℝ → ℝ → ℂ := fun N x ↦ ((v / π * Real.log ((x - 2 * N) / (x - 3 * N)) : ℝ) : ℂ)
    set I : ℝ → ℝ → ℂ := fun N x ↦ ∫ y in Icc (2 * N) (3 * N), K x y
    have hall : ∀ᵐ x, ∀ n : ℕ, x ∉ Icc (2 * (n : ℝ)) (3 * n) → a x * ℓ n x = I n x :=
      ae_all_iff.2 fun n ↦ ae_mul_log_eq_setIntegral_of_hasStandardKernel h n.cast_nonneg
    have hL : ((v / π * Real.log (2 / 3) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_ne_zero (div_ne_zero hv Real.pi_ne_zero)
        (Real.log_neg (by norm_num) (by norm_num)).ne)
    -- At two points where all the identities hold, `a` takes the same value.
    have key (x₁ x₂ : ℝ) (h₁ : ∀ n : ℕ, x₁ ∉ Icc (2 * (n : ℝ)) (3 * n) → a x₁ * ℓ n x₁ = I n x₁)
        (h₂ : ∀ n : ℕ, x₂ ∉ Icc (2 * (n : ℝ)) (3 * n) → a x₂ * ℓ n x₂ = I n x₂) :
        a x₁ = a x₂ := by
      have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hℓ (x : ℝ) : Tendsto (fun n : ℕ ↦ a x * ℓ n x) atTop
          (𝓝 (a x * ((v / π * Real.log (2 / 3) : ℝ) : ℂ))) :=
        tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
          ((tendsto_const_nhds.mul (tendsto_log_sub_two_mul_div_sub_three_mul x)).comp hn))
      have hnot (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ∉ Icc (2 * (n : ℝ)) (3 * n) := by
        filter_upwards [hn.eventually (eventually_gt_atTop |x|)] with n hx hmem
        linarith [hmem.1, le_abs_self x, abs_nonneg x]
      have hI := (h.tendsto_setIntegral_Icc_sub_setIntegral_Icc x₁ x₂).comp hn
      have hlim := ((hℓ x₁).sub (hℓ x₂)).congr' (by
        filter_upwards [hnot x₁, hnot x₂] with n hn₁ hn₂
        rw [h₁ n hn₁, h₂ n hn₂])
      have := tendsto_nhds_unique hlim hI
      rwa [← sub_mul, mul_eq_zero, sub_eq_zero, or_iff_left hL] at this
    obtain ⟨x₀, hx₀⟩ := hall.exists
    exact ⟨a x₀, hall.mono fun x hx ↦ key x x₀ hx hx₀⟩
  · rw [Lp.multiplicationOperator_of_ae_eq_const hc, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp]
    exact ⟨_, _, _, (hasStandardKernel_rieszTransform v).smul c⟩

/-- **The Hilbert transform of multiples by bounded functions.** On the real line, for `v ≠ 0` and
`a ∈ L^∞(ℝ)`, the operator `R_v M_a`, `f ↦ R_v (a · f)`, has a standard kernel if and only if `a`
is almost everywhere constant. Its adjoint is `-M_{conj a} R_v`. -/
theorem exists_hasStandardKernel_rieszTransform_comp_multiplicationOperator_iff [Nontrivial F]
    {v : ℝ} (hv : v ≠ 0) (a : Lp ℂ ∞ (volume : Measure ℝ)) :
    (∃ (K : ℝ → ℝ → ℂ) (C : ℝ≥0) (δ : ℝ),
        HasStandardKernel ((rieszTransform F v).comp (Lp.multiplicationOperator a)) K C δ) ↔
      ∃ c : ℂ, a =ᵐ[volume] fun _ ↦ c := by
  refine ⟨fun ⟨K, C, δ, h⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h' := h.adjoint
    rw [ContinuousLinearMap.adjoint_comp, Lp.adjoint_multiplicationOperator,
      adjoint_rieszTransform, ContinuousLinearMap.comp_neg] at h'
    have h'' := h'.neg
    rw [neg_neg] at h''
    obtain ⟨c, hc⟩ :=
      (exists_hasStandardKernel_multiplicationOperator_comp_rieszTransform_iff hv (star a)).1
        ⟨_, _, _, h''⟩
    refine ⟨star c, ?_⟩
    filter_upwards [Lp.coeFn_star a, hc] with x h₁ h₂
    rw [← h₂, h₁, Pi.star_apply, star_star]
  · rw [Lp.multiplicationOperator_of_ae_eq_const hc, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id]
    exact ⟨_, _, _, (hasStandardKernel_rieszTransform v).smul c⟩

end Multiplication

end TauCeti
