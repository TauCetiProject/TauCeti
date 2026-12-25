/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Parametric.Decay

/-!
# Fock vectors with prescribed values in a mixed model

Let `h` be a mixed model of `𝓕(ε')` along `ℂ^p` with values in `𝓕(ε)`
(`TauCeti.Fock.MixedModel`). For `τ` smooth with compact support on `ℂ^p`, `u : ℂ^p → U(ε)`
smooth and `ξ ∈ 𝓕(ε)` with finite moments, some `Φ ∈ 𝓕(ε')` with finite moments has the value
`τ(x) ω_ε(u(x)) ξ` at every `x`.

The vector `ω_ε(u(x)) ξ` is a superposition, with density `ξ(y)`, of the coherent states
`ϱ(u(x) y) e`. Put `G y x = d(x) ξ(y) ϱ(I u(x) y) e`, where `d(x)` is `τ(x)` times the multiplier of
`ω_ε(u(x))` and `exp |x|²`, and let `𝓕(G y)` be its Fourier transform in `x`. Then
`Φ = ∫∫ ϱ(K (-π i b)) (𝓕(G y) b) db dy`: the Heisenberg law of the mixed model turns the
translates by `K (-π i b)` into Fourier characters, so Fourier inversion gives the values of
`Φ`, and the non-stationary phase bound `TauCeti.exists_pow_mul_norm_fourier_exp_div_le` for
the Gaussian exponents of the coherent states bounds the moments of `Φ`.

## Main results

* `TauCeti.Fock.exists_contDiff_exp_eq_heisenbergRep_vacuum_apply`,
  `TauCeti.Fock.norm_heisenbergRep_vacuum_apply_le`: the values of coherent states are exponentials
  of a smooth function homogeneous of degree two, and decay faster than any power
  of `1 + ‖w‖`.
* `TauCeti.Fock.exists_norm_fourier_heisenbergRep_vacuum_apply_le`: rapid decay of the Fourier
  transforms of smooth compactly supported families of coherent states.
* `TauCeti.Fock.lintegral_moment_heisenbergRep_fourier_ne_top`: the superpositions above have finite
  integrated moments.
* `TauCeti.Fock.MixedModel.integral_slice_heisenbergRep_fourier`: Fourier inversion in a mixed
  model.
* `TauCeti.Fock.MixedModel.exists_hasFiniteMoments_slice_eq_integral`: superpositions with
  prescribed values.
* `TauCeti.Fock.MixedModel.exists_hasFiniteMoments_slice_eq`: Fock vectors of finite moments with
  prescribed values.
* `TauCeti.Fock.MixedModel.exists_hasFiniteMoments_slice_eq_of_hasFiniteMoments`: every Fock
  vector of finite moments is the value at any given point of one.

## Provenance

Adapted from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), at commit `bc0e48a9c6`, file
`src/Lib/Weil/MixedModel/FockSections.lean` (`New.Fock.exists_smooth_exponent_coherent`,
`New.Fock.norm_realHeisenbergOp_vacVector_le`, `New.Fock.rescaled_fourier_decay_of_homog`,
`New.Fock.exists_norm_fourier_coherent_le`, `New.Fock.fourier_smul_realHeisenbergOp_apply`,
`New.Fock.exists_norm_fourier_smul_coherent_le`,
`New.Fock.lintegral_fockMoment_realHeisenbergOp_fourier_ne_top`,
`New.Fock.realHeisenberg_β_eq_fourierChar`,
`New.Fock.MixedModel.integral_slice_realHeisenbergOp_fourier`,
`New.Fock.MixedModel.exists_isSchwartzVector_slice_eq`). The value at a point follows the bump
function argument of `exists_realTargetZeroTerm_eq` in
`grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* G. B. Folland, *Harmonic analysis in phase space*, Ann. of Math. Stud. 122 (1989), Chapter 1.
-/

public noncomputable section

open MeasureTheory Complex Matrix FourierTransform Function
open scoped ENNReal ContDiff

namespace TauCeti.Fock

variable {ι ι' p : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype p]
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}

/-! ### Fourier decay of superpositions of coherent states -/

omit [DecidableEq ι] in
/-- Let `A x` be a family of `ι' × ι` matrices whose entries are smooth in `x`. The value at `w` of
the coherent state `ϱ(A x y) e` is `exp (q ((y, w), x))`, for a smooth `q` that is homogeneous of
degree two in `(y, w)`. -/
theorem exists_contDiff_exp_eq_heisenbergRep_vacuum_apply
    {A : EuclideanSpace ℂ p → Matrix ι' ι ℂ} (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) :
    ∃ q : ((ι → ℂ) × (ι' → ℂ)) × EuclideanSpace ℂ p → ℂ,
      (∀ (y : ι → ℂ) (w : ι' → ℂ) (x : EuclideanSpace ℂ p),
        cexp (q ((y, w), x)) =
          ReproducingModel.heisenbergRep (A x *ᵥ y) (ReproducingModel.vacuum : FockSpace ε') w) ∧
      ContDiff ℝ ∞ q ∧
      ∀ r > (0 : ℝ), ∀ (t : (ι → ℂ) × (ι' → ℂ)) (x : EuclideanSpace ℂ p),
        q (r⁻¹ • t, x) / (r : ℂ)⁻¹ ^ 2 = q (t, x) := by
  -- The exponent of the bicharacter `β (a, w)` plus that of the Gaussian at `w - a`.
  let e (a w : ι' → ℂ) : ℂ :=
    (star w ⬝ᵥ signMatrix ε' *ᵥ a - star a ⬝ᵥ signMatrix ε' *ᵥ w) / 2 +
      -(star (w - a) ⬝ᵥ (w - a)) / 2
  refine ⟨fun ((y, w), x) ↦ e (A x *ᵥ y) w, fun y w x ↦ ?_, ?_, ?_⟩
  · rw [ReproducingModel.heisenbergRep_apply, ReproducingModel.vacuum_apply, heisenbergDatum_apply,
      gaussian_eq_exp_star_dotProduct, ← Complex.exp_add]
  · have h_conj : ContDiff ℝ ∞ (starRingEnd ℂ) := Complex.conjCLE.contDiff
    simp only [e, dotProduct, Pi.star_apply, RCLike.star_def, mulVec, Pi.sub_apply, star_sub]
    fun_prop
  · intro r hr t x
    have hr_ne : (r : ℂ) ≠ 0 := mod_cast hr.ne'
    simp [e, mulVec_smul, star_trivial, field]

omit [DecidableEq ι] in
open scoped Matrix.Norms.Operator in
/-- Rapid decay of a coherent state centred at `A y`, faster than any power of `1 + ‖w‖`, for
`‖A‖ ≤ B` in the operator norm of the sup norms: for every `m`,
`|(ϱ(A y) e)(w)| ≤ exp (m²) (1 + B) ^ m (1 + ‖y‖) ^ m / (1 + ‖y‖ + ‖w‖) ^ m`. -/
theorem norm_heisenbergRep_vacuum_apply_le {A : Matrix ι' ι ℂ} {B : ℝ} (hA : ‖A‖ ≤ B)
    (m : ℕ) (y : ι → ℂ) (w : ι' → ℂ) :
    ‖ReproducingModel.heisenbergRep (A *ᵥ y) (ReproducingModel.vacuum : FockSpace ε') w‖ ≤
      Real.exp (m ^ 2) * (1 + B) ^ m * (1 + ‖y‖) ^ m / (1 + ‖y‖ + ‖w‖) ^ m := by
  have hB : 0 ≤ B := (norm_nonneg A).trans hA
  set ρ : ℝ := 1 + ‖y‖ + ‖w‖
  have hρ : 0 < ρ := by positivity
  have h_le : ρ ≤ (‖w - A *ᵥ y‖ + 1) * ((1 + B) * (1 + ‖y‖)) := by
    unfold ρ
    grw [norm_le_norm_sub_add w (A *ᵥ y), linfty_opNorm_mulVec, hA]
    nlinarith [norm_nonneg y, norm_nonneg (w - A *ᵥ y), mul_nonneg hB (norm_nonneg y)]
  rw [le_div_iff₀ (by positivity), ReproducingModel.heisenbergRep_apply,
    ReproducingModel.vacuum_apply, norm_mul, HeisenbergDatum.norm_apply, one_mul, mul_comm]
  simpa [mul_pow, mul_assoc] using pow_mul_norm_gaussian_le m h_le hρ.le

omit [DecidableEq ι] in
open scoped Matrix.Norms.Operator in
/-- *Non-stationary phase for coherent states.* Let `d` be smooth with compact support on `ℂ^p` and
`A x` a family of `ι' × ι` matrices with smooth entries. The Fourier transform in `x` of
`d x (ϱ(A x y) e)(w)` decays rapidly in `b` and `w`, with polynomial growth in `y`: for all `M`,
`n` there is `C` with `(1 + ‖b‖) ^ M (1 + ‖w‖) ^ n |𝓕 (d · (ϱ(A · y) e)(w)) b| ≤
C (1 + ‖y‖) ^ (2M + n)`. -/
theorem exists_norm_fourier_heisenbergRep_vacuum_apply_le {d : EuclideanSpace ℂ p → ℂ}
    (hd : ContDiff ℝ ∞ d) (hd_supp : HasCompactSupport d) {A : EuclideanSpace ℂ p → Matrix ι' ι ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) (M n : ℕ) :
    ∃ C : ℝ, ∀ (y : ι → ℂ) (w : ι' → ℂ) (b : EuclideanSpace ℂ p),
      (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ n *
          ‖𝓕 (fun x ↦ d x * ReproducingModel.heisenbergRep (A x *ᵥ y)
            (ReproducingModel.vacuum : FockSpace ε') w) b‖ ≤
        C * (1 + ‖y‖) ^ (2 * M + n) := by
  have hA_cont : Continuous A := continuous_pi fun i ↦ continuous_pi fun j ↦ (hA i j).continuous
  obtain ⟨B, hB⟩ := (hd_supp.isCompact.image hA_cont).isBounded.exists_norm_le
  -- The coherent state at `A x y` takes the value `exp (q ((y, w), x))` at `w`.
  obtain ⟨q, exp_q, q_smooth, q_homog⟩ :=
    exists_contDiff_exp_eq_heisenbergRep_vacuum_apply (ε' := ε') hA
  -- Non-stationary phase for the functions `d x exp (q (s, x) / a)`.
  obtain ⟨C, -, hC⟩ := exists_pow_mul_norm_fourier_exp_div_le
    (isCompact_closedBall (0 : (ι → ℂ) × (ι' → ℂ)) 1) (isCompact_closedBall (0 : ℂ) 1)
    hd_supp.isCompact M (c := fun sx ↦ d sx.2) (q := q) (hd.comp contDiff_snd) q_smooth
    fun _ _ _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  set m : ℕ := 2 * M + n
  refine ⟨C * (Real.exp (m ^ 2) * (1 + B) ^ m), fun y w b ↦ ?_⟩
  simp only [← exp_q]
  set f : ℂ := 𝓕 (fun x ↦ d x * cexp (q ((y, w), x))) b
  set D : ℝ := Real.exp (m ^ 2) * (1 + B) ^ m * (1 + ‖y‖) ^ m
  set ρ : ℝ := 1 + ‖y‖ + ‖w‖
  have hρ : 0 < ρ := by positivity
  have h_one_le : 1 ≤ ρ := by unfold ρ; linarith [norm_nonneg y, norm_nonneg w]
  -- The Gaussian centred at `A x y` is at most `D / ρ ^ m` at `w`, as `‖A x‖ ≤ B`.
  have h_gauss (x : EuclideanSpace ℂ p) (hx : x ∈ tsupport d) :
      ‖cexp (q ((y, w), x))‖ ≤ D / ρ ^ m := by
    rw [exp_q]
    exact norm_heisenbergRep_vacuum_apply_le (hB _ ⟨x, hx, rfl⟩) m y w
  -- Non-stationary phase at the rescaled point `ρ⁻¹ • (y, w)` of the unit ball, with the parameter
  -- `a = ρ⁻² ≤ 1`; by homogeneity `q (ρ⁻¹ • t, x) / ρ⁻² = q (t, x)`.
  have h_decay : (ρ⁻¹ ^ 2 * (1 + ‖b‖)) ^ M * ‖f‖ ≤ C * (D / ρ ^ m) := by
    have h_point : ‖ρ⁻¹ • (y, w)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_one₀ hρ, Prod.norm_mk]
      exact max_le (by unfold ρ; linarith [norm_nonneg w]) (by unfold ρ; linarith [norm_nonneg y])
    have h_param : ‖(ρ : ℂ)⁻¹ ^ 2‖ ≤ 1 := by
      simpa [abs_of_pos hρ] using inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) h_one_le)
    simpa [↓q_homog _ hρ, f] using hC b (ρ⁻¹ • (y, w)) (mem_closedBall_zero_iff.2 h_point)
      ((ρ : ℂ)⁻¹ ^ 2) (mem_closedBall_zero_iff.2 h_param) (D / ρ ^ m)
      (by simpa only [q_homog _ hρ] using h_gauss)
  -- The choice `m = 2 M + n` makes the powers of `ρ` match.
  calc
    _ ≤ (1 + ‖b‖) ^ M * ρ ^ n * ‖f‖ := by
      gcongr
      unfold ρ
      linarith [norm_nonneg y]
    _ = (ρ⁻¹ ^ 2 * (1 + ‖b‖)) ^ M * ‖f‖ * ρ ^ m := by simp [m, field, pow_add, pow_mul, mul_pow]
    _ ≤ C * (D / ρ ^ m) * ρ ^ m := by gcongr
    _ = _ := by simp [D, field]

omit [DecidableEq ι] in
/-- Pointwise decay of the Fourier transform of `x ↦ d x • c • ϱ(A x y) e`, for `d` smooth with
compact support and `A x` with smooth entries, evaluated at `w` and weighted by
`(1 + ‖k b‖) ^ N (1 + ‖w‖) ^ N` for a linear `k`: for all `N`, `r`, `r'` there is `C ≥ 0` with
bound `C (1 + ‖y‖) ^ m ‖c‖ (1 + ‖b‖) ^ (-r') (1 + ‖w‖) ^ (-r)`, `m = 2 (r' + ⌈‖k‖⌉ N) + r + N`. -/
private theorem exists_norm_fourier_smul_heisenbergRep_vacuum_apply_le {d : EuclideanSpace ℂ p → ℂ}
    (hd : ContDiff ℝ ∞ d) (hd_supp : HasCompactSupport d) {A : EuclideanSpace ℂ p → Matrix ι' ι ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) (k : EuclideanSpace ℂ p →L[ℂ] ι' → ℂ)
    (N r r' : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (c : ℂ) (y : ι → ℂ) (b : EuclideanSpace ℂ p) (w : ι' → ℂ),
      (1 + ‖k b‖) ^ N * (1 + ‖w‖) ^ N *
          ‖𝓕 (fun x ↦ d x • c • ReproducingModel.heisenbergRep (A x *ᵥ y)
            (ReproducingModel.vacuum : FockSpace ε')) b w‖ ≤
        C * (1 + ‖y‖) ^ (2 * (r' + ⌈‖k‖⌉₊ * N) + (r + N)) * ‖c‖ * ((1 + ‖b‖) ^ r')⁻¹ *
          ((1 + ‖w‖) ^ r)⁻¹ := by
  -- (anonymous, as only `fun_prop` uses it)
  have : Continuous A := continuous_pi fun i ↦ continuous_pi fun j ↦ (hA i j).continuous
  set M : ℕ := r' + ⌈‖k‖⌉₊ * N
  -- Non-stationary phase bounds the Fourier transforms of the values of the coherent states.
  obtain ⟨C, hC⟩ := exists_norm_fourier_heisenbergRep_vacuum_apply_le (ε' := ε') hd hd_supp hA M
    (r + N)
  refine ⟨|C|, abs_nonneg C, fun c y b w ↦ ?_⟩
  set f : ℂ := 𝓕 (fun x ↦ d x * ReproducingModel.heisenbergRep (A x *ᵥ y)
    (ReproducingModel.vacuum : FockSpace ε') w) b
  -- The value at `w` is a continuous linear form, so it passes under the Fourier integral.
  have hf : 𝓕 (fun x ↦ d x • c • ReproducingModel.heisenbergRep (A x *ᵥ y)
      (ReproducingModel.vacuum : FockSpace ε')) b w = c * f := by
    have h_int : Integrable fun x ↦ d x • c • ReproducingModel.heisenbergRep (A x *ᵥ y)
        (ReproducingModel.vacuum : FockSpace ε') :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport hd_supp.smul_right
    rw [← ReproducingModel.evalCLM_apply, ← ContinuousLinearMap.fourier_comp _ h_int]
    simp [f, Real.fourier_eq, ← integral_const_mul, Circle.smul_def,
      ReproducingModel.evalCLM_apply, mul_left_comm]
  calc
    _ ≤ ((1 + ‖b‖) ^ ⌈‖k‖⌉₊) ^ N * (1 + ‖w‖) ^ N * (‖c‖ * ‖f‖) := by
      grw [hf, norm_mul, k.le_opNorm, Nat.le_ceil ‖k‖,
        one_add_le_pow_of_two_add_nonneg (by bound)]
    _ = (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ (r + N) * ‖f‖ * ‖c‖ * ((1 + ‖b‖) ^ r')⁻¹ *
        ((1 + ‖w‖) ^ r)⁻¹ := by
      simp [M, field, pow_add, pow_mul]
    _ ≤ _ := by grw [hC y w b, le_abs_self C]

/-- The superpositions integrated by `MixedModel.exists_hasFiniteMoments_slice_eq_integral` have
finite integrated moments. Let `d` be smooth with compact support on `ℂ^p`, `A x` a family of `ι' ×
ι` matrices with smooth entries, `ξ ∈ 𝓕(ε)` with finite moments and `k : ℂ^p → ℂ^{ι'}` linear. Put
`G y x = d x ξ(y) ϱ(A x y) e` and let `𝓕(G y)` be its Fourier transform in `x`. Then for every `N`
the integral over `(y, b)` of `M_N(ϱ(k b) (𝓕(G y) b))` is finite. -/
theorem lintegral_moment_heisenbergRep_fourier_ne_top {d : EuclideanSpace ℂ p → ℂ}
    (hd : ContDiff ℝ ∞ d) (hd_supp : HasCompactSupport d) {A : EuclideanSpace ℂ p → Matrix ι' ι ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) {ξ : FockSpace ε} (hξ : HasFiniteMoments ξ)
    (k : EuclideanSpace ℂ p →L[ℂ] ι' → ℂ) (N : ℕ) :
    ∫⁻ z : (ι → ℂ) × EuclideanSpace ℂ p,
        moment N (ReproducingModel.heisenbergRep (k z.2) (𝓕 (fun x ↦ d x • ξ z.1 •
          ReproducingModel.heisenbergRep (A x *ᵥ z.1) (ReproducingModel.vacuum : FockSpace ε'))
            z.2))
        ∂(measure ι).prod volume ≠ ⊤ := by
  -- The weights `(1 + ‖w‖) ^ (-r)` and `(1 + ‖b‖) ^ (-r')` are integrable.
  obtain ⟨r, int_w⟩ : (measure ι').HasTemperateGrowth := inferInstance
  obtain ⟨r', int_b⟩ : (volume : Measure (EuclideanSpace ℂ p)).HasTemperateGrowth := inferInstance
  set m : ℕ := 2 * (r' + ⌈‖k‖⌉₊ * N) + (r + N)
  obtain ⟨C, hC_nonneg, h_point⟩ :=
    exists_norm_fourier_smul_heisenbergRep_vacuum_apply_le (ε' := ε') hd hd_supp hA k N r r'
  -- The right side of `h_point` is integrable in `((y, b), w)`, since `ξ` has finite moments and
  -- the weights are integrable; it dominates the integrand.
  have int_y : Integrable (fun y : ι → ℂ ↦ (1 + ‖y‖) ^ m * ‖ξ y‖) (measure ι) :=
    integrable_pow_mul_norm (hξ.moment_ne_top m)
  have h_dom : Integrable (fun z : ((ι → ℂ) × EuclideanSpace ℂ p) × (ι' → ℂ) ↦
      C * ((1 + ‖z.1.1‖) ^ m * ‖ξ z.1.1‖) * (1 + ‖z.1.2‖) ^ (-(r' : ℝ)) *
        (1 + ‖z.2‖) ^ (-(r : ℝ))) (((measure ι).prod volume).prod (measure ι')) :=
    ((int_y.const_mul C).mul_prod int_b).mul_prod int_w
  refine (h_dom.hasFiniteIntegral.trans_le' ?_).ne
  -- `M_N(ϱ(y) v) ≤ (1 + ‖y‖) ^ N M_N(v)`, then compare the integrands.
  grw [lintegral_prod _ h_dom.aestronglyMeasurable.eNorm, moment_heisenbergRep_le,
    (moment_eq_lintegral_ofReal ..).le, lintegral_const_mul_le]
  gcongr with ⟨y, b⟩ w
  dsimp only
  have h_nonneg : 0 ≤ C * ((1 + ‖y‖) ^ m * ‖ξ y‖) * (1 + ‖b‖) ^ (-(r' : ℝ)) *
      (1 + ‖w‖) ^ (-(r : ℝ)) := by positivity
  rw [Real.eNorm_of_nonneg h_nonneg, ← ofReal_norm (k b), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (norm_nonneg _), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    Real.rpow_natCast]
  convert h_point (ξ y) y b w using 1 <;> ring

/-! ### Prescribed values in a mixed model -/

namespace MixedModel

variable [DecidableEq p] (h : MixedModel p ε' ε)

/-- *Fourier inversion in a mixed model*: let `G` be a continuous integrable function on `ℂ^p` with
values in `𝓕(ε')`, and `k b = K (-π i b)`. If the translates `ϱ(k b) (𝓕 G b)` are integrable in `b`,
then for every `x` the integral over `b` of their values at `x` is the value at `x` of `G x`. -/
theorem integral_slice_heisenbergRep_fourier {G : EuclideanSpace ℂ p → FockSpace ε'}
    (hG_cont : Continuous G) (hG_int : Integrable G)
    (hF_int : Integrable fun b : EuclideanSpace ℂ p ↦
      ReproducingModel.heisenbergRep (h.K *ᵥ ((-(Real.pi : ℂ) * Complex.I) • b.ofLp)) (𝓕 G b))
    (x : p → ℂ) :
    ∫ b, h.slice x (ReproducingModel.heisenbergRep (h.K *ᵥ ((-(Real.pi : ℂ) * Complex.I) • b.ofLp))
      (𝓕 G b)) = h.slice x (G (WithLp.toLp 2 x)) := by
  have hFG_int : Integrable (𝓕 G) :=
    hF_int.mono hG_int.continuous_fourier.aestronglyMeasurable
      (.of_forall fun b ↦ by rw [HeisenbergDatum.Representation.norm_apply])
  -- The translate by `K c` multiplies the value at `x` by `β₁(2x, c)`.
  have h_slice_K (c : p → ℂ) (v : FockSpace ε') :
      h.slice x (ReproducingModel.heisenbergRep (h.K *ᵥ c) v) =
        heisenbergDatum (1 : p → ℤˣ) (x + x) c • h.slice x v := by
    simpa [two_mul] using h.slice_heisenbergRep x 0 0 c v
  -- `β₁(2x, -π i b)` is the Fourier character `𝐞 ⟪b, x⟫`: both are
  -- `exp (π i ∑ₖ (xₖ conj bₖ + conj xₖ bₖ))`.
  have h_char (b : EuclideanSpace ℂ p) :
      heisenbergDatum (1 : p → ℤˣ) (x + x) ((-(Real.pi : ℂ) * Complex.I) • b.ofLp) =
        (Real.fourierChar (inner ℝ b (WithLp.toLp 2 x)) : ℂ) := by
    rw [Real.fourierChar_apply, heisenbergDatum_apply, signMatrix_one]
    congr 1
    simp only [dotProduct, neg_mul, neg_smul, Pi.star_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, star_neg, star_mul', RCLike.star_def, conj_ofReal, conj_I, mul_neg, neg_neg,
      one_mulVec, Pi.add_apply, star_add, Finset.sum_neg_distrib, sub_neg_eq_add, PiLp.inner_apply,
      Complex.inner, Finset.mul_sum, ofReal_sum, ofReal_mul, ofReal_ofNat, re_eq_add_conj, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc
    _ = 𝓕⁻ (fun b ↦ h.slice x (𝓕 G b)) (WithLp.toLp 2 x) := by
      simp only [h_slice_K, h_char, Real.fourierInv_eq, Circle.smul_def]
    _ = _ := by
      rw [(h.slice x).fourierInv_comp hFG_int, hG_cont.fourierInv_fourier_eq hG_int hFG_int]

/-- *Superpositions with prescribed values* in a mixed model: let `d` be smooth with compact
support on `ℂ^p`, `A x` a family of `ι' × ι` matrices with smooth entries and `ξ ∈ 𝓕(ε)` with finite
moments. Then some `Φ ∈ 𝓕(ε')` with finite moments has at every `x` the value
`∫ slice x (d x ξ(y) ϱ(A x y) e) dy`. -/
theorem exists_hasFiniteMoments_slice_eq_integral {d : EuclideanSpace ℂ p → ℂ}
    (hd : ContDiff ℝ ∞ d) (hd_supp : HasCompactSupport d) {A : EuclideanSpace ℂ p → Matrix ι' ι ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) {ξ : FockSpace ε} (hξ : HasFiniteMoments ξ) :
    ∃ Φ : FockSpace ε', HasFiniteMoments Φ ∧ ∀ x : p → ℂ,
      h.slice x Φ = ∫ y, h.slice x (d (WithLp.toLp 2 x) • ξ y •
        ReproducingModel.heisenbergRep (A (WithLp.toLp 2 x) *ᵥ y) ReproducingModel.vacuum)
          ∂measure ι := by
  -- Take `Φ = ∫∫ ϱ(k b) (𝓕(G y) b) db dy`, with `k b = K (-π i b)` and `𝓕(G y)` the Fourier
  -- transform of `G y x = d x ξ(y) ϱ(A x y) e`: Fourier inversion gives the values of `Φ`, and
  -- non-stationary phase bounds its moments.
  let k : EuclideanSpace ℂ p →L[ℂ] ι' → ℂ := LinearMap.toContinuousLinearMap
    ((-(Real.pi : ℂ) * Complex.I) • h.K.mulVecLin.comp (EuclideanSpace.equiv p ℂ).toLinearMap)
  have hk (b : EuclideanSpace ℂ p) : k b = h.K *ᵥ ((-(Real.pi : ℂ) * Complex.I) • b.ofLp) := by
    simp [k, mulVec_neg, mulVec_smul, PiLp.coe_continuousLinearEquiv]
  let G (y : ι → ℂ) (x : EuclideanSpace ℂ p) : FockSpace ε' :=
    d x • ξ y • ReproducingModel.heisenbergRep (A x *ᵥ y) ReproducingModel.vacuum
  -- (anonymous, as only `fun_prop` uses them)
  have : Continuous A := continuous_pi fun i ↦ continuous_pi fun j ↦ (hA i j).continuous
  have := hd.continuous
  have G_cont (y : ι → ℂ) : Continuous (G y) := by fun_prop
  have G_int (y : ι → ℂ) : Integrable (G y) :=
    (G_cont y).integrable_of_hasCompactSupport hd_supp.smul_right
  let FG (y : ι → ℂ) : EuclideanSpace ℂ p → FockSpace ε' := 𝓕 (G y)
  have FG_meas : StronglyMeasurable (uncurry FG) := by
    simp only [uncurry_def, FG, Real.fourier_eq]
    exact .integral_prod_right (Continuous.stronglyMeasurable (by fun_prop))
  let F (z : (ι → ℂ) × EuclideanSpace ℂ p) : FockSpace ε' :=
    ReproducingModel.heisenbergRep (k z.2) (FG z.1 z.2)
  have h_mom (N : ℕ) : ∫⁻ z, moment N (F z) ∂(measure ι).prod volume ≠ ⊤ :=
    lintegral_moment_heisenbergRep_fourier_ne_top hd hd_supp hA hξ k N
  -- Finite integrated moments make `F` integrable, with an integral of finite moments.
  obtain ⟨F_int, F_fin⟩ := hasFiniteMoments_integral (F := F) (by fun_prop) h_mom
  refine ⟨∫ z, F z ∂(measure ι).prod volume, F_fin, fun x ↦ ?_⟩
  -- The translate by `k b` multiplies the value at `x` by the character of Fourier inversion.
  have h_inv (y : ι → ℂ) (hy : Integrable fun b ↦ F (y, b)) :
      ∫ b, h.slice x (F (y, b)) = h.slice x (G y (WithLp.toLp 2 x)) := by
    simp only [F, hk] at hy ⊢
    exact h.integral_slice_heisenbergRep_fourier (G_cont y) (G_int y) hy x
  rw [← (h.slice x).integral_comp_comm F_int,
    integral_prod _ ((h.slice x).integrable_comp F_int),
    integral_congr_ae (F_int.prod_right_ae.mono h_inv)]

/-- *Fock vectors with prescribed values* in a mixed model: let `τ` be smooth with compact support
on `ℂ^p`, `u x ∈ U(ε)` with matrix entries smooth in `x`, and `ξ ∈ 𝓕(ε)` with finite moments. Then
some `Φ ∈ 𝓕(ε')` with finite moments has the value `τ x ω_ε(u x) ξ` at every `x`. -/
theorem exists_hasFiniteMoments_slice_eq {τ : (p → ℂ) → ℂ} (hτ : ContDiff ℝ ∞ τ)
    (hτ_supp : HasCompactSupport τ) {u : (p → ℂ) → unitaryGroup ε}
    (hu : ∀ i j, ContDiff ℝ ∞ fun x ↦ ((u x : GL ι ℂ) : Matrix ι ι ℂ) i j) {ξ : FockSpace ε}
    (hξ : HasFiniteMoments ξ) :
    ∃ Φ : FockSpace ε', HasFiniteMoments Φ ∧
      ∀ x : p → ℂ, h.slice x Φ = τ x • weilRep ε (u x) ξ := by
  -- `ω_ε(u x) ξ` is a superposition, with density `ξ y`, of the coherent states `ϱ(u x y) e`.
  -- Apply `exists_hasFiniteMoments_slice_eq_integral` to `A x = I u(x)` and to `d x`, `τ x` times
  -- the multiplier of `ω_ε(u x)` times `exp |x|²`, which cancels the Gaussian of `slice_vacuum`.
  set S : (p → ℂ) → Matrix ι ι ℂ := fun x ↦ ((u x : GL ι ℂ) : Matrix ι ι ℂ)
  have h_ofLp : ContDiff ℝ ∞ fun x : EuclideanSpace ℂ p ↦ x.ofLp := PiLp.contDiff_ofLp
  let d (x : EuclideanSpace ℂ p) : ℂ :=
    τ x.ofLp * (multiplier ε (u x.ofLp) * cexp (star x.ofLp ⬝ᵥ x.ofLp))
  have d_supp : HasCompactSupport d :=
    (hτ_supp.comp_homeomorph (EuclideanSpace.equiv p ℂ).toHomeomorph).mul_right
  -- (anonymous, as only `fun_prop` uses them)
  have : ∀ i j, ContDiff ℝ ∞ fun x : EuclideanSpace ℂ p ↦ S x.ofLp i j :=
    fun i j ↦ (hu i j).comp h_ofLp
  have : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℂ p ↦ x.ofLp i := fun i ↦ by fun_prop
  have h_conj : ContDiff ℝ ∞ (starRingEnd ℂ) := Complex.conjCLE.contDiff
  have h_det : ContDiff ℝ ∞ fun x : EuclideanSpace ℂ p ↦ (negBlock ε (S x.ofLp)).det := by
    simp only [det_apply', negBlock_apply]
    fun_prop
  have h_exp : ContDiff ℝ ∞ fun x : EuclideanSpace ℂ p ↦ cexp (star x.ofLp ⬝ᵥ x.ofLp) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    fun_prop
  have h_mult : ContDiff ℝ ∞ fun x : EuclideanSpace ℂ p ↦ multiplier ε (u x.ofLp) := by
    simp only [multiplier_apply]
    exact h_conj.comp h_det
  have A_smooth (i : ι') (j : ι) :
      ContDiff ℝ ∞ fun x : EuclideanSpace ℂ p ↦ (h.I * S x.ofLp) i j := by
    simp only [Matrix.mul_apply]
    fun_prop
  obtain ⟨Φ, hΦ, h_slice⟩ := h.exists_hasFiniteMoments_slice_eq_integral
    ((hτ.comp h_ofLp).mul (h_mult.mul h_exp)) d_supp A_smooth hξ
  refine ⟨Φ, hΦ, fun x ↦ ?_⟩
  -- `ω_ε(u x) ξ = Δ_∞(u x) ∫ ξ(y) ϱ(u x y) e dy`.
  rw [h_slice, weilRep_eq_integral, smul_smul, ← integral_smul]
  congr 1
  funext y
  have h_slice_I (w : ι → ℂ) (v : FockSpace ε') :
      h.slice x (ReproducingModel.heisenbergRep (h.I *ᵥ w) v) =
        ReproducingModel.heisenbergRep w (h.slice x v) := by
    simpa using h.slice_heisenbergRep x 0 w 0 v
  simp only [← mulVec_mulVec, map_smul, h_slice_I, h.slice_vacuum, smul_smul, smul_def, S,
    Function.comp_apply]
  congr 1
  rw [Complex.exp_neg]
  field_simp

/-- **Every vector of finite moments is a value**: for a Fock vector `ξ` with finite moments and a
point `x` there is a Fock vector `Φ` with finite moments whose value at `x` in the mixed model is
`ξ`. -/
theorem exists_hasFiniteMoments_slice_eq_of_hasFiniteMoments (x : p → ℂ) {ξ : FockSpace ε}
    (hξ : HasFiniteMoments ξ) : ∃ Φ : FockSpace ε', HasFiniteMoments Φ ∧ h.slice x Φ = ξ := by
  let β : ContDiffBump x := default
  obtain ⟨Φ, hΦ, h_slice⟩ := h.exists_hasFiniteMoments_slice_eq (τ := fun y ↦ (β y : ℂ))
    (ofRealCLM.contDiff.comp β.contDiff) (β.hasCompactSupport.comp_left ofReal_zero)
    (u := fun _ ↦ 1) (fun _ _ ↦ contDiff_const) hξ
  refine ⟨Φ, hΦ, ?_⟩
  rw [h_slice, β.apply_center, ofReal_one, one_smul, map_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply]

end MixedModel

end TauCeti.Fock
