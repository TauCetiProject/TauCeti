/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Norm
public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Analysis.Normed.Module.TypeCotype.WalshResolvent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Module.RademacherSum.Projection
import TauCeti.Analysis.Normed.Module.TypeCotype.GaussianComplexification
import TauCeti.Analysis.Normed.Module.TypeCotype.Moment
import TauCeti.Analysis.Semigroups.Resolvent.AnalyticBound
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# The Rademacher projection on spaces of nontrivial type

Let `E` be a normed space of real Rademacher type `p > 1`. This file bounds the first-order
Rademacher projection on `E`-valued functions on the cube `ι → ZMod 2`, in the uniform `Lʳ` norms
and with a constant that does not depend on the number of coordinates. This is the implication from
nontrivial type to K-convexity in Pisier's theorem.

On a complex space, let `A` multiply the Walsh coefficient at `S` by its degree `#S`, let `T` bound
the type constant and let `L = resolventConstant p T`. The resolvent bounds for `A` outside a sector
of half-angle `arctan (2 L)` make the Walsh semigroup `exp (-z A)` bounded for
`|arg z| ≤ π / 2 - arctan (2 L)`, by `(e + 1 / π) (4 L² + 1)`
(`cubeNorm_norm_walshMultiplier_exp_neg_mul_card_le`). Hence the multipliers with symbol `w ^ #S`
satisfy the same bound on the circle `‖w‖ = exp (-π L)`: for `Re w ≥ 0` put `w = exp (-z)`, and
otherwise flip all signs. Cauchy's estimate for the derivative at `w = 0` extracts the first degree
at the cost of the factor `exp (π L)`.

A real space embeds isometrically into its Gaussian complexification, which has the same type
constant. The bound therefore holds with the same constant over the reals
(`cubeNorm_norm_rademacherProjection_le`), and it is at most `10 L exp (2 π L)`
(`cubeNorm_norm_rademacherProjection_le_mul_exp`). The qualitative statement for all exponents in
`(1, ∞)` is `exists_uniform_rademacherProjection_bound_of_tau_lt_top`. The space `E` need not be
complete.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.23–7.4.24 and 7.4.28, pp. 124, 128–129.
* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. (2) 115
  (1982), 375–392.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti.TypeCotype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p r : ℝ} {T : ℝ≥0}

/-- If the type constant vanishes, so does every function on the cube, in norm. -/
private theorem norm_toLp_eq_zero_of_tau_le_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ (0 : ℝ≥0)) (g : (ι → ZMod 2) → E) :
    ‖WithLp.toLp (.ofReal r) g‖ = 0 := by
  have hr : 1 ≤ r := hp.le.trans hpr
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  have h := (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le hr)).2
    (cubeNorm_norm_le_mul_cubeNorm_norm_add_cubeNoise hp hpr hT zero_le_one le_rfl g)
  rw [NNReal.coe_zero, mul_zero,
    Real.zero_rpow (Real.HolderConjugate.conjExponent hp).symm.ne_zero, mul_zero, zero_mul] at h
  exact le_antisymm h (norm_nonneg _)

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A Walsh multiplier in `ℓʳ` as a combination of vectors that depend only on its argument. -/
private theorem sum_smul_toLp_walsh_smul (b : Finset ι → ℂ) (f : (ι → ZMod 2) → E) :
    ∑ S, b S • WithLp.toLp (.ofReal r) (fun x ↦ walsh S x • walshCoeff f S) =
      WithLp.toLp (.ofReal r) (walshMultiplier b f) := by
  simp only [walshMultiplier_eq_sum_smul, WithLp.toLp_sum, WithLp.toLp_smul]

/-- The squared Walsh resolvent outside the sector of half-angle `arctan (2 L)`. -/
private theorem sq_mul_norm_toLp_walshMultiplier_inv_sq_le (hp : 1 < p) (hpr : p ≤ r)
    (hT₀ : 0 < T) (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T)
    (f : (ι → ZMod 2) → E) {w : ℂ} (hw : Real.arctan (2 * resolventConstant p T) ≤ |w.arg|) :
    ‖w‖ ^ 2 * ‖WithLp.toLp (.ofReal r)
        (walshMultiplier (fun S ↦ ((w - #S : ℂ) ^ 2)⁻¹) f)‖ ≤
      (4 * resolventConstant p T ^ 2 + 1) * ‖WithLp.toLp (.ofReal r) f‖ := by
  have hr₀ : 0 < r := one_pos.trans_le (hp.le.trans hpr)
  have hL : 0 < resolventConstant p T := resolventConstant_pos p (NNReal.coe_pos.2 hT₀)
  set L := resolventConstant p T
  have hθ : 0 < Real.arctan (2 * L) := Real.arctan_pos.2 (by positivity)
  have hw₀ : 0 < ‖w‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    rw [Complex.arg_zero, abs_zero] at hw
    exact hw.not_gt hθ
  have hR (g : (ι → ZMod 2) → E) :
      ‖WithLp.toLp (.ofReal r) (walshMultiplier (fun S ↦ (w - #S : ℂ)⁻¹) g)‖ ≤
        2 * L / (Real.sin (Real.arctan (2 * L)) * ‖w‖) * ‖WithLp.toLp (.ofReal r) g‖ :=
    (norm_toLp_le_mul_norm_toLp_iff hr₀).2
      (cubeNorm_norm_walshMultiplier_inv_sub_card_le hp hpr hT hw g)
  have hsq : (fun S : Finset ι ↦ ((w - #S : ℂ) ^ 2)⁻¹) =
      (fun S ↦ (w - #S : ℂ)⁻¹) * fun S ↦ (w - #S : ℂ)⁻¹ := by
    funext S
    rw [Pi.mul_apply, sq, mul_inv]
  have hconst : ‖w‖ ^ 2 * (2 * L / (Real.sin (Real.arctan (2 * L)) * ‖w‖)) ^ 2 = 4 * L ^ 2 + 1 := by
    rw [div_pow, mul_pow (Real.sin _), Real.sin_sq_arctan]
    field_simp
    ring
  rw [hsq, map_mul, mul_apply_eq_comp]
  calc ‖w‖ ^ 2 * ‖WithLp.toLp (.ofReal r) (walshMultiplier (fun S ↦ (w - #S : ℂ)⁻¹)
          (walshMultiplier (fun S ↦ (w - #S : ℂ)⁻¹) f))‖
      ≤ ‖w‖ ^ 2 * (2 * L / (Real.sin (Real.arctan (2 * L)) * ‖w‖) *
          (2 * L / (Real.sin (Real.arctan (2 * L)) * ‖w‖) * ‖WithLp.toLp (.ofReal r) f‖)) := by
        gcongr
        exact (hR _).trans (by gcongr; exact hR f)
    _ = (4 * L ^ 2 + 1) * ‖WithLp.toLp (.ofReal r) f‖ := by
        rw [← hconst]
        ring

/-- **The Walsh semigroup is analytic, uniformly in the dimension.** Let `E` be a complex normed
space of real Rademacher type `p > 1` with constant `T` at the moment `r ≥ p`, and let
`L = resolventConstant p T`. For `|arg z| ≤ π / 2 - arctan (2 L)` the operator `exp (-z A)`, where
`A` is the Walsh degree operator, multiplies the Walsh coefficient at `S` by `exp (-z #S)`. Its norm
on the uniform `Lʳ` norm is at most `(e + 1 / π) (4 L² + 1)`, for every number of coordinates. -/
theorem cubeNorm_norm_walshMultiplier_exp_neg_mul_card_le (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) {z : ℂ}
    (hz : |z.arg| ≤ π / 2 - Real.arctan (2 * resolventConstant p T)) (f : (ι → ZMod 2) → E) :
    cubeNorm r (fun x ↦ ‖walshMultiplier (fun S ↦ Complex.exp (-(z * #S))) f x‖) ≤
      (Real.exp 1 + 1 / π) * (4 * resolventConstant p T ^ 2 + 1) *
        cubeNorm r (fun x ↦ ‖f x‖) := by
  have hr : 1 ≤ r := hp.le.trans hpr
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  refine (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le hr)).1 ?_
  rcases eq_zero_or_pos T with rfl | hT₀
  · rw [norm_toLp_eq_zero_of_tau_le_zero hp hpr hT]
    positivity
  let v (S : Finset ι) := WithLp.toLp (.ofReal r) (fun x ↦ walsh S x • walshCoeff f S)
  have hL : 0 < resolventConstant p T := resolventConstant_pos p (NNReal.coe_pos.2 hT₀)
  have h := Semigroups.norm_sum_exp_neg_mul_smul_le (a := fun S : Finset ι ↦ (#S : ℂ)) (v := v)
    (D := (4 * resolventConstant p T ^ 2 + 1) * ‖WithLp.toLp (.ofReal r) f‖)
    (fun S ↦ by
      rw [Complex.natCast_arg, abs_zero]
      exact Real.arctan_pos.2 (by positivity))
    (fun w hw ↦ by
      rw [sum_smul_toLp_walsh_smul]
      exact sq_mul_norm_toLp_walshMultiplier_inv_sq_le hp hpr hT₀ hT f hw) hz
  rwa [sum_smul_toLp_walsh_smul, ← mul_assoc] at h

/-- For `Re w ≥ 0` on the circle `‖w‖ = exp (-π L)`, the point `-log w` lies in the sector of
half-angle `π / 2 - arctan (2 L)`. -/
private theorem abs_arg_neg_log_le {L : ℝ} (hL : 0 < L) {w : ℂ} (hw : ‖w‖ = Real.exp (-(π * L)))
    (hre : 0 ≤ w.re) : |(-Complex.log w).arg| ≤ π / 2 - Real.arctan (2 * L) := by
  have hre' : (-Complex.log w).re = π * L := by
    rw [Complex.neg_re, Complex.log_re, hw, Real.log_exp, neg_neg]
  have him : |(-Complex.log w).im| ≤ π / 2 := by
    rw [Complex.neg_im, Complex.log_im, abs_neg]
    exact Complex.abs_arg_le_pi_div_two_iff.2 hre
  have hpos : 0 < (-Complex.log w).re := by
    rw [hre']
    positivity
  rw [← Real.arctan_inv_of_pos (by positivity), Complex.arg_eq_arctan_of_re_pos hpos, hre']
  have hq : |(-Complex.log w).im / (π * L)| ≤ (2 * L)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < π * L), div_le_iff₀ (by positivity)]
    calc |(-Complex.log w).im| ≤ π / 2 := him
      _ = (2 * L)⁻¹ * (π * L) := by field_simp
  rw [abs_le] at hq ⊢
  rw [← Real.arctan_neg]
  exact ⟨Real.arctan_strictMono.monotone hq.1, Real.arctan_strictMono.monotone hq.2⟩

/-- The multiplier with symbol `w ^ #S` on the circle `‖w‖ = exp (-π L)`. -/
private theorem norm_toLp_walshMultiplier_pow_card_le (hp : 1 < p) (hpr : p ≤ r) (hT₀ : 0 < T)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) (f : (ι → ZMod 2) → E) {w : ℂ}
    (hw : ‖w‖ = Real.exp (-(π * resolventConstant p T))) :
    ‖WithLp.toLp (.ofReal r) (walshMultiplier (fun S ↦ w ^ #S) f)‖ ≤
      (Real.exp 1 + 1 / π) * (4 * resolventConstant p T ^ 2 + 1) *
        ‖WithLp.toLp (.ofReal r) f‖ := by
  have hr : 1 ≤ r := hp.le.trans hpr
  have hr₀ : 0 < r := one_pos.trans_le hr
  have hL : 0 < resolventConstant p T := resolventConstant_pos p (NNReal.coe_pos.2 hT₀)
  -- In the right half-plane this is the semigroup at the time `-log w`.
  have key {w : ℂ} (hw : ‖w‖ = Real.exp (-(π * resolventConstant p T))) (hre : 0 ≤ w.re) :
      ‖WithLp.toLp (.ofReal r) (walshMultiplier (fun S ↦ w ^ #S) f)‖ ≤
        (Real.exp 1 + 1 / π) * (4 * resolventConstant p T ^ 2 + 1) *
          ‖WithLp.toLp (.ofReal r) f‖ := by
    have hw₀ : w ≠ 0 := norm_pos_iff.1 (hw ▸ Real.exp_pos _)
    have hpow : (fun S : Finset ι ↦ w ^ #S) =
        fun S ↦ Complex.exp (-(-Complex.log w * #S)) := by
      funext S
      rw [neg_mul, neg_neg, mul_comm, Complex.exp_natCast_mul, Complex.exp_log hw₀]
    rw [hpow]
    exact (norm_toLp_le_mul_norm_toLp_iff hr₀).2
      (cubeNorm_norm_walshMultiplier_exp_neg_mul_card_le hp hpr hT (abs_arg_neg_log_le hL hw hre) f)
  rcases le_total 0 w.re with hre | hre
  · exact key hw hre
  -- In the left half-plane flip every sign, that is, compose with noise of parameter `-1`.
  · have hflip : walshMultiplier (fun S ↦ w ^ #S) f =
        cubeNoise (-1) (walshMultiplier (fun S ↦ (-w) ^ #S) f) := by
      apply walshCoeff_injective
      funext S
      rw [walshCoeff_cubeNoise, walshCoeff_walshMultiplier, walshCoeff_walshMultiplier,
        neg_pow w, mul_smul, ← Complex.coe_smul, smul_smul]
      norm_num [← mul_pow]
    have h := (norm_toLp_le_mul_norm_toLp_iff hr₀ (C := 1)
      (g := walshMultiplier (fun S ↦ (-w) ^ #S) f)).2 (by
        simpa only [one_mul] using
          cubeNorm_norm_cubeNoise_le (by norm_num : |(-1 : ℝ)| ≤ 1) hr _)
    rw [one_mul, ← hflip] at h
    exact h.trans (key (by rwa [norm_neg]) (by simpa using hre))

/-- The bound for the first-order projection on a complex space. -/
private theorem norm_toLp_rademacherProjection_le (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) (f : (ι → ZMod 2) → E) :
    ‖WithLp.toLp (.ofReal r) (rademacherProjection f)‖ ≤
      Real.exp (π * resolventConstant p T) *
        ((Real.exp 1 + 1 / π) * (4 * resolventConstant p T ^ 2 + 1)) *
          ‖WithLp.toLp (.ofReal r) f‖ := by
  have hr : 1 ≤ r := hp.le.trans hpr
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  rcases eq_zero_or_pos T with rfl | hT₀
  · rw [norm_toLp_eq_zero_of_tau_le_zero hp hpr hT]
    positivity
  let v (S : Finset ι) := WithLp.toLp (.ofReal r) (fun x ↦ walsh S x • walshCoeff f S)
  -- The projection is the derivative at zero of the polynomial `w ↦ ∑ S, w ^ #S • v S`.
  have hd (w : ℂ) : HasDerivAt (fun w : ℂ ↦ ∑ S, w ^ #S • v S)
      (∑ S, (#S * w ^ (#S - 1)) • v S) w :=
    .fun_sum fun S _ ↦ (hasDerivAt_pow #S w).smul_const (v S)
  have hproj : ∑ S, (#S * (0 : ℂ) ^ (#S - 1)) • v S =
      WithLp.toLp (.ofReal r) (rademacherProjection f) := by
    rw [sum_smul_toLp_walsh_smul]
    congr 1
    apply walshCoeff_injective
    funext S
    rw [walshCoeff_walshMultiplier, walshCoeff_rademacherProjection]
    rcases #S with _ | _ | n <;> simp
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0)
    (Real.exp_pos (-(π * resolventConstant p T)))
    (Differentiable.diffContOnCl fun w ↦ (hd w).differentiableAt) fun w hw ↦ by
      rw [sum_smul_toLp_walsh_smul]
      exact norm_toLp_walshMultiplier_pow_card_le hp hpr hT₀ hT f (mem_sphere_zero_iff_norm.1 hw)
  rw [(hd 0).deriv, hproj, div_eq_mul_inv, ← Real.exp_neg, neg_neg] at h
  exact h.trans_eq (by ring)

end Complex

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Nontrivial type bounds the first-order Rademacher projection.** Let `E` be a real normed space
of Rademacher type `p > 1` with constant `T` at the moment `r ≥ p`, and let
`L = resolventConstant p T`. The first-order Rademacher projection on `E`-valued functions on the
cube has norm at most `exp (π L) (e + 1 / π) (4 L² + 1)` on the uniform `Lʳ` norm, for every
number of coordinates. A complex space is covered through its real structure. -/
theorem cubeNorm_norm_rademacherProjection_le (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) (f : (ι → ZMod 2) → E) :
    cubeNorm r (fun x ↦ ‖rademacherProjection f x‖) ≤
      Real.exp (π * resolventConstant p T) *
        ((Real.exp 1 + 1 / π) * (4 * resolventConstant p T ^ 2 + 1)) *
          cubeNorm r (fun x ↦ ‖f x‖) := by
  have hr : 1 ≤ r := hp.le.trans hpr
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  have : Fact (ENNReal.ofReal r ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  let J : E →ₗᵢ[ℝ] GaussianComplexification (.ofReal r) E := GaussianComplexification.ofRealLI
  have h := (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le hr)).1
    (norm_toLp_rademacherProjection_le hp hpr
      ((GaussianComplexification.tau_eq (ENNReal.ofReal_le_ofReal hpr) le_rfl).trans_le hT)
      fun x ↦ J (f x))
  have hJ (x : ι → ZMod 2) :
      rademacherProjection (fun y ↦ J (f y)) x = J (rademacherProjection f x) :=
    (J.toLinearMap.map_rademacherProjection f x).symm
  simpa only [hJ, J.norm_map] using h

/-- The comparison of the two forms of the constant. -/
private theorem exp_mul_le_mul_exp {L : ℝ} (hL : 1 ≤ L) :
    Real.exp (π * L) * ((Real.exp 1 + 1 / π) * (4 * L ^ 2 + 1)) ≤
      10 * L * Real.exp (2 * π * L) := by
  have he : Real.exp 1 + 1 / π ≤ 4 := by
    have h : 1 / π ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
    linarith [Real.exp_one_lt_three]
  have hexp : 3 * L ≤ Real.exp (π * L) :=
    calc 3 * L ≤ π * L := by gcongr; exact Real.pi_gt_three.le
      _ ≤ Real.exp (π * L) := by linarith [Real.add_one_le_exp (π * L)]
  calc Real.exp (π * L) * ((Real.exp 1 + 1 / π) * (4 * L ^ 2 + 1))
      ≤ Real.exp (π * L) * (4 * (4 * L ^ 2 + 1)) := by gcongr
    _ ≤ Real.exp (π * L) * (10 * L * (3 * L)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    _ ≤ Real.exp (π * L) * (10 * L * Real.exp (π * L)) := by gcongr
    _ = 10 * L * Real.exp (2 * π * L) := by
        rw [mul_assoc 2, two_mul, Real.exp_add]
        ring

/-- The bound of `cubeNorm_norm_rademacherProjection_le` for the first-order Rademacher projection
on a real normed space of Rademacher type `p > 1`, with the simpler constant `10 L exp (2 π L)`,
where `L = resolventConstant p T`. -/
theorem cubeNorm_norm_rademacherProjection_le_mul_exp (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) (f : (ι → ZMod 2) → E) :
    cubeNorm r (fun x ↦ ‖rademacherProjection f x‖) ≤
      10 * resolventConstant p T * Real.exp (2 * π * resolventConstant p T) *
        cubeNorm r (fun x ↦ ‖f x‖) := by
  refine (cubeNorm_norm_rademacherProjection_le hp hpr hT f).trans ?_
  cases subsingleton_or_nontrivial E
  · have hr : r ≠ 0 := (one_pos.trans_le (hp.le.trans hpr)).ne'
    have hf : cubeNorm r (fun x ↦ ‖f x‖) = 0 := by
      simp [cubeNorm_def, Subsingleton.elim (f _) 0, Real.zero_rpow, hr]
    rw [hf, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right (exp_mul_le_mul_exp ?_) (cubeNorm_nonneg _ _)
    have hT₁ : (1 : ℝ) ≤ T := by
      have h := (eLpNorm_le_tau (E := E) (ENNReal.ofReal_pos.2 (one_pos.trans hp)).ne').trans hT
      rw [Measure.isUnitLaw_rademacherMeasure.eLpNorm_id
        (ENNReal.ofReal_pos.2 (one_pos.trans_le (hp.le.trans hpr))).ne'] at h
      exact_mod_cast h
    have hpow : 1 ≤ (2 * T : ℝ) ^ p.conjExponent :=
      Real.one_le_rpow (by linarith) (Real.HolderConjugate.conjExponent hp).symm.nonneg
    rw [resolventConstant_def]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hpow

/-- **Nontrivial type implies K-convexity.** If a real normed space has finite Rademacher type
constant at some exponent `p > 1`, for any nonzero random moment `s`, then the first-order
Rademacher projections on finite cubes are uniformly bounded on `L^q` for every `1 < q < ∞`. -/
theorem exists_uniform_rademacherProjection_bound_of_tau_lt_top {p q s : ℝ≥0∞} (hp : 1 < p)
    (hs : s ≠ 0) (hT : tau E rademacherMeasure p s < ∞) (hq : 1 < q) (hq' : q ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
      eLpNorm (rademacherProjection f) q (uniformOn Set.univ) ≤
        C * eLpNorm f q (uniformOn Set.univ) := by
  -- Lower the exponent to at most two and take the second random moment.
  have hp₂ : min p 2 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right p 2)
  have hs₁ : min s 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right s 1)
  have hp₁ : 1 < (min p 2).toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₂).2 (lt_min hp ENNReal.one_lt_two)
  have hp₂' : (min p 2).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top (min_le_right p 2)
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (min p 2).toReal) := ⟨ENNReal.one_le_ofReal.2 hp₁.le⟩
  have hT' : tau E rademacherMeasure (.ofReal (min p 2).toReal) (.ofReal 2) < ∞ := by
    refine (tau_rademacherMeasure_lt_top_iff
      (ENNReal.toReal_pos (lt_min (pos_iff_ne_zero.2 hs) one_pos).ne' hs₁) two_pos).1 ?_
    rw [ENNReal.ofReal_toReal hs₁]
    refine ((tau_mono_moment (min_le_left s 1)).trans
      (tau_mono_sequence_exponent (ENNReal.ofReal_pos.2 (one_pos.trans hp₁)).ne' ?_)).trans_lt hT
    rw [ENNReal.ofReal_toReal hp₂]
    exact min_le_left p 2
  let L : ℝ := resolventConstant (min p 2).toReal
    (tau E rademacherMeasure (.ofReal (min p 2).toReal) (.ofReal 2)).toNNReal
  have hC : 0 ≤ Real.exp (π * L) * ((Real.exp 1 + 1 / π) * (4 * L ^ 2 + 1)) := by positivity
  refine (exists_uniform_rademacherProjection_bound_iff ENNReal.one_lt_two hq
    ENNReal.ofNat_ne_top hq').1 ⟨(Real.exp (π * L) *
      ((Real.exp 1 + 1 / π) * (4 * L ^ 2 + 1))).toNNReal, fun n f ↦ ?_⟩
  rw [← ENNReal.ofReal_ofNat 2, eLpNorm_uniformOn_univ_eq_ofReal_cubeNorm two_pos,
    eLpNorm_uniformOn_univ_eq_ofReal_cubeNorm two_pos, ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal
    (cubeNorm_norm_rademacherProjection_le hp₁ hp₂' (ENNReal.coe_toNNReal hT'.ne).ge f)

end Real

end TauCeti.TypeCotype
