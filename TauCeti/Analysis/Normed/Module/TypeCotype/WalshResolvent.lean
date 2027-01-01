/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Multiplier
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.ConjExponents

import TauCeti.Analysis.Fourier.BooleanCube.Noise.Erasure
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Analysis.Normed.Module.TypeCotype.CommutingProjections
import TauCeti.Analysis.Semigroups.Resolvent.SectorBound
import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# The Walsh resolvent on spaces of nontrivial type

On functions from the cube `ι → ZMod 2` to a complex normed space `E`, let `A` multiply the Walsh
coefficient at `S` by its degree `#S`. If `E` has real Rademacher type `p > 1`, the resolvents
`(z - A)⁻¹` are bounded on the uniform `Lʳ` norms, `p ≤ r < ∞`, outside a sector of half-angle less
than `π / 2` about the positive real axis, by constants that do not depend on the number of
coordinates.

The semigroup `exp (-t A)` is Boolean noise with parameter `ρ = exp (-t)`, which is an average of
commuting contractive projections (`TauCeti.cubeNoise_eq_sum_coordinateAverage`). The gap estimate
for such averages gives `‖f‖ ≤ 4 (2T)^p' ‖f + cubeNoise ρ f‖` in `Lʳ`
(`cubeNorm_norm_le_mul_cubeNorm_norm_add_cubeNoise`), where `p'` is the conjugate exponent of `p`
and `T` bounds the type constant. The rotated orbits of the semigroup turn it into the two resolvent
bounds, with `L = resolventConstant p T = 4π (2T)^p'`:

* `cubeNorm_norm_walshMultiplier_inv_mul_I_sub_card_le`: the bound `L / |s|` at `z = i s`, for real
  `s ≠ 0`;
* `cubeNorm_norm_walshMultiplier_inv_sub_card_le`: the bound `2 L / (sin θ ‖z‖)` for
  `θ ≤ |arg z|`, where `θ = arctan (2 L)`.

These resolvent bounds make the Walsh semigroup analytic, uniformly in the dimension. Analyticity in
turn bounds the first-order Rademacher projection, which is how nontrivial type implies
K-convexity. The space `E` need not be complete.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.26–7.4.27, pp. 127–128.
* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. (2) 115
  (1982), 375–392.
-/

public section

open Finset TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti.TypeCotype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p r : ℝ} {T : ℝ≥0}

section Gap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A coordinate average contracts the `ℓʳ` norm. -/
private theorem norm_withLpMap_coordinateAverage_le (hr : 1 ≤ r) (s : Finset ι)
    (v : PiLp (.ofReal r) fun _ : ι → ZMod 2 ↦ E) :
    ‖(coordinateAverage s).withLpMap (.ofReal r) v‖ ≤ 1 * ‖v‖ := by
  rw [LinearMap.coe_withLpMap, WithLp.map]
  simpa only [WithLp.toLp_ofLp] using
    (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le hr)
      (f := coordinateAverage s v.ofLp) (g := v.ofLp) (C := 1)).2
      (by simpa using cubeNorm_norm_coordinateAverage_le s hr v.ofLp)

/-- **Gap estimate for Boolean noise.** Let `E` have real Rademacher type `p > 1` with constant
`T` at the moment `r ≥ p`. For `0 ≤ ρ ≤ 1` the operator `1 + cubeNoise ρ` is bounded below on the
uniform `Lʳ` norm of `E`-valued functions on the cube, with a constant that depends neither on
`ρ` nor on the number of coordinates. -/
theorem cubeNorm_norm_le_mul_cubeNorm_norm_add_cubeNoise (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (f : (ι → ZMod 2) → E) :
    cubeNorm r (fun x ↦ ‖f x‖) ≤
      4 * (2 * T) ^ p.conjExponent * cubeNorm r (fun x ↦ ‖f x + cubeNoise ρ f x‖) := by
  have hr : 1 ≤ r := hp.le.trans hpr
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  -- The coordinate averages as commuting contractive projections of `ℓʳ`.
  let P (s : Finset ι) :=
    ((coordinateAverage (E := E) s).withLpMap (.ofReal r)).mkContinuous 1
      (norm_withLpMap_coordinateAverage_le hr s)
  have hP (s : Finset ι) (v : PiLp (.ofReal r) fun _ : ι → ZMod 2 ↦ E) :
      P s v = WithLp.toLp (.ofReal r) (coordinateAverage s v.ofLp) := by
    dsimp only [P]
    rw [LinearMap.mkContinuous_apply, LinearMap.coe_withLpMap, WithLp.map]
  have hmul (s t : Finset ι) : P s * P t = P (s ∪ t) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [mul_apply_eq_comp, hP, coordinateAverage_coordinateAverage]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have ht := tau_piLp_le (κ := ι → ZMod 2) (E := E) (ν := rademacherMeasure)
    (p := .ofReal p) (r := .ofReal r) ENNReal.ofReal_ne_top le_rfl
  rw [min_eq_left (ENNReal.ofReal_le_ofReal hpr)] at ht
  have h := norm_le_mul_norm_add_sum_smul_apply (P := P)
    (w := fun s ↦ (1 - ρ) ^ #s * ρ ^ (Fintype.card ι - #s))
    (fun s ↦ (hmul s s).trans (by rw [union_self]))
    (fun s ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _)
    (fun s t _ ↦ (hmul s t).trans (by rw [union_comm, ← hmul]))
    (fun s ↦ mul_nonneg (pow_nonneg (sub_nonneg.2 hρ₁) _) (pow_nonneg hρ₀ _))
    (by rw [Fintype.sum_pow_mul_eq_add_pow, sub_add_cancel, one_pow])
    (.conjExponent hp)
    ((tau_mono_moment (ENNReal.one_le_ofReal.2 hr)).trans (ht.trans hT))
    (WithLp.toLp (.ofReal r) f)
  have hsum : WithLp.toLp (.ofReal r) f +
      (∑ s, ((1 - ρ) ^ #s * ρ ^ (Fintype.card ι - #s)) • P s) (WithLp.toLp (.ofReal r) f) =
        WithLp.toLp (.ofReal r) (f + cubeNoise ρ f) := by
    rw [cubeNoise_eq_sum_coordinateAverage, WithLp.toLp_add, WithLp.toLp_sum]
    simp only [_root_.sum_apply, _root_.smul_apply, hP, WithLp.toLp_smul]
  rw [hsum] at h
  simpa only [Pi.add_apply] using (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le hr)).1 h

/-- If the real type constant vanishes, every function on the cube has zero uniform
`Lʳ` norm. -/
theorem cubeNorm_norm_eq_zero_of_tau_le_zero (hp : 0 < p) (hr : 0 < r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ (0 : ℝ≥0)) (g : (ι → ZMod 2) → E) :
    cubeNorm r (fun x ↦ ‖g x‖) = 0 := by
  cases subsingleton_or_nontrivial E
  · simp [cubeNorm_def, Subsingleton.elim (g _) 0, Real.zero_rpow, hr.ne']
  · have h := (eLpNorm_le_tau (E := E) (ENNReal.ofReal_pos.2 hp).ne').trans hT
    rw [MeasureTheory.Measure.isUnitLaw_rademacherMeasure.eLpNorm_id
      (ENNReal.ofReal_pos.2 hr).ne', ENNReal.coe_zero] at h
    exact (one_pos.not_ge h).elim

/-- If the real type constant vanishes, every function on the cube has zero counting
`ℓʳ` norm. -/
theorem norm_toLp_eq_zero_of_tau_le_zero (hp : 0 < p) (hr : 0 < r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ (0 : ℝ≥0)) (g : (ι → ZMod 2) → E) :
    ‖WithLp.toLp (.ofReal r) g‖ = 0 := by
  rw [norm_toLp_eq_rpow_mul_cubeNorm hr, cubeNorm_norm_eq_zero_of_tau_le_zero hp hr hT, mul_zero]

end Gap

/-- The constant `4π (2T)^p'`, where `p'` is the conjugate exponent of `p`, in the resolvent bound
for the Walsh degree operator on the imaginary axis over a space of real type `p` with constant
`T`. -/
noncomputable def resolventConstant (p T : ℝ) : ℝ := 4 * π * (2 * T) ^ p.conjExponent

/-- The defining formula of the resolvent constant. -/
theorem resolventConstant_def (p T : ℝ) :
    resolventConstant p T = 4 * π * (2 * T) ^ p.conjExponent := (rfl)

/-- The resolvent constant is nonnegative. -/
theorem resolventConstant_nonneg (p : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ resolventConstant p T := by
  rw [resolventConstant_def]
  positivity

/-- The resolvent constant is positive for a positive type constant. -/
theorem resolventConstant_pos (p : ℝ) {T : ℝ} (hT : 0 < T) : 0 < resolventConstant p T := by
  rw [resolventConstant_def]
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The imaginary-axis and sector bounds for the Walsh expansion of `g` in `ℓʳ`, in terms of
the degree operator. -/
private theorem norm_toLp_le_of_tau_le (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) (g : (ι → ZMod 2) → E) :
    (∀ s : ℝ, |s| * ‖WithLp.toLp (.ofReal r) g‖ ≤ resolventConstant p T *
      ‖WithLp.toLp (.ofReal r)
        ((s * Complex.I) • g - walshMultiplier (fun S ↦ (#S : ℂ)) g)‖) ∧
    ∀ z : ℂ, Real.arctan (2 * resolventConstant p T) ≤ |z.arg| →
      Real.sin (Real.arctan (2 * resolventConstant p T)) * ‖z‖ * ‖WithLp.toLp (.ofReal r) g‖ ≤
        2 * resolventConstant p T *
          ‖WithLp.toLp (.ofReal r) (z • g - walshMultiplier (fun S ↦ (#S : ℂ)) g)‖ := by
  have hr : 1 ≤ r := hp.le.trans hpr
  have hr₀ : 0 < r := one_pos.trans_le hr
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  have hL : resolventConstant p T = π * (4 * (2 * T) ^ p.conjExponent) := by
    rw [resolventConstant_def]
    ring
  let b (t : ℝ) (S : Finset ι) : ℂ := Complex.exp (-(t * #S))
  have hb (t : ℝ) (f : (ι → ZMod 2) → E) :
      walshMultiplier (b t) f = cubeNoise (Real.exp (-t)) f := walshMultiplier_exp_neg_mul_card t f
  have hS (t : ℝ) (ht : 0 ≤ t) (w : PiLp (.ofReal r) fun _ : ι → ZMod 2 ↦ E) :
      ‖(walshMultiplier (b t)).withLpMap (.ofReal r) w‖ ≤ ‖w‖ := by
    have h := (norm_toLp_le_mul_norm_toLp_iff hr₀ (C := 1) (g := w.ofLp)).2 <| by
      simpa using cubeNorm_norm_cubeNoise_le (ρ := Real.exp (-t))
        (by rw [Real.abs_exp]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 ht)) hr w.ofLp
    rw [LinearMap.coe_withLpMap, WithLp.map, hb]
    rwa [one_mul, WithLp.toLp_ofLp] at h
  let v (S : Finset ι) := WithLp.toLp (.ofReal r) (fun x ↦ walsh S x • walshCoeff g S)
  have hv (t : ℝ) (S : Finset ι) :
      (walshMultiplier (b t)).withLpMap (.ofReal r) (v S) = Complex.exp (-(t * #S)) • v S := by
    rw [LinearMap.coe_withLpMap, WithLp.map, WithLp.ofLp_toLp, walshMultiplier_walsh_smul,
      ← WithLp.toLp_smul]
    congr 1
    funext x
    exact smul_comm _ _ _
  have hg : ∑ S, v S = WithLp.toLp (.ofReal r) g := by
    rw [← WithLp.toLp_sum]
    congr 1
    funext x
    simp
  have hAg : ∑ S, (#S : ℂ) • v S =
      WithLp.toLp (.ofReal r) (walshMultiplier (fun S ↦ (#S : ℂ)) g) :=
    sum_smul_toLp_walsh_smul (fun S ↦ (#S : ℂ)) g
  have hgap (t : ℝ) (ht : 0 ≤ t) : ‖∑ S, v S‖ ≤ 4 * (2 * T) ^ p.conjExponent *
      ‖∑ S, v S + (walshMultiplier (b t)).withLpMap (.ofReal r) (∑ S, v S)‖ := by
    rw [hg, LinearMap.coe_withLpMap, WithLp.map, WithLp.ofLp_toLp, hb, ← WithLp.toLp_add]
    exact (norm_toLp_le_mul_norm_toLp_iff hr₀).2
      (cubeNorm_norm_le_mul_cubeNorm_norm_add_cubeNoise hp hpr hT (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)) g)
  have haxis := Semigroups.abs_mul_norm_sum_le_of_forall_norm_sum_le_mul_norm_add
    hS (fun t _ ↦ hv t) (by positivity) hgap
  have hsector (z : ℂ) :=
    Semigroups.sin_arctan_mul_norm_mul_norm_sum_le_of_forall_norm_sum_le_mul_norm_add
      hS (fun t _ ↦ hv t) (by positivity) hgap (z := z)
  simpa only [hg, hAg, ← hL, ← WithLp.toLp_smul, ← WithLp.toLp_sub] using And.intro haxis hsector

/-- **The Walsh resolvent on the imaginary axis.** Let `E` be a complex normed space of real
Rademacher type `p > 1` with constant `T` at the moment `r ≥ p`. For real `s ≠ 0` the resolvent
`(i s - A)⁻¹` of the Walsh degree operator, which multiplies the Walsh coefficient at `S` by
`(i s - #S)⁻¹`, has norm at most `4π (2T)^p' / |s|` on the uniform `Lʳ` norm, for every number of
coordinates. -/
theorem cubeNorm_norm_walshMultiplier_inv_mul_I_sub_card_le (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) {s : ℝ} (hs : s ≠ 0)
    (f : (ι → ZMod 2) → E) :
    cubeNorm r (fun x ↦ ‖walshMultiplier (fun S ↦ (s * Complex.I - #S : ℂ)⁻¹) f x‖) ≤
      resolventConstant p T / |s| * cubeNorm r (fun x ↦ ‖f x‖) := by
  have hz (n : ℕ) : (s * Complex.I : ℂ) ≠ n := fun h ↦ hs (by simpa using congrArg Complex.im h)
  have h := (norm_toLp_le_of_tau_le hp hpr hT
    (walshMultiplier (fun S ↦ (s * Complex.I - #S : ℂ)⁻¹) f)).1 s
  rw [smul_sub_walshMultiplier_walshMultiplier_inv (a := fun S ↦ (#S : ℂ)) (fun S ↦ hz #S)] at h
  refine (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le (hp.le.trans hpr))).1 ?_
  rwa [div_mul_eq_mul_div, le_div_iff₀' (abs_pos.2 hs)]

/-- **The Walsh resolvent outside a sector.** Let `E` be a complex normed space of real Rademacher
type `p > 1` with constant `T` at the moment `r ≥ p`, and let `L = resolventConstant p T` and
`θ = arctan (2 L) < π / 2`. For `θ ≤ |arg z|` the resolvent `(z - A)⁻¹` of the Walsh degree
operator, which multiplies the Walsh coefficient at `S` by `(z - #S)⁻¹`, has norm at most
`2 L / (sin θ ‖z‖)` on the uniform `Lʳ` norm, for every number of coordinates. The hypothesis
excludes `z = 0` unless `E` is trivial. -/
theorem cubeNorm_norm_walshMultiplier_inv_sub_card_le (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T) {z : ℂ}
    (hz : Real.arctan (2 * resolventConstant p T) ≤ |z.arg|) (f : (ι → ZMod 2) → E) :
    cubeNorm r (fun x ↦ ‖walshMultiplier (fun S ↦ (z - #S : ℂ)⁻¹) f x‖) ≤
      2 * resolventConstant p T / (Real.sin (Real.arctan (2 * resolventConstant p T)) * ‖z‖) *
        cubeNorm r (fun x ↦ ‖f x‖) := by
  have hr₀ : 0 < r := one_pos.trans_le (hp.le.trans hpr)
  rcases eq_zero_or_pos T with rfl | hT₀
  · simp only [cubeNorm_norm_eq_zero_of_tau_le_zero (one_pos.trans hp) hr₀ hT, mul_zero, le_refl]
  have hL : 0 < resolventConstant p T := resolventConstant_pos p (NNReal.coe_pos.2 hT₀)
  have hθ : 0 < Real.arctan (2 * resolventConstant p T) := Real.arctan_pos.2 (by positivity)
  have hz₀ : z ≠ 0 := by
    rintro rfl
    simp only [Complex.arg_zero, abs_zero] at hz
    exact hz.not_gt hθ
  have hzn (n : ℕ) : z ≠ n := by
    rintro rfl
    rw [Complex.natCast_arg, abs_zero] at hz
    exact hz.not_gt hθ
  have hsin : 0 < Real.sin (Real.arctan (2 * resolventConstant p T)) :=
    Real.sin_arctan_pos.2 (by positivity)
  have h := (norm_toLp_le_of_tau_le hp hpr hT
    (walshMultiplier (fun S ↦ (z - #S : ℂ)⁻¹) f)).2 z hz
  rw [smul_sub_walshMultiplier_walshMultiplier_inv (a := fun S ↦ (#S : ℂ)) (fun S ↦ hzn #S)] at h
  refine (norm_toLp_le_mul_norm_toLp_iff hr₀).1 ?_
  rwa [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hsin (norm_pos_iff.2 hz₀))]

/-- For `L = resolventConstant p T` and `|arg w| ≥ arctan (2 L)`, the squared Walsh resolvent
scaled by `‖w‖ ^ 2` has norm at most `4 L² + 1` on `ℓʳ`, uniformly in the dimension. -/
theorem sq_mul_norm_toLp_walshMultiplier_inv_sq_le (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T)
    (f : (ι → ZMod 2) → E) {w : ℂ} (hw : Real.arctan (2 * resolventConstant p T) ≤ |w.arg|) :
    ‖w‖ ^ 2 * ‖WithLp.toLp (.ofReal r)
        (walshMultiplier (fun S ↦ ((w - #S : ℂ) ^ 2)⁻¹) f)‖ ≤
      (4 * resolventConstant p T ^ 2 + 1) * ‖WithLp.toLp (.ofReal r) f‖ := by
  have hr₀ : 0 < r := one_pos.trans_le (hp.le.trans hpr)
  rcases eq_zero_or_pos T with rfl | hT₀
  · simp only [norm_toLp_eq_zero_of_tau_le_zero (one_pos.trans hp) hr₀ hT, mul_zero, le_refl]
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

end TauCeti.TypeCotype
