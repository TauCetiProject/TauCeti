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

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Fourier.BooleanCube.Noise.Erasure
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Analysis.Normed.Module.TypeCotype.CommutingProjections
import TauCeti.Analysis.Semigroups.SectorBound
import TauCeti.MeasureTheory.Function.Lp.PiLp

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

open Finset MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti.TypeCotype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p r : ℝ} {T : ℝ≥0}

/-- On the cube, a norm inequality for the `ℓʳ` norms is the same inequality for the normalized
`Lʳ` norms. -/
private theorem norm_toLp_le_mul_norm_toLp_iff {E : Type*} [SeminormedAddCommGroup E] (hr : 0 < r)
    {C : ℝ} {f g : (ι → ZMod 2) → E} :
    ‖WithLp.toLp (.ofReal r) f‖ ≤ C * ‖WithLp.toLp (.ofReal r) g‖ ↔
      cubeNorm r (fun x ↦ ‖f x‖) ≤ C * cubeNorm r (fun x ↦ ‖g x‖) := by
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  rw [norm_toLp_eq_rpow_mul_cubeNorm hr, norm_toLp_eq_rpow_mul_cubeNorm hr, mul_left_comm,
    mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hN _)]

/-- A linear operator on functions on the cube, acting on `ℓʳ`. -/
private noncomputable def piLpMap {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (r : ℝ) (A : Module.End 𝕜 ((ι → ZMod 2) → E)) :
    Module.End 𝕜 (PiLp (.ofReal r) fun _ : ι → ZMod 2 ↦ E) :=
  (WithLp.linearEquiv (.ofReal r) 𝕜 ((ι → ZMod 2) → E)).symm.toLinearMap ∘ₗ A ∘ₗ
    (WithLp.linearEquiv (.ofReal r) 𝕜 ((ι → ZMod 2) → E)).toLinearMap

omit [Fintype ι] [DecidableEq ι] in
private theorem piLpMap_toLp {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A : Module.End 𝕜 ((ι → ZMod 2) → E)) (f : (ι → ZMod 2) → E) :
    piLpMap r A (WithLp.toLp (.ofReal r) f) = WithLp.toLp (.ofReal r) (A f) := rfl

section Gap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite `ℓʳ` sums inherit type `p ≤ r` at the moment `r`, with the same constant. -/
private theorem tau_piLp_le {κ : Type*} [Fintype κ] [Fact (1 ≤ ENNReal.ofReal r)] (hp : 1 ≤ p)
    (hpr : p ≤ r) :
    tau (PiLp (.ofReal r) fun _ : κ ↦ E) rademacherMeasure (.ofReal p) (.ofReal r) ≤
      tau E rademacherMeasure (.ofReal p) (.ofReal r) := by
  let : MeasurableSpace κ := ⊤
  have : DiscreteMeasurableSpace κ := ⟨fun _ ↦ trivial⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have h := tau_Lp_le (E := E) (μ := (Measure.count : Measure κ)) (ν := rademacherMeasure)
    (p := .ofReal p) (r := .ofReal r) (s := .ofReal r) ENNReal.ofReal_ne_top le_rfl
  rw [min_eq_left (ENNReal.ofReal_le_ofReal hpr)] at h
  exact (PiLp.toLpCount (ι := κ) (.ofReal r) ℝ E).tau_le.trans h

/-- A coordinate average contracts the `ℓʳ` norm. -/
private theorem norm_piLpMap_coordinateAverage_le (hr : 1 ≤ r) (s : Finset ι)
    (v : PiLp (.ofReal r) fun _ : ι → ZMod 2 ↦ E) :
    ‖piLpMap r (coordinateAverage s) v‖ ≤ 1 * ‖v‖ :=
  (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le hr)
    (f := coordinateAverage s v.ofLp) (g := v.ofLp)).2 <| by
      simpa using cubeNorm_norm_coordinateAverage_le s hr v.ofLp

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
  let P (s : Finset ι) := (piLpMap r (coordinateAverage (E := E) s)).mkContinuous 1
    (norm_piLpMap_coordinateAverage_le hr s)
  have hP (s : Finset ι) (g : (ι → ZMod 2) → E) :
      P s (WithLp.toLp (.ofReal r) g) = WithLp.toLp (.ofReal r) (coordinateAverage s g) := rfl
  have hmul (s t : Finset ι) : P s * P t = P (s ∪ t) :=
    ContinuousLinearMap.ext fun v ↦ congrArg (WithLp.toLp (.ofReal r))
      (coordinateAverage_coordinateAverage s t v.ofLp)
  have h := norm_le_mul_norm_add_sum_smul_apply (P := P)
    (w := fun s ↦ (1 - ρ) ^ #s * ρ ^ (Fintype.card ι - #s))
    (fun s ↦ (hmul s s).trans (by rw [union_self]))
    (fun s ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _)
    (fun s t _ ↦ (hmul s t).trans (by rw [union_comm, ← hmul]))
    (fun s ↦ mul_nonneg (pow_nonneg (sub_nonneg.2 hρ₁) _) (pow_nonneg hρ₀ _))
    (by rw [Fintype.sum_pow_mul_eq_add_pow, sub_add_cancel, one_pow])
    (.conjExponent hp)
    ((tau_mono_moment (ENNReal.one_le_ofReal.2 hr)).trans ((tau_piLp_le hp.le hpr).trans hT))
    (WithLp.toLp (.ofReal r) f)
  have hsum : WithLp.toLp (.ofReal r) f +
      (∑ s, ((1 - ρ) ^ #s * ρ ^ (Fintype.card ι - #s)) • P s) (WithLp.toLp (.ofReal r) f) =
        WithLp.toLp (.ofReal r) (f + cubeNoise ρ f) := by
    rw [cubeNoise_eq_sum_coordinateAverage, WithLp.toLp_add, WithLp.toLp_sum]
    simp only [_root_.sum_apply, _root_.smul_apply, hP, WithLp.toLp_smul]
  rw [hsum] at h
  simpa only [Pi.add_apply] using (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le hr)).1 h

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

/-- The sectorial bounds for a finite sum of eigenvectors `v k` of the generator, with eigenvalues
`a k`, when `S t` multiplies `v k` by `exp (-t a k)`. -/
private theorem norm_sum_le_of_gap {κ F : Type*} [Fintype κ] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {S : ℝ → F →ₗ[ℂ] F} {a : κ → ℂ} {v : κ → F}
    (hS : ∀ t, 0 ≤ t → ∀ w, ‖S t w‖ ≤ ‖w‖)
    (hv : ∀ t k, S t (v k) = Complex.exp (-(t * a k)) • v k) {M : ℝ} (hM : 0 ≤ M)
    (hgap : ∀ t, 0 ≤ t → ‖∑ k, v k‖ ≤ M * ‖∑ k, v k + S t (∑ k, v k)‖) :
    (∀ s : ℝ, |s| * ‖∑ k, v k‖ ≤
      π * M * ‖(s * Complex.I) • ∑ k, v k - ∑ k, a k • v k‖) ∧
    ∀ z : ℂ, Real.arctan (2 * (π * M)) ≤ |z.arg| →
      Real.sin (Real.arctan (2 * (π * M))) * ‖z‖ * ‖∑ k, v k‖ ≤
        2 * (π * M) * ‖z • ∑ k, v k - ∑ k, a k • v k‖ := by
  have hS₀ : S 0 (∑ k, v k) = ∑ k, v k := by simp [map_sum, hv]
  have hd (t : ℝ) (_ : 0 ≤ t) :
      HasDerivWithinAt (fun u ↦ S u (∑ k, v k)) (-S t (∑ k, a k • v k)) (Set.Ici 0) t := by
    have hk (k : κ) : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u * a k)) • v k)
        (-(Complex.exp (-(t * a k)) • a k • v k)) t := by
      have h := (((hasDerivAt_id' t).ofReal_comp.mul_const (a k)).fun_neg.cexp).smul_const (v k)
      refine h.congr_deriv ?_
      simp [smul_smul]
    simp only [map_sum, map_smul, hv]
    refine ((HasDerivAt.fun_sum fun k (_ : k ∈ univ) ↦ hk k).congr_deriv ?_).hasDerivWithinAt
    rw [sum_neg_distrib]
    exact congrArg Neg.neg (sum_congr rfl fun k _ ↦ smul_comm _ _ _)
  exact ⟨Semigroups.abs_mul_norm_le_of_forall_norm_le_mul_norm_add hS hS₀ hd hM hgap,
    fun _ ↦ Semigroups.sin_arctan_mul_norm_mul_norm_le_of_forall_norm_le_mul_norm_add
      hS hS₀ hd hM hgap⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The two bounds of `norm_sum_le_of_gap` for the Walsh expansion of `g` in `ℓʳ`, in terms of the
degree operator. -/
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
      ‖piLpMap r (walshMultiplier (b t)) w‖ ≤ ‖w‖ := by
    have h := (norm_toLp_le_mul_norm_toLp_iff hr₀ (C := 1) (g := w.ofLp)).2 <| by
      simpa using cubeNorm_norm_cubeNoise_le (ρ := Real.exp (-t))
        (by rw [Real.abs_exp]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 ht)) hr w.ofLp
    rwa [one_mul, ← hb, ← piLpMap_toLp] at h
  let v (S : Finset ι) := WithLp.toLp (.ofReal r) (fun x ↦ walsh S x • walshCoeff g S)
  have hv (t : ℝ) (S : Finset ι) :
      piLpMap r (walshMultiplier (b t)) (v S) = Complex.exp (-(t * #S)) • v S := by
    rw [piLpMap_toLp, walshMultiplier_walsh_smul, ← WithLp.toLp_smul]
    congr 1
    funext x
    exact smul_comm _ _ _
  have hg : ∑ S, v S = WithLp.toLp (.ofReal r) g := by
    rw [← WithLp.toLp_sum]
    congr 1
    funext x
    simp
  have hAg : ∑ S, (#S : ℂ) • v S =
      WithLp.toLp (.ofReal r) (walshMultiplier (fun S ↦ (#S : ℂ)) g) := by
    simp only [v, ← WithLp.toLp_smul, ← WithLp.toLp_sum]
    congr 1
    funext x
    rw [Finset.sum_apply, walshMultiplier_apply]
    exact sum_congr rfl fun S _ ↦ smul_comm _ _ _
  have hgap (t : ℝ) (ht : 0 ≤ t) : ‖∑ S, v S‖ ≤ 4 * (2 * T) ^ p.conjExponent *
      ‖∑ S, v S + piLpMap r (walshMultiplier (b t)) (∑ S, v S)‖ := by
    rw [hg, piLpMap_toLp, hb, ← WithLp.toLp_add]
    exact (norm_toLp_le_mul_norm_toLp_iff hr₀).2
      (cubeNorm_norm_le_mul_cubeNorm_norm_add_cubeNoise hp hpr hT (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)) g)
  have h := norm_sum_le_of_gap hS hv (by positivity) hgap
  simpa only [hg, hAg, ← hL, ← WithLp.toLp_smul, ← WithLp.toLp_sub] using h

/-- The multiplier with symbol `(z - #S)⁻¹` is a right inverse of `z - A`, where `A` is the Walsh
degree operator, for `z` outside the natural numbers. -/
private theorem smul_sub_walshMultiplier_card {z : ℂ} (hz : ∀ n : ℕ, z ≠ n)
    (f : (ι → ZMod 2) → E) :
    z • walshMultiplier (fun S ↦ (z - #S)⁻¹) f -
      walshMultiplier (fun S ↦ (#S : ℂ)) (walshMultiplier (fun S ↦ (z - #S)⁻¹) f) = f := by
  have hsymbol : (algebraMap ℂ (Finset ι → ℂ) z - fun S ↦ (#S : ℂ)) *
      (fun S ↦ (z - #S)⁻¹) = 1 := by
    funext S
    simpa using mul_inv_cancel₀ (sub_ne_zero.2 (hz #S))
  have h := congrArg (fun b ↦ walshMultiplier b f) hsymbol
  simpa [map_mul, map_sub, AlgHom.commutes, mul_apply_eq_comp, Module.algebraMap_end_apply]
    using h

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
  rw [smul_sub_walshMultiplier_card hz] at h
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
  have hL₀ : 0 ≤ resolventConstant p T := resolventConstant_nonneg p T.coe_nonneg
  rcases hL₀.eq_or_lt with hL | hL
  · -- If the constant vanishes, the gap estimate shows that every function has norm zero.
    have hM : 4 * (2 * (T : ℝ)) ^ p.conjExponent = 0 := by
      have h : π * (4 * (2 * (T : ℝ)) ^ p.conjExponent) = 0 := by
        rw [hL, resolventConstant_def]
        ring
      exact (mul_eq_zero.1 h).resolve_left Real.pi_ne_zero
    have h := cubeNorm_norm_le_mul_cubeNorm_norm_add_cubeNoise hp hpr hT zero_le_one le_rfl
      (walshMultiplier (fun S ↦ (z - #S : ℂ)⁻¹) f)
    rw [hM, zero_mul] at h
    simpa [← hL] using h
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
  rw [smul_sub_walshMultiplier_card hzn] at h
  refine (norm_toLp_le_mul_norm_toLp_iff (one_pos.trans_le (hp.le.trans hpr))).1 ?_
  rwa [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hsin (norm_pos_iff.2 hz₀))]

end TauCeti.TypeCotype
