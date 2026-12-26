/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.RCLike.NormSMul

/-!
# The logarithmic norm

For an element `a` of a normed algebra `A` over `𝕜 = ℝ` or `ℂ`, the *logarithmic norm*
(Dahlquist, Lozinskii) is

`μ(a) = inf_{τ > 0} (‖1 + τ a‖ - 1) / τ`

(`TauCeti.logNorm`). For a bounded operator `T` on a Banach space it is the best constant `w`
in the growth bound `‖exp (t T)‖ ≤ exp (t w)`, `t ≥ 0` [Hundsdorfer–Verwer, Theorem I.2.4], so in
the method of lines it measures the stability of the semi-discrete system `u' = T u` in a given
norm; that characterization is not proved in this file. Unlike `‖a‖`, `μ(a)` may be negative.
The scalar field `𝕜` only enters through the real multiples `τ a`.

On a normed algebra with `‖1‖ = 1` we prove:

* the difference quotient `τ ↦ (‖1 + τ a‖ - 1) / τ` is monotone on `τ > 0`
  (`TauCeti.monotoneOn_norm_one_add_smul_sub_one_div`), so it tends to `μ(a)` as `τ ↓ 0`
  (`TauCeti.tendsto_logNorm`), and `-‖a‖ ≤ μ(a) ≤ ‖a‖` (`TauCeti.neg_norm_le_logNorm`,
  `TauCeti.logNorm_le_norm`); bounds on `‖1 + τ a‖` of first order from below and of second
  order from above bound `μ(a)` (`TauCeti.le_logNorm_of_forall_one_add_mul_le`,
  `TauCeti.logNorm_le_of_forall_norm_one_add_smul_le`), and `μ(a)` depends only on the norms
  `‖1 + τ a‖` (`TauCeti.logNorm_eq_of_forall_norm_one_add_smul_eq`, also without `‖1‖ = 1`);
* the calculus of the logarithmic norm: `μ(s + t a) = s + t μ(a)` for real `s` and `t ≥ 0`
  (`TauCeti.logNorm_ofReal_smul_one_add_ofReal_smul`), subadditivity `μ(a + b) ≤ μ(a) + μ(b)`
  (`TauCeti.logNorm_add_le`), and the Lipschitz bound `|μ(a) - μ(b)| ≤ ‖a - b‖`
  (`TauCeti.abs_logNorm_sub_le`);
* the lower bound `‖T v‖ ≥ -μ(T) ‖v‖` for a bounded operator `T`
  (`ContinuousLinearMap.neg_logNorm_mul_norm_le`);
* in a Banach algebra, or more generally when geometric series are summable, every point of the
  spectrum has real part at most `μ(a)`
  (`TauCeti.re_le_logNorm_of_mem_spectrum`), since `1 + τ z` lies in the spectrum of `1 + τ a`.

## References

* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003, §I.2.3, (2.25)–(2.29), pp. 32–33.
* G. Söderlind, *The logarithmic norm. History and modern theory*, BIT **46** (2006), 631–652.
-/

public section

open Filter Set Topology

namespace TauCeti

variable (𝕜 : Type*) [RCLike 𝕜]

section Seminormed

variable {A : Type*} [SeminormedRing A] [NormedAlgebra 𝕜 A]

/-- The *logarithmic norm* `μ(a) = inf_{τ > 0} (‖1 + τ a‖ - 1) / τ` of an element `a` of a normed
algebra over `𝕜 = ℝ` or `ℂ`. On an algebra with `‖1‖ = 1` it is the limit of the quotient as
`τ ↓ 0` (`TauCeti.tendsto_logNorm`) and lies between `-‖a‖` and `‖a‖`. -/
noncomputable def logNorm (a : A) : ℝ :=
  ⨅ τ : Ioi (0 : ℝ), (‖1 + ((τ : ℝ) : 𝕜) • a‖ - 1) / τ

/-- The definition of the logarithmic norm as an infimum, valid without `‖1‖ = 1`. -/
theorem logNorm_eq_iInf (a : A) :
    logNorm 𝕜 a = ⨅ τ : Ioi (0 : ℝ), (‖1 + ((τ : ℝ) : 𝕜) • a‖ - 1) / τ := by
  rw [logNorm]

variable {𝕜} in
/-- Elements of two normed algebras with the same norms `‖1 + τ a‖ = ‖1 + τ b‖` for every `τ > 0`
have the same logarithmic norm. -/
theorem logNorm_eq_of_forall_norm_one_add_smul_eq {B : Type*} [SeminormedRing B]
    [NormedAlgebra 𝕜 B] {a : A} {b : B}
    (h : ∀ τ : ℝ, 0 < τ → ‖1 + (τ : 𝕜) • a‖ = ‖1 + (τ : 𝕜) • b‖) : logNorm 𝕜 a = logNorm 𝕜 b := by
  rw [logNorm_eq_iInf, logNorm_eq_iInf]
  exact iInf_congr fun τ ↦ by rw [h τ τ.property]

variable {𝕜} in
/-- A first-order lower bound `1 + τ w ≤ ‖1 + τ a‖` for every `τ > 0` gives `w ≤ μ(a)`, also
without `‖1‖ = 1`. -/
theorem le_logNorm_of_forall_one_add_mul_le {a : A} {w : ℝ}
    (h : ∀ τ : ℝ, 0 < τ → 1 + τ * w ≤ ‖1 + (τ : 𝕜) • a‖) : w ≤ logNorm 𝕜 a := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  rw [logNorm_eq_iInf]
  refine le_ciInf fun τ ↦ ?_
  rw [le_div_iff₀ τ.property]
  linarith [h τ τ.property]

end Seminormed

section Seminormed

variable {𝕜} {A : Type*} [SeminormedRing A] [NormedAlgebra 𝕜 A] [NormOneClass A]

section Quotient

variable (a : A) {τ : ℝ}

private lemma neg_norm_le_div (hτ : 0 < τ) : -‖a‖ ≤ (‖1 + (τ : 𝕜) • a‖ - 1) / τ := by
  rw [le_div_iff₀ hτ]
  linarith [RCLike.norm_sub_mul_le_norm_add_ofReal_smul (K := 𝕜) hτ.le (1 : A) a, norm_one (α := A)]

private lemma div_le_norm (hτ : 0 < τ) : (‖1 + (τ : 𝕜) • a‖ - 1) / τ ≤ ‖a‖ := by
  rw [div_le_iff₀ hτ]
  linarith [norm_add_le (1 : A) ((τ : 𝕜) • a), RCLike.norm_ofReal_smul_of_nonneg (K := 𝕜) hτ.le a,
    norm_one (α := A)]

private lemma bddBelow_range_div :
    BddBelow (range fun τ : Ioi (0 : ℝ) => (‖1 + ((τ : ℝ) : 𝕜) • a‖ - 1) / τ) :=
  ⟨-‖a‖, by rintro _ ⟨τ, rfl⟩; exact neg_norm_le_div a τ.property⟩

/-- The logarithmic norm is at most each of the quotients that define it. -/
theorem logNorm_le_div (hτ : 0 < τ) : logNorm 𝕜 a ≤ (‖1 + (τ : 𝕜) • a‖ - 1) / τ :=
  ciInf_le (bddBelow_range_div a) (⟨τ, hτ⟩ : Ioi (0 : ℝ))

/-- `w ≤ μ(a)` exactly when `w` is a lower bound for every quotient defining `μ(a)`. -/
theorem le_logNorm_iff {w : ℝ} :
    w ≤ logNorm 𝕜 a ↔ ∀ τ : ℝ, 0 < τ → w ≤ (‖1 + (τ : 𝕜) • a‖ - 1) / τ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  rw [logNorm, le_ciInf_iff (bddBelow_range_div a)]
  exact ⟨fun h τ hτ => h ⟨τ, hτ⟩, fun h τ => h τ τ.property⟩

/-- The difference quotient `τ ↦ (‖1 + τ a‖ - 1) / τ` is monotone on `τ > 0`: it is the slope of
the secant from `0` of the convex function `τ ↦ ‖1 + τ a‖`. -/
theorem monotoneOn_norm_one_add_smul_sub_one_div :
    MonotoneOn (fun τ : ℝ => (‖1 + (τ : 𝕜) • a‖ - 1) / τ) (Ioi 0) := by
  let _ : NormedSpace ℝ A := .restrictScalars ℝ 𝕜 A
  have _ : IsScalarTower ℝ 𝕜 A := .restrictScalars ℝ 𝕜 A
  -- `τ ↦ ‖1 + τ a‖` is the norm composed with the affine line through `1` and `1 + a`.
  have hf : ConvexOn ℝ univ fun τ : ℝ => ‖1 + (τ : 𝕜) • a‖ := by
    have h := convexOn_univ_norm.comp_affineMap (AffineMap.lineMap (k := ℝ) (1 : A) (1 + a))
    rw [preimage_univ] at h
    convert h using 1
    ext τ
    rw [Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub, add_sub_cancel_left, vadd_eq_add,
      add_comm, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  intro σ (hσ : 0 < σ) τ (hτ : 0 < τ) hστ
  simpa using hf.secant_mono (mem_univ 0) (mem_univ σ) (mem_univ τ) hσ.ne' hτ.ne' hστ

/-- The difference quotient `(‖1 + τ a‖ - 1) / τ` tends to the logarithmic norm as `τ ↓ 0`. -/
theorem tendsto_logNorm :
    Tendsto (fun τ : ℝ => (‖1 + (τ : 𝕜) • a‖ - 1) / τ) (𝓝[>] 0) (𝓝 (logNorm 𝕜 a)) := by
  have h := (monotoneOn_norm_one_add_smul_sub_one_div (𝕜 := 𝕜) a).tendsto_nhdsGT
    ⟨-‖a‖, by rintro _ ⟨τ, hτ, rfl⟩; exact neg_norm_le_div a hτ⟩
  rwa [sInf_image', ← logNorm_eq_iInf] at h

/-- The logarithmic norm is bounded below by `-‖a‖`. -/
theorem neg_norm_le_logNorm : -‖a‖ ≤ logNorm 𝕜 a :=
  (le_logNorm_iff a).2 fun _ hτ => neg_norm_le_div a hτ

/-- The logarithmic norm is bounded above by `‖a‖`. -/
theorem logNorm_le_norm : logNorm 𝕜 a ≤ ‖a‖ :=
  (logNorm_le_div a one_pos).trans (div_le_norm a one_pos)

/-- A second-order upper bound `‖1 + τ a‖ ≤ 1 + τ w + τ² C` for every `τ > 0`, with any constant
`C`, gives `μ(a) ≤ w`. -/
theorem logNorm_le_of_forall_norm_one_add_smul_le {w C : ℝ}
    (h : ∀ τ : ℝ, 0 < τ → ‖1 + (τ : 𝕜) • a‖ ≤ 1 + τ * w + τ ^ 2 * C) : logNorm 𝕜 a ≤ w := by
  have hlim : Tendsto (fun τ : ℝ ↦ w + τ * C) (𝓝[>] 0) (𝓝 w) := by
    simpa using (tendsto_const_nhds.add (tendsto_id.mul_const C)).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)))
  refine le_of_tendsto_of_tendsto (tendsto_logNorm a) hlim
    (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) ↦ ?_)
  rw [div_le_iff₀ hτ]
  nlinarith [h τ hτ]

end Quotient

/-- **Calculus of the logarithmic norm.** For real `s` and `t ≥ 0`, `μ(s + t a) = s + t μ(a)`. -/
theorem logNorm_ofReal_smul_one_add_ofReal_smul (a : A) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    logNorm 𝕜 ((s : 𝕜) • (1 : A) + (t : 𝕜) • a) = s + t * logNorm 𝕜 a := by
  set b : A := (s : 𝕜) • (1 : A) + (t : 𝕜) • a
  -- The step `τ'` for `a` that corresponds to the step `τ` for `b`.
  set τ' : ℝ → ℝ := fun τ => τ * t / (1 + τ * s)
  -- Near `0`, `1 + τ s` is positive.
  have hpos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < 1 + τ * s := by
    have : Tendsto (fun τ : ℝ => 1 + τ * s) (𝓝 0) (𝓝 (1 + 0 * s)) :=
      tendsto_const_nhds.add (tendsto_id.mul_const s)
    rw [zero_mul, add_zero] at this
    exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds one_pos))
  -- For `1 + τ s > 0`, `1 + τ b = (1 + τ s) (1 + τ' a)`.
  have hquot : ∀ᶠ τ : ℝ in 𝓝[>] 0, (‖1 + (τ : 𝕜) • b‖ - 1) / τ =
      s + t * ((‖1 + (τ' τ : 𝕜) • a‖ - 1) / τ' τ) := by
    filter_upwards [hpos, self_mem_nhdsWithin] with τ hs (hτ : 0 < τ)
    have hmul : (1 + τ * s) * τ' τ = τ * t := by
      simp only [τ']; field_simp
    have hid : 1 + (τ : 𝕜) • b = ((1 + τ * s : ℝ) : 𝕜) • (1 + (τ' τ : 𝕜) • a) := by
      have hmul' : ((1 + τ * s : ℝ) : 𝕜) * (τ' τ : 𝕜) = (τ : 𝕜) * t := by
        exact_mod_cast hmul
      simp only [b, smul_add, smul_smul, hmul']
      push_cast
      module
    rw [hid, RCLike.norm_ofReal_smul_of_nonneg hs.le]
    rcases ht.eq_or_lt with rfl | ht'
    · simp [τ', hτ.ne']
    · have hτ' : τ' τ ≠ 0 := by simp only [τ']; positivity
      field_simp
      linear_combination (‖1 + (τ' τ : 𝕜) • a‖ - 1) * hmul
  -- `τ'` tends to `0⁺` when `t > 0`.
  have hlim : Tendsto (fun τ => s + t * ((‖1 + (τ' τ : 𝕜) • a‖ - 1) / τ' τ)) (𝓝[>] 0)
      (𝓝 (s + t * logNorm 𝕜 a)) := by
    rcases ht.eq_or_lt with rfl | ht'
    · simp
    refine tendsto_const_nhds.add (((tendsto_logNorm a).comp ?_).const_mul t)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt τ' 0 := by
        refine ContinuousAt.div (continuousAt_id.mul continuousAt_const)
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) ?_
        simp
      have h0 : τ' 0 = 0 := by simp [τ']
      have h := this.tendsto
      rw [h0] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [hpos, self_mem_nhdsWithin] with τ hs (hτ : 0 < τ)
      exact div_pos (mul_pos hτ ht') hs
  exact tendsto_nhds_unique ((tendsto_logNorm b).congr' hquot) hlim

/-- The logarithmic norm of a real multiple of the identity is that real number. -/
@[simp]
theorem logNorm_ofReal_smul_one (s : ℝ) : logNorm 𝕜 ((s : 𝕜) • (1 : A)) = s := by
  simpa using logNorm_ofReal_smul_one_add_ofReal_smul (𝕜 := 𝕜) (1 : A) s le_rfl

/-- The logarithmic norm of `0` is `0`. -/
@[simp]
theorem logNorm_zero : logNorm 𝕜 (0 : A) = 0 := by
  simpa using logNorm_ofReal_smul_one (𝕜 := 𝕜) (A := A) 0

/-- The logarithmic norm of the identity is `1`. -/
@[simp]
theorem logNorm_one : logNorm 𝕜 (1 : A) = 1 := by
  simpa using logNorm_ofReal_smul_one (𝕜 := 𝕜) (A := A) 1

/-- The logarithmic norm is positively homogeneous: `μ(t a) = t μ(a)` for `t ≥ 0`. -/
theorem logNorm_ofReal_smul (a : A) {t : ℝ} (ht : 0 ≤ t) :
    logNorm 𝕜 ((t : 𝕜) • a) = t * logNorm 𝕜 a := by
  simpa using logNorm_ofReal_smul_one_add_ofReal_smul (𝕜 := 𝕜) a 0 ht

/-- Adding a real multiple of the identity shifts the logarithmic norm: `μ(a + s) = μ(a) + s`. -/
@[simp]
theorem logNorm_add_ofReal_smul_one (a : A) (s : ℝ) :
    logNorm 𝕜 (a + (s : 𝕜) • (1 : A)) = logNorm 𝕜 a + s := by
  simpa [add_comm] using logNorm_ofReal_smul_one_add_ofReal_smul (𝕜 := 𝕜) a s zero_le_one

/-- **Subadditivity of the logarithmic norm**: `μ(a + b) ≤ μ(a) + μ(b)`. -/
theorem logNorm_add_le (a b : A) : logNorm 𝕜 (a + b) ≤ logNorm 𝕜 a + logNorm 𝕜 b := by
  -- `2 (1 + τ (a + b)) = (1 + 2 τ a) + (1 + 2 τ b)` bounds the quotient of `a + b` at `τ` by the
  -- sum of the quotients of `a` and `b` at `2 τ`, which tends to `μ(a) + μ(b)`.
  have h2 : Tendsto (fun τ : ℝ => 2 * τ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero two_pos).ge
  have hlim := ((tendsto_logNorm (𝕜 := 𝕜) a).comp h2).add ((tendsto_logNorm (𝕜 := 𝕜) b).comp h2)
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) => ?_)
  refine (logNorm_le_div (a + b) hτ).trans ?_
  have hid : (2 : 𝕜) • (1 + (τ : 𝕜) • (a + b)) =
      (1 + ((2 * τ : ℝ) : 𝕜) • a) + (1 + ((2 * τ : ℝ) : 𝕜) • b) := by
    push_cast
    module
  have hle : 2 * ‖1 + (τ : 𝕜) • (a + b)‖ ≤
      ‖1 + ((2 * τ : ℝ) : 𝕜) • a‖ + ‖1 + ((2 * τ : ℝ) : 𝕜) • b‖ := by
    have h := norm_add_le (1 + ((2 * τ : ℝ) : 𝕜) • a) (1 + ((2 * τ : ℝ) : 𝕜) • b)
    rwa [← hid, norm_smul, RCLike.norm_ofNat] at h
  simp only [Function.comp_apply]
  rw [← add_div, div_le_div_iff₀ hτ (by positivity)]
  nlinarith

/-- The logarithmic norm is `1`-Lipschitz: `|μ(a) - μ(b)| ≤ ‖a - b‖`. -/
theorem abs_logNorm_sub_le (a b : A) : |logNorm 𝕜 a - logNorm 𝕜 b| ≤ ‖a - b‖ := by
  have hab := logNorm_add_le (𝕜 := 𝕜) b (a - b)
  have hba := logNorm_add_le (𝕜 := 𝕜) a (b - a)
  rw [add_sub_cancel] at hab hba
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · linarith [logNorm_le_norm (𝕜 := 𝕜) (a - b)]
  · linarith [logNorm_le_norm (𝕜 := 𝕜) (b - a), norm_sub_rev a b]

end Seminormed

section Spectrum

variable {𝕜} {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NormOneClass A]
  [HasSummableGeomSeries A]

/-- **Spectral abscissa.** In a normed algebra in which geometric series are summable (for
instance a Banach algebra), every point `z` of the spectrum has real part at most the logarithmic
norm: `1 + τ z` lies in the spectrum of `1 + τ a`, so
`1 + τ re z ≤ ‖1 + τ z‖ ≤ ‖1 + τ a‖`. -/
theorem re_le_logNorm_of_mem_spectrum {a : A} {z : 𝕜}
    (hz : z ∈ spectrum 𝕜 a) : RCLike.re z ≤ logNorm 𝕜 a := by
  refine (le_logNorm_iff a).2 fun τ hτ => ?_
  have hτ' : (τ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hτ.ne'
  have hmem : 1 + (τ : 𝕜) * z ∈ spectrum 𝕜 (1 + (τ : 𝕜) • a) := by
    simpa [Units.smul_mk0, add_comm] using spectrum.add_mem_add_iff (s := 1).2
      (spectrum.smul_mem_smul_iff (r := Units.mk0 _ hτ').2 hz)
  have hnorm := spectrum.norm_le_norm_of_mem hmem
  have hre : 1 + τ * RCLike.re z ≤ ‖1 + (τ : 𝕜) * z‖ := by
    simpa using RCLike.re_le_norm (1 + (τ : 𝕜) * z)
  rw [le_div_iff₀ hτ]
  linarith

end Spectrum

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

open TauCeti in
/-- **Lower bound by the logarithmic norm.** For a bounded operator `T`,
`‖T v‖ ≥ -μ(T) ‖v‖`. In particular `μ(T) < 0` makes `T` bounded below. -/
theorem neg_logNorm_mul_norm_le (T : E →L[𝕜] E) (v : E) : -logNorm 𝕜 T * ‖v‖ ≤ ‖T v‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim v 0]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- From `‖v‖ - τ ‖T v‖ ≤ ‖(1 + τ T) v‖ ≤ ‖1 + τ T‖ ‖v‖`, every defining quotient is at least
  -- `-‖T v‖ / ‖v‖`.
  suffices h : -(‖T v‖ / ‖v‖) ≤ logNorm 𝕜 T from (le_div_iff₀ hv').1 (neg_le.1 h)
  refine (le_logNorm_iff T).2 fun τ hτ => ?_
  have h1 : ‖v‖ - τ * ‖T v‖ ≤ ‖(1 + (τ : 𝕜) • T) v‖ := by
    simpa using RCLike.norm_sub_mul_le_norm_add_ofReal_smul hτ.le v (T v)
  have h2 := (1 + (τ : 𝕜) • T).le_opNorm v
  rw [le_div_iff₀ hτ, show -(‖T v‖ / ‖v‖) * τ = -(τ * ‖T v‖) / ‖v‖ by ring, div_le_iff₀ hv']
  nlinarith

end ContinuousLinearMap
