/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# Operator means and the weighted geometric mean

For a real function `f`, a strictly positive element `a` and a self-adjoint element `b` of a
unital algebra carrying a continuous functional calculus, the *operator mean*

`opMean f a b = √a * f(√a⁻¹ * b * √a⁻¹) * √a`

is the element obtained by applying `f` through the functional calculus to the congruence of `b`
by the inverse square root of `a`, and congruencing back. For positive definite matrices this is
the formula mean `A^{1/2} f(A^{-1/2} B A^{-1/2}) A^{1/2}` of Kubo and Ando. The *weighted
geometric mean* `wgm t a b` is the operator mean of the power function `x ↦ x ^ t`; for
nonnegative `b`, at weight `1 / 2` it is the geometric mean `TauCeti.geometricMean a b`.

The definition is phrased through Mathlib's `CFC.conjSqrt`, like `TauCeti.geometricMean`.

## Main declarations

* `TauCeti.opMean`: the operator mean of two elements for a real function `f`.
* `TauCeti.opMean_eq_sqrt_mul_mul`: the explicit square-root formula.
* `TauCeti.opMean_eq_cfc_sqrt_mul_mul`: for strictly positive `a`, the same formula with the
  square root and the inverse square root of `a` written through the real functional calculus.
* `TauCeti.opMean_nonneg`, `TauCeti.isSelfAdjoint_opMean`, `TauCeti.isStrictlyPositive_opMean`:
  positivity, self-adjointness and strict positivity.
* `TauCeti.opMean_const`, `TauCeti.opMean_id`, `TauCeti.opMean_zero_fun`: the operator means of
  a constant, the identity and the zero function; `TauCeti.opMean_congr_nonneg`: only the values
  of `f` on `[0, ∞)` matter for nonnegative `b`; `TauCeti.opMean_le_opMean`,
  `TauCeti.opMean_add`, `TauCeti.opMean_const_mul`: monotonicity and linearity in `f`.
* `TauCeti.opMean_self`, `TauCeti.opMean_zero_right`: `opMean f a a = f 1 • a` and
  `opMean f a 0 = f 0 • a`.
* `TauCeti.opMean_const_add_mul`, `TauCeti.opMean_inv_const_add_mul_inv`: the weighted arithmetic
  and harmonic means are the operator means of `x ↦ r + s * x` and `x ↦ (r + s * x⁻¹)⁻¹`.
* `TauCeti.opMean_eq_opMean_iff`: for strictly positive `a`, the operator mean determines `f` on
  the spectrum of `√a⁻¹ * b * √a⁻¹`.
* `TauCeti.isStrictlyPositive_conjSqrt_ringInverse`: `√a⁻¹ * b * √a⁻¹` is strictly positive for
  strictly positive `a` and `b`; `TauCeti.ringInverse_conjSqrt_ringInverse`: its inverse is
  `√a * b⁻¹ * √a`; `TauCeti.eq_of_spectrum_conjSqrt_ringInverse_subset_one`: if its spectrum is
  contained in `{1}`, then `a = b`.
* `TauCeti.opMean_le_opMean_of_isStrictlyPositive`: for strictly positive `a` and `b`, the operator
  mean is monotone in a function continuous on `(0, ∞)`.
* `TauCeti.opMean_sqrt`: the operator mean of the square root is the geometric mean.
* `TauCeti.wgm`: the weighted geometric mean `a #ₜ b`.
* `TauCeti.wgm_zero`, `TauCeti.wgm_one`, `TauCeti.wgm_self`: the endpoint weights and the
  diagonal; `TauCeti.zero_wgm`, `TauCeti.one_wgm`, `TauCeti.wgm_zero_right`: the arguments `0`
  and `1`; `TauCeti.isSelfAdjoint_wgm`, `TauCeti.isStrictlyPositive_wgm`.
* `TauCeti.wgm_half_eq_geometricMean`: for nonnegative `b`, at weight `1 / 2` the weighted
  geometric mean is `TauCeti.geometricMean`.

## References

* F. Kubo and T. Ando, *Means of positive linear operators*, Math. Ann. **246** (1980), 205--224.
* B. Simon, *Loewner's theorem on monotone matrix functions*, Springer, 2019, (36.9), Prop. 37.5.
-/

public section

noncomputable section

open CFC Ring

namespace TauCeti

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

variable {f : ℝ → ℝ} {a b : A}

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul A]

/-- The operator mean `opMean f a b = √a * f(√a⁻¹ * b * √a⁻¹) * √a` of two elements for a real
function `f`, where `f` acts through the continuous functional calculus. The intended range of the
definition is `a` strictly positive and `b` nonnegative; the value is `0` whenever `a` fails to
be nonnegative. -/
def opMean (f : ℝ → ℝ) (a b : A) : A := conjSqrt a (cfc f (conjSqrt a⁻¹ʳ b))

theorem opMean_def (f : ℝ → ℝ) (a b : A) :
    opMean f a b = conjSqrt a (cfc f (conjSqrt a⁻¹ʳ b)) := (rfl)

/-- Outside the intended range, the operator mean takes the junk value `0`. -/
theorem opMean_of_not_nonneg (f : ℝ → ℝ) (ha : ¬0 ≤ a) (b : A) : opMean f a b = 0 := by
  rw [opMean_def, conjSqrt_of_not_nonneg ha]

@[simp]
theorem zero_opMean (f : ℝ → ℝ) (b : A) : opMean f 0 b = 0 := by
  simp [opMean_def, conjSqrt_apply]

@[simp]
theorem opMean_zero_fun (a b : A) : opMean 0 a b = 0 := by
  rw [opMean_def, cfc_zero, map_zero]

@[simp]
theorem opMean_const_zero (a b : A) : opMean (fun _ ↦ 0) a b = 0 := by
  rw [opMean_def, cfc_const_zero, map_zero]

/-- The operator mean is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_opMean (f : ℝ → ℝ) (a b : A) : IsSelfAdjoint (opMean f a b) :=
  isSelfAdjoint_conjSqrt a IsSelfAdjoint.cfc

/-- The spectrum of the congruence of a nonnegative element lies in `[0, ∞)`. -/
private theorem spectrum_conjSqrt_subset_Ici (c : A) (hb : 0 ≤ b) :
    spectrum ℝ (conjSqrt c b) ⊆ Set.Ici 0 :=
  fun _ hx ↦ spectrum_nonneg_of_nonneg (conjSqrt_nonneg _ hb) hx

/-- The operator mean of a nonnegative element for a function that is nonnegative on `[0, ∞)`
is nonnegative. -/
theorem opMean_nonneg (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hb : 0 ≤ b := by cfc_tac) :
    0 ≤ opMean f a b :=
  conjSqrt_nonneg _ <| cfc_nonneg fun _ hx ↦ hf _ <| spectrum_conjSqrt_subset_Ici _ hb hx

/-- For nonnegative `b`, the operator mean depends only on the values of `f` on `[0, ∞)`. -/
theorem opMean_congr_nonneg {g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0))
    (hb : 0 ≤ b := by cfc_tac) : opMean f a b = opMean g a b := by
  rw [opMean_def, opMean_def, cfc_congr (hfg.mono (spectrum_conjSqrt_subset_Ici _ hb))]

/-- For nonnegative `b`, the operator mean is monotone in a function continuous on `[0, ∞)`. -/
theorem opMean_le_opMean {g : ℝ → ℝ} (hfg : ∀ x, 0 ≤ x → f x ≤ g x)
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hb : 0 ≤ b := by cfc_tac) : opMean f a b ≤ opMean g a b := by
  have hs := spectrum_conjSqrt_subset_Ici a⁻¹ʳ hb
  exact conjSqrt_le_conjSqrt (cfc_mono (fun x hx ↦ hfg x (hs hx)) (hf.mono hs) (hg.mono hs))

/-- For nonnegative `b`, the operator mean is additive in functions continuous on `[0, ∞)`. -/
theorem opMean_add {g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ici 0)) (hb : 0 ≤ b := by cfc_tac) :
    opMean (fun x ↦ f x + g x) a b = opMean f a b + opMean g a b := by
  have hs := spectrum_conjSqrt_subset_Ici a⁻¹ʳ hb
  rw [opMean_def, opMean_def, opMean_def, cfc_add _ f g (hf.mono hs) (hg.mono hs), map_add]

/-- The operator mean commutes with scaling the function, for every function `f`. -/
theorem opMean_const_mul (r : ℝ) : opMean (fun x ↦ r * f x) a b = r • opMean f a b := by
  rw [opMean_def, opMean_def, ← map_smul]
  congr 1
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  by_cases hf : ContinuousOn f (spectrum ℝ (conjSqrt a⁻¹ʳ b))
  · exact cfc_const_mul r f _ hf
  -- Scaling by `r ≠ 0` preserves discontinuity, so both sides take the junk value `0`.
  have hrf : ¬ContinuousOn (fun x ↦ r * f x) (spectrum ℝ (conjSqrt a⁻¹ʳ b)) := fun h ↦
    hf <| (continuousOn_const.mul h).congr fun x _ ↦ (inv_mul_cancel_left₀ hr (f x)).symm
  rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn _ hrf, smul_zero]

/-- The weighted geometric mean `wgm t a b = a #ₜ b = √a * (√a⁻¹ * b * √a⁻¹) ^ t * √a`, the
operator mean of the power function `x ↦ x ^ t`. The intended range of the definition is `a`
strictly positive and `b` nonnegative. -/
def wgm (t : ℝ) (a b : A) : A := opMean (fun x ↦ x ^ t) a b

theorem wgm_def (t : ℝ) (a b : A) : wgm t a b = opMean (fun x ↦ x ^ t) a b := (rfl)

@[simp]
theorem wgm_nonneg (t : ℝ) (hb : 0 ≤ b := by cfc_tac) : 0 ≤ wgm t a b :=
  opMean_nonneg (fun _ hx ↦ Real.rpow_nonneg hx t) hb

/-- The weighted geometric mean is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_wgm (t : ℝ) (a b : A) : IsSelfAdjoint (wgm t a b) :=
  isSelfAdjoint_opMean _ a b

/-- Outside the intended range, the weighted geometric mean takes the junk value `0`. -/
theorem wgm_of_not_nonneg (t : ℝ) (ha : ¬0 ≤ a) (b : A) : wgm t a b = 0 :=
  opMean_of_not_nonneg _ ha b

@[simp]
theorem zero_wgm (t : ℝ) (b : A) : wgm t 0 b = 0 :=
  zero_opMean _ b

end SeparatelyContinuousMul

variable [IsSemitopologicalRing A] [T2Space A]

/-- The operator mean written out through square roots rather than through `CFC.conjSqrt`. -/
theorem opMean_eq_sqrt_mul_mul (f : ℝ → ℝ) (a b : A) :
    opMean f a b = sqrt a * cfc f ((sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ) * sqrt a := by
  rw [opMean_def, conjSqrt_apply, conjSqrt_apply, sqrt_ringInverse]

/-- For strictly positive `a`, the operator mean is
`√a * f(a^{-1/2} * b * a^{-1/2}) * √a` with the square root `√a` and the inverse square root
`a^{-1/2}` of `a` both taken in the real functional calculus. -/
theorem opMean_eq_cfc_sqrt_mul_mul (f : ℝ → ℝ) (b : A)
    (ha : IsStrictlyPositive a := by cfc_tac) :
    opMean f a b = cfc Real.sqrt a *
      cfc f (cfc (fun x ↦ (√x)⁻¹) a * b * cfc (fun x ↦ (√x)⁻¹) a) * cfc Real.sqrt a := by
  have hsqrt : sqrt a = cfc Real.sqrt a := by
    rw [sqrt_eq_real_sqrt a ha.nonneg, cfcₙ_eq_cfc]
  have hinv : cfc (fun x ↦ (√x)⁻¹) a = (cfc Real.sqrt a)⁻¹ʳ :=
    cfc_inv _ _ fun _ hx ↦ (Real.sqrt_pos.2 (ha.spectrum_pos hx)).ne'
  rw [opMean_eq_sqrt_mul_mul, hinv, hsqrt]

@[simp]
theorem one_opMean (f : ℝ → ℝ) (b : A) : opMean f 1 b = cfc f b := by
  simp [opMean_def, conjSqrt_apply]

/-- The operator mean for a constant function `r` is `r • a`. -/
theorem opMean_const (r : ℝ) (ha : 0 ≤ a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    opMean (fun _ ↦ r) a b = r • a := by
  rw [opMean_def, cfc_const r _ (isSelfAdjoint_conjSqrt a⁻¹ʳ hb), conjSqrt_algebraMap ha]

/-- The operator mean for the identity function is `b`. -/
theorem opMean_id (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    opMean (fun x ↦ x) a b = b := by
  rw [opMean_def, cfc_id' ℝ _ (isSelfAdjoint_conjSqrt a⁻¹ʳ hb),
    conjSqrt_conjSqrt_ringInverse a b ha]

/-- For strictly positive `a` and `b`, the congruence `√a⁻¹ * b * √a⁻¹` is strictly positive. -/
theorem isStrictlyPositive_conjSqrt_ringInverse (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) : IsStrictlyPositive (conjSqrt a⁻¹ʳ b) :=
  (isStrictlyPositive_conjSqrt_iff _ _ ha.ringInverse).2 hb

/-- The spectrum of `√a⁻¹ * b * √a⁻¹` lies in `(0, ∞)` for strictly positive `a` and `b`. -/
private theorem spectrum_conjSqrt_ringInverse_subset_Ioi (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ Set.Ioi 0 :=
  fun _ ↦ (isStrictlyPositive_conjSqrt_ringInverse ha hb).spectrum_pos

/-- For strictly positive `a` and `b`, the operator mean is monotone in a function continuous on
`(0, ∞)`. -/
theorem opMean_le_opMean_of_isStrictlyPositive {g : ℝ → ℝ} (hfg : ∀ x, 0 < x → f x ≤ g x)
    (hf : ContinuousOn f (Set.Ioi 0)) (hg : ContinuousOn g (Set.Ioi 0))
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    opMean f a b ≤ opMean g a b := by
  have hs := spectrum_conjSqrt_ringInverse_subset_Ioi ha hb
  exact conjSqrt_le_conjSqrt (cfc_mono (fun x hx ↦ hfg x (hs hx)) (hf.mono hs) (hg.mono hs))

/-- For strictly positive `a`, the inverse of `√a⁻¹ * b * √a⁻¹` is `√a * b⁻¹ * √a`. -/
theorem ringInverse_conjSqrt_ringInverse (b : A) (ha : IsStrictlyPositive a := by cfc_tac) :
    (conjSqrt a⁻¹ʳ b)⁻¹ʳ = conjSqrt a b⁻¹ʳ := by
  rw [ringInverse_conjSqrt _ _ ha.ringInverse, inverse_inverse ha.isUnit]

/-- The operator mean of an affine function `x ↦ r + s * x` is `r • a + s • b`. At `r = 1 - t`,
`s = t` this is the weighted arithmetic mean. -/
theorem opMean_const_add_mul (r s : ℝ) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsSelfAdjoint b := by cfc_tac) :
    opMean (fun x ↦ r + s * x) a b = r • a + s • b := by
  have hX := isSelfAdjoint_conjSqrt a⁻¹ʳ hb
  rw [opMean_def, cfc_const_add r (fun x ↦ s * x) _ (by fun_prop) hX, cfc_const_mul_id s _ hX,
    map_add, map_smul, conjSqrt_algebraMap ha.nonneg, conjSqrt_conjSqrt_ringInverse a b ha]

/-- The operator mean of `x ↦ (r + s * x⁻¹)⁻¹`, for nonnegative weights `r` and `s`, is the
weighted harmonic mean `(r • a⁻¹ + s • b⁻¹)⁻¹` of strictly positive `a` and `b`. -/
theorem opMean_inv_const_add_mul_inv {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    opMean (fun x ↦ (r + s * x⁻¹)⁻¹) a b = (r • a⁻¹ʳ + s • b⁻¹ʳ)⁻¹ʳ := by
  rcases (add_nonneg hr hs).eq_or_lt with hrs | hrs
  · -- both weights vanish, and so do both sides
    obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hr hs).1 hrs.symm
    simp
  set X := conjSqrt a⁻¹ʳ b with hX_def
  have hX : IsStrictlyPositive X := isStrictlyPositive_conjSqrt_ringInverse ha hb
  have hinv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ X) :=
    continuousOn_inv₀.mono fun _ hx ↦ (hX.spectrum_pos hx).ne'
  have hcont : ContinuousOn (fun x : ℝ ↦ s * x⁻¹) (spectrum ℝ X) := continuousOn_const.mul hinv
  have hne : ∀ x ∈ spectrum ℝ X, r + s * x⁻¹ ≠ 0 := fun x hx ↦ by
    have hx := inv_pos.2 (hX.spectrum_pos hx)
    rcases hr.eq_or_lt with rfl | hr
    · simpa using (mul_pos (by simpa using hrs) hx).ne'
    · exact (add_pos_of_pos_of_nonneg hr (mul_nonneg hs hx.le)).ne'
  have hcfc : cfc (fun x ↦ (r + s * x⁻¹)⁻¹) X = (algebraMap ℝ A r + s • X⁻¹ʳ)⁻¹ʳ := by
    rw [cfc_inv _ _ hne (continuousOn_const.add hcont) hX.isSelfAdjoint,
      cfc_const_add r _ _ hcont hX.isSelfAdjoint, cfc_const_mul s _ _ hinv,
      cfc_ringInverse_id X hX.isUnit hX.isSelfAdjoint]
  -- `X⁻¹ = √a * b⁻¹ * √a`, so conjugating it back by `√a⁻¹` gives `b⁻¹`
  have hback : conjSqrt a⁻¹ʳ (algebraMap ℝ A r + s • X⁻¹ʳ) = r • a⁻¹ʳ + s • b⁻¹ʳ := by
    rw [map_add, map_smul, hX_def, ringInverse_conjSqrt_ringInverse b ha,
      conjSqrt_algebraMap ha.ringInverse.nonneg, conjSqrt_ringInverse_conjSqrt a _ ha]
  rw [opMean_def, ← hX_def, hcfc, ← ringInverse_conjSqrt_ringInverse _ ha, hback]

/-- For strictly positive `a`, two functions continuous on the spectrum of `√a⁻¹ * b * √a⁻¹`
have the same operator mean iff they agree on that spectrum. -/
theorem opMean_eq_opMean_iff {g : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ (conjSqrt a⁻¹ʳ b)))
    (hg : ContinuousOn g (spectrum ℝ (conjSqrt a⁻¹ʳ b))) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsSelfAdjoint b := by cfc_tac) :
    opMean f a b = opMean g a b ↔ (spectrum ℝ (conjSqrt a⁻¹ʳ b)).EqOn f g := by
  refine ⟨fun h ↦ eqOn_of_cfc_eq_cfc ?_ hf hg (isSelfAdjoint_conjSqrt _ hb), fun h ↦ ?_⟩
  · simpa only [opMean_def, conjSqrt_ringInverse_conjSqrt a _ ha] using
      congrArg (conjSqrt a⁻¹ʳ) h
  · rw [opMean_def, opMean_def, cfc_congr h]

/-- For strictly positive `a` and self-adjoint `b`, if the spectrum of `√a⁻¹ * b * √a⁻¹` is
contained in `{1}`, then that element is `1` and `a = b`. -/
theorem eq_of_spectrum_conjSqrt_ringInverse_subset_one (h : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ {1})
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) : a = b := by
  rw [← conjSqrt_conjSqrt_ringInverse a b ha,
    CFC.eq_one_of_spectrum_subset_one _ h (isSelfAdjoint_conjSqrt _ hb), conjSqrt_one a ha.nonneg]

/-- The operator mean of a nonnegative element and `0` is `f 0 • a`. -/
@[simp]
theorem opMean_zero_right (f : ℝ → ℝ) (ha : 0 ≤ a := by cfc_tac) : opMean f a 0 = f 0 • a := by
  rw [opMean_def, map_zero, cfc_apply_zero, conjSqrt_algebraMap ha]

/-- The operator mean of a strictly positive element with itself is `f 1 • a`. -/
@[simp]
theorem opMean_self (f : ℝ → ℝ) (ha : IsStrictlyPositive a := by cfc_tac) :
    opMean f a a = f 1 • a := by
  rw [opMean_def, conjSqrt_ringInverse_self a ha, cfc_apply_one, conjSqrt_algebraMap ha.nonneg]

/-- The operator mean of the real square root is the geometric mean, for nonnegative `b`. -/
theorem opMean_sqrt (a : A) (hb : 0 ≤ b := by cfc_tac) :
    opMean Real.sqrt a b = geometricMean a b := by
  rw [opMean_def, geometricMean_def, sqrt_eq_real_sqrt _ (conjSqrt_nonneg _ hb), cfcₙ_eq_cfc]

/-- For a nonnegative nonunit first argument, the weighted geometric mean is that argument
scaled by `0 ^ t`, independently of the second argument. -/
theorem wgm_of_not_isUnit (ha : ¬ IsUnit a) (hp : 0 ≤ a) (b : A) (t : ℝ) :
    wgm t a b = (0 : ℝ) ^ t • a := by
  rw [wgm_def, opMean_def, inverse_non_unit _ ha, conjSqrt_apply (c := (0 : A)), sqrt_zero,
    zero_mul, zero_mul, cfc_apply_zero, conjSqrt_algebraMap hp]

/-- At weight `0` the weighted geometric mean of a nonnegative `a` and a self-adjoint `b` is
`a`. -/
@[simp]
theorem wgm_zero (ha : 0 ≤ a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    wgm 0 a b = a := by
  simp only [wgm_def, Real.rpow_zero, opMean_const 1 ha hb, one_smul]

/-- At weight `1` the weighted geometric mean of a strictly positive `a` and a self-adjoint `b`
is `b`. -/
@[simp]
theorem wgm_one (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    wgm 1 a b = b := by
  simp only [wgm_def, Real.rpow_one, opMean_id ha hb]

/-- The weighted geometric mean of `a` and `0` is `0`, at every nonzero weight. -/
@[simp]
theorem wgm_zero_right {t : ℝ} (ht : t ≠ 0) (a : A) : wgm t a 0 = 0 := by
  by_cases ha : 0 ≤ a
  · rw [wgm_def, opMean_zero_right _ ha, Real.zero_rpow ht, zero_smul]
  · exact wgm_of_not_nonneg t ha 0

@[simp]
theorem one_wgm (t : ℝ) (b : A) : wgm t 1 b = cfc (fun x : ℝ ↦ x ^ t) b :=
  one_opMean _ b

/-- The operator mean of strictly positive elements, for a function that is positive and
continuous on `(0, ∞)`, is strictly positive. -/
theorem isStrictlyPositive_opMean (hf : ∀ x, 0 < x → 0 < f x)
    (hfc : ContinuousOn f (Set.Ioi 0)) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) : IsStrictlyPositive (opMean f a b) := by
  have hc := isStrictlyPositive_conjSqrt_ringInverse ha hb
  rw [opMean_def, isStrictlyPositive_conjSqrt_iff a _ ha,
    cfc_isStrictlyPositive_iff _ _ (hfc.mono fun _ hx ↦ Set.mem_Ioi.2 (hc.spectrum_pos hx))
      hc.isSelfAdjoint]
  exact fun x hx ↦ hf x (hc.spectrum_pos hx)

/-- The weighted geometric mean of strictly positive elements is strictly positive. -/
theorem isStrictlyPositive_wgm (t : ℝ) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) : IsStrictlyPositive (wgm t a b) :=
  isStrictlyPositive_opMean (fun _ hx ↦ Real.rpow_pos_of_pos hx t)
    (continuousOn_id.rpow_const fun _ hx ↦ .inl (Set.mem_Ioi.1 hx).ne') ha hb

/-- The weighted geometric mean of a strictly positive element with itself is that element, at
every weight. -/
@[simp]
theorem wgm_self (t : ℝ) (ha : IsStrictlyPositive a := by cfc_tac) : wgm t a a = a := by
  rw [wgm_def, opMean_self _ ha, Real.one_rpow, one_smul]

/-- At weight `1 / 2` the weighted geometric mean of `a` and a nonnegative `b` is the geometric
mean `TauCeti.geometricMean a b`. -/
theorem wgm_half_eq_geometricMean (a : A) (hb : 0 ≤ b := by cfc_tac) :
    wgm (1 / 2) a b = geometricMean a b := by
  have hf : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt := funext fun x ↦ (Real.sqrt_eq_rpow x).symm
  rw [wgm_def, hf, opMean_sqrt a hb]

end TauCeti
