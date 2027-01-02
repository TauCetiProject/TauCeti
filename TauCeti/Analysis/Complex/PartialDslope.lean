/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.PartialDeriv
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Calculus.DSlope.Analytic
import TauCeti.Analysis.Calculus.DSlope.Integral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Dividing an entire function by a coordinate

For a function `f : (ι → ℂ) → E`, a coordinate `i : ι` and `ζ : ℂ`, let `f₀ z = f (update z i ζ)`
be `f` with its `i`-th variable replaced by `ζ`. The *divided difference of `f` in the `i`-th
variable at `ζ`* is the function `g = TauCeti.partialDslope i f ζ` with

  `f z = f₀ z + (zᵢ - ζ) • g z`:

on `zᵢ ≠ ζ` it is the difference quotient `(f z - f₀ z) / (zᵢ - ζ)`, and on the hyperplane
`zᵢ = ζ` it is the derivative of `f` along the `i`-th coordinate axis, which is the partial
derivative `∂ᵢ f z` for `f` differentiable at `z`. On each line parallel to the `i`-th coordinate
axis it is Mathlib's `dslope`. Repeating this division along the roots of a polynomial `P(zᵢ)` is
how an entire function is divided by `P(zᵢ)` with a remainder that is a polynomial in `zᵢ`, the
first step of Schwarz's lemma for Cartesian products in the transcendence method of Schneider,
Lang and Baker.

For entire `f` in finitely many variables with values in a complete space the quotient is again
entire, being a coordinate divided difference of an analytic function
(`TauCeti.analyticAt_dslope_update`). For complete `E` it also has the integral representation
`g z = ∫₀¹ ∂ᵢ f (z with zᵢ replaced by ζ + t (zᵢ - ζ)) dt`. The quotient is moreover controlled in
size and in degree:

* if `‖ζ‖ ≤ r < R` and `‖f‖ ≤ M` on the closed polydisc of radius `R`, then `‖f₀‖ ≤ M` there, and
  `‖g z‖ ≤ 2 M / (R - r)` at its points `z` for which `f` is differentiable on the disc of radius
  `R - r` around `ζ` in the `i`-th variable: inside that disc by the Schwarz lemma, and outside it
  because the denominator of the difference quotient is at least `R - r`;
* the partial derivatives `∂ⱼ` with `j ≠ i` commute with `f ↦ f₀` and `f ↦ g`, while `∂ᵢ f₀ = 0`;
  so for `j ≠ i`, if `f` is a polynomial of degree at most `e` in `zⱼ`, in the sense that
  `∂ⱼ^(e+1) f = 0`, so are `f₀` and `g`. Separately, if `∂ᵢ^(e+1) f = 0` then `∂ᵢ^e g = 0`: `g` has
  degree less than `e` in `zᵢ`.

## Main definitions and results

* `TauCeti.partialDslope`: the divided difference `g` of `f` in the `i`-th variable at `ζ`.
* `TauCeti.add_sub_smul_partialDslope`: `f₀ z + (zᵢ - ζ) • g z = f z`.
* `TauCeti.partialDslope_comp_update`: `g` only sees `f` on lines parallel to the `i`-th axis.
* `TauCeti.partialDslope_of_ne`, `TauCeti.partialDslope_of_eq`: the values of `g` off and on the
  hyperplane `zᵢ = ζ`.
* `TauCeti.eq_partialDslope`: a function with the property of `g` in
  `TauCeti.add_sub_smul_partialDslope`, continuous along the `i`-th coordinate on the hyperplane
  `zᵢ = ζ`, is `g`.
* `TauCeti.partialDslope_eq_integral`: the integral representation of `g`, for complete `E`.
* `TauCeti.differentiable_partialDslope`: `g` is entire when `f` is, for finite `ι` and complete
  `E`.
* `TauCeti.norm_apply_update_le`, `TauCeti.norm_partialDslope_le`: the bounds `‖f₀‖ ≤ M` and
  `‖g‖ ≤ 2 M / (R - r)` on the polydisc of radius `R`.
* `TauCeti.partialDeriv_partialDslope_of_ne`, `TauCeti.iterate_partialDeriv_partialDslope_of_ne`:
  `∂ⱼ` commutes with `f ↦ g` for `j ≠ i`; the corresponding statements for `f ↦ f₀` are
  `TauCeti.partialDeriv_comp_update_of_ne`, `TauCeti.iterate_partialDeriv_comp_update_of_ne` and
  `TauCeti.partialDeriv_comp_update_self`.
* `TauCeti.iterate_partialDeriv_partialDslope_eq_zero`: `g` has lower degree in `zᵢ` than `f`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §4.3, proof of Lemma 4.8, Step 2
  (pp. 124–125).
-/

public section

open Function Metric Set MeasureTheory

namespace TauCeti

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The divided difference of `f : (ι → ℂ) → E` in the `i`-th variable at `ζ`: the function `g`
with `f z = f (update z i ζ) + (z i - ζ) • g z`. It is the difference quotient
`(z i - ζ)⁻¹ • (f z - f (update z i ζ))` off the hyperplane `z i = ζ` and, for `f` differentiable
at `z`, the partial derivative `∂ᵢ f z` on it. On each line parallel to the `i`-th axis it is
Mathlib's `dslope`. -/
noncomputable def partialDslope (i : ι) (f : (ι → ℂ) → E) (ζ : ℂ) : (ι → ℂ) → E :=
  fun z ↦ dslope (fun s ↦ f (update z i s)) ζ (z i)

variable {i : ι} {f : (ι → ℂ) → E} {ζ : ℂ} {z : ι → ℂ}

theorem partialDslope_apply (i : ι) (f : (ι → ℂ) → E) (ζ : ℂ) (z : ι → ℂ) :
    partialDslope i f ζ z = dslope (fun s ↦ f (update z i s)) ζ (z i) := (rfl)

/-- On a line parallel to the `i`-th axis, the divided difference is `dslope`. -/
theorem partialDslope_update (i : ι) (f : (ι → ℂ) → E) (ζ : ℂ) (z : ι → ℂ) (s : ℂ) :
    partialDslope i f ζ (update z i s) = dslope (fun t ↦ f (update z i t)) ζ s := by
  simp [partialDslope_apply]

/-- The divided difference in the `i`-th variable only sees `f` on lines parallel to the `i`-th
axis: freezing the other variables at those of `z` commutes with it. -/
theorem partialDslope_comp_update (i : ι) (f : (ι → ℂ) → E) (ζ : ℂ) (z w : ι → ℂ) :
    partialDslope i (fun w ↦ f (update z i (w i))) ζ w =
      partialDslope i f ζ (update z i (w i)) := by
  simp [partialDslope_apply]

/-- The defining identity of the divided difference, in the form of Mathlib's `sub_smul_dslope`. -/
theorem sub_smul_partialDslope (i : ι) (f : (ι → ℂ) → E) (ζ : ℂ) (z : ι → ℂ) :
    (z i - ζ) • partialDslope i f ζ z = f z - f (update z i ζ) := by
  rw [partialDslope_apply, sub_smul_dslope, update_eq_self]

/-- **Division by a coordinate.** `f z = f (update z i ζ) + (z i - ζ) • partialDslope i f ζ z`. -/
theorem add_sub_smul_partialDslope (i : ι) (f : (ι → ℂ) → E) (ζ : ℂ) (z : ι → ℂ) :
    f (update z i ζ) + (z i - ζ) • partialDslope i f ζ z = f z := by
  rw [sub_smul_partialDslope, add_sub_cancel]

/-- Off the hyperplane `z i = ζ`, the divided difference is the difference quotient. -/
theorem partialDslope_of_ne (h : z i ≠ ζ) :
    partialDslope i f ζ z = (z i - ζ)⁻¹ • (f z - f (update z i ζ)) := by
  rw [← sub_smul_partialDslope, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h), one_smul]

/-- On the hyperplane `z i = ζ`, the divided difference of a function differentiable at `z` is
its partial derivative in the `i`-th variable. -/
@[simp]
theorem partialDslope_of_eq (hf : DifferentiableAt ℂ f z) (h : z i = ζ) :
    partialDslope i f ζ z = partialDeriv i f z := by
  rw [partialDslope_apply, h, dslope_same, ← h, partialDeriv_eq_deriv_update hf]

/-- The divided difference of the zero function is zero. -/
@[simp]
theorem partialDslope_zero_fun (i : ι) (ζ : ℂ) : partialDslope i (0 : (ι → ℂ) → E) ζ = 0 := by
  ext z
  by_cases h : z i = ζ
  · rw [partialDslope_apply, h, dslope_same]
    simp
  · simp [partialDslope_of_ne h]

/-- **Uniqueness of the divided difference.** A function `g` with
`f z = f (update z i ζ) + (z i - ζ) • g z` for every `z`, which is continuous along the `i`-th
coordinate at the points of the hyperplane `z i = ζ`, is the divided difference of `f`. -/
theorem eq_partialDslope {g : (ι → ℂ) → E}
    (hg : ∀ z, z i = ζ → ContinuousAt (fun w ↦ g (update z i w)) ζ)
    (hfg : ∀ z, f (update z i ζ) + (z i - ζ) • g z = f z) :
    g = partialDslope i f ζ := by
  ext z
  rw [partialDslope_apply]
  exact (eventuallyEq_dslope_update_of_factorization (x := z)
    (.of_forall hg)
    (.of_forall fun w ↦ sub_eq_of_eq_add' (hfg w).symm)).eq_of_nhds.symm

/-- **Integral representation of the divided difference.** For `f` with values in a complete space,
differentiable at the points `update z i s` with `s` in an open set `U` containing the segment from
`ζ` to `z i`, `partialDslope i f ζ z = ∫₀¹ ∂ᵢ f (update z i (ζ + t (z i - ζ))) dt`. -/
theorem partialDslope_eq_integral [CompleteSpace E] (i : ι) (ζ : ℂ) (z : ι → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hzU : segment ℝ ζ (z i) ⊆ U)
    (hf : ∀ s ∈ U, DifferentiableAt ℂ f (update z i s)) :
    partialDslope i f ζ z =
      ∫ t in (0 : ℝ)..1, partialDeriv i f (update z i (ζ + t * (z i - ζ))) := by
  have hd : DifferentiableOn ℂ (fun s ↦ f (update z i s)) U := fun s hs ↦
    (hasDerivAt_comp_update (hf s hs)).differentiableAt.differentiableWithinAt
  rw [partialDslope_apply, dslope_eq_integral_deriv hU (hd.contDiffOn hU) hzU]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hs : ζ + (t : ℂ) * (z i - ζ) ∈ U := by
    rw [← Complex.real_smul]
    exact hzU (segment_eq_image' ℝ ζ (z i) ▸ mem_image_of_mem _ ht)
  simp only [Complex.real_smul]
  exact (hasDerivAt_comp_update (hf _ hs)).deriv

/-- **The divided difference of an entire function is entire**, for functions of finitely many
variables with values in a complete space. -/
theorem differentiable_partialDslope [Finite ι] [CompleteSpace E] (hf : Differentiable ℂ f)
    (i : ι) (ζ : ℂ) : Differentiable ℂ (partialDslope i f ζ) := by
  have := Fintype.ofFinite ι
  have ha (x : ι → ℂ) : AnalyticAt ℂ f x :=
    hf.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem
  have hg : partialDslope i f ζ = fun z ↦ dslope (fun s ↦ f (update z i s)) ζ (z i) :=
    funext (partialDslope_apply i f ζ)
  rw [hg]
  exact fun x ↦ (analyticAt_dslope_update i ζ (ha x) (ha _)).differentiableAt

/-! ### Size on polydiscs -/

section Bounds

variable [Fintype ι] {r R M : ℝ}

omit [NormedSpace ℂ E] in
/-- If `‖ζ‖ ≤ R` and `‖f‖ ≤ M` on the closed polydisc of radius `R`, then `f` with its `i`-th
variable replaced by `ζ` is bounded by `M` there. -/
theorem norm_apply_update_le (hζ : ‖ζ‖ ≤ R) (hM : ∀ w : ι → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M)
    (hz : ‖z‖ ≤ R) : ‖f (update z i ζ)‖ ≤ M :=
  hM _ (Pi.norm_update_le hz hζ)

/-- **Size of the divided difference.** If `‖ζ‖ ≤ r < R`, `‖f‖ ≤ M` on the closed polydisc of
radius `R` and `f` is differentiable along the line through `z` parallel to the `i`-th axis on the
disc of radius `R - r` around `ζ`, then `‖partialDslope i f ζ z‖ ≤ 2 M / (R - r)` for `z` in that
polydisc. -/
theorem norm_partialDslope_le (hf : DifferentiableOn ℂ (fun s ↦ f (update z i s)) (ball ζ (R - r)))
    (hζ : ‖ζ‖ ≤ r) (hrR : r < R) (hM : ∀ w : ι → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M) (hz : ‖z‖ ≤ R) :
    ‖partialDslope i f ζ z‖ ≤ 2 * M / (R - r) := by
  have hζR := hζ.trans hrR.le
  -- The numerator of the difference quotient is at most `M + M = 2 M`.
  have hnum {s : ℂ} (hs : ‖s‖ ≤ R) : ‖f (update z i s) - f (update z i ζ)‖ ≤ 2 * M := by
    linarith [norm_sub_le (f (update z i s)) (f (update z i ζ)),
      hM _ (Pi.norm_update_le (i := i) hz hs), norm_apply_update_le (i := i) hζR hM hz]
  rw [partialDslope_apply]
  by_cases hzi : z i ∈ ball ζ (R - r)
  · -- Inside the disc, apply the Schwarz lemma.
    refine Complex.norm_dslope_le_div_of_mapsTo_ball hf (fun s hs ↦ ?_) hzi
    rw [mem_closedBall_iff_norm]
    refine hnum ?_
    rw [mem_ball_iff_norm] at hs
    linarith [norm_le_norm_add_norm_sub' s ζ]
  -- Outside it, the denominator of the difference quotient is at least `R - r`.
  rw [mem_ball_iff_norm, not_lt] at hzi
  have hne : z i ≠ ζ := fun h ↦ by
    rw [h, sub_self, norm_zero] at hzi
    linarith
  rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv, inv_mul_eq_div, update_eq_self]
  have h := hnum ((norm_le_pi_norm z i).trans hz)
  rw [update_eq_self] at h
  exact div_le_div₀ ((norm_nonneg _).trans h) h (sub_pos.2 hrR) hzi

end Bounds

/-! ### Degree in each variable -/

section Degree

variable [Finite ι] [CompleteSpace E]

/-- The partial derivative `∂ⱼ` in another variable `j ≠ i` commutes with the divided difference
in the `i`-th variable. -/
theorem partialDeriv_partialDslope_of_ne (hf : Differentiable ℂ f) {i j : ι} (hji : j ≠ i)
    (ζ : ℂ) : partialDeriv j (partialDslope i f ζ) = partialDslope i (partialDeriv j f) ζ := by
  ext z
  rw [partialDeriv_eq_deriv_update (differentiable_partialDslope hf i ζ z)]
  have hupd (s : ℂ) : update z j s i = z i := update_of_ne hji.symm _ _
  by_cases h : z i = ζ
  · -- On the hyperplane `z i = ζ` the divided difference is `∂ᵢ f`, and partial derivatives
    -- commute.
    have hline : (fun s ↦ partialDslope i f ζ (update z j s)) =
        fun s ↦ partialDeriv i f (update z j s) :=
      funext fun s ↦ partialDslope_of_eq (hf _) ((hupd s).trans h)
    rw [hline, ← partialDeriv_eq_deriv_update (differentiable_partialDeriv hf i z),
      partialDslope_of_eq (differentiable_partialDeriv hf j z) h, partialDeriv_comm hf]
  · -- Off the hyperplane, differentiate the difference quotient.
    have hline : (fun s ↦ partialDslope i f ζ (update z j s)) =
        fun s ↦ (z i - ζ)⁻¹ • (f (update z j s) - f (update (update z i ζ) j s)) := by
      funext s
      rw [partialDslope_of_ne ((hupd s).trans_ne h), hupd, update_comm hji]
    have hz : update (update z i ζ) j (z j) = update z i ζ := by
      rw [← update_of_ne hji ζ z, update_eq_self]
    rw [hline, partialDslope_of_ne h]
    refine (((hasDerivAt_comp_update (hf _)).sub (hasDerivAt_comp_update (hf _))).const_smul
      (z i - ζ)⁻¹).deriv.trans ?_
    rw [update_eq_self, hz]

/-- The iterated partial derivatives `∂ⱼ^m` in another variable `j ≠ i` commute with the divided
difference in the `i`-th variable. In particular, if `f` is a polynomial of degree at most `e` in
`zⱼ`, in the sense that `∂ⱼ^(e+1) f = 0`, then so is `partialDslope i f ζ`. -/
theorem iterate_partialDeriv_partialDslope_of_ne (hf : Differentiable ℂ f) {i j : ι}
    (hji : j ≠ i) (ζ : ℂ) (m : ℕ) :
    (partialDeriv j)^[m] (partialDslope i f ζ) = partialDslope i ((partialDeriv j)^[m] f) ζ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih,
      partialDeriv_partialDslope_of_ne (differentiable_iterate_partialDeriv hf j m) hji]

/-- **Dividing by `zᵢ - ζ` lowers the degree in `zᵢ`.** If `f` is entire and a polynomial of
degree at most `e` in `zᵢ`, in the sense that `∂ᵢ^(e+1) f = 0`, then `partialDslope i f ζ` is a
polynomial of degree less than `e` in `zᵢ`: `∂ᵢ^e (partialDslope i f ζ) = 0`. -/
theorem iterate_partialDeriv_partialDslope_eq_zero (hf : Differentiable ℂ f) {e : ℕ}
    (he : (partialDeriv i)^[e + 1] f = 0) (ζ : ℂ) :
    (partialDeriv i)^[e] (partialDslope i f ζ) = 0 := by
  ext z
  have hline := congrFun (iteratedDeriv_comp_update (differentiable_partialDslope hf i ζ) i z e)
    (z i)
  rw [update_eq_self] at hline
  rw [Pi.zero_apply, ← hline]
  simp only [partialDslope_update]
  refine congrFun
    (Differentiable.iteratedDeriv_dslope_eq_zero
      (differentiable_comp_update z i hf.differentiableOn)
      ?_ ζ) (z i)
  rw [iteratedDeriv_comp_update hf, he]
  funext _
  simp

end Degree

end TauCeti
