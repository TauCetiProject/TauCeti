/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.PDE.HeatKernel.AppellTransform
import TauCeti.Analysis.PDE.Parabolic.Widder.Representation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Nonnegative ancient solutions of the heat equation on the line

Functions `u : ℝ → ℝ → ℝ` take the time first, and the heat equation `∂ₜu = ∂ₓ²u` on the line
reads `HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t`. A solution is *ancient* if it is
defined at all negative times. For every real `z` the function `exp(xz + tz²)` is a positive
ancient solution, and so is every superposition of these. Widder's theorem says that there are no
others: a nonnegative solution on `(-∞, 0) × ℝ`, `C²` in space with `∂ₓ²u` jointly continuous, is

`u(t, x) = ∫ exp(xz + tz²) dα(z)`

for exactly one measure `α` on `ℝ` for which all these integrals converge. For instance `α` is the
Dirac mass at `0` for `u = 1`, the Dirac mass at `1` for `u = exp(x + t)`, and half the sum of the
Dirac masses at `1` and `-1` for `u = exp(t) cosh(x)`.

A consequence is a Liouville theorem: an ancient solution which is bounded below, and bounded above
on a single time slice, is constant.

## The argument

The Appell transform `w(s, ξ) = K_s(ξ) u(-1/s, ξ/s)` of `u` is a nonnegative solution on
`(0, ∞) × ℝ`, so it is the Gauss–Weierstrass integral of exactly one measure `ν`. Since
`K_{-1/t}(-x/t - y) = K_{-1/t}(-x/t) exp(x(y/2) + t(y/2)²)`, dividing by the kernel factor of the
transform turns `w(-1/t, -x/t) = ∫ K_{-1/t}(-x/t - y) dν(y)` into
`u(t, x) = ∫ exp(x(y/2) + t(y/2)²) dν(y)`, and `α` is the image of `ν` under `y ↦ y/2`. The
integrability conditions on `ν` and `α` correspond to each other, so uniqueness of `ν` gives
uniqueness of `α`.

For the Liouville theorem, let `α` represent `u + B ≥ 0`, and suppose `u(t₀, ·) + B ≤ C`. As
`2 + (xz)² ≤ exp(xz) + exp(-xz)`, adding the representations at `x` and `-x` gives
`x² ∫ z² exp(t₀ z²) dα(z) ≤ 2C` for every `x`. So the integral vanishes, `α` is concentrated at
`0`, and `u + B` is the constant `α({0})`.

## Main declarations

All declarations are in the `TauCeti.PDE` namespace.

* `existsUnique_eq_integral_exp_of_nonneg`: **Widder's representation of nonnegative ancient
  solutions**.
* `exists_forall_eq_const_of_forall_le`: the **Liouville theorem** for ancient solutions which are
  bounded below, and bounded above on one time slice.

## References

* D. V. Widder, *The role of the Appell transformation in the theory of heat conduction*, Trans.
  Amer. Math. Soc. 109 (1963), 121–134.
* F. Lin and Q. S. Zhang, *On ancient solutions of the heat equation*, arXiv:1712.04091,
  the discussion after Theorem 1.1.
-/

public section

namespace TauCeti.PDE

open _root_.MeasureTheory Real Set
open scoped ContDiff

variable {u : ℝ → ℝ → ℝ} {t x : ℝ}

/-! ### The kernel and the change of variables -/

/-- The heat kernel at the point `(-1/t, -x/t - y)` is the kernel at `(-1/t, -x/t)` times
`exp(x(y/2) + t(y/2)²)`. -/
private theorem heatKernel_neg_inv_sub (ht : t ≠ 0) (x y : ℝ) :
    heatKernel (-t⁻¹) (-x / t - y) =
      heatKernel (-t⁻¹) (-x / t) * exp (x * (y / 2) + t * (y / 2) ^ 2) := by
  rw [heatKernel_real_apply, heatKernel_real_apply, mul_assoc _ (exp _), ← exp_add]
  congr 2
  field_simp
  ring

/-- The change of variables `y ↦ y / 2` as a measurable equivalence. -/
private noncomputable def halve : ℝ ≃ᵐ ℝ :=
  MeasurableEquiv.mulRight₀ (2⁻¹ : ℝ) (by norm_num)

private theorem halve_apply (y : ℝ) : halve y = y / 2 := by
  simp [halve, div_eq_mul_inv]

/-- A measure `ν` of Gaussian growth of every rate represents the Appell transform of `u` at all
positive times exactly when its image under `y ↦ y / 2` represents `u` at all negative times. -/
private theorem represents_appellTransform_iff (u : ℝ → ℝ → ℝ) (ν : Measure ℝ) :
    ((∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) ν) ∧
        ∀ s > 0, ∀ ξ, appellTransform u s ξ = gaussWeierstrass ν s ξ) ↔
      (∀ t < 0, ∀ x, Integrable (fun z ↦ exp (x * z + t * z ^ 2)) (ν.map halve)) ∧
        ∀ t < 0, ∀ x, u t x = ∫ z, exp (x * z + t * z ^ 2) ∂(ν.map halve) := by
  have hint (t x : ℝ) : Integrable (fun z ↦ exp (x * z + t * z ^ 2)) (ν.map halve) ↔
      Integrable (fun y ↦ exp (x * (y / 2) + t * (y / 2) ^ 2)) ν := by
    simp only [integrable_map_equiv, Function.comp_def, halve_apply]
  -- The two integrability conditions agree.
  have hiff : (∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) ν) ↔
      ∀ t < 0, ∀ x, Integrable (fun z ↦ exp (x * z + t * z ^ 2)) (ν.map halve) := by
    refine ⟨fun h t ht x ↦ (hint t x).2 ?_, fun h c hc ↦ ?_⟩
    · have hs : 0 < -t⁻¹ := neg_pos.2 (inv_lt_zero.2 ht)
      have hct : 4 * (-t / 8) * -t⁻¹ < 1 := by
        have : 4 * (-t / 8) * -t⁻¹ = 1 / 2 := by
          field_simp [ht.ne]
          norm_num
        rw [this]
        norm_num
      have hK := integrable_heatKernel_sub (c := -t / 8) (ν := ν)
        (by simpa only [Real.norm_eq_abs, sq_abs] using h _ (by linarith)) hs hct (-x / t)
      simp only [heatKernel_neg_inv_sub ht.ne] at hK
      exact (integrable_const_mul_iff (heatKernel_pos hs _).ne'.isUnit _).1 hK
    · refine ((hint (-(4 * c)) 0).1 (h _ (by linarith) 0)).congr (ae_of_all _ fun y ↦ ?_)
      ring_nf
  refine and_congr hiff ⟨fun h t ht x ↦ ?_, fun h s hs ξ ↦ ?_⟩
  · have hs : 0 < -t⁻¹ := neg_pos.2 (inv_lt_zero.2 ht)
    have := h _ hs (-x / t)
    rw [appellTransform_neg_inv u ht.ne, gaussWeierstrass_def] at this
    simp only [heatKernel_neg_inv_sub ht.ne, integral_const_mul] at this
    simpa only [integral_map_equiv, halve_apply] using
      mul_left_cancel₀ (heatKernel_pos hs _).ne' this
  · have hs' : -s⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hs)
    have h1 : -(-s⁻¹)⁻¹ = s := by simp
    have h2 : -(ξ / s) / -s⁻¹ = ξ := by field_simp
    have hK (y : ℝ) := heatKernel_neg_inv_sub hs'.ne (ξ / s) y
    simp only [h1, h2] at hK
    rw [appellTransform_apply, h _ hs', gaussWeierstrass_def]
    simp only [hK, integral_const_mul, integral_map_equiv, halve_apply]

/-! ### Widder's representation theorem -/

section Ancient

variable
    (hcd : ∀ ⦃r⦄, r ∈ Iio 0 → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Iio 0 → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Iio 0 ×ˢ univ))

include hcd hheat hreg in
/-- **Widder's representation of nonnegative ancient solutions.** Let `u` be a nonnegative solution
of `∂ₜu = ∂ₓ²u` on `(-∞, 0) × ℝ` which is `C²` in space with `∂ₓ²u` jointly continuous. Then there
is exactly one measure `α` on `ℝ` such that `z ↦ exp(xz + tz²)` is `α`-integrable for all `t < 0`
and all `x`, and `u(t, x) = ∫ exp(xz + tz²) dα(z)` for all `t < 0` and all `x`.

If `u` is jointly `C²` on `(-∞, 0) × ℝ`, the continuity of `∂ₓ²u` is
`ContDiffOn.continuousOn_iteratedDerivWithin_prod_right`. -/
theorem existsUnique_eq_integral_exp_of_nonneg (hnn : ∀ ⦃r⦄, r ∈ Iio 0 → ∀ y, 0 ≤ u r y) :
    ∃! α : Measure ℝ, (∀ t < 0, ∀ x, Integrable (fun z ↦ exp (x * z + t * z ^ 2)) α) ∧
      ∀ t < 0, ∀ x, u t x = ∫ z, exp (x * z + t * z ^ 2) ∂α := by
  have hneg {s : ℝ} (hs : s ∈ Ioi 0) : -s⁻¹ ∈ Iio 0 := neg_lt_zero.2 (inv_pos.2 hs)
  -- A nonnegative solution is jointly smooth, so its Appell transform is a smooth solution.
  have hsm : ContDiffOn ℝ 2 (Function.uncurry u) (Iio 0 ×ˢ univ) :=
    (contDiffOn_uncurry_of_nonneg isOpen_Iio hcd hheat hreg hnn).of_le (by simp)
  have hw : ContDiffOn ℝ 2 (Function.uncurry (appellTransform u)) (Ioi 0 ×ˢ univ) :=
    (contDiffOn_appellTransform_uncurry hsm).mono fun _ hp ↦ ⟨hp.1, hneg hp.1, mem_univ _⟩
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hW := existsUnique_eq_gaussWeierstrass_Ioi_of_nonneg (u := appellTransform u)
    (fun s hs ξ ↦ contDiffAt_appellTransform (hcd (hneg hs) _))
    (fun s hs ξ ↦ hasDerivAt_appellTransform_of_deriv_eq hs
      (hsm.contDiffAt ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hneg hs, mem_univ _⟩))
      (hheat (hneg hs) _).deriv)
    (by simpa only [iteratedDerivWithin_univ, Function.uncurry_apply_pair] using
      hw.continuousOn_iteratedDerivWithin_prod_right hopen.uniqueDiffOn 2 le_rfl)
    (fun s hs ξ ↦ appellTransform_nonneg (le_of_lt hs) (hnn (hneg hs) _))
  simp only [represents_appellTransform_iff] at hW
  obtain ⟨ν, hν, huniq⟩ := hW
  refine ⟨ν.map halve, hν, fun β hβ ↦ ?_⟩
  rw [← huniq (β.map halve.symm) (by simpa only [MeasurableEquiv.map_map_symm] using hβ),
    MeasurableEquiv.map_map_symm]

/-! ### The Liouville theorem -/

/-- A measure `α` whose integrals `∫ exp(xz + tz²) dα(z)` are bounded in `x`, for one real `t`, is
concentrated at `0`. -/
private theorem ae_eq_zero_of_forall_integral_exp_le {α : Measure ℝ} {C : ℝ}
    (hα : ∀ x, Integrable (fun z ↦ exp (x * z + t * z ^ 2)) α)
    (hC : ∀ x, ∫ z, exp (x * z + t * z ^ 2) ∂α ≤ C) : ∀ᵐ z ∂α, z = 0 := by
  have hpt (x z : ℝ) : x ^ 2 * (z ^ 2 * exp (t * z ^ 2)) ≤
      exp (x * z + t * z ^ 2) + exp (-x * z + t * z ^ 2) := by
    have h := one_add_sq_div_two_le_cosh (x * z)
    rw [cosh_eq] at h
    rw [exp_add, exp_add, neg_mul]
    nlinarith [exp_pos (t * z ^ 2)]
  have hnn (z : ℝ) : 0 ≤ z ^ 2 * exp (t * z ^ 2) := by positivity
  have hint : Integrable (fun z ↦ z ^ 2 * exp (t * z ^ 2)) α :=
    ((hα 1).add (hα (-1))).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
      simpa only [Real.norm_of_nonneg (hnn z), one_pow, one_mul, Pi.add_apply] using hpt 1 z)
  have hbound (x : ℝ) : x ^ 2 * ∫ z, z ^ 2 * exp (t * z ^ 2) ∂α ≤ 2 * C := by
    rw [← integral_const_mul]
    refine (integral_mono (hint.const_mul _) ((hα x).add (hα (-x))) (hpt x)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hα x) (hα (-x))]
    linarith [hC x, hC (-x)]
  -- A nonnegative number `I` with `x² I ≤ 2C` for every `x` is zero.
  have hzero : ∫ z, z ^ 2 * exp (t * z ^ 2) ∂α = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    by_contra! hI
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / ∫ z, z ^ 2 * exp (t * z ^ 2) ∂α)
    rw [div_lt_iff₀ hI] at hn
    have h1 := hbound (n + 1)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2 + n + 1) hI.le]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hint).1 hzero] with z hz
  simpa [(exp_pos _).ne'] using hz

include hcd hheat hreg in
/-- **Liouville theorem for ancient solutions of the heat equation.** Let `u` be a solution of
`∂ₜu = ∂ₓ²u` on `(-∞, 0) × ℝ` which is `C²` in space with `∂ₓ²u` jointly continuous. If `u` is
bounded below, and bounded above on one time slice `{t₀} × ℝ`, `t₀ < 0`, then `u` is constant.

The bound on the slice cannot be dropped, as `u = exp(x + t)` shows. Neither can the lower bound:
Tychonoff's solution, translated in time by `t₀`, vanishes for `t ≤ t₀` but is not constant. -/
theorem exists_forall_eq_const_of_forall_le {m M t₀ : ℝ} (ht₀ : t₀ < 0)
    (hm : ∀ ⦃r⦄, r ∈ Iio 0 → ∀ y, m ≤ u r y) (hM : ∀ y, u t₀ y ≤ M) :
    ∃ c, ∀ t < 0, ∀ x, u t x = c := by
  have hD (r y : ℝ) : iteratedDeriv 2 (fun z ↦ -m + u r z) y = iteratedDeriv 2 (u r) y :=
    iteratedDeriv_const_add two_pos (-m)
  obtain ⟨α, ⟨hαi, hαr⟩, -⟩ := existsUnique_eq_integral_exp_of_nonneg
    (u := fun r y ↦ -m + u r y) (fun r hr y ↦ contDiffAt_const.add (hcd hr y))
    (fun r hr y ↦ by simpa only [hD] using (hheat hr y).const_add (-m))
    (by simpa only [hD] using hreg) (fun r hr y ↦ by linarith [hm hr y])
  have h0 := ae_eq_zero_of_forall_integral_exp_le (C := -m + M) (hαi t₀ ht₀) fun x ↦ by
    linarith [hαr t₀ ht₀ x, hM x]
  refine ⟨m + α.real univ, fun t ht x ↦ ?_⟩
  have h1 : ∫ z, exp (x * z + t * z ^ 2) ∂α = α.real univ := by
    rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (h0.mono fun z hz ↦ by simp [hz])]
    simp
  linarith [hαr t ht x]

end Ancient

end TauCeti.PDE
