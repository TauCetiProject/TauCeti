/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Transformations of second-order Fuchsian differential equations

This file provides gauge transformations (including the Liouville normal form) and Möbius
transformations preserving the class of second-order Fuchsian differential equations
`w'' + f(z) w' + g(z) w = 0`:

* `TauCeti.fuchsian_mul_cpow_prod`: dependent-variable gauge transformation
  `w(z) = (∏ c ∈ A, (z - c) ^ (μ c)) * u(z)`, shifting finite exponents by `-μ c` and the
  exponents at `∞` by `∑ μ c`.
* `TauCeti.fuchsian_normal_form`: the Liouville normal form (DLMF 31.14.1–31.14.5)
  `w(z) = (∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W(z)` eliminating the first-order term `f w'`.
* `TauCeti.ode_comp_mobius_iff`, `TauCeti.fuchsian_comp_mobius`: Möbius pullback along
  `T ζ = (k ζ + l) / (m ζ + n)` (`k n - l m ≠ 0`), showing invariance of the Fuchsian class,
  preservation of exponents at mapped finite singularities, and explicit coefficients at `-n/m`.

## References

* E. G. C. Poole, *Introduction to the Theory of Linear Differential Equations*, Oxford, 1936.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford, 1995, Part A, §2.3.
* NIST Digital Library of Mathematical Functions (DLMF), §§31.14(i)–31.14(ii).
-/

public section

noncomputable section

open Complex Filter Finset Set Topology
open scoped BigOperators

namespace TauCeti

/-! ## Dependent-variable gauge transformation and normal form -/

private lemma fuchsian_mul_cpow_prod_C1_sum {A : Finset ℂ} (A₁ C₁ μ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0) :
    ∑ j ∈ A, (C₁ j + ∑ k ∈ A.erase j, (A₁ j * μ k + μ j * A₁ k + 2 * μ j * μ k) / (j - k)) =
      0 := by
  rw [Finset.sum_add_distrib, hCsum, zero_add]
  refine Finset.sum_sum_erase_eq_zero A fun j _ k _ hjk ↦ ?_
  have : j - k ≠ 0 := sub_ne_zero.mpr hjk
  have : k - j ≠ 0 := sub_ne_zero.mpr hjk.symm
  field_simp
  ring

private lemma fuchsian_mul_cpow_prod_g_eq {A : Finset ℂ} (A₁ B₁ C₁ μ : ℂ → ℂ)
    {z : ℂ} (hzA : z ∉ A) :
    let f : ℂ → ℂ := fun z ↦ ∑ c ∈ A, A₁ c / (z - c)
    let g : ℂ → ℂ := fun z ↦ ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))
    let L : ℂ → ℂ := fun x ↦ ∑ c ∈ A, μ c / (x - c)
    let B₁' : ℂ → ℂ := fun j ↦ B₁ j + A₁ j * μ j + μ j * (μ j - 1)
    let C₁' : ℂ → ℂ := fun j ↦
      C₁ j + ∑ k ∈ A.erase j, (A₁ j * μ k + μ j * A₁ k + 2 * μ j * μ k) / (j - k)
    g z + (f z * L z + (L z ^ 2 + ∑ c ∈ A, -(μ c) / (z - c) ^ 2)) =
      ∑ c ∈ A, (B₁' c / (z - c) ^ 2 + C₁' c / (z - c)) := by
  intro f g L B₁' C₁'
  have hfL := Finset.sum_div_sub_mul_sum_div_sub A A₁ μ hzA
  have hLL : L z ^ 2 = ∑ j ∈ A, (μ j * μ j / (z - j) ^ 2 +
      (∑ k ∈ A.erase j, (μ j * μ k + μ j * μ k) / (j - k)) / (z - j)) := by
    rw [sq]; exact Finset.sum_div_sub_mul_sum_div_sub A μ μ hzA
  rw [hfL, hLL]
  dsimp only [g, B₁', C₁']
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hC_sub : (∑ x ∈ A.erase j, (A₁ j * μ x + μ j * A₁ x) / (j - x)) / (z - j) +
        (∑ x ∈ A.erase j, (μ j * μ x + μ j * μ x) / (j - x)) / (z - j) =
      (∑ k ∈ A.erase j, (A₁ j * μ k + μ j * A₁ k + 2 * μ j * μ k) / (j - k)) / (z - j) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsq : μ j * (μ j - 1) / (z - j) ^ 2 = μ j * μ j / (z - j) ^ 2 + -μ j / (z - j) ^ 2 := by
    rw [← add_div]; congr 1; ring
  rw [add_div, add_div, add_div, hsq]
  calc B₁ j / (z - j) ^ 2 + C₁ j / (z - j) +
        (A₁ j * μ j / (z - j) ^ 2 +
          (∑ x ∈ A.erase j, (A₁ j * μ x + μ j * A₁ x) / (j - x)) / (z - j) +
          (μ j * μ j / (z - j) ^ 2 +
            (∑ x ∈ A.erase j, (μ j * μ x + μ j * μ x) / (j - x)) / (z - j) +
            -(μ j) / (z - j) ^ 2))
      = B₁ j / (z - j) ^ 2 + A₁ j * μ j / (z - j) ^ 2 +
          (μ j * μ j / (z - j) ^ 2 + -μ j / (z - j) ^ 2) +
          (C₁ j / (z - j) +
            ((∑ x ∈ A.erase j, (A₁ j * μ x + μ j * A₁ x) / (j - x)) / (z - j) +
              (∑ x ∈ A.erase j, (μ j * μ x + μ j * μ x) / (j - x)) / (z - j))) := by ring
    _ = _ := by rw [← hsq, hC_sub]

private lemma fuchsian_mul_cpow_prod_eval {A : Finset ℂ} (A₁ B₁ C₁ μ : ℂ → ℂ)
    {U : Set ℂ} (hUo : IsOpen U) (hU : ∀ z ∈ U, ∀ c ∈ A, z - c ∈ slitPlane)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U) {z : ℂ} (hz : z ∈ U) :
    let P : ℂ → ℂ := fun z ↦ ∏ c ∈ A, (z - c) ^ μ c
    let w : ℂ → ℂ := fun z ↦ P z * u z
    let f : ℂ → ℂ := fun z ↦ ∑ c ∈ A, A₁ c / (z - c)
    let g : ℂ → ℂ := fun z ↦ ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))
    let f' : ℂ → ℂ := fun z ↦ ∑ c ∈ A, (A₁ c + 2 * μ c) / (z - c)
    let g' : ℂ → ℂ := fun z ↦ ∑ c ∈ A, ((B₁ c + A₁ c * μ c + μ c * (μ c - 1)) / (z - c) ^ 2 +
      (C₁ c + ∑ k ∈ A.erase c, (A₁ c * μ k + μ c * A₁ k + 2 * μ c * μ k) / (c - k)) / (z - c))
    P z ≠ 0 ∧ deriv (deriv w) z + f z * deriv w z + g z * w z =
      P z * (deriv (deriv u) z + f' z * deriv u z + g' z * u z) := by
  intro P w f g f' g'
  refine ⟨Finset.prod_ne_zero_iff.mpr fun c hc ↦
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hU z hz c hc))), ?_⟩
  have hzA : z ∉ A := fun hc ↦ slitPlane_ne_zero (hU z hz z hc) (sub_self z)
  let L : ℂ → ℂ := fun x ↦ ∑ c ∈ A, μ c / (x - c)
  have hopen : IsOpen {x : ℂ | ∀ c ∈ A, x - c ∈ slitPlane} := by
    rw [show {x : ℂ | ∀ c ∈ A, x - c ∈ slitPlane} = ⋂ c ∈ A, {x : ℂ | x - c ∈ slitPlane} by
      ext x; simp]
    exact isOpen_biInter_finset fun c _ ↦
      isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
  have hL_d : HasDerivAt L (∑ c ∈ A, -(μ c) / (z - c) ^ 2) z := HasDerivAt.fun_sum fun c hc ↦ by
    refine ((hasDerivAt_const z (μ c)).div ((hasDerivAt_id z).sub_const c)
      (slitPlane_ne_zero (hU z hz c hc))).congr_deriv ?_
    simp only [id, zero_mul, zero_sub, mul_one]
  have hP_dd := hasDerivAt_deriv_of_eventually_hasDerivAt_mul
    (Filter.eventually_of_mem (hopen.mem_nhds (hU z hz)) fun x hx ↦
      hasDerivAt_prod_sub_cpow A μ hx) hL_d
  have hPa : AnalyticAt ℂ P z := Finset.analyticAt_fun_prod A fun c hc ↦
    (analyticAt_id.sub analyticAt_const).cpow analyticAt_const (hU z hz c hc)
  have hu_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ u x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦ hu.differentiableAt (hUo.mem_nhds hx)
  have hcomp := TauCeti.hasDerivAt_deriv_mul_comp
    (hPa.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (analyticAt_id.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt) hu_ev
    hPa.deriv.differentiableAt (by simp : DifferentiableAt ℂ (deriv (id : ℂ → ℂ)) z)
    ((hu.deriv hUo).differentiableAt (hUo.mem_nhds hz))
  have hev_d := TauCeti.deriv_mul_comp_eventuallyEq
    (hPa.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (analyticAt_id.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt) hu_ev
  rw [show w = fun x ↦ P x * u (id x) from rfl, hev_d.eq_of_nhds, hcomp.deriv,
    deriv_id z, show deriv (deriv (id : ℂ → ℂ)) z = 0 by simp, one_pow, mul_one, mul_one,
    mul_zero, add_zero, hP_dd.deriv, (hasDerivAt_prod_sub_cpow A μ (hU z hz)).deriv]
  dsimp only [id]
  have hf_split : f z + 2 * L z = f' z := by
    dsimp only [f, L, f']; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_split := fuchsian_mul_cpow_prod_g_eq A₁ B₁ C₁ μ hzA
  dsimp only [f, g, L, f', g'] at hf_split hg_split ⊢
  rw [← hf_split, ← hg_split]; ring

/-- Multiplying a dependent variable `u` by `∏ c ∈ A, (z - c) ^ (μ c)` transforms a
second-order Fuchsian equation with partial-fraction data `(A₁, B₁, C₁)` into a Fuchsian
equation for `u` with shifted parameters `A₁'`, `B₁'`, `C₁'` (`∑ C₁' = 0`), shifting each
finite exponent `ρ` by `-μ c` and the infinity exponents `σ` by `∑ μ c`. -/
theorem fuchsian_mul_cpow_prod {A : Finset ℂ} (A₁ B₁ C₁ μ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0) {U : Set ℂ} (hUo : IsOpen U)
    (hU : ∀ z ∈ U, ∀ c ∈ A, z - c ∈ slitPlane)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U) :
    let P : ℂ → ℂ := fun z ↦ ∏ c ∈ A, (z - c) ^ μ c
    let w : ℂ → ℂ := fun z ↦ P z * u z
    let f : ℂ → ℂ := fun z ↦ ∑ c ∈ A, A₁ c / (z - c)
    let g : ℂ → ℂ := fun z ↦ ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))
    let A₁' : ℂ → ℂ := fun j ↦ A₁ j + 2 * μ j
    let B₁' : ℂ → ℂ := fun j ↦ B₁ j + A₁ j * μ j + μ j * (μ j - 1)
    let C₁' : ℂ → ℂ := fun j ↦
      C₁ j + ∑ k ∈ A.erase j, (A₁ j * μ k + μ j * A₁ k + 2 * μ j * μ k) / (j - k)
    let f' : ℂ → ℂ := fun z ↦ ∑ c ∈ A, A₁' c / (z - c)
    let g' : ℂ → ℂ := fun z ↦ ∑ c ∈ A, (B₁' c / (z - c) ^ 2 + C₁' c / (z - c))
    DifferentiableOn ℂ w U ∧
      (∑ j ∈ A, C₁' j = 0) ∧
      (∀ z ∈ U, P z ≠ 0 ∧
        deriv (deriv w) z + f z * deriv w z + g z * w z =
          P z * (deriv (deriv u) z + f' z * deriv u z + g' z * u z)) ∧
      ((∀ z ∈ U, deriv (deriv w) z + f z * deriv w z + g z * w z = 0) ↔
        ∀ z ∈ U, deriv (deriv u) z + f' z * deriv u z + g' z * u z = 0) := by
  intro P w f g A₁' B₁' C₁' f' g'
  have hP_diff : DifferentiableOn ℂ P U := fun z hz ↦
    (hasDerivAt_prod_sub_cpow A μ (hU z hz)).differentiableAt.differentiableWithinAt
  have hw_diff : DifferentiableOn ℂ w U := hP_diff.mul hu
  have hrel : ∀ z ∈ U, P z ≠ 0 ∧
      deriv (deriv w) z + f z * deriv w z + g z * w z =
        P z * (deriv (deriv u) z + f' z * deriv u z + g' z * u z) :=
    fun z hz ↦ fuchsian_mul_cpow_prod_eval A₁ B₁ C₁ μ hUo hU hu hz
  refine ⟨hw_diff, fuchsian_mul_cpow_prod_C1_sum A₁ C₁ μ hCsum, hrel, ?_⟩
  exact ⟨fun hw z hz ↦ ((mul_eq_zero.mp ((hrel z hz).2.symm.trans (hw z hz))).resolve_left
    (hrel z hz).1), fun hu' z hz ↦ by rw [(hrel z hz).2, hu' z hz, mul_zero]⟩

/-- **Normal form of a general second-order Fuchsian equation** (DLMF 31.14.1, 31.14.3–31.14.5).
On an open set `U` where `z - c ∈ slitPlane` for every `c ∈ A`, the gauge
`w(z) = (∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W(z)` removes the first-order term `f w'`, turning
`w'' + f w' + g w = 0` into `W'' = (∑ j ∈ A, (d j / (z - j)² + q j / (z - j))) W` with
`d j = (A₁ j / 2) * (A₁ j / 2 - 1) - B₁ j`, `q j = -C₁ j + (1 / 2) * ∑ k ∈ A.erase j,
(A₁ j * A₁ k) / (j - k)`, and `∑ j ∈ A, q j = 0`. -/
theorem fuchsian_normal_form {A : Finset ℂ} (A₁ B₁ C₁ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0)
    {U : Set ℂ} (hUo : IsOpen U) (hU : ∀ z ∈ U, ∀ c ∈ A, z - c ∈ slitPlane)
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W U) :
    let P : ℂ → ℂ := fun z ↦ ∏ c ∈ A, (z - c) ^ (-A₁ c / 2)
    let w : ℂ → ℂ := fun z ↦ P z * W z
    let f : ℂ → ℂ := fun z ↦ ∑ c ∈ A, A₁ c / (z - c)
    let g : ℂ → ℂ := fun z ↦ ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))
    let d : ℂ → ℂ := fun j ↦ (A₁ j / 2) * (A₁ j / 2 - 1) - B₁ j
    let qtilde : ℂ → ℂ := fun j ↦
      -C₁ j + (1 / 2) * ∑ k ∈ A.erase j, (A₁ j * A₁ k) / (j - k)
    DifferentiableOn ℂ w U ∧
      (∑ j ∈ A, qtilde j = 0) ∧
      ((∀ z ∈ U, deriv (deriv w) z + f z * deriv w z + g z * w z = 0) ↔
        ∀ z ∈ U, deriv (deriv W) z =
          (∑ j ∈ A, (d j / (z - j) ^ 2 + qtilde j / (z - j))) * W z) := by
  intro P w f g d qtilde
  let μ : ℂ → ℂ := fun c ↦ -A₁ c / 2
  rcases fuchsian_mul_cpow_prod A₁ B₁ C₁ μ hCsum hUo hU hW with ⟨hw_diff, hCsum', _, hiff⟩
  -- Simplify each shifted parameter at `μ c = -A₁ c / 2`.
  have hq_neg : ∀ j, qtilde j =
      -(C₁ j + ∑ k ∈ A.erase j, (A₁ j * μ k + μ j * A₁ k + 2 * μ j * μ k) / (j - k)) :=
    fun j ↦ by
      dsimp only [qtilde, μ]
      rw [Finset.mul_sum, ← neg_eq_iff_eq_neg]
      have hs : ∑ k ∈ A.erase j, (A₁ j * (-A₁ k / 2) + -A₁ j / 2 * A₁ k +
            2 * (-A₁ j / 2) * (-A₁ k / 2)) / (j - k) =
          -∑ k ∈ A.erase j, 1 / 2 * (A₁ j * A₁ k / (j - k)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]; ring
  have hA0 : ∀ z : ℂ, ∑ c ∈ A, (A₁ c + 2 * μ c) / (z - c) = 0 := fun z ↦
    Finset.sum_eq_zero fun c _ ↦ by dsimp only [μ]; ring
  have hgs : ∀ z : ℂ, ∑ c ∈ A, ((B₁ c + A₁ c * μ c + μ c * (μ c - 1)) / (z - c) ^ 2 +
        (C₁ c + ∑ k ∈ A.erase c,
          (A₁ c * μ k + μ c * A₁ k + 2 * μ c * μ k) / (c - k)) / (z - c)) =
      -∑ j ∈ A, (d j / (z - j) ^ 2 + qtilde j / (z - j)) := fun z ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hq_neg j]; dsimp only [d, μ]; ring_nf
  refine ⟨hw_diff, by rw [Finset.sum_congr rfl fun j _ ↦ hq_neg j, Finset.sum_neg_distrib, hCsum',
    neg_zero], ?_⟩
  rw [hiff]
  exact ⟨fun h z hz ↦ by
      have h0 := h z hz; dsimp only at h0
      rw [hA0 z, zero_mul, add_zero, hgs z, neg_mul, add_neg_eq_zero] at h0
      exact h0,
    fun h z hz ↦ by
      dsimp only; rw [hA0 z, zero_mul, add_zero, hgs z, h z hz]; ring⟩

/-! ## Möbius invariance of Fuchsian equations -/

private lemma isOpen_mobius_image {k l m n : ℂ} (hD : k * n - l * m ≠ 0)
    {U : Set ℂ} (hUo : IsOpen U) (hm : ∀ ζ ∈ U, m * ζ + n ≠ 0) :
    IsOpen ((fun ζ ↦ (k * ζ + l) / (m * ζ + n)) '' U) := by
  let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
  let Tinv : ℂ → ℂ := fun z ↦ (n * z - l) / (k - m * z)
  have him : T '' U = {z : ℂ | k - m * z ≠ 0} ∩ Tinv ⁻¹' U := by
    ext z; constructor
    · rintro ⟨ζ, hζ, rfl⟩
      have hmζ := hm ζ hζ
      refine ⟨by rw [Set.mem_ofPred_eq, sub_mul_mobius hmζ]; exact div_ne_zero hD hmζ, ?_⟩
      simpa [Set.mem_preimage, Tinv, T] using (mobiusInv_comp_mobius hD hmζ).symm ▸ hζ
    · rintro ⟨hz1, hz2⟩
      rw [Set.mem_ofPred_eq] at hz1; rw [Set.mem_preimage] at hz2
      exact ⟨Tinv z, hz2, mobius_comp_mobiusInv hD hz1⟩
  rw [him]
  have hcont : ContinuousOn Tinv {z : ℂ | k - m * z ≠ 0} :=
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun _ hz ↦ hz
  exact ContinuousOn.isOpen_inter_preimage hcont
    (isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const) hUo

/-- Pullback of a second-order linear ODE `w'' + f w' + g w = 0` along a Möbius map
`T ζ = (k ζ + l) / (m ζ + n)` with determinant `D = k n - l m ≠ 0`. -/
theorem ode_comp_mobius_iff {f g w : ℂ → ℂ} {k l m n : ℂ} (hD : k * n - l * m ≠ 0)
    {U : Set ℂ} (hUo : IsOpen U) (hm : ∀ ζ ∈ U, m * ζ + n ≠ 0)
    (hw : DifferentiableOn ℂ w ((fun ζ ↦ (k * ζ + l) / (m * ζ + n)) '' U)) :
    let D := k * n - l * m
    let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
    let v : ℂ → ℂ := fun ζ ↦ w (T ζ)
    let ftilde : ℂ → ℂ := fun ζ ↦ f (T ζ) * (D / (m * ζ + n) ^ 2) + 2 * m / (m * ζ + n)
    let gtilde : ℂ → ℂ := fun ζ ↦ g (T ζ) * (D / (m * ζ + n) ^ 2) ^ 2
    DifferentiableOn ℂ v U ∧
      ((∀ ζ ∈ U, deriv (deriv v) ζ + ftilde ζ * deriv v ζ + gtilde ζ * v ζ = 0) ↔
        ∀ ζ ∈ U, deriv (deriv w) (T ζ) + f (T ζ) * deriv w (T ζ) +
          g (T ζ) * w (T ζ) = 0) := by
  intro D T v ftilde gtilde
  have hT_diff : DifferentiableOn ℂ T U := fun ζ hζ ↦
    (TauCeti.hasDerivAt_mul_add_div_mul_add (hm ζ hζ)).differentiableAt.differentiableWithinAt
  refine ⟨hw.comp hT_diff (Set.mapsTo_image T U), ?_⟩
  have hopen_im : IsOpen (T '' U) := isOpen_mobius_image hD hUo hm
  have hrel : ∀ ζ ∈ U,
      deriv (deriv v) ζ + ftilde ζ * deriv v ζ + gtilde ζ * v ζ =
        (D / (m * ζ + n) ^ 2) ^ 2 *
          (deriv (deriv w) (T ζ) + f (T ζ) * deriv w (T ζ) + g (T ζ) * w (T ζ)) := by
    intro ζ hζ
    have hmζ := hm ζ hζ
    have hT_ev : ∀ᶠ x in 𝓝 ζ, DifferentiableAt ℂ T x :=
      Filter.eventually_of_mem (hUo.mem_nhds hζ) fun x hx ↦
        (TauCeti.hasDerivAt_mul_add_div_mul_add (hm x hx)).differentiableAt
    have h1_ev : ∀ᶠ x in 𝓝 ζ, DifferentiableAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) x :=
      Filter.Eventually.of_forall fun _ ↦ differentiableAt_const 1
    have hw_ev : ∀ᶠ x in 𝓝 ζ, DifferentiableAt ℂ w (T x) :=
      Filter.eventually_of_mem (hUo.mem_nhds hζ) fun x hx ↦
        hw.differentiableAt (hopen_im.mem_nhds ⟨x, hx, rfl⟩)
    have h1'_at : DifferentiableAt ℂ (deriv fun _ : ℂ ↦ (1 : ℂ)) ζ := by
      rw [show (deriv fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _]
      exact differentiableAt_const 0
    have hcomp := TauCeti.hasDerivAt_deriv_mul_comp h1_ev hT_ev hw_ev h1'_at
      (TauCeti.hasDerivAt_deriv_mul_add_div_mul_add hmζ).differentiableAt
      ((hw.deriv hopen_im).differentiableAt (hopen_im.mem_nhds ⟨ζ, hζ, rfl⟩))
    have hev_d := TauCeti.deriv_mul_comp_eventuallyEq h1_ev hT_ev hw_ev
    rw [show v = fun x ↦ (1 : ℂ) * w (T x) from funext fun _ ↦ (one_mul _).symm,
      hev_d.eq_of_nhds, hcomp.deriv]
    simp only [deriv_const', zero_mul, zero_add, one_mul]
    rw [(TauCeti.hasDerivAt_mul_add_div_mul_add hmζ).deriv,
      (TauCeti.hasDerivAt_deriv_mul_add_div_mul_add hmζ).deriv]
    dsimp only [ftilde, gtilde, D, T]; field_simp; ring
  exact ⟨fun hv ζ hζ ↦ (mul_eq_zero.mp ((hrel ζ hζ).symm.trans (hv ζ hζ))).resolve_left
    (pow_ne_zero 2 (div_ne_zero hD (pow_ne_zero 2 (hm ζ hζ)))),
    fun hw' ζ hζ ↦ by rw [hrel ζ hζ, hw' ζ hζ, mul_zero]⟩

private lemma mobius_inv_injOn {S : Finset ℂ} {k l m n : ℂ} (hD : k * n - l * m ≠ 0)
    (hS : ∀ c ∈ S, k - m * c ≠ 0) :
    Set.InjOn (fun c ↦ (n * c - l) / (k - m * c)) S := fun c₁ hc₁ c₂ hc₂ heq ↦ by
  dsimp only at heq
  calc c₁ = (k * ((n * c₁ - l) / (k - m * c₁)) + l) / (m * ((n * c₁ - l) / (k - m * c₁)) + n) :=
      (mobius_comp_mobiusInv hD (hS c₁ hc₁)).symm
    _ = (k * ((n * c₂ - l) / (k - m * c₂)) + l) / (m * ((n * c₂ - l) / (k - m * c₂)) + n) := by
      rw [heq]
    _ = c₂ := mobius_comp_mobiusInv hD (hS c₂ hc₂)

private lemma mobius_neg_div_notMem_image (A : Finset ℂ) {k l m n : ℂ} (hD : k * n - l * m ≠ 0)
    (hm0 : m ≠ 0) :
    -n / m ∉ ((A.filter fun c ↦ k - m * c ≠ 0).image fun c ↦ (n * c - l) / (k - m * c)) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨c, hc, hce⟩
  have hmc : m * ((n * c - l) / (k - m * c)) + n ≠ 0 := by
    rw [mul_mobiusInv_add (Finset.mem_filter.mp hc).2]
    exact div_ne_zero hD (Finset.mem_filter.mp hc).2
  rw [hce] at hmc
  exact hmc (by field_simp [hm0]; ring)

private lemma fuchsian_comp_mobius_C1_sum {A : Finset ℂ} (B₁ C₁ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0) {k l m n : ℂ} (hD : k * n - l * m ≠ 0) :
    let D := k * n - l * m
    let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
    let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
    let S := A.filter fun c ↦ k - m * c ≠ 0
    let A' := if m = 0 then S.image invT else insert (-n / m) (S.image invT)
    let C₁' : ℂ → ℂ := fun c' ↦
      if m * c' + n = 0 then
        ∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D
      else (-2 * m * (k - m * T c') * B₁ (T c') + (k - m * T c') ^ 2 * C₁ (T c')) / D
    ∑ c' ∈ A', C₁' c' = 0 := by
  intro D T invT S A' C₁'
  have hmc_ne : ∀ c ∈ S, m * invT c + n ≠ 0 := fun c hc ↦ by
    have h := (Finset.mem_filter.mp hc).2
    dsimp only [invT]; rw [mul_mobiusInv_add h]; exact div_ne_zero hD h
  have hC1_coeff : ∀ c ∈ S, C₁' (invT c) =
      (-2 * m * (k - m * c) * B₁ c + (k - m * c) ^ 2 * C₁ c) / D := fun c hc ↦ by
    have h := (Finset.mem_filter.mp hc).2
    simp only [C₁', hmc_ne c hc, ↓reduceIte]
    dsimp only [T, invT]; rw [mobius_comp_mobiusInv hD h]
  have hCsum_fin : ∑ c' ∈ S.image invT, C₁' c' =
      ∑ c ∈ A, (-2 * m * (k - m * c) * B₁ c + (k - m * c) ^ 2 * C₁ c) / D := by
    rw [Finset.sum_image (mobius_inv_injOn hD fun c hc ↦ (Finset.mem_filter.mp hc).2),
      Finset.sum_congr rfl hC1_coeff, Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ ↦ by
      by_cases hkm : k - m * c = 0
      · simp [hkm]
      · simp [hkm]
  by_cases hm0 : m = 0
  · simp only [A', hm0, ↓reduceIte, hCsum_fin, mul_zero, zero_mul, sub_zero, zero_add]
    rw [← Finset.sum_div, ← Finset.mul_sum, hCsum, mul_zero, zero_div]
  · have hm_eq : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
    have hnot : -n / m ∉ S.image invT := mobius_neg_div_notMem_image A hD hm0
    simp only [A', hm0, ↓reduceIte, Finset.sum_insert hnot,
      hCsum_fin, C₁', hm_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun c _ ↦ by ring

private lemma fuchsian_comp_mobius_notin {A : Finset ℂ} {k l m n : ℂ} (hD : k * n - l * m ≠ 0)
    {ζ : ℂ} (hζ : ζ ∉ if m = 0 then (A.filter fun c ↦ k - m * c ≠ 0).image
        (fun c ↦ (n * c - l) / (k - m * c))
      else insert (-n / m) ((A.filter fun c ↦ k - m * c ≠ 0).image
        (fun c ↦ (n * c - l) / (k - m * c)))) :
    m * ζ + n ≠ 0 ∧ (k * ζ + l) / (m * ζ + n) ∉ A := by
  let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
  let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
  have hmζ : m * ζ + n ≠ 0 := by
    by_cases hm0 : m = 0
    · intro hn0; exact hD (by simp [hm0, show n = 0 by simpa [hm0] using hn0])
    · intro hmn; apply hζ
      simp only [hm0, ↓reduceIte, Finset.mem_insert]
      exact Or.inl (by field_simp [hm0]; rw [mul_comm, eq_neg_iff_add_eq_zero]; exact hmn)
  refine ⟨hmζ, fun hmem ↦ ?_⟩
  have hkm : k - m * T ζ ≠ 0 := by
    rw [show T ζ = (k * ζ + l) / (m * ζ + n) from rfl, sub_mul_mobius hmζ]
    exact div_ne_zero hD hmζ
  have hinv_eq : invT (T ζ) = ζ := by dsimp only [T, invT]; exact mobiusInv_comp_mobius hD hmζ
  have hAfin_mem : ζ ∈ (A.filter fun c ↦ k - m * c ≠ 0).image invT :=
    Finset.mem_image.mpr ⟨T ζ, Finset.mem_filter.mpr ⟨hmem, hkm⟩, hinv_eq⟩
  by_cases hm0 : m = 0
  · exact hζ (by simpa [hm0, invT] using hAfin_mem)
  · exact hζ (by simp only [hm0, ↓reduceIte]; exact Finset.mem_insert_of_mem hAfin_mem)

private lemma fuchsian_comp_mobius_f_term {A : Finset ℂ} (A₁ : ℂ → ℂ) {k l m n ζ : ℂ}
    (hD : k * n - l * m ≠ 0) (hmζ : m * ζ + n ≠ 0)
    (hTc : ∀ c ∈ A, (k * ζ + l) / (m * ζ + n) - c ≠ 0) {c : ℂ} (hc : c ∈ A) :
    A₁ c / ((k * ζ + l) / (m * ζ + n) - c) * ((k * n - l * m) / (m * ζ + n) ^ 2) =
      (if k - m * c = 0 then 0 else A₁ c / (ζ - (n * c - l) / (k - m * c))) -
        m * A₁ c / (m * ζ + n) := by
  by_cases hkm : k - m * c = 0
  · have hm0 : m ≠ 0 := fun h0 ↦ hD (by simp [h0, show k = 0 by simpa [h0] using hkm])
    have hck : k = m * c := sub_eq_zero.mp hkm
    have hTc_deg : (k * ζ + l) / (m * ζ + n) - c = -(k * n - l * m) / (m * (m * ζ + n)) := by
      rw [hck]; field_simp [hm0, hmζ]; ring
    simp only [hkm, ↓reduceIte, zero_sub, hTc_deg]
    field_simp [hmζ, hD]
  · have hnum : (k - m * c) * ζ - (n * c - l) ≠ 0 := fun h0 ↦
      hTc c hc (by rw [mobius_sub_const hmζ, h0, zero_div])
    simp only [hkm, ↓reduceIte, mobius_sub_const hmζ, sub_mobiusInv hkm, div_div_eq_mul_div]
    set P := m * ζ + n; set N := (k - m * c) * ζ - (n * c - l)
    have hP : P ≠ 0 := hmζ; have hN : N ≠ 0 := hnum
    field_simp [hP, hN]; dsimp only [P, N]; ring

private lemma fuchsian_comp_mobius_f_sum {A : Finset ℂ} (A₁ : ℂ → ℂ) {k l m n ζ : ℂ}
    (hD : k * n - l * m ≠ 0) (hmζ : m * ζ + n ≠ 0)
    (hTc : ∀ c ∈ A, (k * ζ + l) / (m * ζ + n) - c ≠ 0) :
    let S := A.filter fun c ↦ k - m * c ≠ 0
    let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
    let A' := if m = 0 then S.image invT else insert (-n / m) (S.image invT)
    let A₁' : ℂ → ℂ := fun c' ↦
      if m * c' + n = 0 then 2 - ∑ c ∈ A, A₁ c
      else A₁ ((k * c' + l) / (m * c' + n))
    (∑ c ∈ A, A₁ c / ((k * ζ + l) / (m * ζ + n) - c)) * ((k * n - l * m) / (m * ζ + n) ^ 2) +
        2 * m / (m * ζ + n) =
      ∑ c' ∈ A', A₁' c' / (ζ - c') := by
  intro S invT A' A₁'
  have hmc_ne : ∀ c ∈ S, m * invT c + n ≠ 0 := fun c hc ↦ by
    have h := (Finset.mem_filter.mp hc).2
    dsimp only [invT]; rw [mul_mobiusInv_add h]; exact div_ne_zero hD h
  have hA1_coeff : ∀ c ∈ S, A₁' (invT c) = A₁ c := fun c hc ↦ by
    have h := (Finset.mem_filter.mp hc).2
    simp only [A₁', hmc_ne c hc, ↓reduceIte]
    dsimp only [invT]; rw [mobius_comp_mobiusInv hD h]
  have hLHS : (∑ c ∈ A, A₁ c / ((k * ζ + l) / (m * ζ + n) - c)) *
        ((k * n - l * m) / (m * ζ + n) ^ 2) + 2 * m / (m * ζ + n) =
      2 * m / (m * ζ + n) - (∑ c ∈ A, m * A₁ c / (m * ζ + n)) +
        ∑ c ∈ S, A₁ c / (ζ - invT c) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun c hc ↦
        fuchsian_comp_mobius_f_term A₁ hD hmζ hTc hc, Finset.sum_sub_distrib]
    have hS1 : (∑ c ∈ A, if k - m * c = 0 then (0 : ℂ) else A₁ c / (ζ - invT c)) =
        ∑ c ∈ S, A₁ c / (ζ - invT c) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ ↦ by by_cases hkm : k - m * c = 0 <;> simp [hkm]
    rw [hS1]; ring
  rw [hLHS]
  have hinj := mobius_inv_injOn (S := S) hD fun c hc ↦ (Finset.mem_filter.mp hc).2
  by_cases hm0 : m = 0
  · simp only [A', hm0, ↓reduceIte, zero_mul, mul_zero, zero_div]
    rw [Finset.sum_eq_zero (fun _ _ ↦ rfl), sub_zero, zero_add, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun c hc ↦ by rw [hA1_coeff c hc]
  · have hm_eq : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
    have hA0 : A₁' (-n / m) / (ζ - -n / m) =
        2 * m / (m * ζ + n) - ∑ c ∈ A, m * A₁ c / (m * ζ + n) := by
      simp only [A₁', hm_eq, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum]
      field_simp [hm0, hmζ]; ring
    have hnot : -n / m ∉ S.image invT := mobius_neg_div_notMem_image A hD hm0
    simp only [A', hm0, ↓reduceIte, Finset.sum_insert hnot, hA0]
    rw [Finset.sum_image hinj]
    congr 1; exact Finset.sum_congr rfl fun c hc ↦ by rw [hA1_coeff c hc]

private lemma fuchsian_comp_mobius_g_pole_term {A : Finset ℂ} (B₁ C₁ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0) {k l m n ζ : ℂ} (hm0 : m ≠ 0)
    (hmζ : m * ζ + n ≠ 0) :
    let D := k * n - l * m
    (∑ c ∈ A, (B₁ c + c * C₁ c)) / (ζ - -n / m) ^ 2 +
        (∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D) / (ζ - -n / m) =
      ∑ c ∈ A, (B₁ c * m ^ 2 / (m * ζ + n) ^ 2 - C₁ c * (k - m * c) * m / (m * ζ + n) ^ 2 +
        (2 * m ^ 2 * (k - m * c) * B₁ c - m * (k - m * c) ^ 2 * C₁ c) / (D * (m * ζ + n)) -
        C₁ c * D * m / (m * ζ + n) ^ 3) := by
  intro D
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  have haddC : ∑ c ∈ A, C₁ c * k * m / (m * ζ + n) ^ 2 = 0 := by
    simp only [← Finset.sum_div, ← Finset.sum_mul, hCsum, zero_mul, zero_div]
  have haddC3 : ∑ c ∈ A, C₁ c * D * m / (m * ζ + n) ^ 3 = 0 := by
    simp only [← Finset.sum_div, ← Finset.sum_mul, hCsum, zero_mul, zero_div]
  have hzm : ζ - -n / m = (m * ζ + n) / m := by field_simp [hm0]; ring
  rw [show ∀ f : ℂ → ℂ, ∑ c ∈ A, f c = (∑ c ∈ A, f c) - ∑ c ∈ A, C₁ c * k * m / (m * ζ + n) ^ 2 -
      ∑ c ∈ A, C₁ c * D * m / (m * ζ + n) ^ 3 from fun f ↦ by
    rw [haddC, haddC3, sub_zero, sub_zero], ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hzm, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
  set P := m * ζ + n; have hP : P ≠ 0 := hmζ
  field_simp [hP]; dsimp only [P, D]; ring

private lemma fuchsian_comp_mobius_g_term (B₁ C₁ : ℂ → ℂ) {k l m n ζ c : ℂ}
    (hD : k * n - l * m ≠ 0) (hm0 : m ≠ 0) (hmζ : m * ζ + n ≠ 0)
    (hTc : (k * ζ + l) / (m * ζ + n) - c ≠ 0) :
    let D := k * n - l * m
    let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
    let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
    let B₁' : ℂ → ℂ := fun c' ↦ if m * c' + n = 0 then ∑ d ∈ ∅, (B₁ d + d * C₁ d) else B₁ (T c')
    let C₁' : ℂ → ℂ := fun c' ↦
      if m * c' + n = 0 then 0
      else (-2 * m * (k - m * T c') * B₁ (T c') + (k - m * T c') ^ 2 * C₁ (T c')) / D
    (B₁ c / (T ζ - c) ^ 2 + C₁ c / (T ζ - c)) * (D / (m * ζ + n) ^ 2) ^ 2 =
      (if k - m * c = 0 then (0 : ℂ) else
          (B₁' (invT c) / (ζ - invT c) ^ 2 + C₁' (invT c) / (ζ - invT c))) +
        (B₁ c * m ^ 2 / (m * ζ + n) ^ 2 - C₁ c * (k - m * c) * m / (m * ζ + n) ^ 2 +
          (2 * m ^ 2 * (k - m * c) * B₁ c - m * (k - m * c) ^ 2 * C₁ c) / (D * (m * ζ + n)) -
          C₁ c * D * m / (m * ζ + n) ^ 3) := by
  intro D T invT B₁' C₁'
  by_cases hkm : k - m * c = 0
  · have hck : k = m * c := sub_eq_zero.mp hkm
    have hTc_deg : T ζ - c = -D / (m * (m * ζ + n)) := by
      dsimp only [T, D]; rw [hck]; field_simp [hm0, hmζ]; ring
    simp only [hkm, ↓reduceIte, zero_add, hTc_deg]
    set P := m * ζ + n; have hP : P ≠ 0 := hmζ; have hD' : D ≠ 0 := hD
    field_simp [hm0, hP, hD']; dsimp only [P, D]; rw [hck]; ring
  · have hmc : m * invT c + n ≠ 0 := by
      dsimp only [invT]; rw [mul_mobiusInv_add hkm]; exact div_ne_zero hD hkm
    have hnum : (k - m * c) * ζ - (n * c - l) ≠ 0 := fun h0 ↦
      hTc (by rw [mobius_sub_const hmζ, h0, zero_div])
    simp only [hkm, B₁', C₁', hmc, ↓reduceIte]
    dsimp only [T, invT]
    rw [mobius_comp_mobiusInv hD hkm, mobius_sub_const hmζ, sub_mobiusInv hkm, div_pow,
      div_div_eq_mul_div]
    set P := m * ζ + n; set N := (k - m * c) * ζ - (n * c - l)
    have hP : P ≠ 0 := hmζ; have hN : N ≠ 0 := hnum; have hD' : D ≠ 0 := hD
    field_simp [hP, hN, hD']; dsimp only [P, N, D]; ring

private lemma fuchsian_comp_mobius_g_sum_ne_zero {A : Finset ℂ} (B₁ C₁ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0) {k l m n ζ : ℂ} (hD : k * n - l * m ≠ 0)
    (hm0 : m ≠ 0) (hmζ : m * ζ + n ≠ 0)
    (hTc : ∀ c ∈ A, (k * ζ + l) / (m * ζ + n) - c ≠ 0) :
    let D := k * n - l * m
    let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
    let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
    let S := A.filter fun c ↦ k - m * c ≠ 0
    let B₁' : ℂ → ℂ := fun c' ↦ if m * c' + n = 0 then ∑ c ∈ A, (B₁ c + c * C₁ c) else B₁ (T c')
    let C₁' : ℂ → ℂ := fun c' ↦
      if m * c' + n = 0 then
        ∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D
      else (-2 * m * (k - m * T c') * B₁ (T c') + (k - m * T c') ^ 2 * C₁ (T c')) / D
    (∑ c ∈ A, (B₁ c / (T ζ - c) ^ 2 + C₁ c / (T ζ - c))) * (D / (m * ζ + n) ^ 2) ^ 2 =
      ∑ c' ∈ insert (-n / m) (S.image invT), (B₁' c' / (ζ - c') ^ 2 + C₁' c' / (ζ - c')) := by
  intro D T invT S B₁' C₁'
  have hmc_ne : ∀ c ∈ S, m * invT c + n ≠ 0 := fun c hc ↦ by
    have h := (Finset.mem_filter.mp hc).2
    dsimp only [invT]; rw [mul_mobiusInv_add h]; exact div_ne_zero hD h
  have hB1_coeff : ∀ c ∈ S, B₁' (invT c) = B₁ c := fun c hc ↦ by
    have h := (Finset.mem_filter.mp hc).2
    simp only [B₁', hmc_ne c hc, ↓reduceIte, T, invT, mobius_comp_mobiusInv hD h]
  have hC1_coeff : ∀ c ∈ S, C₁' (invT c) =
      (-2 * m * (k - m * c) * B₁ c + (k - m * c) ^ 2 * C₁ c) / D := fun c hc ↦ by
    have h := (Finset.mem_filter.mp hc).2
    simp only [C₁', hmc_ne c hc, ↓reduceIte, T, invT, mobius_comp_mobiusInv hD h]
  have hinj := mobius_inv_injOn (S := S) hD fun c hc ↦ (Finset.mem_filter.mp hc).2
  have hm_eq : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
  rw [Finset.sum_insert (mobius_neg_div_notMem_image A hD hm0), Finset.sum_image hinj,
    Finset.sum_mul]
  have h0_term : B₁' (-n / m) / (ζ - -n / m) ^ 2 + C₁' (-n / m) / (ζ - -n / m) =
      ∑ c ∈ A, (B₁ c * m ^ 2 / (m * ζ + n) ^ 2 - C₁ c * (k - m * c) * m / (m * ζ + n) ^ 2 +
        (2 * m ^ 2 * (k - m * c) * B₁ c - m * (k - m * c) ^ 2 * C₁ c) / (D * (m * ζ + n)) -
        C₁ c * D * m / (m * ζ + n) ^ 3) := by
    simp only [B₁', C₁', hm_eq, ↓reduceIte]
    exact fuchsian_comp_mobius_g_pole_term B₁ C₁ hCsum hm0 hmζ
  have hLHS : ∑ c ∈ A, (B₁ c / (T ζ - c) ^ 2 + C₁ c / (T ζ - c)) * (D / (m * ζ + n) ^ 2) ^ 2 =
      ∑ c ∈ A, ((if k - m * c = 0 then (0 : ℂ) else
          (B₁' (invT c) / (ζ - invT c) ^ 2 + C₁' (invT c) / (ζ - invT c))) +
        (B₁ c * m ^ 2 / (m * ζ + n) ^ 2 - C₁ c * (k - m * c) * m / (m * ζ + n) ^ 2 +
          (2 * m ^ 2 * (k - m * c) * B₁ c - m * (k - m * c) ^ 2 * C₁ c) /
            (D * (m * ζ + n)) - C₁ c * D * m / (m * ζ + n) ^ 3)) :=
    Finset.sum_congr rfl fun c hc ↦ by
      by_cases hkm : k - m * c = 0
      · simpa [hkm] using fuchsian_comp_mobius_g_term B₁ C₁ hD hm0 hmζ (hTc c hc)
      · have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hc, hkm⟩
        simpa [hkm, hB1_coeff c hcS, hC1_coeff c hcS, hmc_ne c hcS, T, invT,
          mobius_comp_mobiusInv hD hkm] using
          fuchsian_comp_mobius_g_term B₁ C₁ hD hm0 hmζ (hTc c hc)
  rw [hLHS, Finset.sum_add_distrib, h0_term, add_comm]
  congr 1; symm; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ ↦ by
    dsimp only [invT]
    by_cases hkm : k - m * c = 0 <;>
      simp only [hkm, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]

private lemma fuchsian_comp_mobius_g_sum {A : Finset ℂ} (B₁ C₁ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0) {k l m n ζ : ℂ} (hD : k * n - l * m ≠ 0) (hmζ : m * ζ + n ≠ 0)
    (hTc : ∀ c ∈ A, (k * ζ + l) / (m * ζ + n) - c ≠ 0)
    (hζc : ∀ c ∈ A.filter (fun c ↦ k - m * c ≠ 0), ζ - (n * c - l) / (k - m * c) ≠ 0) :
    let D := k * n - l * m
    let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
    let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
    let S := A.filter fun c ↦ k - m * c ≠ 0
    let A' := if m = 0 then S.image invT else insert (-n / m) (S.image invT)
    let B₁' : ℂ → ℂ := fun c' ↦ if m * c' + n = 0 then ∑ c ∈ A, (B₁ c + c * C₁ c) else B₁ (T c')
    let C₁' : ℂ → ℂ := fun c' ↦
      if m * c' + n = 0 then
        ∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D
      else (-2 * m * (k - m * T c') * B₁ (T c') + (k - m * T c') ^ 2 * C₁ (T c')) / D
    (∑ c ∈ A, (B₁ c / (T ζ - c) ^ 2 + C₁ c / (T ζ - c))) * (D / (m * ζ + n) ^ 2) ^ 2 =
      ∑ c' ∈ A', (B₁' c' / (ζ - c') ^ 2 + C₁' c' / (ζ - c')) := by
  intro D T invT S A' B₁' C₁'
  by_cases hm0 : m = 0
  · have hn0 : n ≠ 0 := fun h0 ↦ hD (by simp [hm0, h0])
    have hk0 : k ≠ 0 := fun h0 ↦ hD (by simp [h0, hm0])
    have hS_eq : S = A := by ext c; simp [S, hm0, hk0]
    have hmc_ne : ∀ c ∈ S, m * invT c + n ≠ 0 := fun _ _ ↦ by simpa [hm0] using hn0
    have hinj := mobius_inv_injOn (S := S) hD fun c hc ↦ (Finset.mem_filter.mp hc).2
    simp only [A', hm0, ↓reduceIte]
    rw [Finset.sum_image hinj, Finset.sum_mul, hS_eq]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcS : c ∈ S := hS_eq ▸ hc
    have hTc' := hTc c hc; have hζc' := hζc c hcS
    have hk_ne := (Finset.mem_filter.mp hcS).2
    simp only [B₁', C₁', hmc_ne c hcS, ↓reduceIte, T, invT, mobius_comp_mobiusInv hD hk_ne]
    dsimp only [T, invT, D] at hTc' hζc' ⊢
    simp only [hm0, zero_mul, zero_add, sub_zero, mul_zero] at hTc' hζc' ⊢
    field_simp [hn0, hk0, hTc', hζc']; ring
  · simp only [A', hm0, ↓reduceIte]
    exact fuchsian_comp_mobius_g_sum_ne_zero B₁ C₁ hCsum hD hm0 hmζ hTc


/-- **Möbius invariance of second-order Fuchsian equations.** Pulling back partial-fraction
coefficients `(A₁, B₁, C₁)` with `∑ C₁ = 0` along `T ζ = (k ζ + l) / (m ζ + n)`
(`D = k n - l m ≠ 0`) produces partial-fraction coefficients `(A₁', B₁', C₁')` on
`A' = (S.image invT)` (plus `-n/m` when `m ≠ 0`) with `∑ C₁' = 0`. Each mapped finite
point preserves `A₁' (invT c) = A₁ c` and `B₁' (invT c) = B₁ c` (identical indicial
polynomial); at `-n/m` (image of `∞`), `A₁' (-n/m) = 2 - ∑ A₁` and
`B₁' (-n/m) = ∑ (B₁ + c C₁)`, both vanishing when `∞` is ordinary. -/
theorem fuchsian_comp_mobius {A : Finset ℂ} (A₁ B₁ C₁ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0) {k l m n : ℂ} (hD : k * n - l * m ≠ 0) :
    let D := k * n - l * m
    let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
    let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
    let S := A.filter fun c ↦ k - m * c ≠ 0
    let Afin := S.image invT
    let A' := if m = 0 then Afin else insert (-n / m) Afin
    let A₁' : ℂ → ℂ := fun c' ↦
      if m * c' + n = 0 then 2 - ∑ c ∈ A, A₁ c else A₁ (T c')
    let B₁' : ℂ → ℂ := fun c' ↦
      if m * c' + n = 0 then ∑ c ∈ A, (B₁ c + c * C₁ c) else B₁ (T c')
    let C₁' : ℂ → ℂ := fun c' ↦
      if m * c' + n = 0 then
        ∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D
      else (-2 * m * (k - m * T c') * B₁ (T c') + (k - m * T c') ^ 2 * C₁ (T c')) / D
    (∑ c' ∈ A', C₁' c' = 0) ∧
      (∀ c ∈ S, A₁' (invT c) = A₁ c ∧ B₁' (invT c) = B₁ c) ∧
      (m ≠ 0 → A₁' (-n / m) = 2 - ∑ c ∈ A, A₁ c ∧
        B₁' (-n / m) = ∑ c ∈ A, (B₁ c + c * C₁ c) ∧
        C₁' (-n / m) =
          (2 * k * m * ∑ c ∈ A, (B₁ c + c * C₁ c) -
            m ^ 2 * ∑ c ∈ A, (2 * c * B₁ c + c ^ 2 * C₁ c)) / D) ∧
      ∀ ζ ∉ A', m * ζ + n ≠ 0 ∧ T ζ ∉ A ∧
        (∑ c ∈ A, A₁ c / (T ζ - c)) * (D / (m * ζ + n) ^ 2) + 2 * m / (m * ζ + n) =
          ∑ c' ∈ A', A₁' c' / (ζ - c') ∧
        (∑ c ∈ A, (B₁ c / (T ζ - c) ^ 2 + C₁ c / (T ζ - c))) *
            (D / (m * ζ + n) ^ 2) ^ 2 =
          ∑ c' ∈ A', (B₁' c' / (ζ - c') ^ 2 + C₁' c' / (ζ - c')) := by
  intro D T invT S Afin A' A₁' B₁' C₁'
  -- Combine residue sum, mapped finite-point coefficients, `-n/m` coefficients, and `f`/`g`.
  have hmc_ne : ∀ c ∈ S, m * invT c + n ≠ 0 := fun c hc ↦ by
    have h := (Finset.mem_filter.mp hc).2
    dsimp only [invT]; rw [mul_mobiusInv_add h]; exact div_ne_zero hD h
  refine ⟨fuchsian_comp_mobius_C1_sum B₁ C₁ hCsum hD, fun c hc ↦ ?_, fun hm0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have h := (Finset.mem_filter.mp hc).2
    simp only [A₁', B₁', hmc_ne c hc, ↓reduceIte]
    dsimp only [T, invT]; rw [mobius_comp_mobiusInv hD h]; exact ⟨rfl, rfl⟩
  · have hm_eq : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
    refine ⟨by simp [A₁', hm_eq], by simp [B₁', hm_eq], ?_⟩
    simp only [C₁', hm_eq, ↓reduceIte]
    have hsplit : ∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D =
        ((2 * k * m * ∑ c ∈ A, (B₁ c + c * C₁ c) -
            m ^ 2 * ∑ c ∈ A, (2 * c * B₁ c + c ^ 2 * C₁ c)) - k ^ 2 * ∑ c ∈ A, C₁ c) / D := by
      rw [← Finset.sum_div]; congr 1
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsplit, hCsum, mul_zero, sub_zero]
  · obtain ⟨hmζ, hTζ⟩ := fuchsian_comp_mobius_notin hD hζ
    have hTc : ∀ c ∈ A, T ζ - c ≠ 0 := fun c hc ↦ sub_ne_zero.mpr fun h ↦ hTζ (by
      dsimp only [T] at h; exact h ▸ hc)
    have hζc : ∀ c ∈ S, ζ - invT c ≠ 0 := fun c hc h0 ↦ hTζ (by
      rw [sub_eq_zero.mp h0]
      dsimp only [invT]; rw [mobius_comp_mobiusInv hD (Finset.mem_filter.mp hc).2]
      exact (Finset.mem_filter.mp hc).1)
    exact ⟨hmζ, hTζ, fuchsian_comp_mobius_f_sum A₁ hD hmζ hTc,
      fuchsian_comp_mobius_g_sum B₁ C₁ hCsum hD hmζ hTc hζc⟩

end TauCeti
