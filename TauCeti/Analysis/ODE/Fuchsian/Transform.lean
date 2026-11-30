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
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Transformations of second-order Fuchsian differential equations

This file provides the two fundamental structural transformations preserving the class of
second-order Fuchsian differential equations `w'' + f(z) w' + g(z) w = 0`:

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

private theorem hasDerivAt_sub_cpow {c₁ ρ z : ℂ} (hz : z - c₁ ∈ slitPlane) :
    HasDerivAt (fun x : ℂ ↦ (x - c₁) ^ ρ) ((z - c₁) ^ ρ * (ρ / (z - c₁))) z := by
  have hz0 : z - c₁ ≠ 0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id z).sub_const c₁).cpow_const hz).congr_deriv ?_
  dsimp only [id]
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp

private theorem hasDerivAt_prod_sub_cpow (A : Finset ℂ) (μ : ℂ → ℂ) {z : ℂ}
    (hz : ∀ c ∈ A, z - c ∈ slitPlane) :
    HasDerivAt (fun x : ℂ ↦ ∏ c ∈ A, (x - c) ^ μ c)
      ((∏ c ∈ A, (z - c) ^ μ c) * ∑ c ∈ A, μ c / (z - c)) z := by
  have hfac : ∀ c ∈ A, HasDerivAt (fun x : ℂ ↦ (x - c) ^ μ c)
      ((z - c) ^ μ c * (μ c / (z - c))) z :=
    fun c hc ↦ hasDerivAt_sub_cpow (hz c hc)
  refine (HasDerivAt.fun_finsetProd hfac).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul A (fun j ↦ (z - j) ^ μ j) hc]

private theorem sum_skew_erase_eq_zero (A : Finset ℂ) (F : ℂ → ℂ → ℂ)
    (hskew : ∀ j ∈ A, ∀ k ∈ A, j ≠ k → F j k + F k j = 0) :
    ∑ j ∈ A, ∑ k ∈ A.erase j, F j k = 0 := by
  have hrew : ∀ j ∈ A, ∑ k ∈ A.erase j, F j k = ∑ k ∈ A, if j = k then 0 else F j k := by
    intro j hj
    symm
    rw [← Finset.add_sum_erase A _ hj]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.ne_of_mem_erase hk |>.symm]
  have h1 : ∑ j ∈ A, ∑ k ∈ A.erase j, F j k =
      ∑ j ∈ A, ∑ k ∈ A, if j = k then 0 else F j k :=
    Finset.sum_congr rfl hrew
  have h2 : ∑ j ∈ A, ∑ k ∈ A, (if j = k then 0 else F j k) =
      ∑ j ∈ A, ∑ k ∈ A, (if k = j then 0 else F k j) :=
    Finset.sum_comm
  have hadd : (∑ j ∈ A, ∑ k ∈ A.erase j, F j k) + (∑ j ∈ A, ∑ k ∈ A.erase j, F j k) = 0 := by
    calc (∑ j ∈ A, ∑ k ∈ A.erase j, F j k) + (∑ j ∈ A, ∑ k ∈ A.erase j, F j k)
        = (∑ j ∈ A, ∑ k ∈ A, if j = k then 0 else F j k) +
            ∑ j ∈ A, ∑ k ∈ A, (if k = j then 0 else F k j) := by
          conv_lhs =>
            lhs; rw [h1]
          conv_lhs =>
            rhs; rw [h1, h2]
      _ = ∑ j ∈ A, ∑ k ∈ A, ((if j = k then 0 else F j k) + if k = j then 0 else F k j) := by
          simp only [← Finset.sum_add_distrib]
      _ = ∑ _j ∈ A, ∑ _k ∈ A, (0 : ℂ) := by
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          by_cases hjk : j = k
          · simp [hjk]
          · simp [hjk, Ne.symm hjk, hskew j hj k hk hjk]
      _ = 0 := by simp
  linear_combination (1 / 2 : ℂ) * hadd

private theorem sum_div_sub_mul_sum_div_sub {A : Finset ℂ} (u v : ℂ → ℂ) {z : ℂ} (hz : z ∉ A) :
    (∑ j ∈ A, u j / (z - j)) * (∑ k ∈ A, v k / (z - k)) =
      ∑ j ∈ A, (u j * v j / (z - j) ^ 2 +
        (∑ k ∈ A.erase j, (u j * v k + v j * u k) / (j - k)) / (z - j)) := by
  have hzne : ∀ c ∈ A, z - c ≠ 0 := fun c hc ↦ sub_ne_zero.mpr fun h ↦ hz (h ▸ hc)
  rw [Finset.sum_mul_sum]
  have hsplit : ∀ j ∈ A, ∑ k ∈ A, (u j / (z - j)) * (v k / (z - k)) =
      u j * v j / (z - j) ^ 2 +
        ∑ k ∈ A, if j = k then 0 else (u j * v k) / ((z - j) * (z - k)) := by
    intro j hj
    rw [← Finset.add_sum_erase A _ hj]
    congr 1
    · have := hzne j hj; field_simp
    · symm
      rw [← Finset.add_sum_erase A _ hj]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, div_mul_div_comm]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hpf : ∀ j ∈ A, ∀ k ∈ A, j ≠ k →
      (u j * v k) / ((z - j) * (z - k)) =
        ((u j * v k) / (j - k)) / (z - j) + ((u j * v k) / (k - j)) / (z - k) := by
    intro j hj k hk hjk
    have := hzne j hj
    have := hzne k hk
    have : j - k ≠ 0 := sub_ne_zero.mpr hjk
    have : k - j ≠ 0 := sub_ne_zero.mpr hjk.symm
    field_simp
    ring
  have hpf_sum : ∑ j ∈ A, ∑ k ∈ A, (if j = k then (0 : ℂ) else (u j * v k) / ((z - j) * (z - k))) =
      (∑ j ∈ A, ∑ k ∈ A, if j = k then 0 else ((u j * v k) / (j - k)) / (z - j)) +
        ∑ j ∈ A, ∑ k ∈ A, if j = k then 0 else ((u j * v k) / (k - j)) / (z - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk, hpf j hj k hk hjk]
  have hswap : ∑ j ∈ A, ∑ k ∈ A, (if j = k then (0 : ℂ) else ((u j * v k) / (k - j)) / (z - k)) =
      ∑ j ∈ A, ∑ k ∈ A, if j = k then 0 else ((v j * u k) / (j - k)) / (z - j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk, Ne.symm hjk, mul_comm]
  rw [hpf_sum, hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.add_sum_erase A _ hj]
  simp only [↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
  simp only [hne, ↓reduceIte]
  ring

/-- Multiplying a dependent variable `u` by `∏ c ∈ A, (z - c) ^ (μ c)` transforms a second-order
Fuchsian equation with partial-fraction data `(A₁, B₁, C₁)` into a Fuchsian equation for `u` with
shifted parameters `A₁'`, `B₁'`, `C₁'` (`∑ C₁' = 0`), shifting each finite exponent `ρ` by `-μ c`
and the infinity exponents `σ` by `∑ μ c`. -/
theorem fuchsian_mul_cpow_prod {A : Finset ℂ} (A₁ B₁ C₁ μ : ℂ → ℂ)
    (hCsum : ∑ c ∈ A, C₁ c = 0) {U : Set ℂ} (hUo : IsOpen U)
    (hU : ∀ z ∈ U, ∀ c ∈ A, z - c ∈ slitPlane) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U) :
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
  have hCsum' : ∑ j ∈ A, C₁' j = 0 := by
    dsimp only [C₁']
    rw [Finset.sum_add_distrib, hCsum, zero_add]
    refine sum_skew_erase_eq_zero A _ fun j _ k _ hjk ↦ ?_
    have : j - k ≠ 0 := sub_ne_zero.mpr hjk
    have : k - j ≠ 0 := sub_ne_zero.mpr hjk.symm
    field_simp
    ring
  have hrel : ∀ z ∈ U, P z ≠ 0 ∧
      deriv (deriv w) z + f z * deriv w z + g z * w z =
        P z * (deriv (deriv u) z + f' z * deriv u z + g' z * u z) := by
    intro z hz
    have hPne : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c hc ↦
      cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hU z hz c hc)))
    refine ⟨hPne, ?_⟩
    have hzA : z ∉ A := fun hc ↦ slitPlane_ne_zero (hU z hz z hc) (sub_self z)
    let L : ℂ → ℂ := fun x ↦ ∑ c ∈ A, μ c / (x - c)
    have hopen : IsOpen {x : ℂ | ∀ c ∈ A, x - c ∈ slitPlane} := by
      have heq : {x : ℂ | ∀ c ∈ A, x - c ∈ slitPlane} =
          ⋂ c ∈ A, {x : ℂ | x - c ∈ slitPlane} := by
        ext x; simp
      rw [heq]
      exact isOpen_biInter_finset fun c _ ↦
        isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
    have hP_ev : ∀ᶠ x in 𝓝 z, HasDerivAt P (P x * L x) x :=
      Filter.eventually_of_mem (hopen.mem_nhds (hU z hz)) fun x hx ↦
        hasDerivAt_prod_sub_cpow A μ hx
    have hL_d : HasDerivAt L (∑ c ∈ A, -(μ c) / (z - c) ^ 2) z := by
      refine HasDerivAt.fun_sum fun c hc ↦ ?_
      have hzc : z - c ≠ 0 := slitPlane_ne_zero (hU z hz c hc)
      refine ((hasDerivAt_const z (μ c)).div ((hasDerivAt_id z).sub_const c) hzc).congr_deriv ?_
      simp only [id, zero_mul, zero_sub, mul_one]
    have hP_dd : HasDerivAt (deriv P) (P z * (L z ^ 2 + ∑ c ∈ A, -(μ c) / (z - c) ^ 2)) z :=
      hasDerivAt_deriv_of_eventually_hasDerivAt_mul hP_ev hL_d
    have hPa : AnalyticAt ℂ P z :=
      Finset.analyticAt_fun_prod A fun c hc ↦
        (analyticAt_id.sub analyticAt_const).cpow analyticAt_const (hU z hz c hc)
    have hid_a : AnalyticAt ℂ id z := analyticAt_id
    have hu_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ u x :=
      Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦ hu.differentiableAt (hUo.mem_nhds hx)
    have hu'_at : DifferentiableAt ℂ (deriv u) z :=
      (hu.deriv hUo).differentiableAt (hUo.mem_nhds hz)
    have hcomp := TauCeti.hasDerivAt_deriv_mul_comp
      (hPa.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
      (hid_a.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt) hu_ev
      hPa.deriv.differentiableAt (by simp : DifferentiableAt ℂ (deriv (id : ℂ → ℂ)) z) hu'_at
    have hev_d := TauCeti.deriv_mul_comp_eventuallyEq
      (hPa.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
      (hid_a.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt) hu_ev
    have hw_eq : w = fun x ↦ P x * u (id x) := rfl
    rw [hw_eq, hev_d.eq_of_nhds, hcomp.deriv]
    have hid1 : deriv (id : ℂ → ℂ) z = 1 := deriv_id z
    have hid2 : deriv (deriv (id : ℂ → ℂ)) z = 0 := by simp
    rw [hid1, hid2, one_pow, mul_one, mul_one, mul_zero, add_zero, hP_dd.deriv,
      (hasDerivAt_prod_sub_cpow A μ (hU z hz)).deriv]
    dsimp only [id]
    have hf_split : f z + 2 * L z = f' z := by
      dsimp only [f, L, f', A₁']
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hfL : f z * L z = ∑ j ∈ A, (A₁ j * μ j / (z - j) ^ 2 +
        (∑ k ∈ A.erase j, (A₁ j * μ k + μ j * A₁ k) / (j - k)) / (z - j)) :=
      sum_div_sub_mul_sum_div_sub A₁ μ hzA
    have hLL : L z ^ 2 = ∑ j ∈ A, (μ j * μ j / (z - j) ^ 2 +
        (∑ k ∈ A.erase j, (μ j * μ k + μ j * μ k) / (j - k)) / (z - j)) := by
      rw [sq]
      exact sum_div_sub_mul_sum_div_sub μ μ hzA
    have hg_split : g z + (f z * L z + (L z ^ 2 + ∑ c ∈ A, -(μ c) / (z - c) ^ 2)) = g' z := by
      rw [hfL, hLL]
      dsimp only [g, g', B₁', C₁']
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hC_sub : (∑ x ∈ A.erase j, (A₁ j * μ x + μ j * A₁ x) / (j - x)) / (z - j) +
            (∑ x ∈ A.erase j, (μ j * μ x + μ j * μ x) / (j - x)) / (z - j) =
          (∑ k ∈ A.erase j, (A₁ j * μ k + μ j * A₁ k + 2 * μ j * μ k) / (j - k)) / (z - j) := by
        rw [← add_div, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsq : μ j * (μ j - 1) / (z - j) ^ 2 = μ j * μ j / (z - j) ^ 2 + -μ j / (z - j) ^ 2 := by
        rw [← add_div]; congr 1; ring
      rw [add_div, add_div, add_div, hsq]
      linear_combination hC_sub
    calc P z * (L z ^ 2 + ∑ c ∈ A, -μ c / (z - c) ^ 2) * u z +
            2 * (P z * L z) * deriv u z + P z * deriv (deriv u) z +
          f z * (P z * L z * u z + P z * deriv u z) + g z * (P z * u z)
        = P z * (deriv (deriv u) z + (f z + 2 * L z) * deriv u z +
            (g z + (f z * L z + (L z ^ 2 + ∑ c ∈ A, -μ c / (z - c) ^ 2))) * u z) := by
          ring
      _ = P z * (deriv (deriv u) z + f' z * deriv u z + g' z * u z) := by
          rw [hf_split, hg_split]
  refine ⟨hw_diff, hCsum', hrel, ?_⟩
  constructor
  · intro hw z hz
    rcases hrel z hz with ⟨hPz, heq⟩
    rw [hw z hz] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hPz
  · intro hu' z hz
    rcases hrel z hz with ⟨_, heq⟩
    rw [heq, hu' z hz, mul_zero]

/-- **Normal form of a general second-order Fuchsian equation** (DLMF 31.14.1, 31.14.3–31.14.5).
On an open set `U` where `z - c ∈ slitPlane` for every `c ∈ A`, the gauge
`w(z) = (∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W(z)` removes the first-order term `f w'`, turning
`w'' + f w' + g w = 0` into `W'' = (∑ j ∈ A, (d j / (z - j)² + q̃ j / (z - j))) W` with
`d j = (A₁ j / 2) * (A₁ j / 2 - 1) - B₁ j`, `q̃ j = -C₁ j + (1 / 2) * ∑ k ∈ A.erase j,
(A₁ j * A₁ k) / (j - k)`, and `∑ j ∈ A, q̃ j = 0`. -/
theorem fuchsian_normal_form {A : Finset ℂ} (A₁ B₁ C₁ : ℂ → ℂ) (hCsum : ∑ c ∈ A, C₁ c = 0)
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
  have hgauge := fuchsian_mul_cpow_prod A₁ B₁ C₁ μ hCsum hUo hU hW
  rcases hgauge with ⟨hw_diff, hCsum', _, hiff⟩
  refine ⟨hw_diff, ?_, ?_⟩
  · have hq_neg : ∀ j ∈ A, qtilde j =
        -(C₁ j + ∑ k ∈ A.erase j, (A₁ j * μ k + μ j * A₁ k + 2 * μ j * μ k) / (j - k)) := by
      intro j _
      dsimp only [qtilde, μ]
      rw [Finset.mul_sum]
      have hs : ∑ k ∈ A.erase j, (1 / 2) * (A₁ j * A₁ k / (j - k)) =
          -∑ k ∈ A.erase j,
            (A₁ j * (-A₁ k / 2) + -A₁ j / 2 * A₁ k + 2 * (-A₁ j / 2) * (-A₁ k / 2)) / (j - k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]
      ring
    rw [Finset.sum_congr rfl hq_neg, Finset.sum_neg_distrib, hCsum', neg_zero]
  · rw [hiff]
    constructor <;> intro h z hz
    · have h0 := h z hz
      dsimp only at h0
      have hA0 : ∑ c ∈ A, (A₁ c + 2 * μ c) / (z - c) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by dsimp only [μ]; ring
      rw [hA0, zero_mul, add_zero] at h0
      have hgs : ∑ c ∈ A, ((B₁ c + A₁ c * μ c + μ c * (μ c - 1)) / (z - c) ^ 2 +
            (C₁ c + ∑ k ∈ A.erase c, (A₁ c * μ k + μ c * A₁ k + 2 * μ c * μ k) / (c - k)) /
              (z - c)) =
          -∑ j ∈ A, (d j / (z - j) ^ 2 + qtilde j / (z - j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [d, qtilde, μ]
        have hs : ∑ k ∈ A.erase j,
              (A₁ j * (-A₁ k / 2) + -A₁ j / 2 * A₁ k + 2 * (-A₁ j / 2) * (-A₁ k / 2)) /
                (j - k) =
            -(1 / 2 * ∑ k ∈ A.erase j, A₁ j * A₁ k / (j - k)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hs]
        ring
      rw [hgs] at h0
      linear_combination h0
    · have h0 := h z hz
      dsimp only
      have hA0 : ∑ c ∈ A, (A₁ c + 2 * μ c) / (z - c) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by dsimp only [μ]; ring
      have hgs : ∑ c ∈ A, ((B₁ c + A₁ c * μ c + μ c * (μ c - 1)) / (z - c) ^ 2 +
            (C₁ c + ∑ k ∈ A.erase c, (A₁ c * μ k + μ c * A₁ k + 2 * μ c * μ k) / (c - k)) /
              (z - c)) =
          -∑ j ∈ A, (d j / (z - j) ^ 2 + qtilde j / (z - j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [d, qtilde, μ]
        have hs : ∑ k ∈ A.erase j,
              (A₁ j * (-A₁ k / 2) + -A₁ j / 2 * A₁ k + 2 * (-A₁ j / 2) * (-A₁ k / 2)) /
                (j - k) =
            -(1 / 2 * ∑ k ∈ A.erase j, A₁ j * A₁ k / (j - k)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hs]
        ring
      rw [hA0, zero_mul, add_zero, hgs]
      linear_combination h0

/-! ## Möbius invariance of Fuchsian equations -/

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
        ∀ ζ ∈ U, deriv (deriv w) (T ζ) + f (T ζ) * deriv w (T ζ) + g (T ζ) * w (T ζ) = 0) := by
  intro D T v ftilde gtilde
  have hT_diff : DifferentiableOn ℂ T U := fun ζ hζ ↦
    (TauCeti.hasDerivAt_mul_add_div_mul_add (hm ζ hζ)).differentiableAt.differentiableWithinAt
  have hv_diff : DifferentiableOn ℂ v U := hw.comp hT_diff (Set.mapsTo_image T U)
  refine ⟨hv_diff, ?_⟩
  have hopen_im : IsOpen (T '' U) := by
    let Tinv : ℂ → ℂ := fun z ↦ (n * z - l) / (-m * z + k)
    have him : T '' U = {z : ℂ | -m * z + k ≠ 0} ∩ Tinv ⁻¹' U := by
      ext z
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        have hmζ := hm ζ hζ
        have hnz : -m * T ζ + k = D / (m * ζ + n) := by
          dsimp only [T, D]
          rw [eq_div_iff hmζ, add_mul, mul_div_assoc', div_mul_cancel₀ _ hmζ]
          ring
        have hinv : Tinv (T ζ) = ζ := by
          have hnum : n * T ζ - l = (D * ζ) / (m * ζ + n) := by
            dsimp only [T, D]
            rw [eq_div_iff hmζ, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hmζ]
            ring
          dsimp only [Tinv]
          rw [hnz, hnum, div_div_div_cancel_right₀ hmζ]
          exact mul_div_cancel_left₀ ζ hD
        refine ⟨?_, ?_⟩
        · rw [Set.mem_ofPred_eq, hnz]; exact div_ne_zero hD hmζ
        · rw [Set.mem_preimage, hinv]; exact hζ
      · rintro ⟨hz1, hz2⟩
        rw [Set.mem_ofPred_eq] at hz1
        rw [Set.mem_preimage] at hz2
        have hmz : m * Tinv z + n = D / (-m * z + k) := by
          dsimp only [Tinv, D]
          rw [eq_div_iff hz1, add_mul, mul_div_assoc', div_mul_cancel₀ _ hz1]
          ring
        have hnum : k * Tinv z + l = (D * z) / (-m * z + k) := by
          dsimp only [Tinv, D]
          rw [eq_div_iff hz1, add_mul, mul_div_assoc', div_mul_cancel₀ _ hz1]
          ring
        refine ⟨Tinv z, hz2, ?_⟩
        dsimp only [T]
        rw [hmz, hnum, div_div_div_cancel_right₀ hz1]
        exact mul_div_cancel_left₀ z hD
    rw [him]
    have hcont : ContinuousOn Tinv {z : ℂ | -m * z + k ≠ 0} :=
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).div
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        fun _ hz ↦ hz
    exact ContinuousOn.isOpen_inter_preimage hcont
      (isOpen_ne_fun ((continuous_const.mul continuous_id).add continuous_const) continuous_const)
      hUo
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
    have hw'_at : DifferentiableAt ℂ (deriv w) (T ζ) :=
      (hw.deriv hopen_im).differentiableAt (hopen_im.mem_nhds ⟨ζ, hζ, rfl⟩)
    have hT'_at : DifferentiableAt ℂ (deriv T) ζ :=
      (TauCeti.hasDerivAt_deriv_mul_add_div_mul_add hmζ).differentiableAt
    have h1'_at : DifferentiableAt ℂ (deriv fun _ : ℂ ↦ (1 : ℂ)) ζ := by
      have heq : (deriv fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [heq]
      exact differentiableAt_const 0
    have hcomp := TauCeti.hasDerivAt_deriv_mul_comp h1_ev hT_ev hw_ev h1'_at hT'_at hw'_at
    have hev_d := TauCeti.deriv_mul_comp_eventuallyEq h1_ev hT_ev hw_ev
    have hv_eq : v = fun x ↦ (1 : ℂ) * w (T x) := funext fun _ ↦ (one_mul _).symm
    rw [hv_eq, hev_d.eq_of_nhds, hcomp.deriv]
    simp only [deriv_const', zero_mul, zero_add, one_mul]
    rw [(TauCeti.hasDerivAt_mul_add_div_mul_add hmζ).deriv,
      (TauCeti.hasDerivAt_deriv_mul_add_div_mul_add hmζ).deriv]
    dsimp only [ftilde, gtilde, D, T]
    field_simp
    ring
  constructor
  · intro hv ζ hζ
    have hmζ := hm ζ hζ
    have hne : (D / (m * ζ + n) ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (div_ne_zero hD (pow_ne_zero 2 hmζ))
    have heq := hrel ζ hζ
    rw [hv ζ hζ] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hne
  · intro hw' ζ hζ
    rw [hrel ζ hζ, hw' ζ hζ, mul_zero]

/-- **Möbius invariance of second-order Fuchsian equations.** Pulling back partial-fraction
coefficients `(A₁, B₁, C₁)` with `∑ C₁ = 0` along `T ζ = (k ζ + l) / (m ζ + n)` (`D = k n - l m
≠ 0`) produces partial-fraction coefficients `(A₁', B₁', C₁')` on `A' = (S.image invT)` (plus
`-n/m` when `m ≠ 0`) with `∑ C₁' = 0`. Each mapped finite point preserves `A₁' (invT c) = A₁ c`
and `B₁' (invT c) = B₁ c` (identical indicial polynomial); at `-n/m` (image of `∞`),
`A₁' (-n/m) = 2 - ∑ A₁` and `B₁' (-n/m) = ∑ (B₁ + c C₁)`, both vanishing when `∞` is ordinary. -/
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
        (∑ c ∈ A, (B₁ c / (T ζ - c) ^ 2 + C₁ c / (T ζ - c))) * (D / (m * ζ + n) ^ 2) ^ 2 =
          ∑ c' ∈ A', (B₁' c' / (ζ - c') ^ 2 + C₁' c' / (ζ - c')) := by
  intro D T invT S Afin A' A₁' B₁' C₁'
  have hD' : D ≠ 0 := hD
  have hinv_T : ∀ c, k - m * c ≠ 0 → T (invT c) = c := by
    intro c hc
    have hmc : m * invT c + n = D / (k - m * c) := by
      dsimp only [invT, D]; rw [eq_div_iff hc, add_mul, mul_div_assoc', div_mul_cancel₀ _ hc]; ring
    have hnum : k * invT c + l = (D * c) / (k - m * c) := by
      dsimp only [invT, D]; rw [eq_div_iff hc, add_mul, mul_div_assoc', div_mul_cancel₀ _ hc]; ring
    dsimp only [T]
    rw [hmc, hnum, div_div_div_cancel_right₀ hc]
    exact mul_div_cancel_left₀ c hD
  have hmc_ne : ∀ c, k - m * c ≠ 0 → m * invT c + n ≠ 0 := by
    intro c hc
    have : m * invT c + n = D / (k - m * c) := by
      dsimp only [invT, D]; rw [eq_div_iff hc, add_mul, mul_div_assoc', div_mul_cancel₀ _ hc]; ring
    rw [this]
    exact div_ne_zero hD hc
  have hinv_inj : Set.InjOn invT S := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases Finset.mem_filter.mp hc₁ with ⟨_, h1⟩
    rcases Finset.mem_filter.mp hc₂ with ⟨_, h2⟩
    calc c₁ = T (invT c₁) := (hinv_T c₁ h1).symm
      _ = T (invT c₂) := by rw [heq]
      _ = c₂ := hinv_T c₂ h2
  have hm_n_notin : m ≠ 0 → -n / m ∉ Afin := by
    intro hm0 hmem
    rcases Finset.mem_image.mp hmem with ⟨c, hc, hce⟩
    rcases Finset.mem_filter.mp hc with ⟨_, hkm⟩
    have hne := hmc_ne c hkm
    rw [hce] at hne
    exact hne (by field_simp; ring)
  have hA1_coeff : ∀ c ∈ S, A₁' (invT c) = A₁ c := fun c hc ↦ by
    rcases Finset.mem_filter.mp hc with ⟨_, hkm⟩
    simp only [A₁', hmc_ne c hkm, ↓reduceIte, hinv_T c hkm]
  have hB1_coeff : ∀ c ∈ S, B₁' (invT c) = B₁ c := fun c hc ↦ by
    rcases Finset.mem_filter.mp hc with ⟨_, hkm⟩
    simp only [B₁', hmc_ne c hkm, ↓reduceIte, hinv_T c hkm]
  have hC1_coeff : ∀ c ∈ S,
      C₁' (invT c) = (-2 * m * (k - m * c) * B₁ c + (k - m * c) ^ 2 * C₁ c) / D := fun c hc ↦ by
    rcases Finset.mem_filter.mp hc with ⟨_, hkm⟩
    simp only [C₁', hmc_ne c hkm, ↓reduceIte, hinv_T c hkm]
  have hS_sum : ∀ F : ℂ → ℂ, (∀ c ∈ A, k - m * c = 0 → F c = 0) →
      ∑ c ∈ S, F c = ∑ c ∈ A, F c := by
    intro F hF0
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    by_cases hkm : k - m * c = 0
    · simp [hkm, (hF0 c hc hkm).symm]
    · simp [hkm]
  have hCsum_fin : ∑ c' ∈ Afin, C₁' c' =
      ∑ c ∈ A, (-2 * m * (k - m * c) * B₁ c + (k - m * c) ^ 2 * C₁ c) / D := by
    rw [Finset.sum_image hinv_inj]
    calc ∑ c ∈ S, C₁' (invT c)
        = ∑ c ∈ S, (-2 * m * (k - m * c) * B₁ c + (k - m * c) ^ 2 * C₁ c) / D :=
          Finset.sum_congr rfl hC1_coeff
      _ = ∑ c ∈ A, (-2 * m * (k - m * c) * B₁ c + (k - m * c) ^ 2 * C₁ c) / D := by
          refine hS_sum _ fun c _ hkm ↦ ?_
          rw [hkm]
          ring
  refine ⟨?_, fun c hc ↦ ⟨hA1_coeff c hc, hB1_coeff c hc⟩, ?_, ?_⟩
  · by_cases hm0 : m = 0
    · simp only [A', hm0, ↓reduceIte, hCsum_fin]
      simp only [mul_zero, zero_mul, sub_zero, zero_add]
      rw [← Finset.sum_div, ← Finset.mul_sum, hCsum, mul_zero, zero_div]
    · simp only [A', hm0, ↓reduceIte]
      rw [Finset.sum_insert (hm_n_notin hm0), hCsum_fin]
      have hm_eq : m * (-n / m) + n = 0 := by field_simp; ring
      have hC0 : C₁' (-n / m) =
          ∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D := by
        simp only [C₁', hm_eq, ↓reduceIte]
      rw [hC0, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun c _ ↦ by ring
  · intro hm0
    have hm_eq : m * (-n / m) + n = 0 := by field_simp; ring
    refine ⟨by simp only [A₁', hm_eq, ↓reduceIte], by simp only [B₁', hm_eq, ↓reduceIte], ?_⟩
    simp only [C₁', hm_eq, ↓reduceIte]
    have hsplit : ∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D =
        ((2 * k * m * ∑ c ∈ A, (B₁ c + c * C₁ c) -
          m ^ 2 * ∑ c ∈ A, (2 * c * B₁ c + c ^ 2 * C₁ c)) - k ^ 2 * ∑ c ∈ A, C₁ c) / D := by
      rw [← Finset.sum_div]
      congr 1
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsplit, hCsum, mul_zero, sub_zero]
  · intro ζ hζ
    have hmζ : m * ζ + n ≠ 0 := by
      by_cases hm0 : m = 0
      · simp only [hm0, zero_mul, zero_add]
        intro hn0
        apply hD
        simp [hm0, hn0]
      · intro hmn
        apply hζ
        simp only [A', hm0, ↓reduceIte]
        refine Finset.mem_insert.mpr (Or.inl ?_)
        field_simp [hm0]
        linear_combination hmn
    have hTζ : T ζ ∉ A := by
      intro hmem
      have hkm : k - m * T ζ ≠ 0 := by
        intro h0
        have heq : (k - m * T ζ) * (m * ζ + n) = D := by
          dsimp only [T, D]; rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hmζ]; ring
        rw [h0, zero_mul] at heq
        exact hD heq.symm
      have hSmem : T ζ ∈ S := Finset.mem_filter.mpr ⟨hmem, hkm⟩
      have hinvζ : invT (T ζ) = ζ := by
        have heq : k - m * T ζ = D / (m * ζ + n) := by
          dsimp only [T, D]; rw [eq_div_iff hmζ, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hmζ]
          ring
        have hnum : n * T ζ - l = (D * ζ) / (m * ζ + n) := by
          dsimp only [T, D]; rw [eq_div_iff hmζ, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hmζ]
          ring
        dsimp only [invT]
        rw [heq, hnum, div_div_div_cancel_right₀ hmζ]
        exact mul_div_cancel_left₀ ζ hD
      apply hζ
      have hAfin_mem : ζ ∈ Afin := Finset.mem_image.mpr ⟨T ζ, hSmem, hinvζ⟩
      by_cases hm0 : m = 0
      · simpa [A', hm0] using hAfin_mem
      · simp only [A', hm0, ↓reduceIte]
        exact Finset.mem_insert_of_mem hAfin_mem
    refine ⟨hmζ, hTζ, ?_, ?_⟩
    · have hTc_ne : ∀ c ∈ A, T ζ - c ≠ 0 := fun c hc ↦ sub_ne_zero.mpr fun h ↦ hTζ (h ▸ hc)
      have hterm : ∀ c ∈ A, A₁ c / (T ζ - c) * (D / (m * ζ + n) ^ 2) =
          (if k - m * c = 0 then 0 else A₁ c / (ζ - invT c)) - m * A₁ c / (m * ζ + n) := by
        intro c hc
        have hTc := hTc_ne c hc
        by_cases hkm : k - m * c = 0
        · simp only [hkm, ↓reduceIte, zero_sub]
          have hTc_eq : T ζ - c = -D / (m * (m * ζ + n)) := by
            have hm0 : m ≠ 0 := fun h0 ↦ by
              rw [h0, zero_mul, sub_zero] at hkm
              exact hD (by simp [h0, hkm])
            have hck : k = m * c := sub_eq_zero.mp hkm
            dsimp only [T, D]
            rw [hck]
            field_simp [hm0, hmζ]
            ring
          rw [hTc_eq]
          field_simp [hmζ, hD']
        · simp only [hkm, ↓reduceIte]
          have hTz_diff : T ζ - c = ((k - m * c) * ζ - (n * c - l)) / (m * ζ + n) := by
            dsimp only [T]; rw [eq_div_iff hmζ, sub_mul, div_mul_cancel₀ _ hmζ]; ring
          have hzc_diff : ζ - invT c = ((k - m * c) * ζ - (n * c - l)) / (k - m * c) := by
            dsimp only [invT]; rw [eq_div_iff hkm, sub_mul, div_mul_cancel₀ _ hkm]; ring
          have hnum : (k - m * c) * ζ - (n * c - l) ≠ 0 := fun h0 ↦
            hTc (by rw [hTz_diff, h0, zero_div])
          rw [hTz_diff, hzc_diff, div_div_eq_mul_div, div_div_eq_mul_div]
          let P := m * ζ + n
          let N := (k - m * c) * ζ - (n * c - l)
          have hP : P ≠ 0 := hmζ
          have hN : N ≠ 0 := hnum
          have hres :
              A₁ c * P / N * (D / P ^ 2) = A₁ c * (k - m * c) / N - m * A₁ c / P := by
            field_simp [hP, hN]
            dsimp only [P, N, D]
            ring
          exact hres
      have hLHS : (∑ c ∈ A, A₁ c / (T ζ - c)) * (D / (m * ζ + n) ^ 2) + 2 * m / (m * ζ + n) =
          2 * m / (m * ζ + n) - (∑ c ∈ A, m * A₁ c / (m * ζ + n)) +
            ∑ c ∈ S, A₁ c / (ζ - invT c) := by
        rw [Finset.sum_mul, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        have hS1 : (∑ c ∈ A, if k - m * c = 0 then (0 : ℂ) else A₁ c / (ζ - invT c)) =
            ∑ c ∈ S, A₁ c / (ζ - invT c) := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun c _ ↦ by
            by_cases hkm : k - m * c = 0 <;> simp [hkm]
        rw [hS1]
        ring
      rw [hLHS]
      by_cases hm0 : m = 0
      · simp only [A', hm0, ↓reduceIte, zero_mul, mul_zero, zero_div]
        rw [Finset.sum_eq_zero (fun _ _ ↦ rfl), sub_zero, zero_add, Finset.sum_image hinv_inj]
        exact Finset.sum_congr rfl fun c hc ↦ by rw [hA1_coeff c hc]
      · simp only [A', hm0, ↓reduceIte, Finset.sum_insert (hm_n_notin hm0)]
        have hm_eq : m * (-n / m) + n = 0 := by field_simp; ring
        have hA0 : A₁' (-n / m) / (ζ - -n / m) =
            2 * m / (m * ζ + n) - ∑ c ∈ A, m * A₁ c / (m * ζ + n) := by
          simp only [A₁', hm_eq, ↓reduceIte]
          rw [← Finset.sum_div, ← Finset.mul_sum]
          field_simp [hm0, hmζ]
          ring
        rw [hA0, Finset.sum_image hinv_inj]
        congr 1
        exact Finset.sum_congr rfl fun c hc ↦ by rw [hA1_coeff c hc]
    · have hTc_ne : ∀ c ∈ A, T ζ - c ≠ 0 := fun c hc ↦ sub_ne_zero.mpr fun h ↦ hTζ (h ▸ hc)
      have hζc_ne : ∀ c ∈ S, ζ - invT c ≠ 0 := fun c hc ↦ by
        intro h0
        rcases Finset.mem_filter.mp hc with ⟨hcA, hkm⟩
        have : T ζ = c := by rw [sub_eq_zero.mp h0, hinv_T c hkm]
        exact hTζ (this ▸ hcA)
      by_cases hm0 : m = 0
      · have hn0 : n ≠ 0 := fun h0 ↦ hD (by simp [hm0, h0])
        have hk0 : k ≠ 0 := fun h0 ↦ hD (by simp [h0, hm0])
        simp only [A', hm0, ↓reduceIte]
        rw [Finset.sum_image hinv_inj, Finset.sum_mul]
        have hS_eq : S = A := by
          ext c
          simp [S, hm0, hk0]
        rw [hS_eq]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hkm : k - m * c ≠ 0 := by simp [hm0, hk0]
        have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hc, hkm⟩
        rw [hB1_coeff c hcS, hC1_coeff c hcS]
        have hTc := hTc_ne c hc
        have hζc := hζc_ne c hcS
        dsimp only [T, invT, D] at hTc hζc ⊢
        simp only [hm0, zero_mul, zero_add, sub_zero, mul_zero] at hTc hζc ⊢
        field_simp [hn0, hk0, hTc, hζc]
        ring
      · have hm_eq : m * (-n / m) + n = 0 := by field_simp; ring
        simp only [A', hm0, ↓reduceIte, Finset.sum_insert (hm_n_notin hm0)]
        rw [Finset.sum_image hinv_inj]
        have hB0 : B₁' (-n / m) = ∑ c ∈ A, (B₁ c + c * C₁ c) := by
          simp only [B₁', hm_eq, ↓reduceIte]
        have hC0 : C₁' (-n / m) =
            ∑ c ∈ A, (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D := by
          simp only [C₁', hm_eq, ↓reduceIte]
        have h0_term : B₁' (-n / m) / (ζ - -n / m) ^ 2 + C₁' (-n / m) / (ζ - -n / m) =
            ∑ c ∈ A, (B₁ c * m ^ 2 / (m * ζ + n) ^ 2 -
              C₁ c * (k - m * c) * m / (m * ζ + n) ^ 2 +
              (2 * m ^ 2 * (k - m * c) * B₁ c - m * (k - m * c) ^ 2 * C₁ c) /
                (D * (m * ζ + n)) -
              C₁ c * D * m / (m * ζ + n) ^ 3) := by
          rw [hB0, hC0, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          have haddC : ∑ c ∈ A, C₁ c * k * m / (m * ζ + n) ^ 2 = 0 := by
            simp only [← Finset.sum_div, ← Finset.sum_mul, hCsum, zero_mul, zero_div]
          have haddC3 : ∑ c ∈ A, C₁ c * D * m / (m * ζ + n) ^ 3 = 0 := by
            simp only [← Finset.sum_div, ← Finset.sum_mul, hCsum, zero_mul, zero_div]
          have hzm : ζ - -n / m = (m * ζ + n) / m := by field_simp [hm0]; ring
          calc ∑ c ∈ A, ((B₁ c + c * C₁ c) / (ζ - -n / m) ^ 2 +
                (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D / (ζ - -n / m))
              = ∑ c ∈ A, ((B₁ c + c * C₁ c) / (ζ - -n / m) ^ 2 +
                  (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D / (ζ - -n / m)) -
                ∑ c ∈ A, C₁ c * k * m / (m * ζ + n) ^ 2 -
                ∑ c ∈ A, C₁ c * D * m / (m * ζ + n) ^ 3 := by
                rw [haddC, haddC3, sub_zero, sub_zero]
            _ = _ := by
                simp only [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [hzm, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
                let P := m * ζ + n
                have hP : P ≠ 0 := hmζ
                have hres : (B₁ c + c * C₁ c) * m ^ 2 / P ^ 2 +
                    (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / D * m / P -
                    C₁ c * k * m / P ^ 2 - C₁ c * D * m / P ^ 3 =
                  B₁ c * m ^ 2 / P ^ 2 - C₁ c * (k - m * c) * m / P ^ 2 +
                    (2 * m ^ 2 * (k - m * c) * B₁ c - m * (k - m * c) ^ 2 * C₁ c) / (D * P) -
                    C₁ c * D * m / P ^ 3 := by
                  field_simp [hP, hD']
                  dsimp only [P, D]
                  ring
                exact hres
        have hLHS : (∑ c ∈ A, (B₁ c / (T ζ - c) ^ 2 + C₁ c / (T ζ - c))) *
              (D / (m * ζ + n) ^ 2) ^ 2 =
            ∑ c ∈ A, ((if k - m * c = 0 then (0 : ℂ) else
                (B₁' (invT c) / (ζ - invT c) ^ 2 + C₁' (invT c) / (ζ - invT c))) +
              (B₁ c * m ^ 2 / (m * ζ + n) ^ 2 - C₁ c * (k - m * c) * m / (m * ζ + n) ^ 2 +
                (2 * m ^ 2 * (k - m * c) * B₁ c - m * (k - m * c) ^ 2 * C₁ c) /
                  (D * (m * ζ + n)) -
                C₁ c * D * m / (m * ζ + n) ^ 3)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hTc := hTc_ne c hc
          by_cases hkm : k - m * c = 0
          · simp only [hkm, ↓reduceIte, zero_add]
            have hTc_eq : T ζ - c = -D / (m * (m * ζ + n)) := by
              have hck : k = m * c := sub_eq_zero.mp hkm
              dsimp only [T, D]
              rw [hck]
              field_simp [hm0, hmζ]
              ring
            have hck : k = m * c := sub_eq_zero.mp hkm
            rw [hTc_eq]
            let P := m * ζ + n
            have hP : P ≠ 0 := hmζ
            have hres : (B₁ c / (-D / (m * P)) ^ 2 + C₁ c / (-D / (m * P))) * (D / P ^ 2) ^ 2 =
                B₁ c * m ^ 2 / P ^ 2 - C₁ c * 0 * m / P ^ 2 +
                  (2 * m ^ 2 * 0 * B₁ c - m * 0 ^ 2 * C₁ c) / (D * P) - C₁ c * D * m / P ^ 3 := by
              field_simp [hm0, hP, hD']
              dsimp only [P, D]
              rw [hck]
              ring
            exact hres
          · simp only [hkm, ↓reduceIte]
            have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hc, hkm⟩
            have hTz_diff : T ζ - c = ((k - m * c) * ζ - (n * c - l)) / (m * ζ + n) := by
              dsimp only [T]; rw [eq_div_iff hmζ, sub_mul, div_mul_cancel₀ _ hmζ]; ring
            have hzc_diff : ζ - invT c = ((k - m * c) * ζ - (n * c - l)) / (k - m * c) := by
              dsimp only [invT]; rw [eq_div_iff hkm, sub_mul, div_mul_cancel₀ _ hkm]; ring
            have hnum : (k - m * c) * ζ - (n * c - l) ≠ 0 := fun h0 ↦
              hTc (by rw [hTz_diff, h0, zero_div])
            rw [hB1_coeff c hcS, hC1_coeff c hcS, hTz_diff, hzc_diff]
            simp only [div_pow, div_div_eq_mul_div]
            let P := m * ζ + n
            let N := (k - m * c) * ζ - (n * c - l)
            have hP : P ≠ 0 := hmζ
            have hN : N ≠ 0 := hnum
            have hres : (B₁ c * P ^ 2 / N ^ 2 + C₁ c * P / N) * (D ^ 2 / (P ^ 2) ^ 2) =
                B₁ c * (k - m * c) ^ 2 / N ^ 2 +
                  (-2 * m * (k - m * c) * B₁ c + (k - m * c) ^ 2 * C₁ c) / D * (k - m * c) / N +
                  (B₁ c * m ^ 2 / P ^ 2 - C₁ c * (k - m * c) * m / P ^ 2 +
                    (2 * m ^ 2 * (k - m * c) * B₁ c - m * (k - m * c) ^ 2 * C₁ c) / (D * P) -
                    C₁ c * D * m / P ^ 3) := by
              field_simp [hP, hN, hD']
              dsimp only [P, N, D]
              ring
            exact hres
        rw [hLHS, Finset.sum_add_distrib, h0_term, add_comm]
        congr 1
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ by
          by_cases hkm : k - m * c = 0 <;> simp [hkm]

end TauCeti
