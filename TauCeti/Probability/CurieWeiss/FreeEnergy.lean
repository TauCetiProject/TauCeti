/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.InformationTheory.KullbackLeibler.Bernoulli

/-!
# The mean-field free energy of the Curie–Weiss model

The Curie–Weiss model is the Ising model on `N` spins `σᵢ = ±1` in which every pair of spins
interacts with the same strength: a configuration has probability proportional to
`exp (β M² / (2 N) + h M)`, where `M = ∑ᵢ σᵢ` and `M / N` is the magnetisation. In the limit
`N → ∞` the model is governed by functions of a single real variable `m ∈ [-1, 1]`, the
magnetisation density, and this file defines them and develops their basic theory.

* `TauCeti.CurieWeiss.freeEnergy β m` is the mean-field free energy
  `f_β(m) = -β m² / 2 - s(m)`, where `s(m) = binEntropy ((1 + m) / 2)` is the entropy of a single
  spin of mean `m`. It is even, continuous, and differentiable on `(-1, 1)` with derivative
  `artanh m - β m` (`TauCeti.CurieWeiss.hasDerivAt_freeEnergy`), so that its critical points
  there are exactly the solutions of the mean-field equation `tanh (β m) = m`
  (`TauCeti.CurieWeiss.deriv_freeEnergy_eq_zero_iff`).
* `TauCeti.CurieWeiss.pressure β h` is the variational pressure
  `ψ(β, h) = max_{m ∈ [-1, 1]} (h m - f_β(m))`. The maximum is attained
  (`TauCeti.CurieWeiss.isGreatest_pressure`), the pressure is convex in the field
  (`TauCeti.CurieWeiss.convexOn_pressure`), at zero field it is minus the minimum of the free
  energy (`TauCeti.CurieWeiss.pressure_zero_right`), and at `β = 0` it is the pressure
  `log (2 cosh h)` of independent spins (`TauCeti.CurieWeiss.pressure_zero_left`).
* `TauCeti.CurieWeiss.rateFunction β h m = f_β(m) - h m + ψ(β, h)` is the rate function of the
  magnetisation. It is nonnegative on `[-1, 1]` and vanishes exactly at the maximisers of
  `h m - f_β(m)`.
* `TauCeti.CurieWeiss.spontaneousMagnetization β`, written `m*(β)`, is the largest solution in
  `[0, 1]` of the mean-field equation (`TauCeti.CurieWeiss.isGreatest_spontaneousMagnetization`).

The coupling is normalised so that the phase transition happens at `β = 1`. The external field
`h` is not multiplied by `β`.

Outside `[-1, 1]` Mathlib's `Real.binEntropy` takes junk values (`Real.log` is `log |x|` on
negative numbers), so the statements about the free energy as a function on the magnetisations
restrict `m` to `[-1, 1]`.

## References

* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Chapter 2: Definition 2.4 and (2.5) for the
  free energy, (2.8), (2.12), (2.14) and (2.19) for the rate function, the mean-field equation and
  the pressure, Theorem 2.8 for the pressure in a field and its value at zero field. Their
  Hamiltonian is ours with the dimension parameter `d = 1 / 2`.
-/

noncomputable section

public section

open Real Set

namespace TauCeti.CurieWeiss

/-! ### The free energy -/

/-- The mean-field free energy `f_β(m) = -β m² / 2 - s(m)` of the Curie–Weiss model at inverse
temperature `β`, where `s(m) = binEntropy ((1 + m) / 2)` is the entropy of a spin `±1` of mean `m`.
It is meaningful for `m ∈ [-1, 1]`; elsewhere `Real.binEntropy` takes junk values. -/
def freeEnergy (β m : ℝ) : ℝ :=
  -(β * m ^ 2 / 2) - binEntropy ((1 + m) / 2)

theorem freeEnergy_def (β m : ℝ) :
    freeEnergy β m = -(β * m ^ 2 / 2) - binEntropy ((1 + m) / 2) :=
  (rfl)

/-- The free energy is even in the magnetisation, for every real `m`: flipping every spin
exchanges `(1 + m) / 2` and `(1 - m) / 2`, and the binary entropy is symmetric. -/
@[simp]
theorem freeEnergy_neg (β m : ℝ) : freeEnergy β (-m) = freeEnergy β m := by
  have h : (1 + -m) / 2 = 1 - (1 + m) / 2 := by ring
  rw [freeEnergy_def, freeEnergy_def, h, binEntropy_one_sub, neg_sq]

/-- The free energy only depends on `|m|`. -/
theorem freeEnergy_abs (β m : ℝ) : freeEnergy β |m| = freeEnergy β m := by
  rcases abs_choice m with h | h <;> simp [h]

/-- At zero magnetisation the entropy is maximal, `s(0) = log 2`. -/
@[simp]
theorem freeEnergy_zero_right (β : ℝ) : freeEnergy β 0 = -log 2 := by
  simp [freeEnergy_def]

/-- At full magnetisation the entropy vanishes, `s(1) = 0`. -/
@[simp]
theorem freeEnergy_one_right (β : ℝ) : freeEnergy β 1 = -(β / 2) := by
  norm_num [freeEnergy_def]

@[fun_prop]
theorem continuous_freeEnergy (β : ℝ) : Continuous (freeEnergy β) := by
  rw [funext (freeEnergy_def β)]
  fun_prop

/-- **The derivative of the free energy.** On `(-1, 1)` the free energy has derivative
`artanh m - β m`: the entropy `s(m)` has derivative `-artanh m`. -/
theorem hasDerivAt_freeEnergy (β : ℝ) {m : ℝ} (hm : m ∈ Ioo (-1) 1) :
    HasDerivAt (freeEnergy β) (artanh m - β * m) m := by
  obtain ⟨hm₁, hm₂⟩ := hm
  have hp₀ : (1 + m) / 2 ≠ 0 := by linarith
  have hp₁ : (1 + m) / 2 ≠ 1 := by linarith
  have hs : HasDerivAt (fun m : ℝ ↦ binEntropy ((1 + m) / 2))
      ((log (1 - (1 + m) / 2) - log ((1 + m) / 2)) * (1 / 2)) m :=
    (hasDerivAt_binEntropy hp₀ hp₁).comp m (((hasDerivAt_id' m).const_add 1).div_const 2)
  have hq : HasDerivAt (fun m : ℝ ↦ -(β * m ^ 2 / 2)) (-(β * m)) m := by
    convert (((hasDerivAt_pow 2 m).const_mul β).div_const 2).neg using 1
    push_cast
    ring
  rw [funext (freeEnergy_def β)]
  convert hq.sub hs using 1
  have h₁ : 1 - (1 + m) / 2 = (1 - m) / 2 := by ring
  rw [artanh_eq_half_log ⟨hm₁.le, hm₂.le⟩, h₁, log_div (by linarith) (by linarith),
    log_div (by linarith) two_ne_zero, log_div (by linarith) two_ne_zero]
  ring

theorem differentiableOn_freeEnergy (β : ℝ) :
    DifferentiableOn ℝ (freeEnergy β) (Ioo (-1) 1) := fun _ hm ↦
  (hasDerivAt_freeEnergy β hm).differentiableAt.differentiableWithinAt

theorem deriv_freeEnergy (β : ℝ) {m : ℝ} (hm : m ∈ Ioo (-1) 1) :
    deriv (freeEnergy β) m = artanh m - β * m :=
  (hasDerivAt_freeEnergy β hm).deriv

/-- **The critical points of the free energy solve the mean-field equation.** For `m ∈ (-1, 1)`,
the derivative of the free energy vanishes at `m` exactly when `tanh (β m) = m`. -/
theorem deriv_freeEnergy_eq_zero_iff (β : ℝ) {m : ℝ} (hm : m ∈ Ioo (-1) 1) :
    deriv (freeEnergy β) m = 0 ↔ tanh (β * m) = m := by
  rw [deriv_freeEnergy β hm, sub_eq_zero, tanh_eq_iff_eq_artanh hm, eq_comm]

/-! ### The pressure -/

/-- The variational pressure `ψ(β, h) = max_{m ∈ [-1, 1]} (h m - f_β(m))` of the Curie–Weiss model
at inverse temperature `β` and external field `h`. The maximum is attained
(`TauCeti.CurieWeiss.isGreatest_pressure`). -/
def pressure (β h : ℝ) : ℝ :=
  sSup ((fun m ↦ h * m - freeEnergy β m) '' Icc (-1) 1)

theorem pressure_def (β h : ℝ) :
    pressure β h = sSup ((fun m ↦ h * m - freeEnergy β m) '' Icc (-1) 1) :=
  (rfl)

/-- The pressure is the greatest value of `h m - f_β(m)` on `[-1, 1]`: the supremum of a
continuous function on a compact interval is attained. -/
theorem isGreatest_pressure (β h : ℝ) :
    IsGreatest ((fun m ↦ h * m - freeEnergy β m) '' Icc (-1) 1) (pressure β h) :=
  (isCompact_Icc.image (by fun_prop)).isGreatest_sSup ((nonempty_Icc.2 (by norm_num)).image _)

theorem le_pressure (β h : ℝ) {m : ℝ} (hm : m ∈ Icc (-1) 1) :
    h * m - freeEnergy β m ≤ pressure β h :=
  (isGreatest_pressure β h).2 ⟨m, hm, rfl⟩

theorem exists_eq_pressure (β h : ℝ) :
    ∃ m ∈ Icc (-1) 1, h * m - freeEnergy β m = pressure β h :=
  (isGreatest_pressure β h).1

theorem pressure_le_iff {β h c : ℝ} :
    pressure β h ≤ c ↔ ∀ m ∈ Icc (-1) 1, h * m - freeEnergy β m ≤ c := by
  refine ⟨fun hc m hm ↦ (le_pressure β h hm).trans hc, fun hc ↦ ?_⟩
  obtain ⟨m, hm, hmeq⟩ := exists_eq_pressure β h
  exact hmeq ▸ hc m hm

/-- **The pressure is convex in the field**, as a maximum of functions affine in `h`. -/
theorem convexOn_pressure (β : ℝ) : ConvexOn ℝ univ (pressure β) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨m, hm, hmeq⟩ := exists_eq_pressure β (a • h₁ + b • h₂)
  rw [← hmeq, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc (a * h₁ + b * h₂) * m - freeEnergy β m
      = a * (h₁ * m - freeEnergy β m) + b * (h₂ * m - freeEnergy β m) := by
        linear_combination freeEnergy β m * hab
    _ ≤ a * pressure β h₁ + b * pressure β h₂ := by
        gcongr
        exacts [le_pressure β h₁ hm, le_pressure β h₂ hm]

/-- **The pressure at zero field** is minus the minimum of the free energy on `[-1, 1]`. -/
theorem pressure_zero_right (β : ℝ) : pressure β 0 = -sInf (freeEnergy β '' Icc (-1) 1) := by
  rw [pressure_def, ← Real.sSup_neg]
  congr 1
  ext x
  simp [neg_eq_iff_eq_neg]

/-- The function maximised by the pressure at `β = 0` is `log (2 cosh h)` minus a binary
Kullback–Leibler divergence, from the law of a spin of mean `m` to that of a spin of mean
`tanh h`. -/
private theorem mul_sub_freeEnergy_zero_left (h m : ℝ) :
    h * m - freeEnergy 0 m =
      log (2 * cosh h) - klBin ((1 + m) / 2) ((1 + tanh h) / 2) := by
  have hb : (1 + tanh h) / 2 = exp h / (2 * cosh h) := by
    rw [one_add_tanh, div_div, mul_comm]
  have hb' : 1 - (1 + tanh h) / 2 = exp (-h) / (2 * cosh h) := by
    rw [show 1 - (1 + tanh h) / 2 = (1 - tanh h) / 2 by ring, one_sub_tanh, div_div, mul_comm]
  have h₀ : (1 + tanh h) / 2 ≠ 0 := by
    rw [hb]
    positivity
  have h₁ : (1 + tanh h) / 2 ≠ 1 := by
    intro h₁
    rw [h₁, sub_self, eq_comm] at hb'
    exact (div_pos (exp_pos _) (by positivity)).ne' hb'
  rw [klBin_eq_neg_binEntropy_sub h₀ h₁, hb', hb, log_div (exp_pos _).ne' (by positivity),
    log_div (exp_pos _).ne' (by positivity), log_exp, log_exp, freeEnergy_def]
  ring

/-- **The pressure at infinite temperature.** At `β = 0` the spins are independent, and the
pressure is `log (2 cosh h)`, attained at the magnetisation `m = tanh h`. -/
@[simp]
theorem pressure_zero_left (h : ℝ) : pressure 0 h = log (2 * cosh h) := by
  refine (isGreatest_pressure 0 h).unique ⟨⟨tanh h, ?_, ?_⟩, ?_⟩
  · exact ⟨(neg_one_lt_tanh h).le, (tanh_lt_one h).le⟩
  · simp only [mul_sub_freeEnergy_zero_left, klBin_self, sub_zero]
  · rintro _ ⟨m, hm, rfl⟩
    simp only [mul_sub_freeEnergy_zero_left, sub_le_self_iff]
    exact klBin_nonneg ⟨by linarith [hm.1], by linarith [hm.2]⟩
      ⟨by linarith [neg_one_lt_tanh h], by linarith [tanh_lt_one h]⟩

/-! ### The rate function -/

/-- The rate function `I_{β,h}(m) = f_β(m) - h m + ψ(β, h)` of the magnetisation of the
Curie–Weiss model. It is nonnegative on `[-1, 1]` (`TauCeti.CurieWeiss.rateFunction_nonneg`) and
vanishes exactly at the maximisers of `h m - f_β(m)`
(`TauCeti.CurieWeiss.rateFunction_eq_zero_iff`). -/
def rateFunction (β h m : ℝ) : ℝ :=
  freeEnergy β m - h * m + pressure β h

theorem rateFunction_def (β h m : ℝ) :
    rateFunction β h m = freeEnergy β m - h * m + pressure β h :=
  (rfl)

theorem rateFunction_nonneg (β h : ℝ) {m : ℝ} (hm : m ∈ Icc (-1) 1) :
    0 ≤ rateFunction β h m := by
  rw [rateFunction_def]
  linarith [le_pressure β h hm]

/-- The rate function is continuous in the magnetisation. -/
@[fun_prop]
theorem continuous_rateFunction (β h : ℝ) : Continuous (rateFunction β h) := by
  rw [funext (rateFunction_def β h)]
  fun_prop

/-- The rate function vanishes at `m ∈ [-1, 1]` exactly when `m` maximises `h m - f_β(m)` on
`[-1, 1]`. -/
theorem rateFunction_eq_zero_iff (β h : ℝ) {m : ℝ} (hm : m ∈ Icc (-1) 1) :
    rateFunction β h m = 0 ↔ IsMaxOn (fun m ↦ h * m - freeEnergy β m) (Icc (-1) 1) m := by
  rw [rateFunction_def, isMaxOn_iff]
  constructor
  · intro h₀ x hx
    linarith [le_pressure β h hx]
  · intro hmax
    linarith [le_pressure β h hm, pressure_le_iff.2 hmax]

/-- The infimum of the rate function over a nonempty set `J ⊆ [-1, 1]` is the pressure minus the
supremum of `h m - f_β(m)` over `J`. -/
theorem sInf_rateFunction_image (β h : ℝ) {J : Set ℝ} (hJ : J ⊆ Icc (-1) 1) (hne : J.Nonempty) :
    sInf (rateFunction β h '' J) =
      pressure β h - sSup ((fun m ↦ h * m - freeEnergy β m) '' J) := by
  have hbdd : BddAbove ((fun m ↦ h * m - freeEnergy β m) '' J) :=
    (isCompact_Icc.bddAbove_image (by fun_prop)).mono (image_mono hJ)
  have hanti : Antitone fun t : ℝ ↦ pressure β h - t := fun _ _ hst ↦ sub_le_sub_left hst _
  rw [hanti.map_csSup_of_continuousAt (by fun_prop) (hne.image _) hbdd, image_image]
  congr 2 with m
  rw [rateFunction_def]
  ring

/-! ### The spontaneous magnetisation -/

/-- The spontaneous magnetisation `m*(β)`, the largest solution in `[0, 1]` of the mean-field
equation `tanh (β m) = m` (`TauCeti.CurieWeiss.isGreatest_spontaneousMagnetization`). Since `0` is
always a solution, `m*(β) ∈ [0, 1]`. -/
def spontaneousMagnetization (β : ℝ) : ℝ :=
  sSup {m ∈ Icc (0 : ℝ) 1 | tanh (β * m) = m}

theorem spontaneousMagnetization_def (β : ℝ) :
    spontaneousMagnetization β = sSup {m ∈ Icc (0 : ℝ) 1 | tanh (β * m) = m} :=
  (rfl)

/-- The spontaneous magnetisation is the greatest solution in `[0, 1]` of the mean-field
equation: the solution set is closed and bounded and contains `0`. -/
theorem isGreatest_spontaneousMagnetization (β : ℝ) :
    IsGreatest {m ∈ Icc (0 : ℝ) 1 | tanh (β * m) = m} (spontaneousMagnetization β) :=
  (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_id)).isGreatest_sSup
    ⟨0, by simp⟩

theorem spontaneousMagnetization_mem_Icc (β : ℝ) : spontaneousMagnetization β ∈ Icc 0 1 :=
  (isGreatest_spontaneousMagnetization β).1.1

theorem spontaneousMagnetization_nonneg (β : ℝ) : 0 ≤ spontaneousMagnetization β :=
  (spontaneousMagnetization_mem_Icc β).1

theorem tanh_mul_spontaneousMagnetization (β : ℝ) :
    tanh (β * spontaneousMagnetization β) = spontaneousMagnetization β :=
  (isGreatest_spontaneousMagnetization β).1.2

/-- The spontaneous magnetisation is less than `1`, since `|tanh| < 1`. -/
theorem spontaneousMagnetization_lt_one (β : ℝ) : spontaneousMagnetization β < 1 :=
  tanh_mul_spontaneousMagnetization β ▸ tanh_lt_one _

/-- Every real solution of the mean-field equation is at most `m*(β)`. -/
theorem le_spontaneousMagnetization {β m : ℝ} (hm : tanh (β * m) = m) :
    m ≤ spontaneousMagnetization β := by
  rcases le_total 0 m with hm₀ | hm₀
  · exact (isGreatest_spontaneousMagnetization β).2 ⟨⟨hm₀, hm ▸ (tanh_lt_one _).le⟩, hm⟩
  · exact hm₀.trans (spontaneousMagnetization_nonneg β)

end TauCeti.CurieWeiss
