/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.CompactSupport
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.FormalComposition
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Pseudodifferential.Composition.Continuity
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# The composition of weakly parameter-dependent symbols

Let `b(x, ξ, r)` and `a(x, ξ, r)` be weakly parameter-dependent symbols
(`TauCeti.WeakParameterSymbol`) of frequency orders `m'` and `m` and of the same anisotropy `d`, on
an open set `R` of reciprocal spectral parameters `r = 1 / λ`, and let `a` vanish at the positions
outside a compact set (`TauCeti.WeakParameterSymbol.HasCompactSpatialSupport`). At each parameter
the operator `Op(b(r)) ∘ Op(a(r))` has the symbol

`(b # a)(x, ξ, r) = ∫ exp(2πi ⟪η, x⟫) b(x, ξ + 2πη, r) ∘ â(η, ξ, r) dη`,

where `â` is the Fourier transform of `a` in the position. This file shows that `b # a` is again
weakly parameter-dependent, of frequency order `m' + m` and anisotropy `d`, and that the remainder
`b # a - ∑_{k < N} sharpTerm b a k` of its asymptotic expansion is weakly parameter-dependent of
frequency order `m' + m - N`. So the weakly parametric calculus is closed under composition, with
an asymptotic expansion within the calculus.

## Main definitions and results

* `TauCeti.WeakParameterSymbol.sharp`: the composition symbol `b # a`. Its value at a parameter is
  the composition `TauCeti.Symbol.sharp` of the values
  (`TauCeti.WeakParameterSymbol.toSymbol_sharp`), and its parameter derivatives are given by
  Leibniz's rule `∂_r^j (b # a) = ∑ᵢ (j choose i) ∂_r^i b # ∂_r^(j - i) a`
  (`TauCeti.WeakParameterSymbol.iteratedDerivSymbol_sharp`).
* `TauCeti.WeakParameterSymbol.quantizeSchwartzValue_eval_sharp`: `Op((b # a)(r))` is the
  composition `Op(b(r)) ∘ Op(a(r))` on Schwartz functions.
* `TauCeti.WeakParameterSymbol.sharp_assoc`: composition is associative.
* `TauCeti.WeakParameterSymbol.sharpRemainder`: the remainder of the expansion after `N` terms, of
  frequency order `m' + m - N`. Its value at a parameter is the remainder of the composition of the
  values (`TauCeti.WeakParameterSymbol.eval_sharpRemainder`,
  `TauCeti.WeakParameterSymbol.toSymbol_sharpRemainder`).
* `TauCeti.WeakParameterSymbol.isAsymptoticSum_sharp`: `b # a ∼ ∑ₖ sharpTerm b a k` in the weakly
  parametric calculus.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.sharp`: if `b ∼ ∑ᵢ sᵢ` and `a ∼ ∑ⱼ tⱼ`, then `b # a`
  is an asymptotic sum of the terms `∑_{i + j + l = k} sharpTerm sᵢ tⱼ l` of the formal composition
  (`TauCeti.WeakParameterSymbol.sharpTerms`).
* `TauCeti.WeakParameterSymbol.HasParameterDecay.sharp_left`,
  `TauCeti.WeakParameterSymbol.HasParameterDecay.sharp_right`: if one factor decays in the
  parameter, so does the composition.
* `TauCeti.WeakParameterSymbol.HasParameterDecay.sharpRemainder_left`,
  `TauCeti.WeakParameterSymbol.HasParameterDecay.sharpRemainder_right`: the same for the remainders
  of the composition expansion.

## The holomorphic dependence on the parameter

For each `(x, ξ)` the integrand of `b # a` is holomorphic in `r ∈ R` and bounded, uniformly in
`r`, by a multiple of `⟨η⟩ ^ (-(n + 1))`, because the symbol estimates of `a` and `b` are uniform in
`r`. The same holds for the integral defining `â(η, ξ, r)`. Hence both integrals are holomorphic and
may be differentiated under the integral sign any number of times
(`TauCeti.iteratedDeriv_integral_of_dominated`), which gives Leibniz's rule in `r`. The term
`∂_r^i b # ∂_r^(j - i) a` has order `m' + d i + m + d (j - i) = m' + m + d j`, and its seminorms are
bounded by finitely many seminorms of the two factors
(`TauCeti.Symbol.exists_seminorm_sharp_le`), hence uniformly in `r`. The same argument applies to
the remainders, by `TauCeti.Symbol.exists_seminorm_sharpRemainder_le`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §2.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open TopologicalSpace (Compacts)
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {d m m' : ℝ}

/-! ### The Fourier transform of the position slices -/

section Fourier

variable {a : WeakParameterSymbol n R V W d m}

/-- The integrand of the Fourier transform of the position slices of a symbol with compact spatial
support is dominated, uniformly in the parameter. -/
private theorem exists_integrable_norm_fourierChar_smul_le (ha : a.HasCompactSpatialSupport)
    (ξ η : CoordinateSpace n) : ∃ bound : CoordinateSpace n → ℝ, Integrable bound ∧
      ∀ y r, ‖(𝐞 (-⟪y, η⟫) : ℂ) • a.coefficient (y, ξ) r‖ ≤ bound y := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  obtain ⟨C, -, hC⟩ := a.exists_bound_eval hK [] []
  refine ⟨K.indicator fun _ ↦ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2),
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet, fun y r ↦ ?_⟩
  rw [norm_smul, Circle.norm_coe, one_mul]
  by_cases hy : y ∈ K
  · simpa [hy] using hC r y hy ξ
  · simp [hy, hKa y hy ξ r]

private theorem aestronglyMeasurable_fourierChar_smul (a : WeakParameterSymbol n R V W d m)
    (ξ η : CoordinateSpace n) (r : ℂ) :
    AEStronglyMeasurable (fun y ↦ (𝐞 (-⟪y, η⟫) : ℂ) • a.coefficient (y, ξ) r) := by
  have h : Continuous fun y ↦ (a.eval r).coefficient (y, ξ) :=
    (a.eval r).contDiff_coefficient.continuous.comp (by fun_prop)
  simp only [coefficient_eval] at h
  have he : Continuous fun y : CoordinateSpace n ↦ (𝐞 (-⟪y, η⟫) : ℂ) := by fun_prop
  exact (he.smul h).aestronglyMeasurable

/-- The Fourier transform in the position of a weakly parameter-dependent symbol with compact
spatial support is analytic in the parameter. -/
theorem HasCompactSpatialSupport.analyticOnNhd_fourier_slice (ha : a.HasCompactSpatialSupport)
    (ξ η : CoordinateSpace n) :
    AnalyticOnNhd ℂ (fun r ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ) r) η) R := by
  obtain ⟨bound, hbound, hle⟩ := exists_integrable_norm_fourierChar_smul_le ha ξ η
  simp only [Real.fourier_eq, Circle.smul_def]
  exact analyticOnNhd_integral_of_dominated R.isOpen
    (fun r _ ↦ aestronglyMeasurable_fourierChar_smul a ξ η r)
    (fun r _ ↦ ⟨_, Filter.univ_mem, bound, hbound, .of_forall fun y r _ ↦ hle y r⟩)
    (.of_forall fun y ↦ (a.differentiableOn_coefficient (y, ξ)).fun_const_smul _)

/-- The parameter derivatives of the Fourier transform in the position of a weakly
parameter-dependent symbol with compact spatial support are the Fourier transforms of its parameter
derivatives. -/
theorem HasCompactSpatialSupport.iteratedDeriv_fourier_slice (ha : a.HasCompactSpatialSupport)
    (ξ η : CoordinateSpace n) (j : ℕ) {r : ℂ} (hr : r ∈ R) :
    iteratedDeriv j (fun r ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ) r) η) r =
      𝓕 (fun y ↦ (a.iteratedDerivSymbol j hr).coefficient (y, ξ)) η := by
  obtain ⟨bound, hbound, hle⟩ := exists_integrable_norm_fourierChar_smul_le ha ξ η
  simp only [Real.fourier_eq, Circle.smul_def]
  rw [iteratedDeriv_integral_of_dominated R.isOpen
    (fun r _ ↦ aestronglyMeasurable_fourierChar_smul a ξ η r)
    (fun r _ ↦ ⟨_, Filter.univ_mem, bound, hbound, .of_forall fun y r _ ↦ hle y r⟩)
    (.of_forall fun y ↦ (a.differentiableOn_coefficient (y, ξ)).fun_const_smul _) j hr]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [coefficient_iteratedDerivSymbol]
  exact iteratedDeriv_fun_const_smul (a.contDiffAt_coefficient _ hr) _

end Fourier

/-! ### The integrand of the composition symbol -/

section Integrand

variable {b : WeakParameterSymbol n R W U d m'} {a : WeakParameterSymbol n R V W d m}

/-- The integrand of the composition symbol of the values `b(r)` and `a(r)` is dominated, uniformly
in the parameter. -/
private theorem exists_integrable_norm_sharpIntegrand_eval_le (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (p : CoordinateSpace n × CoordinateSpace n) :
    ∃ bound : CoordinateSpace n → ℝ, Integrable bound ∧
      ∀ η r, ‖Symbol.sharpIntegrand (b.eval r) (a.eval r) (2 * π) p η‖ ≤ bound η := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  obtain ⟨t, C, hC0, hC⟩ := Symbol.exists_norm_fourier_slice_le_sum_seminorm (V := V) (W := W)
    (m := m) ⟨K, hK⟩ ((n : ℝ) + 1 + |m'|)
  obtain ⟨B, -, hB⟩ := b.exists_bound_eval (isCompact_singleton (x := p.1)) [] []
  choose A hA0 hA using fun γ : List (Fin n) ↦ a.exists_bound_eval hK γ []
  refine ⟨fun η ↦ B * 2 ^ (|m'| / 2) * (1 + (2 * π) ^ 2) ^ (|m'| / 2) * (C * ∑ γ ∈ t, A γ) *
      (1 + ‖p.2‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2),
    integrable_one_add_norm_sq_rpow_neg_succ_div_two.const_mul _, fun η r ↦ ?_⟩
  rw [Symbol.sharpIntegrand_apply, norm_smul, Circle.norm_coe, one_mul]
  refine Symbol.norm_comp_fourier_slice_le
    (by rw [norm_smul, Real.norm_of_nonneg two_pi_pos.le]) ?_ ?_
  · simpa using hB r p.1 rfl (p.2 + (2 * π) • η)
  · refine (hC (a.eval r) (fun x hx ξ ↦ by rw [coefficient_eval, hKa x hx ξ r]) η p.2).trans ?_
    gcongr with γ
    exact Symbol.seminorm_le_bound ⟨K, hK⟩ γ [] _ (hA0 γ) (hA γ r)

private theorem differentiableOn_sharpIntegrand_eval (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (p : CoordinateSpace n × CoordinateSpace n)
    (η : CoordinateSpace n) : DifferentiableOn ℂ
      (fun r ↦ Symbol.sharpIntegrand (b.eval r) (a.eval r) (2 * π) p η) R := by
  simp only [Symbol.sharpIntegrand_apply, coefficient_eval]
  exact ((b.differentiableOn_coefficient _).clm_comp
    (ha.analyticOnNhd_fourier_slice p.2 η).differentiableOn).fun_const_smul (𝐞 ⟪η, p.1⟫ : ℂ)

/-- Leibniz's rule in the parameter for the integrand of the composition symbol. -/
private theorem iteratedDeriv_sharpIntegrand_eval (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (p : CoordinateSpace n × CoordinateSpace n)
    (η : CoordinateSpace n) (j : ℕ) {r : ℂ} (hr : r ∈ R) :
    iteratedDeriv j (fun r ↦ Symbol.sharpIntegrand (b.eval r) (a.eval r) (2 * π) p η) r =
      ∑ i : Fin (j + 1), (j.choose i : ℂ) • Symbol.sharpIntegrand (b.iteratedDerivSymbol i hr)
        (a.iteratedDerivSymbol (j - i) hr) (2 * π) p η := by
  have hF : ContDiffAt ℂ j (fun r ↦ 𝓕 (fun y ↦ a.coefficient (y, p.2) r) η) r :=
    ((ha.analyticOnNhd_fourier_slice p.2 η).contDiffOn R.isOpen.uniqueDiffOn).contDiffAt
      (R.isOpen.mem_nhds hr)
  have hB := b.contDiffAt_coefficient (p.1, p.2 + (2 * π) • η) hr (N := j)
  have hL := (ContinuousLinearMap.compL ℂ V W U).iteratedDeriv_of_bilinear hB hF
  simp only [ContinuousLinearMap.compL_apply] at hL
  simp only [Symbol.sharpIntegrand_apply, coefficient_eval]
  rw [iteratedDeriv_fun_const_smul (hB.clm_comp hF), hL, Finset.smul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ha.iteratedDeriv_fourier_slice p.2 η _ hr, coefficient_iteratedDerivSymbol,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_comm]

end Integrand

/-! ### The composition symbol -/

section Sharp

variable {b : WeakParameterSymbol n R W U d m'} {a : WeakParameterSymbol n R V W d m}

private theorem coefficient_sharp_eval (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    ((b.eval r).sharp (a.eval r) (ha.eval r)).coefficient p =
      ∫ η, Symbol.sharpIntegrand (b.eval r) (a.eval r) (2 * π) p η := by
  simp only [Symbol.sharpIntegrand_apply]
  exact Symbol.coefficient_sharp _ p.1 p.2

private theorem contDiffOn_coefficient_sharp_eval (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (p : CoordinateSpace n × CoordinateSpace n) :
    ContDiffOn ℂ ∞ (fun r ↦ ((b.eval r).sharp (a.eval r) (ha.eval r)).coefficient p) R := by
  obtain ⟨bound, hbound, hle⟩ := exists_integrable_norm_sharpIntegrand_eval_le b ha p
  simp only [coefficient_sharp_eval b ha]
  refine (analyticOnNhd_integral_of_dominated R.isOpen (fun r _ ↦
      ((ha.eval r).integrable_sharpIntegrand (2 * π) p).aestronglyMeasurable)
    (fun r _ ↦ ⟨_, Filter.univ_mem, bound, hbound, .of_forall fun η r _ ↦ hle η r⟩)
    (.of_forall fun η ↦ differentiableOn_sharpIntegrand_eval b ha p η)).contDiffOn
      R.isOpen.uniqueDiffOn

/-- **Leibniz's rule in the parameter**, for the coefficient of the composition symbol. -/
private theorem iteratedDeriv_coefficient_sharp_eval (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (p : CoordinateSpace n × CoordinateSpace n) (j : ℕ) {r : ℂ}
    (hr : r ∈ R) :
    iteratedDeriv j (fun r ↦ ((b.eval r).sharp (a.eval r) (ha.eval r)).coefficient p) r =
      ∑ i : Fin (j + 1), (j.choose i : ℂ) • ((b.iteratedDerivSymbol i hr).sharp
        (a.iteratedDerivSymbol (j - i) hr) (ha.iteratedDerivSymbol _ hr)).coefficient p := by
  obtain ⟨bound, hbound, hle⟩ := exists_integrable_norm_sharpIntegrand_eval_le b ha p
  simp only [coefficient_sharp_eval b ha]
  rw [iteratedDeriv_integral_of_dominated R.isOpen (fun r _ ↦
      ((ha.eval r).integrable_sharpIntegrand (2 * π) p).aestronglyMeasurable)
    (fun r _ ↦ ⟨_, Filter.univ_mem, bound, hbound, .of_forall fun η r _ ↦ hle η r⟩)
    (.of_forall fun η ↦ differentiableOn_sharpIntegrand_eval b ha p η) j hr]
  simp only [iteratedDeriv_sharpIntegrand_eval b ha p _ j hr]
  rw [integral_finsetSum _ fun i _ ↦
    ((ha.iteratedDerivSymbol _ hr).integrable_sharpIntegrand (2 * π) p).fun_smul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [integral_smul, Symbol.sharpIntegrand_apply]
  rw [Symbol.coefficient_sharp _ p.1 p.2]

/-- If the seminorms of `T i r` are bounded, uniformly in `r ∈ R`, by products of finitely many
seminorms of `∂_r^i b` and `∂_r^(j - i) a`, then the seminorms of the combinations
`∑ᵢ (j choose i) T i r` in Leibniz's rule are bounded uniformly in `r ∈ R`. -/
private theorem exists_seminorm_sum_choose_smul_le (b : WeakParameterSymbol n R W U d m')
    (a : WeakParameterSymbol n R V W d m) (j : ℕ) {k : ℝ}
    (T : Fin (j + 1) → (r : ℂ) → r ∈ R → Symbol n V U k) (K L : Compacts (CoordinateSpace n))
    (α β : List (Fin n))
    (hT : ∀ i, ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ r (hr : r ∈ R), Symbol.seminorm L α β (T i r hr) ≤
        C * (∑ l ∈ s, Symbol.seminorm L l.1 l.2 (b.iteratedDerivSymbol i hr)) *
          ∑ l ∈ t, Symbol.seminorm K l.1 l.2 (a.iteratedDerivSymbol (j - i) hr)) :
    ∃ C, ∀ r (hr : r ∈ R),
      Symbol.seminorm L α β (∑ i : Fin (j + 1), (j.choose i : ℂ) • T i r hr) ≤ C := by
  choose s t C hC0 hC using hT
  choose B hB using fun (i : Fin (j + 1)) (l : List (Fin n) × List (Fin n)) ↦
    b.bddAbove_seminorm_iteratedDerivSymbol i L l.1 l.2
  choose A hA using fun (i : Fin (j + 1)) (l : List (Fin n) × List (Fin n)) ↦
    a.bddAbove_seminorm_iteratedDerivSymbol (j - i) K l.1 l.2
  refine ⟨∑ i : Fin (j + 1), ‖(j.choose i : ℂ)‖ *
    (C i * (∑ l ∈ s i, B i l) * ∑ l ∈ t i, A i l), fun r hr ↦ ?_⟩
  refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ((hC i r hr).trans ?_) (norm_nonneg _)
  have hBr (l) : Symbol.seminorm L l.1 l.2 (b.iteratedDerivSymbol i hr) ≤ B i l :=
    hB i l ⟨⟨r, hr⟩, rfl⟩
  have hAr (l) : Symbol.seminorm K l.1 l.2 (a.iteratedDerivSymbol (j - i) hr) ≤ A i l :=
    hA i l ⟨⟨r, hr⟩, rfl⟩
  have := hC0 i
  have : 0 ≤ ∑ l ∈ s i, B i l := Finset.sum_nonneg fun l _ ↦ (apply_nonneg _ _).trans (hBr l)
  gcongr
  · exact hBr _
  · exact hAr _

/-- Uniform seminorm bounds for Leibniz's rule in the parameter for an operation `S` on symbols,
such as the composition or its remainder, whose seminorms are bounded by products of finitely many
seminorms of the factors when the right factor vanishes at the positions outside a fixed compact
set. -/
private theorem exists_seminorm_sum_choose_smul_inclusion_le (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) {o : ℝ → ℝ → ℝ}
    (S : ∀ {m₁ m₂ : ℝ}, Symbol n W U m₁ → (a₀ : Symbol n V W m₂) →
      a₀.HasCompactSpatialSupport → Symbol n V U (o m₁ m₂))
    (hS : ∀ {m₁ m₂ : ℝ} (K L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
      ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
        ∀ (b₀ : Symbol n W U m₁) (a₀ : Symbol n V W m₂) (ha₀ : a₀.HasCompactSpatialSupport),
          (∀ x ∉ K, ∀ ξ, a₀.coefficient (x, ξ) = 0) →
            Symbol.seminorm L α β (S b₀ a₀ ha₀) ≤
              C * (∑ l ∈ s, Symbol.seminorm L l.1 l.2 b₀) * ∑ l ∈ t, Symbol.seminorm K l.1 l.2 a₀)
    (j : ℕ) {k : ℝ} (ho : ∀ i : Fin (j + 1), o (m' + d * i) (m + d * ↑(j - i : ℕ)) ≤ k)
    (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C, ∀ r (hr : r ∈ R), Symbol.seminorm L α β (∑ i : Fin (j + 1), (j.choose i : ℂ) •
      Symbol.inclusion (ho i) (S (b.iteratedDerivSymbol i hr) (a.iteratedDerivSymbol (j - i) hr)
        (ha.iteratedDerivSymbol _ hr))) ≤ C := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  refine exists_seminorm_sum_choose_smul_le b a j _ ⟨K, hK⟩ L α β fun i ↦ ?_
  obtain ⟨s, t, C, hC0, hC⟩ := hS (m₁ := m' + d * i) (m₂ := m + d * ↑(j - i : ℕ)) ⟨K, hK⟩ L α β
  exact ⟨s, t, C, hC0, fun r hr ↦ (Symbol.seminorm_inclusion_le _ L α β _).trans
    (hC _ _ (ha.iteratedDerivSymbol _ hr) fun x hx ξ ↦
      coefficient_iteratedDerivSymbol_eq_zero (hKa x hx ξ) _ hr)⟩

variable (b a) in
/-- **The composition symbol of weakly parameter-dependent symbols.** For `b` of frequency order
`m'` and `a` of frequency order `m` with compact spatial support, `b # a` is the weakly
parameter-dependent symbol of frequency order `m' + m` whose value at `r ∈ R` is the symbol
`b(r) # a(r)` of the operator `Op(b(r)) ∘ Op(a(r))`
(`TauCeti.WeakParameterSymbol.toSymbol_sharp`):

`(b # a)(x, ξ, r) = ∫ exp(2πi ⟪η, x⟫) b(x, ξ + 2πη, r) ∘ â(η, ξ, r) dη`

(`TauCeti.WeakParameterSymbol.coefficient_sharp`). -/
def sharp (ha : a.HasCompactSpatialSupport) : WeakParameterSymbol n R V U d (m' + m) :=
  ofIteratedDerivSymbol (fun p r ↦ ((b.eval r).sharp (a.eval r) (ha.eval r)).coefficient p)
    (contDiffOn_coefficient_sharp_eval b ha)
    (fun p r hr ↦ by
      rw [Symbol.coefficient_sharp]
      simp [b.coefficient_of_notMem _ r hr])
    (fun j r hr ↦ ∑ i : Fin (j + 1), (j.choose i : ℂ) •
      Symbol.inclusion (add_mul_add_add_mul_sub_eq i).le
        ((b.iteratedDerivSymbol i hr).sharp (a.iteratedDerivSymbol (j - i) hr)
          (ha.iteratedDerivSymbol _ hr)))
    (fun j r hr p ↦ by
      rw [iteratedDeriv_coefficient_sharp_eval b ha p j hr]
      simp)
    (fun j ↦ exists_seminorm_sum_choose_smul_inclusion_le b ha (fun b₀ a₀ ha₀ ↦ b₀.sharp a₀ ha₀)
      (fun K L α β ↦ Symbol.exists_seminorm_sharp_le K L α β) j
      fun i ↦ (add_mul_add_add_mul_sub_eq i).le)

/-- The value of a composition at a parameter is the composition of the values. -/
@[simp]
theorem eval_sharp (b : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport)
    (r : ℂ) : (b.sharp a ha).eval r = (b.eval r).sharp (a.eval r) (ha.eval r) :=
  Symbol.ext (funext fun _ ↦ by simp [sharp])

theorem coefficient_sharp (b : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport)
    (x ξ : CoordinateSpace n) (r : ℂ) :
    (b.sharp a ha).coefficient (x, ξ) r = ∫ η, (𝐞 ⟪η, x⟫ : ℂ) •
      (b.coefficient (x, ξ + (2 * π) • η) r).comp (𝓕 (fun y ↦ a.coefficient (y, ξ) r) η) := by
  rw [← coefficient_eval, eval_sharp, Symbol.coefficient_sharp]
  simp only [coefficient_eval]

/-- The value of a composition at a parameter in `R` is the composition of the values. -/
@[simp]
theorem toSymbol_sharp (b : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport)
    {r : ℂ} (hr : r ∈ R) :
    (b.sharp a ha).toSymbol hr = (b.toSymbol hr).sharp (a.toSymbol hr) (ha.toSymbol hr) := by
  simp only [← eval_eq_toSymbol, eval_sharp]

/-- **Leibniz's rule for the parameter derivatives of a composition.** The `j`-th parameter
derivative of `b # a` is the sum of the compositions `(j choose i) ∂_r^i b # ∂_r^(j - i) a`, each of
order `m' + m + d j`. -/
@[simp]
theorem iteratedDerivSymbol_sharp (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (j : ℕ) {r : ℂ} (hr : r ∈ R) :
    (b.sharp a ha).iteratedDerivSymbol j hr = ∑ i : Fin (j + 1), (j.choose i : ℂ) •
      Symbol.inclusion (add_mul_add_add_mul_sub_eq i).le
        ((b.iteratedDerivSymbol i hr).sharp (a.iteratedDerivSymbol (j - i) hr)
          (ha.iteratedDerivSymbol _ hr)) :=
  iteratedDerivSymbol_ofIteratedDerivSymbol ..

theorem add_sharp (b₁ b₂ : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport) :
    (b₁ + b₂).sharp a ha = b₁.sharp a ha + b₂.sharp a ha :=
  ext_eval fun r ↦ by simp [Symbol.add_sharp]

theorem sharp_add (b : WeakParameterSymbol n R W U d m') {a₁ a₂ : WeakParameterSymbol n R V W d m}
    (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport) :
    b.sharp (a₁ + a₂) (ha₁.add ha₂) = b.sharp a₁ ha₁ + b.sharp a₂ ha₂ :=
  ext_eval fun r ↦ by simp [Symbol.sharp_add _ (ha₁.eval r) (ha₂.eval r)]

@[simp]
theorem smul_sharp (c : ℂ) (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) : (c • b).sharp a ha = c • b.sharp a ha :=
  ext_eval fun r ↦ by simp [Symbol.smul_sharp]

@[simp]
theorem sharp_smul (b : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport)
    (c : ℂ) : b.sharp (c • a) (ha.smul c) = c • b.sharp a ha :=
  ext_eval fun r ↦ by simp [Symbol.sharp_smul _ (ha.eval r)]

@[simp]
theorem zero_sharp (ha : a.HasCompactSpatialSupport) :
    (0 : WeakParameterSymbol n R W U d m').sharp a ha = 0 :=
  ext_eval fun r ↦ by simp [Symbol.zero_sharp]

@[simp]
theorem sharp_zero (b : WeakParameterSymbol n R W U d m') :
    b.sharp (0 : WeakParameterSymbol n R V W d m) hasCompactSpatialSupport_zero = 0 :=
  ext_eval fun r ↦ by simp [Symbol.sharp_zero]

@[simp]
theorem neg_sharp (b : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport) :
    (-b).sharp a ha = -b.sharp a ha :=
  ext_eval fun r ↦ by simp [Symbol.neg_sharp]

@[simp]
theorem sharp_neg (b : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport) :
    b.sharp (-a) ha.neg = -b.sharp a ha :=
  ext_eval fun r ↦ by simp [Symbol.sharp_neg _ (ha.eval r)]

theorem sub_sharp (b₁ b₂ : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport) :
    (b₁ - b₂).sharp a ha = b₁.sharp a ha - b₂.sharp a ha :=
  ext_eval fun r ↦ by simp [Symbol.sub_sharp]

theorem sharp_sub (b : WeakParameterSymbol n R W U d m') {a₁ a₂ : WeakParameterSymbol n R V W d m}
    (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport) :
    b.sharp (a₁ - a₂) (ha₁.sub ha₂) = b.sharp a₁ ha₁ - b.sharp a₂ ha₂ :=
  ext_eval fun r ↦ by simp [Symbol.sharp_sub _ (ha₁.eval r) (ha₂.eval r)]

/-- Raising the order of the left factor raises the order of the composition. -/
theorem inclusion_sharp {m'' : ℝ} (h : m' ≤ m'') (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) :
    (inclusion h le_rfl b).sharp a ha = inclusion (by linarith) le_rfl (b.sharp a ha) :=
  ext_eval fun r ↦ by simp [Symbol.inclusion_sharp]

/-- Raising the order of the right factor raises the order of the composition. -/
theorem sharp_inclusion {m'' : ℝ} (h : m ≤ m'') (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) :
    b.sharp (inclusion h le_rfl a) (ha.inclusion h le_rfl) =
      inclusion (by linarith) le_rfl (b.sharp a ha) :=
  ext_eval fun r ↦ by simp [Symbol.sharp_inclusion h _ (ha.eval r)]

/-- The composition of parameter-independent symbols is the composition of ordinary symbols. -/
theorem ofSymbol_sharp_ofSymbol (b : Symbol n W U m') {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) :
    (ofSymbol b : WeakParameterSymbol n R W U d m').sharp (ofSymbol a) ha.ofSymbol =
      ofSymbol (b.sharp a ha) := by
  refine ext_of_mem fun p r hr ↦ ?_
  rw [← coefficient_toSymbol _ hr, ← coefficient_toSymbol _ hr]
  simp

/-- If both factors have compact spatial support, so does their composition `b # a`. -/
theorem HasCompactSpatialSupport.sharp (hb : b.HasCompactSpatialSupport)
    (ha : a.HasCompactSpatialSupport) : (b.sharp a ha).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKb⟩ := hasCompactSpatialSupport_iff.1 hb
  exact hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ r ↦ by simp [coefficient_sharp, hKb x hx]⟩

/-- **The composition symbol quantizes to the composition of operators.** At every parameter `r`,
`Op((b # a)(r)) u = Op(b(r)) (Op(a(r)) u)` for Schwartz functions `u`. -/
theorem quantizeSchwartzValue_eval_sharp [CompleteSpace W] [CompleteSpace U]
    (b : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport) (r : ℂ)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((b.sharp a ha).eval r).coefficient u x =
      quantizeSchwartzValue (b.eval r).coefficient
        (((ha.eval r).hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          ((a.eval r).contDiff_quantizeSchwartzValue u)) x := by
  rw [eval_sharp, Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue]

/-- **Associativity.** `(c # b) # a = c # (b # a)`, up to the identification of the orders
`(m'' + m') + m = m'' + (m' + m)`. -/
theorem sharp_assoc [CompleteSpace V] [CompleteSpace W] [CompleteSpace U] {U' : Type*}
    [NormedAddCommGroup U'] [NormedSpace ℂ U'] [CompleteSpace U'] {m'' : ℝ}
    (c : WeakParameterSymbol n R U U' d m'') (hb : b.HasCompactSpatialSupport)
    (ha : a.HasCompactSpatialSupport) :
    (c.sharp b hb).sharp a ha =
      inclusion (add_assoc m'' m' m).ge le_rfl (c.sharp (b.sharp a ha) (hb.sharp ha)) :=
  ext_eval fun r ↦ by simp [Symbol.sharp_assoc _ (hb.eval r) (ha.eval r)]

/-- The composition `b # a` decays in the parameter if the left factor `b` does. -/
theorem HasParameterDecay.sharp_left (hb : b.HasParameterDecay) (ha : a.HasCompactSpatialSupport) :
    (b.sharp a ha).HasParameterDecay := by
  obtain ⟨c, hc⟩ := hasParameterDecay_iff.1 hb
  refine hasParameterDecay_iff.2
    ⟨WeakParameterSymbol.inclusion (le_of_eq (by ring)) le_rfl (c.sharp a ha), fun ⟨x, ξ⟩ r ↦ ?_⟩
  simp only [coefficient_inclusion, coefficient_sharp, hc, ← integral_smul,
    ContinuousLinearMap.smul_comp, smul_comm r]

/-- The composition `b # a` decays in the parameter if the right factor `a` does. -/
theorem HasParameterDecay.sharp_right (b : WeakParameterSymbol n R W U d m')
    (had : a.HasParameterDecay) (ha : a.HasCompactSpatialSupport) :
    (b.sharp a ha).HasParameterDecay := by
  obtain ⟨c, hc⟩ := hasParameterDecay_iff.1 had
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  have hcK : c.HasCompactSpatialSupport := hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ r ↦ by rw [hc, hKa x hx, smul_zero]⟩
  refine hasParameterDecay_iff.2
    ⟨WeakParameterSymbol.inclusion (le_of_eq (by ring)) le_rfl (b.sharp c hcK), fun ⟨x, ξ⟩ r ↦ ?_⟩
  have h (η : CoordinateSpace n) : 𝓕 (fun y ↦ c.coefficient (y, ξ) r) η =
      r • 𝓕 (fun y ↦ a.coefficient (y, ξ) r) η := by
    simp only [Real.fourier_eq, hc, ← integral_smul, smul_comm r]
  simp only [coefficient_inclusion, coefficient_sharp, h, ← integral_smul,
    ContinuousLinearMap.comp_smul, smul_comm r]

end Sharp

/-! ### The asymptotic expansion -/

section Remainder

variable [CompleteSpace W] [CompleteSpace U] {b : WeakParameterSymbol n R W U d m'}
  {a : WeakParameterSymbol n R V W d m}

/-- The difference `b # a - ∑_{k < N} sharpTerm b a k` as a symbol of the order `m' + m` of the
composition; `sharpRemainder` is the same family with its order `m' + m - N`. -/
private def sharpSubSum (b : WeakParameterSymbol n R W U d m') (ha : a.HasCompactSpatialSupport)
    (N : ℕ) : WeakParameterSymbol n R V U d (m' + m) :=
  b.sharp a ha - ∑ k ∈ Finset.range N,
    inclusion (sub_le_self _ (Nat.cast_nonneg k)) le_rfl (b.sharpTerm a k)

private theorem coefficient_iteratedDerivSymbol_sharpSubSum (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (N j : ℕ) {r : ℂ} (hr : r ∈ R) :
    ((sharpSubSum b ha N).iteratedDerivSymbol j hr).coefficient =
      ∑ i : Fin (j + 1), (j.choose i : ℂ) • ((b.iteratedDerivSymbol i hr).sharpRemainder
        (a.iteratedDerivSymbol (j - i) hr) (ha.iteratedDerivSymbol _ hr) N).coefficient := by
  simp only [sharpSubSum, iteratedDerivSymbol_sub, iteratedDerivSymbol_sum,
    iteratedDerivSymbol_sharp, iteratedDerivSymbol_inclusion, iteratedDerivSymbol_sharpTerm,
    Symbol.coefficient_sub, Symbol.coefficient_sum, Symbol.coefficient_smul,
    Symbol.coefficient_inclusion, Symbol.coefficient_sharpRemainder, smul_sub, Finset.smul_sum,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

variable (b a) in
/-- **The remainder of the composition expansion.** The difference
`b # a - ∑_{k < N} sharpTerm b a k` is a weakly parameter-dependent symbol of frequency order
`m' + m - N` (`TauCeti.WeakParameterSymbol.coefficient_sharpRemainder`). Its value at `r ∈ R` is the
remainder `TauCeti.Symbol.sharpRemainder` of the composition of the values
(`TauCeti.WeakParameterSymbol.toSymbol_sharpRemainder`). -/
def sharpRemainder (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    WeakParameterSymbol n R V U d (m' + m - N) :=
  ofIteratedDerivSymbol (sharpSubSum b ha N).coefficient
    (sharpSubSum b ha N).contDiffOn_coefficient (sharpSubSum b ha N).coefficient_of_notMem
    (fun j r hr ↦ ∑ i : Fin (j + 1), (j.choose i : ℂ) •
      Symbol.inclusion
        (le_of_eq (by rw [sub_add_eq_add_sub, ← add_mul_add_add_mul_sub_eq i]))
        ((b.iteratedDerivSymbol i hr).sharpRemainder (a.iteratedDerivSymbol (j - i) hr)
          (ha.iteratedDerivSymbol _ hr) N))
    (fun j r hr p ↦ by
      rw [← coefficient_iteratedDerivSymbol _ j hr,
        coefficient_iteratedDerivSymbol_sharpSubSum b ha N j hr]
      simp)
    (fun j ↦ exists_seminorm_sum_choose_smul_inclusion_le b ha
      (o := fun m₁ m₂ ↦ m₁ + m₂ - N) (fun b₀ a₀ ha₀ ↦ b₀.sharpRemainder a₀ ha₀ N)
      (fun K L α β ↦ Symbol.exists_seminorm_sharpRemainder_le K L N α β) j
      fun i ↦ (le_of_eq (by rw [sub_add_eq_add_sub, ← add_mul_add_add_mul_sub_eq i])))

@[simp]
theorem coefficient_sharpRemainder (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    (b.sharpRemainder a ha N).coefficient =
      (b.sharp a ha).coefficient - ∑ k ∈ Finset.range N, (b.sharpTerm a k).coefficient := by
  simp [sharpRemainder, sharpSubSum]

/-- The value of the remainder at an arbitrary parameter is the remainder of the composition of the
values. -/
@[simp]
theorem eval_sharpRemainder (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (N : ℕ) (r : ℂ) :
    (b.sharpRemainder a ha N).eval r = (b.eval r).sharpRemainder (a.eval r) (ha.eval r) N := by
  refine Symbol.ext (funext fun p ↦ ?_)
  rw [coefficient_eval, coefficient_sharpRemainder, Symbol.coefficient_sharpRemainder,
    ← eval_sharp b ha]
  simp only [Pi.sub_apply, Finset.sum_apply, ← eval_sharpTerm, coefficient_eval]

/-- The value of the remainder at a parameter is the remainder of the composition of the values. -/
@[simp]
theorem toSymbol_sharpRemainder (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (N : ℕ) {r : ℂ} (hr : r ∈ R) :
    (b.sharpRemainder a ha N).toSymbol hr =
      (b.toSymbol hr).sharpRemainder (a.toSymbol hr) (ha.toSymbol hr) N := by
  simp only [← eval_eq_toSymbol, eval_sharpRemainder]

/-- The remainder of the composition expansion of `b # a` decays in the parameter if the left factor
`b` does. -/
theorem HasParameterDecay.sharpRemainder_left (hb : b.HasParameterDecay)
    (ha : a.HasCompactSpatialSupport) (N : ℕ) : (b.sharpRemainder a ha N).HasParameterDecay := by
  obtain ⟨c, hc⟩ := hasParameterDecay_iff.1 hb
  refine hasParameterDecay_iff.2
    ⟨WeakParameterSymbol.inclusion (le_of_eq (by ring)) le_rfl (c.sharpRemainder a ha N),
      fun p r ↦ ?_⟩
  have h : (c.eval r).coefficient = r • (b.eval r).coefficient := funext fun q ↦ by simp [hc]
  simpa only [← eval_sharpRemainder _ ha, coefficient_eval, coefficient_inclusion,
    Pi.smul_apply] using
      congrFun (Symbol.coefficient_sharpRemainder_eq_smul_left h (ha.eval r) N) p

/-- The remainder of the composition expansion of `b # a` decays in the parameter if the right
factor `a` does. -/
theorem HasParameterDecay.sharpRemainder_right (b : WeakParameterSymbol n R W U d m')
    (had : a.HasParameterDecay) (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    (b.sharpRemainder a ha N).HasParameterDecay := by
  obtain ⟨c, hc⟩ := hasParameterDecay_iff.1 had
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  have hcK : c.HasCompactSpatialSupport := hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ r ↦ by rw [hc, hKa x hx, smul_zero]⟩
  refine hasParameterDecay_iff.2
    ⟨WeakParameterSymbol.inclusion (le_of_eq (by ring)) le_rfl (b.sharpRemainder c hcK N),
      fun p r ↦ ?_⟩
  have h : (c.eval r).coefficient = r • (a.eval r).coefficient := funext fun q ↦ by simp [hc]
  simpa only [← eval_sharpRemainder _ ha, ← eval_sharpRemainder _ hcK, coefficient_eval,
    coefficient_inclusion, Pi.smul_apply] using
      congrFun (Symbol.coefficient_sharpRemainder_eq_smul_right (a := b.eval r) h (hcK.eval r)
        (ha.eval r) N) p

/-- **Leibniz's rule for the parameter derivatives of the remainder.** The `j`-th parameter
derivative of the remainder is the sum of `(j choose i)` times the remainders of the compositions
`∂_r^i b # ∂_r^(j - i) a`, each of order `m' + m - N + d j`. -/
@[simp]
theorem iteratedDerivSymbol_sharpRemainder (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (N j : ℕ) {r : ℂ} (hr : r ∈ R) :
    (b.sharpRemainder a ha N).iteratedDerivSymbol j hr = ∑ i : Fin (j + 1), (j.choose i : ℂ) •
      Symbol.inclusion (le_of_eq (by rw [sub_add_eq_add_sub, ← add_mul_add_add_mul_sub_eq i]))
        ((b.iteratedDerivSymbol i hr).sharpRemainder (a.iteratedDerivSymbol (j - i) hr)
          (ha.iteratedDerivSymbol _ hr) N) :=
  iteratedDerivSymbol_ofIteratedDerivSymbol ..

/-- **The composition expansion with remainder.** For every `N`,
`b # a = ∑_{k < N} sharpTerm b a k + sharpRemainder b a N`, where `sharpTerm b a k` has frequency
order `m' + m - k` and the remainder has frequency order `m' + m - N`. -/
theorem sharp_eq_sum_sharpTerm_add_sharpRemainder (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    b.sharp a ha = ∑ k ∈ Finset.range N,
        inclusion (sub_le_self _ (Nat.cast_nonneg k)) le_rfl (b.sharpTerm a k) +
      inclusion (sub_le_self _ (Nat.cast_nonneg N)) le_rfl (b.sharpRemainder a ha N) := by
  ext1
  simp

/-- **The asymptotic expansion of the composition symbol.** In the weakly parametric calculus,
`b # a ∼ ∑ₖ sharpTerm b a k`, with terms of frequency orders `m' + m - k`. -/
theorem isAsymptoticSum_sharp (b : WeakParameterSymbol n R W U d m')
    (ha : a.HasCompactSpatialSupport) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (inclusion (by simp) le_rfl (b.sharp a ha))
      (b.sharpTerm a) :=
  isAsymptoticSum_iff.2 fun N ↦ ⟨b.sharpRemainder a ha N, by simp⟩

/-! ### The composition of two expansions -/

/-- **The composition terms of an expansion of the right factor.** If `a ∼ ∑ⱼ tⱼ`, then
`sharpTerm b a k ∼ ∑ⱼ sharpTerm b tⱼ k`. -/
theorem IsAsymptoticSum.sharpTerm_left {μ : ℕ → ℝ} {a : WeakParameterSymbol n R V W d (μ 0)}
    {t : ∀ j, WeakParameterSymbol n R V W d (μ j)} (h : a.IsAsymptoticSum t)
    (b : WeakParameterSymbol n R W U d m') (k : ℕ) :
    IsAsymptoticSum (m := fun j ↦ m' + μ j - k) (b.sharpTerm a k) fun j ↦ b.sharpTerm (t j) k := by
  refine isAsymptoticSum_iff.2 fun N ↦ ?_
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 h N
  refine ⟨b.sharpTerm c k, ?_⟩
  -- The relation `a = c + ∑_{j < N} tⱼ` passes to the composition terms.
  have := coefficient_sharpTerm_eq_sum_right (Finset.insertNone (Finset.range N)) (fun _ ↦ 1)
    (μ := fun i ↦ i.elim (μ N) μ) (fun | none => c | some j => t j) (a₀ := a)
    (by simp [Finset.sum_insertNone, ← hc]) b k
  simpa [Finset.sum_insertNone, sub_eq_iff_eq_add] using this

/-- **The composition terms of an expansion of the left factor.** If `b ∼ ∑ᵢ sᵢ`, then
`sharpTerm b a k ∼ ∑ᵢ sharpTerm sᵢ a k`. -/
theorem IsAsymptoticSum.sharpTerm_right {μ : ℕ → ℝ} {b : WeakParameterSymbol n R W U d (μ 0)}
    {s : ∀ i, WeakParameterSymbol n R W U d (μ i)} (h : b.IsAsymptoticSum s)
    (a : WeakParameterSymbol n R V W d m) (k : ℕ) :
    IsAsymptoticSum (m := fun i ↦ μ i + m - k) (b.sharpTerm a k) fun i ↦ (s i).sharpTerm a k := by
  refine isAsymptoticSum_iff.2 fun N ↦ ?_
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 h N
  refine ⟨c.sharpTerm a k, ?_⟩
  -- The relation `b = c + ∑_{i < N} sᵢ` passes to the composition terms.
  have := coefficient_sharpTerm_eq_sum_left (Finset.insertNone (Finset.range N)) (fun _ ↦ 1)
    (μ := fun i ↦ i.elim (μ N) μ) (fun | none => c | some i => s i) (b₀ := b)
    (by simp [Finset.sum_insertNone, ← hc]) a k
  simpa [Finset.sum_insertNone, sub_eq_iff_eq_add] using this

/-- **The composition terms of two expansions.** If `b ∼ ∑ᵢ sᵢ` with `sᵢ` of order `m' - i` and
`a ∼ ∑ⱼ tⱼ` with `tⱼ` of order `m - j`, then `sharpTerm b a k` is an asymptotic sum of the diagonal
sums `∑_{i + j = l} sharpTerm sᵢ tⱼ k` of orders `m' + m - k - l`. -/
theorem IsAsymptoticSum.sharpTerm_diagonalTerms
    {s : ∀ i : ℕ, WeakParameterSymbol n R W U d (m' - i)}
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}
    (hb : IsAsymptoticSum (m := fun i : ℕ ↦ m' - i) (inclusion (by simp) le_rfl b) s)
    (ha : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl a) t) (k : ℕ) :
    IsAsymptoticSum (m := fun l : ℕ ↦ m' + m - k - l)
      (inclusion (by simp) le_rfl (b.sharpTerm a k))
      (WeakParameterSymbol.diagonalTerms fun i j ↦
        inclusion (le_of_eq (by ring)) le_rfl ((s i).sharpTerm (t j) k)) := by
  -- Expand first the left factor and then the right factor; only the forms of the orders differ.
  refine IsAsymptoticSum.diagonalTerms
    (c := fun i ↦ inclusion (le_of_eq (by ring)) le_rfl ((s i).sharpTerm a k))
    (isAsymptoticSum_iff.2 fun N ↦ ?_) fun i ↦ isAsymptoticSum_iff.2 fun N ↦ ?_
  · obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 (hb.sharpTerm_right a k) N
    exact ⟨inclusion (le_of_eq (by ring)) le_rfl c, by simpa using hc⟩
  · obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 (ha.sharpTerm_left (s i) k) N
    exact ⟨inclusion (le_of_eq (by ring)) le_rfl c, by simpa using hc⟩

/-- **The composition of two expansions.** If `b ∼ ∑ᵢ sᵢ` with `sᵢ` of order `m' - i` and
`a ∼ ∑ⱼ tⱼ` with `tⱼ` of order `m - j`, then `b # a` is an asymptotic sum of the terms
`∑_{i + j + l = k} sharpTerm sᵢ tⱼ l` of the formal composition of the two expansions. The terms
`tⱼ` need not have compact spatial support. -/
theorem IsAsymptoticSum.sharp {s : ∀ i : ℕ, WeakParameterSymbol n R W U d (m' - i)}
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}
    (hb : IsAsymptoticSum (m := fun i : ℕ ↦ m' - i) (inclusion (by simp) le_rfl b) s)
    (hat : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl a) t)
    (ha : a.HasCompactSpatialSupport) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (inclusion (by simp) le_rfl (b.sharp a ha))
      (sharpTerms s t) := by
  convert (isAsymptoticSum_sharp b ha).diagonalTerms fun k ↦ hb.sharpTerm_diagonalTerms hat k
    using 1
  refine funext fun k ↦ WeakParameterSymbol.ext (funext fun p ↦ funext fun r ↦ ?_)
  simp only [coefficient_sharpTerms, coefficient_diagonalTerms, coefficient_inclusion,
    Finset.sum_apply]
  exact (Finset.sum_range_sum_range_tsub_eq_sum_ite
    (fun l i j ↦ ((s i).sharpTerm (t j) l).coefficient p r) k).symm

end Remainder

end WeakParameterSymbol

end TauCeti
