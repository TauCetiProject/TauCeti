/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos.Derivative
import TauCeti.Probability.Malliavin.ChainRule
import TauCeti.Probability.Malliavin.Decomposition

/-!
# Constants and indicators in `𝔻^{1,2}`

For an isonormal process `W`, the constants are the only elements of `𝔻^{1,2}` with derivative
`0`: if `DF = 0` then `F` is orthogonal to every chaos of positive order, so its chaos expansion
reduces to the term of order `0`, the constant `E F`. Conversely, for complete `H`, a constant lies
in the chaos of order `0`, where the derivative vanishes. A functional with values `0` and `1` has
derivative `0` by the chain rule, applied with a function `φ` that fixes `0` and `1` and has
derivative `0` there. Hence the indicator of an event `A` lies in `𝔻^{1,2}` exactly when
`P A = 0` or `P A = 1`.

## Main results

* `TauCeti.IsIsonormal.eq_toL2_integral_of_malliavinDeriv_eq_zero`: an element `F` of
  `𝔻^{1,2}` with derivative `0` is the constant `E F`; no completeness of `H` is needed.
* `TauCeti.IsIsonormal.malliavinDeriv_eq_zero_iff`: for complete `H` and `F ∈ 𝔻^{1,2}`,
  `DF = 0` exactly when `F` is the constant `E F`.
* `TauCeti.IsIsonormal.malliavinDeriv_eq_zero_of_ae_eq_zero_or_one`: for complete `H`, a
  functional with values `0` and `1` almost surely has derivative `0`.
* `TauCeti.IsIsonormal.indicator_mem_sobolev12_iff`: for complete `H` and a null-measurable
  event `A`, the indicator of `A` lies in `𝔻^{1,2}` exactly when `P A = 0` or `P A = 1`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer (2006),
  Propositions 1.2.5 and 1.2.6, p. 30.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press
  (2018), Proposition 4.2.6, p. 68.
* V. I. Bogachev, *Gaussian Measures*, American Mathematical Society (1998), Examples 5.4.16
  and 5.4.17, p. 225.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

namespace IsIsonormal

/-- **Zero derivative.** For an isonormal process, an element `F` of `𝔻^{1,2}` with `DF = 0` is
the constant `E F`. -/
theorem eq_toL2_integral_of_malliavinDeriv_eq_zero (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (h0 : malliavinDeriv W P F = 0) :
    F = toL2 P fun _ ↦ ∫ ω, F ω ∂P := by
  have := hW.isProbabilityMeasure
  -- `⟪DF, n :W(h)ⁿ⁻¹: h⟫ = n ⟪F, :W(h)ⁿ:⟫`, so `F` is orthogonal to the chaoses of positive order.
  have hJ (n : ℕ) (hn : n ≠ 0) : chaosProj W P n F = 0 := by
    have hle : wienerChaos W P n ≤ (ℝ ∙ F)ᗮ :=
      wienerChaos_le (Submodule.isClosed_orthogonal _) fun h ↦ by
        have h' := hW.inner_malliavinDeriv_toL2_wickPower hF n h
        rw [h0, inner_zero_left, eq_comm, mul_eq_zero] at h'
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
          (h'.resolve_left (Nat.cast_ne_zero.2 hn))
    exact chaosProj_apply_eq_zero_iff.2 <| (Submodule.mem_orthogonal' _ _).2 fun X hX ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hX)
  rw [← chaosProj_zero (W := W)]
  exact (hW.hasSum_chaosProj (hW.sobolev12_le_gaussianL2 hF)).unique (hasSum_single 0 hJ)

/-- **Zero derivative.** For an isonormal process on a complete `H` and `F ∈ 𝔻^{1,2}`, `DF = 0`
exactly when `F` is the constant `E F`. -/
theorem malliavinDeriv_eq_zero_iff [CompleteSpace H] (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) :
    malliavinDeriv W P F = 0 ↔ F = toL2 P fun _ ↦ ∫ ω, F ω ∂P :=
  ⟨hW.eq_toL2_integral_of_malliavinDeriv_eq_zero hF, fun h ↦ by
    have := hW.isProbabilityMeasure
    -- A constant lies in the chaos of order `0`, on which `E‖DX‖² = 0 · E[X²]`.
    have h₀ : F ∈ wienerChaos W P 0 := by
      rw [h, wienerChaos_zero, toL2_const]
      exact LinearMap.mem_range_self _ _
    simpa using hW.norm_malliavinDeriv_sq_of_mem_wienerChaos h₀⟩

/-- For an isonormal process on a complete `H`, a functional `F` with values `0` and `1` almost
surely has Malliavin derivative `0`, whether or not it lies in `𝔻^{1,2}`. -/
theorem malliavinDeriv_eq_zero_of_ae_eq_zero_or_one [CompleteSpace H] (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} (hF : ∀ᵐ ω ∂P, F ω = 0 ∨ F ω = 1) : malliavinDeriv W P F = 0 := by
  by_cases hmem : F ∈ sobolev12 W P
  swap
  · exact malliavinDeriv_of_notMem hmem
  -- The chain rule with `φ = (1 - cos (π x)) / 2`, which fixes `0` and `1`, where `φ' = 0`.
  set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  set g : ℝ → ℝ := fun x ↦ (1 - cos (π * x)) / 2
  have hg (x : ℝ) : HasDerivAt g (π / 2 * sin (π * x)) x := by
    refine ((((hasDerivAt_id x).const_mul π).cos.const_sub 1).div_const 2).congr_deriv ?_
    simp only [id_eq]
    ring
  have hfd (v : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (g ∘ p) v = (π / 2 * sin (π * p v)) • p :=
    ((hg (p v)).comp_hasFDerivAt v p.hasFDerivAt).fderiv
  have hcd : ContDiff ℝ 1 (g ∘ p) := (by fun_prop : ContDiff ℝ 1 g).comp p.contDiff
  have hC (v : EuclideanSpace ℝ (Fin 1)) : ‖fderiv ℝ (g ∘ p) v‖ ≤ π / 2 := by
    have hp : ‖p‖ ≤ 1 := PiLp.norm_proj_le_one 0
    have hs : ‖π / 2 * sin (π * p v)‖ ≤ π / 2 := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (by simpa using abs_sin_le_one (π * p v))
    rw [hfd]
    simpa using (norm_smul_le _ _).trans (mul_le_mul hs hp (norm_nonneg _) (by positivity))
  have hD := hW.malliavinDeriv_comp (F := fun _ ↦ F) (fun _ ↦ hmem) hcd hC (G := F) <| by
    filter_upwards [hF] with ω hω
    rcases hω with hω | hω <;> simp [hω, g, p]
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [hD, hF] with ω hω h01
  rw [hω, Fin.sum_univ_one, hfd]
  rcases h01 with h | h <;> simp [h, p]

/-- **Indicators.** For an isonormal process on a complete `H` and a null-measurable event `A`,
the indicator of `A` lies in `𝔻^{1,2}` exactly when `P A = 0` or `P A = 1`. -/
theorem indicator_mem_sobolev12_iff [CompleteSpace H] (hW : IsIsonormal W P) {A : Set Ω}
    (hA : NullMeasurableSet A P) :
    toL2 P (A.indicator fun _ ↦ (1 : ℝ)) ∈ sobolev12 W P ↔ P A = 0 ∨ P A = 1 := by
  have := hW.isProbabilityMeasure
  -- Replace `A` by a measurable set that agrees with it almost everywhere.
  have hB := hA.toMeasurable_ae_eq
  rw [← measure_congr hB, ← toL2_congr_ae (indicator_ae_eq_of_ae_eq_set hB)]
  set B := toMeasurable P A
  have hBm : MeasurableSet B := measurableSet_toMeasurable P A
  have hL := (memLp_indicator_const 2 hBm.nullMeasurableSet (1 : ℝ)
    (.inr (measure_ne_top P B))).coeFn_toL2
  constructor
  · intro hmem
    have h := hW.eq_toL2_integral_of_malliavinDeriv_eq_zero hmem
      (hW.malliavinDeriv_eq_zero_of_ae_eq_zero_or_one (by
        filter_upwards [hL] with ω hω
        by_cases h : ω ∈ B <;> simp [hω, h]))
    rw [integral_congr_ae hL, integral_indicator_const _ hBm, smul_eq_mul, mul_one] at h
    -- The indicator of `B` is almost surely the constant `P.real B`, a value it takes.
    have hae : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun _ ↦ P.real B :=
      hL.symm.trans (by rw [h]; exact (memLp_const _).coeFn_toL2)
    obtain ⟨ω, hω⟩ := hae.exists
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB, eq_comm, measureReal_def, ENNReal.toReal_eq_one_iff] at hω
      exact .inr hω
    · rw [Set.indicator_of_notMem hωB] at hω
      exact .inl ((measureReal_eq_zero_iff (measure_ne_top P B)).1 hω.symm)
  · rintro (h | h)
    · rw [toL2_congr_ae (indicator_ae_eq_of_ae_eq_set (ae_eq_empty.2 h)), Set.indicator_empty,
        ← Pi.zero_def, toL2_zero]
      exact zero_mem _
    · have hBu : B =ᵐ[P] (Set.univ : Set Ω) :=
        (ae_eq_univ_iff_measure_eq hBm.nullMeasurableSet).2 (h.trans measure_univ.symm)
      rw [toL2_congr_ae (indicator_ae_eq_of_ae_eq_set hBu), Set.indicator_univ]
      refine hW.wienerChaos_le_sobolev12 0 ?_
      rw [wienerChaos_zero, toL2_const]
      exact LinearMap.mem_range_self _ _

end IsIsonormal

end TauCeti
