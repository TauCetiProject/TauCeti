/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Pinching
public import TauCeti.Analysis.Fourier.Multiplier.Basic
import TauCeti.Analysis.Fourier.Multiplier.Trigonometric
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Spectral Schur multipliers from Fourier multipliers on Schatten classes

Let `Pᵢ`, `i ∈ s`, be pairwise orthogonal projections on a Hilbert space `H`, labelled by real
spectral values `aᵢ`, and `Qⱼ`, `j ∈ t`, pairwise orthogonal projections on a Hilbert space `K`,
labelled by `bⱼ`. A scalar function `m : ℝ → ℂ` defines the spectral Schur multiplier

`A ↦ ∑_{aᵢ ≠ bⱼ} m(aᵢ - bⱼ) Pᵢ A Qⱼ`

on operators `A : K → H`. Fix a Schatten exponent `1 ≤ p ≤ ∞`. If `m` is continuous off zero and
its Fourier multiplier has bound `C` on the Bochner space `L^q(ℝ; S_p(K, H))` for some exponent
`q ≠ 0` (`q = ∞` allowed), then this Schur multiplier has
norm at most `2C` on the Schatten class `S_p(K, H)`
(`TauCeti.FourierMultiplierBound.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le`).
The bound is uniform in the projections and in the finite sets `s` and `t`.

## The argument

Write `λᵢⱼ = aᵢ - bⱼ` and `A'` for the off-diagonal part `∑_{aᵢ ≠ bⱼ} Pᵢ A Qⱼ` of `A`. The orbit
`y ↦ ∑_{aᵢ ≠ bⱼ} e(λᵢⱼ y) Pᵢ A Qⱼ = U(y) A' V(y)*` of `A'` under the partial isometries
`U(y) = ∑ᵢ e(aᵢ y) Pᵢ` and `V(y) = ∑ⱼ e(bⱼ y) Qⱼ` (unitary only when `∑ᵢ Pᵢ = 1` and
`∑ⱼ Qⱼ = 1`; in general their restrictions to the ranges of `∑ᵢ Pᵢ` and `∑ⱼ Qⱼ` form unitary
groups) has constant Schatten norm, and so does the orbit of the Schur image of
`A` (`TauCeti.schattenGauge_sum_sum_fourierChar_mul_smul_comp_comp`). Every nonzero frequency
`λᵢⱼ` is a point of continuity of `m`, so deterministic transference
(`TauCeti.FourierMultiplierBound.le_mul_of_forall_enorm_sum_fourierChar_smul_le`) bounds the Schur
image of `A` by `C ‖A'‖_p`. Deleting the blocks with `aᵢ = bⱼ` costs one pinching, so
`‖A'‖_p ≤ 2 ‖A‖_p` (`TauCeti.schattenGauge_sum_sum_ite_ne_comp_comp_le`). No Hilbert structure of
the Schatten class is used, so the result holds for every `1 ≤ p ≤ ∞` and every `q ≠ 0`.

## References

* E. Berkson, T. A. Gillespie and P. S. Muhly, *Generalized analyticity in UMD spaces*,
  Ark. Mat. 27 (1989), 1–14 (transference to unitary group actions).
* D. Potapov and F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann classes*,
  Acta Math. 207 (2011), 375–389 (spectral Schur multipliers from Fourier multipliers).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.4.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory
open scoped ENNReal NNReal Function StarRing Topology RealInnerProductSpace Real FourierTransform

namespace TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : ι → H →L[ℂ] H} {Q : κ → K →L[ℂ] K} {s : Finset ι} {t : Finset κ}

/-- The extended norm of a weighted sum of off-diagonal blocks, as an element of `S_p(K, H)`, is the
Schatten gauge of the corresponding double sum of operators. -/
private theorem enorm_sum_smul_compCompₗ {A : SchattenClass ℂ p K H} (a : ι → ℝ) (b : κ → ℝ)
    (g : ι × κ → ℂ) :
    ‖∑ ij ∈ (s ×ˢ t).filter (fun ij ↦ a ij.1 ≠ b ij.2),
        g ij • SchattenClass.compCompₗ (P ij.1) (Q ij.2) A‖ₑ =
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        (if a i ≠ b j then g (i, j) else 0) • P i ∘L A.toContinuousLinearMap ∘L Q j) := by
  rw [SchattenClass.enorm_eq_schattenGauge, ← OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    map_sum, Finset.sum_filter, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp_all [OperatorGauge.Carrier.toContinuousLinearMapL_apply]

variable (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
  (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
include hP hPo hQ hQo

variable (p) in
/-- **Two-sided orbits preserve the Schatten gauge.** Modulating each block `wᵢⱼ Pᵢ A Qⱼ` by the
phase `e((aᵢ - bⱼ) y)` does not change the extended Schatten gauge: the modulated operator is
`U(y) (∑ᵢ ∑ⱼ wᵢⱼ Pᵢ A Qⱼ) V(y)*` for the partial isometries `U(y) = ∑ᵢ e(aᵢ y) Pᵢ` and
`V(y) = ∑ⱼ e(bⱼ y) Qⱼ`, which are unitary only when `∑ᵢ Pᵢ = 1` and `∑ⱼ Qⱼ = 1`. -/
theorem schattenGauge_sum_sum_fourierChar_mul_smul_comp_comp (a : ι → ℝ) (b : κ → ℝ) (y : ℝ)
    (w : ι → κ → ℂ) (A : K →L[ℂ] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, ((𝐞 ((a i - b j) * y) : ℂ) * w i j) • P i ∘L A ∘L Q j) =
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) := by
  have hcirc (z : ℝ) : ‖(𝐞 z : ℂ)‖ ≤ 1 := (Circle.norm_coe _).le
  have hphase (u v : ℝ) : (𝐞 ((u - v) * y) : ℂ) = (𝐞 (u * y) : ℂ) * (𝐞 (-(v * y)) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
  have hinv (u v : ℝ) :
      (𝐞 (-(u * y)) : ℂ) * (𝐞 (v * y) : ℂ) * (𝐞 ((u - v) * y) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      show -(u * y) + v * y + (u - v) * y = 0 by ring, AddChar.map_zero_eq_one, Circle.coe_one]
  apply le_antisymm
  · have := schattenGauge_sum_sum_mul_smul_comp_comp_le p hP hPo hQ hQo
      (c := fun i ↦ (𝐞 (a i * y) : ℂ)) (d := fun j ↦ (𝐞 (-(b j * y)) : ℂ))
      (fun i _ ↦ hcirc _) (fun j _ ↦ hcirc _) w A
    simpa only [← hphase] using this
  · have := schattenGauge_sum_sum_mul_smul_comp_comp_le p hP hPo hQ hQo
      (c := fun i ↦ (𝐞 (-(a i * y)) : ℂ)) (d := fun j ↦ (𝐞 (b j * y) : ℂ))
      (fun i _ ↦ hcirc _) (fun j _ ↦ hcirc _) (fun i j ↦ (𝐞 ((a i - b j) * y) : ℂ) * w i j) A
    simpa only [← mul_assoc, hinv, one_mul] using this

/-- Along the two-sided orbit, the trigonometric sum of the weighted off-diagonal blocks of
`A ∈ S_p(K, H)` has the gauge of the weighted blocks themselves. -/
private theorem enorm_sum_fourierChar_mul_smul_compCompₗ (a : ι → ℝ) (b : κ → ℝ)
    (A : SchattenClass ℂ p K H) (g : ℝ → ℂ) (y : ℝ) :
    ‖∑ ij ∈ (s ×ˢ t).filter (fun ij ↦ a ij.1 ≠ b ij.2),
        ((𝐞 ⟪a ij.1 - b ij.2, y⟫ : ℂ) * g (a ij.1 - b ij.2)) •
          SchattenClass.compCompₗ (P ij.1) (Q ij.2) A‖ₑ =
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        if a i ≠ b j then g (a i - b j) • P i ∘L A.toContinuousLinearMap ∘L Q j else 0) := by
  rw [enorm_sum_smul_compCompₗ]
  calc _ = schattenGauge p (∑ i ∈ s, ∑ j ∈ t, ((𝐞 ((a i - b j) * y) : ℂ) *
        (if a i ≠ b j then g (a i - b j) else 0)) • P i ∘L A.toContinuousLinearMap ∘L Q j) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [Real.inner_apply]
        · simp
    _ = schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        (if a i ≠ b j then g (a i - b j) else 0) • P i ∘L A.toContinuousLinearMap ∘L Q j) :=
      schattenGauge_sum_sum_fourierChar_mul_smul_comp_comp p hP hPo hQ hQo a b y _ _
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          split_ifs <;> simp

/-- The transference step: the spectral Schur image of `A ∈ S_p(K, H)` is bounded by `C` times
the off-diagonal part of `A`. -/
private theorem schattenGauge_sum_sum_ite_ne_smul_comp_comp_le_mul {q : ℝ≥0∞} {m : ℝ → ℂ}
    {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : q ≠ 0) (hm : ContinuousOn m {0}ᶜ) (a : ι → ℝ) (b : κ → ℝ)
    (A : SchattenClass ℂ p K H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        if a i ≠ b j then m (a i - b j) • P i ∘L A.toContinuousLinearMap ∘L Q j else 0) ≤
      C * schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        if a i ≠ b j then P i ∘L A.toContinuousLinearMap ∘L Q j else 0) := by
  let x : ι × κ → SchattenClass ℂ p K H := fun ij ↦ SchattenClass.compCompₗ (P ij.1) (Q ij.2) A
  -- Every nonzero frequency is a point of continuity of the symbol.
  have hcont (ij : ι × κ) (hij : ij ∈ (s ×ˢ t).filter (fun ij ↦ a ij.1 ≠ b ij.2)) :
      Tendsto (fun r ↦ ⨍ ξ in Metric.ball (a ij.1 - b ij.2) r,
        ‖(m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) (x ij) -
          (m (a ij.1 - b ij.2) • ContinuousLinearMap.id ℂ _) (x ij)‖) (𝓝[>] 0) (𝓝 0) := by
    have hne : a ij.1 - b ij.2 ≠ 0 := sub_ne_zero.2 (Finset.mem_filter.1 hij).2
    have hc : ContinuousAt (fun ξ ↦ (m ξ • ContinuousLinearMap.id ℂ
        (SchattenClass ℂ p K H)) (x ij)) (a ij.1 - b ij.2) := by
      simp only [smul_apply, id_apply]
      exact (hm.continuousAt (isOpen_compl_singleton.mem_nhds hne)).smul continuousAt_const
    exact hc.tendsto_setAverage_ball_norm_sub volume
  have hα (y : ℝ) : ‖∑ ij ∈ (s ×ˢ t).filter (fun ij ↦ a ij.1 ≠ b ij.2),
      (𝐞 ⟪a ij.1 - b ij.2, y⟫ : ℂ) • x ij‖ₑ ≤ schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        if a i ≠ b j then P i ∘L A.toContinuousLinearMap ∘L Q j else 0) := by
    have := enorm_sum_fourierChar_mul_smul_compCompₗ hP hPo hQ hQo a b A (fun _ ↦ 1) y
    simp only [mul_one, one_smul] at this
    exact this.le
  have hβ (y : ℝ) : schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
      if a i ≠ b j then m (a i - b j) • P i ∘L A.toContinuousLinearMap ∘L Q j else 0) ≤
      ‖∑ ij ∈ (s ×ˢ t).filter (fun ij ↦ a ij.1 ≠ b ij.2), (𝐞 ⟪a ij.1 - b ij.2, y⟫ : ℂ) •
        (m (a ij.1 - b ij.2) • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) (x ij)‖ₑ := by
    have := enorm_sum_fourierChar_mul_smul_compCompₗ hP hPo hQ hQo a b A m y
    simp only [smul_apply, id_apply, smul_smul]
    exact this.ge
  exact h.le_mul_of_forall_enorm_sum_fourierChar_smul_le hq
    ((s ×ˢ t).filter (fun ij ↦ a ij.1 ≠ b ij.2)) (fun ij ↦ a ij.1 - b ij.2) x hcont hα hβ

/-- **Spectral Schur multipliers from Fourier multipliers.** Let `m : ℝ → ℂ` be continuous off
zero, and let `1 ≤ p ≤ ∞`. Suppose `m` has Fourier multiplier bound `C` on `L^q(ℝ; S_p(K, H))` for
an exponent `q ≠ 0` (`q = ∞` allowed). For
pairwise orthogonal projections `Pᵢ` on `H` and `Qⱼ` on `K`, labelled by real numbers `aᵢ` and
`bⱼ`, and every `A` in the Schatten class `S_p(K, H)`,
`‖∑_{aᵢ ≠ bⱼ} m(aᵢ - bⱼ) Pᵢ A Qⱼ‖_p ≤ 2 C ‖A‖_p`. -/
theorem FourierMultiplierBound.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le {q : ℝ≥0∞}
    {m : ℝ → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : q ≠ 0) (hm : ContinuousOn m {0}ᶜ) (a : ι → ℝ) (b : κ → ℝ)
    {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        if a i ≠ b j then m (a i - b j) • P i ∘L A ∘L Q j else 0) ≤
      2 * C * schattenGauge p A := by
  calc _ ≤ _ := schattenGauge_sum_sum_ite_ne_smul_comp_comp_le_mul hP hPo hQ hQo h hq hm a b
        ⟨A, by rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]; exact hA⟩
    _ ≤ C * (2 * schattenGauge p A) := by
        gcongr
        exact schattenGauge_sum_sum_ite_ne_comp_comp_le p hP hPo hQ hQo a b A
    _ = 2 * C * schattenGauge p A := by ring

end TauCeti
