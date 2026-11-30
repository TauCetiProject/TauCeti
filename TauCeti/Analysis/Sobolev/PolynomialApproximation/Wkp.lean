/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PolynomialApproximation.AveragedTaylor
public import TauCeti.Analysis.Sobolev.Wkp.AveragedTaylor
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.IteratedGradient.Contraction
import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Sobolev.Wkp.IntegrationByParts

/-!
# Averaged Taylor polynomials on `W^{k,p}(Ω)`

This file connects `TauCeti.averagedTaylorPolynomialLp` (and `TauCeti.averagedTaylorPolynomial`)
to the Sobolev spaces `TauCeti.Wkp` on an open set `Ω ⊆ EuclideanSpace ℝ ι` with an additive Haar
measure `μ`:

* `TauCeti.averagedTaylorPolynomialLp_value_eq_sum_setIntegral_fullContractL`: the weak-derivative
  form of `Q^m u` for any `u ∈ W^{m,p}(Ω)` (`1 ≤ p ≤ ∞`) when `tsupport φ ⊆ Ω`, expressing
  `Q^m u (x)` in terms of `Wkp.value m u` and
  `IteratedGradient.fullContractL j (x - y) (Wkp.iteratedGradient j _ y)`.
* `TauCeti.averagedTaylorPolynomialLp_value_eq_integral_taylorPolynomial`: when `u ∈ W^{m,p}(Ω)` is
  represented almost everywhere on `Ω` by a `C^m` function `f`, `Q^m u` coincides with the cutoff
  average of `TauCeti.taylorPolynomial m f`.
* `TauCeti.iteratedFDeriv_averagedTaylorPolynomialLp_value_of_lt`,
  `TauCeti.fullContractL_iteratedGradientChain_averagedTaylorPolynomialLp_value_of_lt`, and
  `TauCeti.iteratedFDeriv_averagedTaylorPolynomialLp_eq_zero_of_lt`: Brenner–Scott
  Proposition 4.1.17 weak-derivative commutation for `Q^m u`, in both directional-tuple and
  repeated-direction contraction forms.
* `TauCeti.norm_averagedTaylorPolynomialLp_value_le`: uniform `W^{m,p}(Ω) → L^∞(closure Ω)`
  diameter and chunkiness bound for `Q^m u` (Brenner–Scott Lemma 4.3.1).

## References

* Susanne C. Brenner and L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer (2008), Chapter 4, Proposition 4.1.17 and Lemma 4.3.1.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-! ### Weak-derivative and smooth-representative forms of `Q^m u` -/

/-- **Weak-derivative expansion of the averaged Taylor polynomial on `W^{m,p}(Ω)`.** For any
`u ∈ W^{m,p}(Ω)` (`1 ≤ p ≤ ∞`) and any `C^m` compactly supported cutoff `φ` with `tsupport φ ⊆ Ω`,
`(Q^m u)(x)` equals
`∫_Ω u * φ + ∑ j < m, ((j + 1)!)⁻¹ ∫_Ω fullContractL j (x - y) (D^{j+1} u y) * φ y ∂μ`. -/
theorem averagedTaylorPolynomialLp_value_eq_sum_setIntegral_fullContractL
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω)
    (u : Wkp μ Ω p m) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value m u) :
        EuclideanSpace ℝ ι → ℝ) x =
      ∫ y in Ω, Wkp.value m u y * φ y ∂μ +
        ∑ j : Fin m, (((j : ℕ) + 1).factorial : ℝ)⁻¹ *
          ∫ y in Ω, IteratedGradient.fullContractL j (x - y)
            (Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u) y) * φ y ∂μ := by
  let b := EuclideanSpace.basisFun ι ℝ
  rw [averagedTaylorPolynomialLp_restrict_eq_sum_setIntegral_iteratedFDeriv p hφ hsupp
    (Wkp.value m u) x, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    Finset.univ_unique, Finset.sum_singleton, Fintype.prod_empty, iteratedFDeriv_zero_apply]
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ => mul_comm _ _
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) + 1 ≤ m := j.isLt
    have hibp := Wkp.setIntegral_fullContractL_sub_mul_eq_sum_iteratedFDeriv b j
      (Wkp.toOrderL hj u) (hφ.of_le (by exact_mod_cast hj)) hsupp hΩ x
    have hval : (Wkp.value ((j : ℕ) + 1) (Wkp.toOrderL hj u) : EuclideanSpace ℝ ι → ℝ) =
        Wkp.value m u := by
      rw [Wkp.value_toOrderL]
    simp_rw [hval] at hibp
    rw [hibp]; ring

/-- **`L¹` weak-derivative expansion of the averaged Taylor polynomial on `W^{m,1}(Ω)`.** -/
theorem averagedTaylorPolynomial_value_eq_sum_setIntegral_fullContractL
    {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω) (u : Wkp μ Ω 1 m)
    (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp (Wkp.value m u) :
        EuclideanSpace ℝ ι → ℝ) x =
      ∫ y in Ω, Wkp.value m u y * φ y ∂μ +
        ∑ j : Fin m, (((j : ℕ) + 1).factorial : ℝ)⁻¹ *
          ∫ y in Ω, IteratedGradient.fullContractL j (x - y)
            (Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u) y) * φ y ∂μ := by
  rw [← averagedTaylorPolynomialLp_one]
  exact averagedTaylorPolynomialLp_value_eq_sum_setIntegral_fullContractL 1 hφ hsupp hΩ u x

/-- **Smooth-representative formula for `Q^m u`.** When `u ∈ W^{m,p}(Ω)` agrees almost everywhere
on `Ω` with a `C^m` function `f`, `(Q^m u)(x)` equals
`∫ y, taylorPolynomial m f y x * φ y ∂μ`. -/
theorem averagedTaylorPolynomialLp_value_eq_integral_taylorPolynomial
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} {φ f : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω)
    (hf : ContDiffOn ℝ m f Ω) (u : Wkp μ Ω p m)
    (hu : (Wkp.value m u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f)
    (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value m u) :
        EuclideanSpace ℝ ι → ℝ) x =
      ∫ y, taylorPolynomial m f y x * φ y ∂μ :=
  averagedTaylorPolynomialLp_restrict_eq_integral_taylorPolynomial p hφ hsupp hΩ
    (fun _y hy => hf.contDiffAt (Ω.isOpen.mem_nhds (hΩ hy))) hu x

/-- **Set-integral smooth-representative formula for `Q^m u`.** -/
theorem averagedTaylorPolynomialLp_value_eq_setIntegral_taylorPolynomial
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} {φ f : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω)
    (hf : ContDiffOn ℝ m f Ω) (u : Wkp μ Ω p m)
    (hu : (Wkp.value m u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f)
    (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value m u) :
        EuclideanSpace ℝ ι → ℝ) x =
      ∫ y in Ω, taylorPolynomial m f y x * φ y ∂μ := by
  rw [averagedTaylorPolynomialLp_value_eq_integral_taylorPolynomial p hφ hsupp hΩ hf u hu x]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun _y hy => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hΩ h)), mul_zero]

/-! ### Derivative commutation for `averagedTaylorPolynomialLp` (Brenner–Scott Prop. 4.1.17) -/

/-- **Derivative commutation for `averagedTaylorPolynomialLp` along arbitrary direction tuples.**
For `j < m`, `u ∈ W^{j+1,p}(Ω)`, and `tsupport φ ⊆ Ω`, differentiating `Q^m u` along
`v : Fin (j + 1) → EuclideanSpace ℝ ι` gives `Q^{m - j - 1} (D^{j+1}_v u)`. -/
theorem iteratedFDeriv_averagedTaylorPolynomialLp_value_of_lt
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {j m : ℕ} (hjm : j < m)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hΩ : tsupport φ ⊆ Ω) (u : Wkp μ Ω p (j + 1)) (x : EuclideanSpace ℝ ι)
    (v : Fin (j + 1) → EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ (j + 1)
      (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value (j + 1) u) :
        EuclideanSpace ℝ ι → ℝ) x v =
      (averagedTaylorPolynomialLp (μ.restrict Ω) p (m - j - 1) φ
        (hφ.of_le (by exact_mod_cast (by omega : m - j - 1 ≤ m))) hsupp
        (Wkp.iteratedLineDerivZeroL (j + 1) v u) : EuclideanSpace ℝ ι → ℝ) x := by
  let b := EuclideanSpace.basisFun ι ℝ
  have hsub : m - j - 1 + 1 = m - j := by omega
  have hlhs : (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value (j + 1) u) :
      EuclideanSpace ℝ ι → ℝ) = fun x' => ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * ∑ I : Fin r → ι, ∫ y in Ω,
          iteratedFDeriv ℝ r
            (fun z => (∏ l : Fin r, ⟪b (I l), x' - z⟫_ℝ) * φ z) y (b ∘ I) *
            Wkp.value (j + 1) u y ∂μ :=
    funext (averagedTaylorPolynomialLp_restrict_eq_sum_setIntegral_iteratedFDeriv p hφ hsupp
      (Wkp.value (j + 1) u))
  have hrhs : (averagedTaylorPolynomialLp (μ.restrict Ω) p (m - j - 1) φ
      (hφ.of_le (by exact_mod_cast (by omega : m - j - 1 ≤ m))) hsupp
      (Wkp.iteratedLineDerivZeroL (j + 1) v u) : EuclideanSpace ℝ ι → ℝ) x =
      ∑ d ∈ Finset.range (m - j), ((-1 : ℝ) ^ d / (d.factorial : ℝ)) * ∑ J : Fin d → ι,
        ∫ y in Ω, iteratedFDeriv ℝ d
          (fun z => (∏ l : Fin d, ⟪b (J l), x - z⟫_ℝ) * φ z) y (b ∘ J) *
          IteratedGradient.evalTupleL j (v ∘ Fin.rev) (Wkp.iteratedGradient j u y) ∂μ := by
    rw [averagedTaylorPolynomialLp_restrict_eq_sum_setIntegral_iteratedFDeriv p
      (hφ.of_le (by exact_mod_cast (by omega : m - j - 1 ≤ m))) hsupp
      (Wkp.iteratedLineDerivZeroL (j + 1) v u) x, hsub]
    refine Finset.sum_congr rfl fun d _ => congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
    refine integral_congr_ae ((Wkp.iteratedLineDerivZeroL_succ_ae j v u).mono fun y hy => ?_)
    dsimp only; rw [hy]
  rw [hlhs, hrhs]
  exact Wkp.iteratedFDeriv_sum_setIntegral_iteratedFDeriv b j m u hφ hsupp hΩ x v

/-- **Higher-order derivatives of `Q^m f` beyond degree `m` vanish identically.** -/
theorem iteratedFDeriv_averagedTaylorPolynomialLp_eq_zero_of_lt
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {k m : ℕ} (hmk : m < k)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (f : Lp ℝ p (μ.restrict Ω)) (x : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ k
      (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp f :
        EuclideanSpace ℝ ι → ℝ) x = 0 :=
  congrFun (iteratedFDeriv_eq_zero_of_mem_polynomialsDegLE hmk
    (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp f).property) x

/-- **Coordinate-free iterated-gradient contraction form of derivative commutation for `Q^m u`.** -/
theorem fullContractL_iteratedGradientChain_averagedTaylorPolynomialLp_value_of_lt
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {j m : ℕ} (hjm : j < m)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hΩ : tsupport φ ⊆ Ω) (u : Wkp μ Ω p (j + 1)) (x h : EuclideanSpace ℝ ι) :
    IteratedGradient.fullContractL j h
      (iteratedGradientChain
        (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value (j + 1) u) :
          EuclideanSpace ℝ ι → ℝ) j x) =
      (averagedTaylorPolynomialLp (μ.restrict Ω) p (m - j - 1) φ
        (hφ.of_le (by exact_mod_cast (by omega : m - j - 1 ≤ m))) hsupp
        ((IteratedGradient.fullContractL j h).compLp (Wkp.iteratedGradient j u)) :
        EuclideanSpace ℝ ι → ℝ) x := by
  have hcd : ContDiffAt ℝ (j + 1)
      (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value (j + 1) u) :
        EuclideanSpace ℝ ι → ℝ) x :=
    (contDiff_of_mem_polynomialsDegLE
      (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value (j + 1) u)).property
      ).contDiffAt
  rw [IteratedGradient.fullContractL_iteratedGradientChain_eq_iteratedFDerivAlong j hcd h,
    ← List.ofFn_const (j + 1) h,
    hcd.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv le_rfl,
    iteratedFDeriv_averagedTaylorPolynomialLp_value_of_lt p hjm hφ hsupp hΩ u x (fun _ => h),
    Wkp.iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp, Function.comp_def,
    IteratedGradient.evalTupleL_const]

/-! ### Uniform `W^{m,p}(Ω) → L^∞(closure Ω)` diameter and chunkiness bound -/

/-- **Uniform `W^{m,p}(Ω) → L^∞(closure Ω)` diameter and chunkiness bound for `Q^m u`**
(Brenner–Scott, Lemma 4.3.1). -/
theorem norm_averagedTaylorPolynomialLp_value_le
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω)
    {x₀ : EuclideanSpace ℝ ι} {ρ M γ : ℝ} (hρ : 0 < ρ)
    (hdiam : Metric.diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ)
    (hsupp_ball : Function.support φ ⊆ Metric.closedBall x₀ ρ)
    (hφ_bd : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ ι)),
      ‖φ y‖ ≤ M * ρ ^ (-(Fintype.card ι : ℝ)))
    (u : Wkp μ Ω p m) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι))) :
    ‖(averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value m u) :
        EuclideanSpace ℝ ι → ℝ) x‖ ≤
      M * μ.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) ^ (1 - 1 / p.toReal) *
        γ ^ ((Fintype.card ι : ℝ) / p.toReal) *
        Metric.diam (Ω : Set (EuclideanSpace ℝ ι)) ^
          (-(Fintype.card ι : ℝ) / p.toReal) *
        (‖Wkp.value m u‖ + ∑ j : Fin m, (((j : ℕ) + 1).factorial : ℝ)⁻¹ *
          Metric.diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((j : ℕ) + 1) *
          ‖Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u)‖) := by
  let d := Metric.diam (Ω : Set (EuclideanSpace ℝ ι))
  let n := Fintype.card ι
  let C : ℝ := M * μ.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) ^ (1 - 1 / p.toReal) *
    γ ^ ((n : ℝ) / p.toReal)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = n := finrank_euclideanSpace
  have hφ_bd' : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ ι)),
      ‖φ y‖ ≤ M * ρ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)) := by
    simpa only [hfin] using hφ_bd
  have h0 : ‖∫ y in Ω, Wkp.value m u y * φ y ∂μ‖ ≤
      C * d ^ (-(n : ℝ) / p.toReal) * ‖Wkp.value m u‖ := by
    simpa only [C, d, hfin] using
      Wkp.norm_setIntegral_value_mul_le_of_support_subset_closedBall hΩ_bdd m u hρ hdiam
        hsupp_ball hφ_bd'
  have hj_bound : ∀ j : Fin m,
      (((j : ℕ) + 1).factorial : ℝ)⁻¹ *
        ‖∫ y in Ω, IteratedGradient.fullContractL j (x - y)
          (Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u) y) * φ y ∂μ‖ ≤
        C * d ^ (-(n : ℝ) / p.toReal) *
          ((((j : ℕ) + 1).factorial : ℝ)⁻¹ * d ^ ((j : ℕ) + 1) *
            ‖Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u)‖) := by
    intro j
    have hstep := Wkp.norm_setIntegral_fullContractL_sub_iteratedGradient_mul_le hΩ_bdd j
      (Wkp.toOrderL j.isLt u) hx hρ hdiam hsupp_ball hφ_bd'
    rw [hfin] at hstep
    have hfac : (0 : ℝ) ≤ (((j : ℕ) + 1).factorial : ℝ)⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left hstep hfac).trans_eq ?_
    rcases (Metric.diam_nonneg (s := (Ω : Set (EuclideanSpace ℝ ι)))).eq_or_lt with hd0 | hd_pos
    · have hexp : ((j : ℕ) + 1 : ℝ) - (n : ℝ) / p.toReal ≠ 0 := by
        have hpos_j : (0 : ℝ) < ((j : ℕ) + 1 : ℝ) := by positivity
        rcases eq_or_ne n 0 with hn0 | hn0
        · simp [hn0, hpos_j.ne']
        · obtain ⟨y₀, hy₀⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
          have hnt : Nontrivial (EuclideanSpace ℝ ι) :=
            Module.nontrivial_of_finrank_pos (hfin.symm ▸ Nat.pos_of_ne_zero hn0)
          exact absurd (IsOpen.diam_pos Ω.isOpen hΩ_bdd hy₀) (by linarith)
      change (((j : ℕ) + 1).factorial : ℝ)⁻¹ *
          (C * d ^ (((j : ℕ) + 1 : ℝ) - (n : ℝ) / p.toReal) *
            ‖Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u)‖) =
          C * d ^ (-(n : ℝ) / p.toReal) *
            ((((j : ℕ) + 1).factorial : ℝ)⁻¹ * d ^ ((j : ℕ) + 1) *
              ‖Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u)‖)
      change 0 = d at hd0
      rw [← hd0, Real.zero_rpow hexp, zero_pow (Nat.succ_ne_zero _)]
      ring
    · have hrpow : d ^ (((j : ℕ) + 1 : ℝ) - (n : ℝ) / p.toReal) =
          d ^ (-(n : ℝ) / p.toReal) * d ^ ((j : ℕ) + 1) := by
        rw [← Real.rpow_natCast d ((j : ℕ) + 1), ← Real.rpow_add hd_pos]
        congr 1; push_cast; ring
      change (((j : ℕ) + 1).factorial : ℝ)⁻¹ *
          (C * d ^ (((j : ℕ) + 1 : ℝ) - (n : ℝ) / p.toReal) *
            ‖Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u)‖) =
          C * d ^ (-(n : ℝ) / p.toReal) *
            ((((j : ℕ) + 1).factorial : ℝ)⁻¹ * d ^ ((j : ℕ) + 1) *
              ‖Wkp.iteratedGradient j (Wkp.toOrderL j.isLt u)‖)
      rw [hrpow]; ring
  rw [averagedTaylorPolynomialLp_value_eq_sum_setIntegral_fullContractL p hφ hsupp hΩ u x]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add h0 ((norm_sum_le _ _).trans ?_)).trans_eq (mul_add _ _ _).symm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact hj_bound j

end TauCeti
