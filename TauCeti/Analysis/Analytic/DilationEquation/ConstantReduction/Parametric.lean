/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.DilationEquation.ConstantReduction.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Normed.Operator.CompactFamily
import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.SpecificLimits.HalfPowSucc
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Analytic parameter dependence of local constant reduction

Let `A` be a complete normed `ℂ`-algebra (for instance `Matrix (Fin n) (Fin n) ℂ`), let `q ∈ ℂ`
satisfy `‖q‖ < 1`, and let `F : ℂ × S → A` be a family of systems `Y(qz, s) = F(z, s) Y(z, s)`
depending holomorphically on `z` near `0` and on a parameter `s ∈ S`. When `C₀ = F(0, s₀)` is
invertible and nonresonant — meaning every positive-degree coefficient operator
`X ↦ q ^ m • (X * C₀) - C₀ * X` is bijective — both invertibility of `F(0, s)` and positive-degree
nonresonance hold on an open neighbourhood of `s₀`, and the normalized local gauge
`H(z, s) = ∑' n, z ^ n • cₙ(s)` with `H(0, s) = 1` and `H(q z, s) F(0, s) = F(z, s) H(z, s)` is
jointly holomorphic (and `C^ω`) on a common product `ball 0 r ×ˢ U`, invertible there with jointly
holomorphic inverse.

Cauchy estimates for the Taylor coefficients of `F(·, s)` combine with the uniform operator-norm
bound on the inverses of `constantReductionOperator q (F (0, s)) n` near `s₀`. They give a common
radius of convergence and uniform domination on compact concentric subdiscs. The manifold extension
and holomorphic pullback are developed in the `ConstantReduction.Manifold` module.

## Main results

* `TauCeti.isOpen_isUnit_and_forall_isUnit_constantReductionOperator`: openness of the locus where
  `C(s)` is invertible and every `constantReductionOperator q (C s) n` is a unit.
* `TauCeti.constantReductionFamily`: the canonical normalized gauge family `H(z, s)` defined by
  the coefficient recurrence `constantReductionFamilyCoeff`.
  `AnalyticAt.hasFPowerSeriesAt_constantReductionFamily` gives its power series at each
  analytic slice with invertible constant term and contracting dilation.
* `TauCeti.eqOn_of_comp_mul_mul_eq_mul`: fiberwise uniqueness of
  holomorphic solutions with matching initial values on a common disc.
  `Filter.Eventually.eventuallyEq_of_comp_mul_mul_eq_mul` gives the corresponding germ equality.
* `AnalyticAt.exists_differentiableOn_constantReductionFamily` and
  `AnalyticAt.exists_analyticOnNhd_constantReductionFamily`: joint holomorphy and analyticity over a
  complex normed parameter space.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §§1.1.1 and 1.1.3,
  <https://www.numdam.org/item/AIF_2000__50_4_1021_0/>.
-/

public noncomputable section

open Filter Finset Function Metric Set Topology
open scoped ENNReal

namespace TauCeti

/-! ### Openness and uniform inverse bounds for the nonresonance locus -/

section NonresonanceLocus

variable {𝕜 A S : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [TopologicalSpace S]

omit [TopologicalSpace S] in
/-- On a parameter set where `C` is bounded, the constant-reduction operators
`n ↦ constantReductionOperator q (C s) n` converge uniformly to
`-ContinuousLinearMap.mul 𝕜 A (C s)`. -/
theorem tendstoUniformlyOn_constantReductionOperator {q : 𝕜} (hq : ‖q‖ < 1)
    {C : S → A} {K : Set S} (hC : Bornology.IsBounded (C '' K)) :
    TendstoUniformlyOn (fun n s ↦ constantReductionOperator q (C s) n)
      (fun s ↦ -ContinuousLinearMap.mul 𝕜 A (C s)) atTop K := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hC
  have hlim : Tendsto
      (fun n ↦ ‖-ContinuousLinearMap.mul 𝕜 A - constantReductionOperatorCLM q n‖ * max M 0)
      atTop (𝓝 0) := by
    have hnorm := (tendsto_iff_norm_sub_tendsto_zero (E := A →L[𝕜] A →L[𝕜] A)).mp
      (tendsto_constantReductionOperatorCLM (A := A) hq)
    simpa only [zero_mul, norm_sub_rev _ (-ContinuousLinearMap.mul 𝕜 A)] using
      hnorm.mul_const (max M 0)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn s hs
  rw [dist_eq_norm, ← constantReductionOperatorCLM_apply, ← neg_apply,
    ← sub_apply]
  calc
    _ ≤ ‖-ContinuousLinearMap.mul 𝕜 A - constantReductionOperatorCLM q n‖ * ‖C s‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖-ContinuousLinearMap.mul 𝕜 A - constantReductionOperatorCLM q n‖ * max M 0 :=
      mul_le_mul_of_nonneg_left ((hM (C s) ⟨s, hs, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
    _ < ε := hn

/-- Near a parameter `s₀` where `C s₀` is a unit and every `constantReductionOperator q (C s₀) n`
is a unit, both conditions persist on a neighbourhood and the inverse operator norms admit a
common uniform bound. -/
theorem exists_nhds_isUnit_norm_inverse_constantReductionOperator_le [CompleteSpace A]
    {q : 𝕜} (hq : ‖q‖ < 1) {C : S → A} {s₀ : S} (hC_cont : ContinuousAt C s₀)
    (hC : IsUnit (C s₀)) (hres : ∀ n : ℕ, IsUnit (constantReductionOperator q (C s₀) n)) :
    ∃ U ∈ 𝓝 s₀, ∃ K : ℝ, ∀ s ∈ U, IsUnit (C s) ∧ ∀ n : ℕ,
      IsUnit (constantReductionOperator q (C s) n) ∧
        ‖Ring.inverse (constantReductionOperator q (C s) n)‖ ≤ K := by
  let T : Set 𝕜 := insert 0 (Set.range fun n : ℕ ↦ q ^ (n + 1))
  have hpow : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have hT : IsCompact T := hpow.isCompact_insert_range
  let L : 𝕜 × S → A →L[𝕜] A := fun p ↦ constantReductionOperatorCLMOfScalar p.1 (C p.2)
  have hL (t : 𝕜) : ContinuousAt L (t, s₀) :=
    (continuous_constantReductionOperatorCLMOfScalar.continuousAt.comp
      continuousAt_fst).clm_apply (hC_cont.comp continuousAt_snd)
  have hL_pow (n : ℕ) (s : S) : L (q ^ (n + 1), s) = constantReductionOperator q (C s) n := by
    simp only [L, ← constantReductionOperatorCLM_eq, constantReductionOperatorCLM_apply]
  have hL_inv : ∀ t ∈ T, (L (t, s₀)).IsInvertible := by
    intro t ht
    apply ContinuousLinearMap.isInvertible_iff_isUnit.mpr
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨n, rfl⟩
    · simpa only [L, constantReductionOperatorCLMOfScalar_zero,
        neg_apply, AlgHom.coe_Lmul] using (hC.map (AlgHom.Lmul 𝕜 A)).neg
    · exact hL_pow n s₀ ▸ hres n
  obtain ⟨U, hU, K, -, hbound⟩ :=
    hT.exists_mem_nhds_isInvertible_norm_inverse_le L s₀ (fun t _ ↦ hL t) hL_inv
  refine ⟨U ∩ {s | IsUnit (C s)}, inter_mem hU (hC_cont.eventually (Units.isOpen.mem_nhds hC)),
    K, fun s ⟨hsU, hsC⟩ ↦ ⟨hsC, fun n ↦ ?_⟩⟩
  simpa only [hL_pow, ContinuousLinearMap.isInvertible_iff_isUnit,
    ContinuousLinearMap.ringInverse_eq_inverse] using
    hbound (q ^ (n + 1)) (mem_insert_of_mem _ (mem_range_self n)) s hsU

/-- The nonresonance locus on an open set `W` where `C` is continuous — the set of parameters
`s ∈ W` for which `C s` and every `constantReductionOperator q (C s) n` are units — is open. -/
theorem isOpen_isUnit_and_forall_isUnit_constantReductionOperator [CompleteSpace A]
    {q : 𝕜} (hq : ‖q‖ < 1) {C : S → A} {W : Set S} (hW : IsOpen W) (hC : ContinuousOn C W) :
    IsOpen {s ∈ W | IsUnit (C s) ∧ ∀ n : ℕ, IsUnit (constantReductionOperator q (C s) n)} := by
  refine isOpen_iff_mem_nhds.mpr fun s₀ ⟨hsW, hC₀, hres⟩ ↦ ?_
  obtain ⟨U, hU, _, hprop⟩ := exists_nhds_isUnit_norm_inverse_constantReductionOperator_le hq
    (hC.continuousAt (hW.mem_nhds hsW)) hC₀ hres
  filter_upwards [hW.mem_nhds hsW, hU] with s hs₁ hs₂
  exact ⟨hs₁, (hprop s hs₂).1, fun n ↦ ((hprop s hs₂).2 n).1⟩

end NonresonanceLocus

/-! ### Canonical parametric constant-reduction series -/

section ParametricSeries

variable {𝕜 S S' A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- The `n`-th Taylor coefficient (in `z` at `0`) of the normalized constant-reduction gauge for
the family `F : 𝕜 × S → A` and dilation `q : 𝕜`. -/
def constantReductionFamilyCoeff (q : 𝕜) (F : 𝕜 × S → A) (n : ℕ) (s : S) : A :=
  constantReductionCoeff (fun k ↦ Ring.inverse (constantReductionOperator q (F (0, s)) k))
    (fun j ↦ PowerSeries.coeff j (taylorSeries (fun z ↦ F (z, s)) 0)) n

/-- The degree-zero coefficient of the parametric constant-reduction gauge is `1`. -/
@[simp]
theorem constantReductionFamilyCoeff_zero (q : 𝕜) (F : 𝕜 × S → A) (s : S) :
    constantReductionFamilyCoeff q F 0 s = 1 :=
  constantReductionCoeff_zero _ _

/-- The degree-`n + 1` coefficient of the parametric constant-reduction gauge satisfies the
constant-reduction recurrence at each parameter `s`. -/
theorem constantReductionFamilyCoeff_succ (q : 𝕜) (F : 𝕜 × S → A) (n : ℕ) (s : S) :
    constantReductionFamilyCoeff q F (n + 1) s =
      Ring.inverse (constantReductionOperator q (F (0, s)) n)
        (∑ j ∈ range (n + 1), PowerSeries.coeff (j + 1) (taylorSeries (fun z ↦ F (z, s)) 0) *
          constantReductionFamilyCoeff q F (n - j) s) :=
  constantReductionCoeff_succ _ _ n

/-- Pulling back the parameter commutes with forming `constantReductionFamilyCoeff`. -/
@[simp]
theorem constantReductionFamilyCoeff_comp (q : 𝕜) (F : 𝕜 × S → A) (g : S' → S) (n : ℕ)
    (s' : S') :
    constantReductionFamilyCoeff q (fun p ↦ F (p.1, g p.2)) n s' =
      constantReductionFamilyCoeff q F n (g s') :=
  (rfl)

/-- If two families agree near `(0, s)` in the `z`-variable, their gauge coefficients at `s`
agree. -/
theorem constantReductionFamilyCoeff_congr (q : 𝕜) {F G : 𝕜 × S → A} {s : S}
    (h : (fun z ↦ F (z, s)) =ᶠ[𝓝 0] fun z ↦ G (z, s)) (n : ℕ) :
    constantReductionFamilyCoeff q F n s = constantReductionFamilyCoeff q G n s := by
  simp only [constantReductionFamilyCoeff, h.self_of_nhds, taylorSeries_congr h]

/-- The canonical normalized constant-reduction gauge family attached to `F : 𝕜 × S → A` and
dilation `q : 𝕜`, evaluated via `FormalMultilinearSeries.sum` of its coefficient series. -/
def constantReductionFamily (q : 𝕜) (F : 𝕜 × S → A) (p : 𝕜 × S) : A :=
  (mkPiRingSeries 𝕜 (fun n ↦ constantReductionFamilyCoeff q F n p.2)).sum p.1

/-- Scalar-power series expansion of `TauCeti.constantReductionFamily`. -/
theorem constantReductionFamily_eq_tsum (q : 𝕜) (F : 𝕜 × S → A) (p : 𝕜 × S) :
    constantReductionFamily q F p =
      ∑' n : ℕ, p.1 ^ n • constantReductionFamilyCoeff q F n p.2 := by
  simp only [constantReductionFamily, FormalMultilinearSeries.sum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, coeff_mkPiRingSeries]

/-- At `z = 0`, the canonical constant-reduction gauge family takes the value `1`. -/
@[simp]
theorem constantReductionFamily_zero (q : 𝕜) (F : 𝕜 × S → A) (s : S) :
    constantReductionFamily q F (0, s) = 1 := by
  rw [constantReductionFamily_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Pulling back the parameter commutes with `constantReductionFamily`. -/
@[simp]
theorem constantReductionFamily_comp (q : 𝕜) (F : 𝕜 × S → A) (g : S' → S) (p : 𝕜 × S') :
    constantReductionFamily q (fun x ↦ F (x.1, g x.2)) p =
      constantReductionFamily q F (p.1, g p.2) :=
  (rfl)

/-- At a fixed parameter `s`, `constantReductionFamily` depends only on the germ of `F(·, s)`
at `0`. -/
theorem constantReductionFamily_congr (q : 𝕜) {F G : 𝕜 × S → A} {s : S}
    (h : (fun z ↦ F (z, s)) =ᶠ[𝓝 0] fun z ↦ G (z, s)) (z : 𝕜) :
    constantReductionFamily q F (z, s) = constantReductionFamily q G (z, s) := by
  simp only [constantReductionFamily]
  congr 2 with n
  exact constantReductionFamilyCoeff_congr q h n

/-- At an analytic slice with invertible constant term and contracting dilation, the gauge slice
has the power series given by its coefficient recurrence. -/
theorem _root_.AnalyticAt.hasFPowerSeriesAt_constantReductionFamily [CompleteSpace A]
    {F : 𝕜 × S → A} {s : S} {q : 𝕜} (hF : AnalyticAt 𝕜 (fun z ↦ F (z, s)) 0)
    (hC : IsUnit (F (0, s))) (hq : ‖q‖ < 1) :
    HasFPowerSeriesAt (fun z ↦ constantReductionFamily q F (z, s))
      (mkPiRingSeries 𝕜 (fun n ↦ constantReductionFamilyCoeff q F n s)) 0 := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨K, hK⟩ := bddAbove_norm_inverse_constantReductionOperator hq hC
  have hbound n : ‖Ring.inverse (constantReductionOperator q (F (0, s)) n)‖ ≤ K :=
    hK (mem_range_self n)
  have hpos := radius_pos_constantReductionCoeff p hp.radius_pos _ hbound
  have hcoeff : (fun n ↦ PowerSeries.coeff n (taylorSeries (fun z ↦ F (z, s)) 0)) = p.coeff :=
    funext hp.coeff_taylorSeries
  have hr : 0 < (mkPiRingSeries 𝕜 (fun n ↦ constantReductionFamilyCoeff q F n s)).radius := by
    simpa only [constantReductionFamilyCoeff, hcoeff] using hpos
  exact ((mkPiRingSeries 𝕜 _).hasFPowerSeriesOnBall hr).hasFPowerSeriesAt

private theorem exists_pos_norm_constantReductionFamilyCoeff_mul_pow_le
    {F : 𝕜 × S → A} {U : Set S} {q : 𝕜} {R M K : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ s ∈ U, ∀ j : ℕ, ‖PowerSeries.coeff j (taylorSeries (fun z ↦ F (z, s)) 0)‖ ≤ M / R ^ j)
    (hB : ∀ s ∈ U, ∀ k : ℕ, ‖Ring.inverse (constantReductionOperator q (F (0, s)) k)‖ ≤ K) :
    ∃ t : ℝ, 0 < t ∧ ∀ s ∈ U, ∀ n : ℕ,
      ‖constantReductionFamilyCoeff q F n s‖ * t ^ n ≤ ‖(1 : A)‖ := by
  let t : ℝ := (1 + K * M)⁻¹ * (R / 2)
  have htpos : 0 < t :=
    mul_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hK hM))) (half_pos hR)
  refine ⟨t, htpos, fun s hs n ↦
    norm_constantReductionCoeff_mul_pow_le_of_sum_le _ (hB s hs) _ (half_pos hR).le
      (fun m ↦ ?_) n⟩
  calc
    ∑ j ∈ range (m + 1),
        ‖PowerSeries.coeff (j + 1) (taylorSeries (fun z ↦ F (z, s)) 0)‖ * (R / 2) ^ (j + 1)
      ≤ ∑ j ∈ range (m + 1), (M / R ^ (j + 1)) * (R / 2) ^ (j + 1) := by
          gcongr with j _; exact ha s hs (j + 1)
    _ = M * ∑ j ∈ range (m + 1), (1 / 2 : ℝ) ^ (j + 1) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          have hhalf : (R / 2) / R = 1 / 2 := by rw [div_right_comm, div_self hR.ne']
          calc
            _ = M * ((R / 2) ^ (j + 1) / R ^ (j + 1)) := by
              rw [div_mul_eq_mul_div, mul_div_assoc]
            _ = _ := by rw [← div_pow, hhalf]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left (sum_half_pow_succ_le_one (m + 1)) hM
    _ = M := mul_one M

end ParametricSeries

/-! ### Fiberwise uniqueness on a complex disc -/

section FiberwiseUniqueness

variable {S A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Fiberwise uniqueness of holomorphic constant-reduction gauges.** Two families `H, G` that
are holomorphic in `z` on `ball 0 r`, agree at `z = 0`, and satisfy
`H(q z, s) F(0, s) = F(z, s) H(z, s)` near `0` coincide throughout `ball 0 r ×ˢ U` when each
slice `F(·, s)` is analytic at `0` and the constant-reduction operators at `F(0, s)` are injective
in every positive degree. -/
theorem eqOn_of_comp_mul_mul_eq_mul [CompleteSpace A]
    {F H G : ℂ × S → A} {r : ℝ} {U : Set S} {q : ℂ}
    (hF : ∀ s ∈ U, AnalyticAt ℂ (fun z ↦ F (z, s)) 0)
    (hH : ∀ s ∈ U, DifferentiableOn ℂ (fun z ↦ H (z, s)) (ball 0 r))
    (hG : ∀ s ∈ U, DifferentiableOn ℂ (fun z ↦ G (z, s)) (ball 0 r))
    (hres : ∀ s ∈ U, ∀ m : ℕ, 0 < m →
      Injective (fun X : A ↦ q ^ m • (X * F (0, s)) - F (0, s) * X))
    (h₀ : ∀ s ∈ U, H (0, s) = G (0, s))
    (hHeq : ∀ s ∈ U, ∀ᶠ z in 𝓝 0, H (q * z, s) * F (0, s) = F (z, s) * H (z, s))
    (hGeq : ∀ s ∈ U, ∀ᶠ z in 𝓝 0, G (q * z, s) * F (0, s) = F (z, s) * G (z, s)) :
    EqOn H G (ball (0 : ℂ) r ×ˢ U) := by
  rintro ⟨z, s⟩ ⟨hz, hs⟩
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hHa := (hH s hs).analyticOnNhd isOpen_ball
  have hGa := (hG s hs).analyticOnNhd isOpen_ball
  have hev : (fun w ↦ H (w, s)) =ᶠ[𝓝 0] fun w ↦ G (w, s) :=
    AnalyticAt.eventuallyEq_of_comp_mul_mul_eq_mul (hF s hs) (hHa 0 h0mem) (hGa 0 h0mem)
      (hres s hs) (h₀ s hs) (hHeq s hs) (hGeq s hs)
  exact hHa.eqOn_of_preconnected_of_eventuallyEq hGa (convex_ball (0 : ℂ) r).isPreconnected
    h0mem hev hz

/-- Two gauges agree near `(0, s₀)` if their slices are holomorphic on a product neighbourhood,
their initial values agree and all positive-degree coefficient operators are injective near
`s₀`, and both gauges satisfy the constant-reduction equation near `(0, s₀)`. -/
theorem _root_.Filter.Eventually.eventuallyEq_of_comp_mul_mul_eq_mul
    [TopologicalSpace S] [CompleteSpace A]
    {F H G : ℂ × S → A} {s₀ : S} {q : ℂ}
    (hF : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ (fun z ↦ F (z, s)) 0)
    (hH : ∀ᶠ p in 𝓝 ((0 : ℂ), s₀), DifferentiableAt ℂ (fun z ↦ H (z, p.2)) p.1)
    (hG : ∀ᶠ p in 𝓝 ((0 : ℂ), s₀), DifferentiableAt ℂ (fun z ↦ G (z, p.2)) p.1)
    (hres : ∀ᶠ s in 𝓝 s₀, ∀ m : ℕ, 0 < m →
      Injective (fun X : A ↦ q ^ m • (X * F (0, s)) - F (0, s) * X))
    (h₀ : ∀ᶠ s in 𝓝 s₀, H (0, s) = G (0, s))
    (hHeq : ∀ᶠ p in 𝓝 ((0 : ℂ), s₀), H (q * p.1, p.2) * F (0, p.2) = F p * H p)
    (hGeq : ∀ᶠ p in 𝓝 ((0 : ℂ), s₀), G (q * p.1, p.2) * F (0, p.2) = F p * G p) :
    H =ᶠ[𝓝 ((0 : ℂ), s₀)] G := by
  have hp := hH.and (hG.and (hHeq.and hGeq))
  rw [nhds_prod_eq] at hp
  obtain ⟨r, hr, U, hU, hprop⟩ := Metric.eventually_nhds_prod_iff.mp hp
  obtain ⟨V, hV, hVopen, hs₀⟩ := _root_.mem_nhds_iff.mp (hU.and (hF.and (hres.and h₀)))
  have hs {z : ℂ} {s : S} (hz : z ∈ ball 0 r) (hs : s ∈ V) :=
    hprop (Metric.mem_ball.mp hz) (hV hs).1
  refine eventually_nhds_iff.mpr ⟨ball (0 : ℂ) r ×ˢ V, ?_, isOpen_ball.prod hVopen,
    mem_ball_self hr, hs₀⟩
  exact eqOn_of_comp_mul_mul_eq_mul (fun _ hs ↦ (hV hs).2.1)
    (fun _ hs' _ hz ↦ (hs hz hs').1.differentiableWithinAt)
    (fun _ hs' _ hz ↦ (hs hz hs').2.1.differentiableWithinAt)
    (fun _ hs ↦ (hV hs).2.2.1) (fun _ hs ↦ (hV hs).2.2.2)
    (fun _ hs' ↦ Filter.Eventually.mono (ball_mem_nhds 0 hr) fun _ hz ↦ (hs hz hs').2.2.1)
    (fun _ hs' ↦ Filter.Eventually.mono (ball_mem_nhds 0 hr) fun _ hz ↦ (hs hz hs').2.2.2)

end FiberwiseUniqueness

/-! ### Parametric constant reduction on a complex normed space -/

section NormedSpace

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem differentiableOn_constantReductionFamilyCoeff
    {F : ℂ × E → A} {R : ℝ} {U : Set E} {q : ℂ} (hR : 0 < R) (hU : IsOpen U)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R ×ˢ U))
    (hres : ∀ s ∈ U, ∀ k : ℕ, IsUnit (constantReductionOperator q (F (0, s)) k)) (n : ℕ) :
    DifferentiableOn ℂ (constantReductionFamilyCoeff q F n) U := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have hzero : constantReductionFamilyCoeff q F 0 = fun _ ↦ 1 :=
        funext (constantReductionFamilyCoeff_zero q F)
      rw [hzero]
      exact differentiableOn_const 1
    have hF0 : DifferentiableOn ℂ (fun s ↦ F (0, s)) U := fun s hs ↦
      ((hF (0, s) ⟨mem_ball_self hR, hs⟩).curry_right.differentiableAt).differentiableWithinAt
    have hinv : DifferentiableOn ℂ
        (fun s ↦ Ring.inverse (constantReductionOperator q (F (0, s)) n)) U := by
      intro s hs
      have hT : DifferentiableAt ℂ (fun s ↦ constantReductionOperator q (F (0, s)) n) s := by
        simpa only [Function.comp_def, constantReductionOperatorCLM_apply] using
          (constantReductionOperatorCLM q n).differentiableAt.comp s
            ((hF0 s hs).differentiableAt (hU.mem_nhds hs))
      exact ((analyticAt_inverse (hres s hs n).unit).differentiableAt.comp s
        hT).differentiableWithinAt
    have hsum : DifferentiableOn ℂ (fun s ↦ ∑ j ∈ range (n + 1),
        PowerSeries.coeff (j + 1) (taylorSeries (fun z ↦ F (z, s)) 0) *
          constantReductionFamilyCoeff q F (n - j) s) U := by
      refine DifferentiableOn.fun_sum fun j _ ↦ ?_
      have hcoeff : DifferentiableOn ℂ
          (fun s ↦ PowerSeries.coeff (j + 1) (taylorSeries (fun z ↦ F (z, s)) 0)) U :=
        fun s hs ↦ by
          have hswap : AnalyticAt ℂ (fun p : E × ℂ ↦ F (p.2, p.1)) (s, 0) :=
            (hF (0, s) ⟨mem_ball_self hR, hs⟩).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
          exact (hswap.curry_left_coeff_taylorSeries_snd (j + 1)).differentiableAt
            |>.differentiableWithinAt
      exact hcoeff.mul (ih (n - j) (Nat.lt_succ_of_le (Nat.sub_le n j)))
    exact (hinv.clm_apply hsum).congr fun s _ ↦ constantReductionFamilyCoeff_succ q F n s

private theorem differentiableOn_constantReductionFamily_of_bound
    {F : ℂ × E → A} {U : Set E} {q : ℂ} {t : ℝ} (hU : IsOpen U) (ht : 0 < t)
    (hdiff : ∀ n : ℕ, DifferentiableOn ℂ (constantReductionFamilyCoeff q F n) U)
    (hbound : ∀ s ∈ U, ∀ n : ℕ, ‖constantReductionFamilyCoeff q F n s‖ * t ^ n ≤ ‖(1 : A)‖) :
    DifferentiableOn ℂ (constantReductionFamily q F) (ball (0 : ℂ) t ×ˢ U) := by
  intro ⟨z₀, s₀⟩ ⟨hz₀, hs₀⟩
  let r₁ : ℝ := (‖z₀‖ + t) / 2
  have hz₀_lt : ‖z₀‖ < r₁ := by dsimp [r₁]; linarith [mem_ball_zero_iff.mp hz₀]
  have hr₁_lt : r₁ < t := by dsimp [r₁]; linarith [mem_ball_zero_iff.mp hz₀]
  have : 0 ≤ r₁ := (norm_nonneg z₀).trans hz₀_lt.le
  have hsumm : Summable (fun n : ℕ ↦ ‖(1 : A)‖ * (r₁ / t) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one ht).mpr hr₁_lt)).mul_left _
  let S_part : ℕ → ℂ × E → A :=
    fun N p ↦ ∑ n ∈ range N, p.1 ^ n • constantReductionFamilyCoeff q F n p.2
  have htend : TendstoUniformlyOn S_part (constantReductionFamily q F) atTop
      (ball (0 : ℂ) r₁ ×ˢ U) := by
    have hseries : constantReductionFamily q F =
        fun p ↦ ∑' n : ℕ, p.1 ^ n • constantReductionFamilyCoeff q F n p.2 :=
      funext (constantReductionFamily_eq_tsum q F)
    rw [hseries]
    refine tendstoUniformlyOn_tsum_nat hsumm fun n ⟨z, s⟩ ⟨hz, hs⟩ ↦ ?_
    have hr₁_eq : r₁ ^ n = t ^ n * (r₁ / t) ^ n := by
      rw [← mul_pow, mul_div_cancel₀ _ ht.ne']
    rw [norm_smul, norm_pow]
    calc
      ‖z‖ ^ n * ‖constantReductionFamilyCoeff q F n s‖
        ≤ r₁ ^ n * ‖constantReductionFamilyCoeff q F n s‖ := by
            gcongr; exact (mem_ball_zero_iff.mp hz).le
      _ = (‖constantReductionFamilyCoeff q F n s‖ * t ^ n) * (r₁ / t) ^ n := by
            rw [hr₁_eq]; ring
      _ ≤ ‖(1 : A)‖ * (r₁ / t) ^ n := by gcongr; exact hbound s hs n
  have hpart : ∀ N : ℕ, DifferentiableOn ℂ (S_part N) (ball (0 : ℂ) r₁ ×ˢ U) := fun N ↦
    DifferentiableOn.fun_sum fun n _ ↦ ((differentiable_fst.pow n).differentiableOn).smul
      ((hdiff n).comp (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := E)).differentiableOn
        (s := ball (0 : ℂ) r₁ ×ˢ U) fun _ hp ↦ hp.2)
  have hd := htend.differentiableOn (Eventually.of_forall hpart) (isOpen_ball.prod hU)
  exact (hd.differentiableAt ((isOpen_ball.prod hU).mem_nhds
    ⟨mem_ball_zero_iff.mpr hz₀_lt, hs₀⟩)).differentiableWithinAt

private theorem hasFPowerSeriesOnBall_constantReductionFamily_slice
    {F : ℂ × S → A} {q : ℂ} {t : ℝ} (ht : 0 < t) {s : S}
    (hbound : ∀ n : ℕ, ‖constantReductionFamilyCoeff q F n s‖ * t ^ n ≤ ‖(1 : A)‖) :
    HasFPowerSeriesOnBall (fun z ↦ constantReductionFamily q F (z, s))
      (mkPiRingSeries ℂ (fun n ↦ constantReductionFamilyCoeff q F n s)) 0
      (ENNReal.ofReal t) := by
  let u := mkPiRingSeries ℂ (fun n ↦ constantReductionFamilyCoeff q F n s)
  have hrad : ENNReal.ofReal t ≤ u.radius := by
    exact le_radius_mkPiRingSeries_of_bound _ ht.le hbound
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  exact (u.hasFPowerSeriesOnBall (lt_of_lt_of_le hpos hrad)).mono hpos hrad

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem constantReductionFamily_mul_eq_on_ball
    {F : ℂ × S → A} {q : ℂ} {R t : ℝ} (hq : ‖q‖ < 1) (hR : 0 < R) (ht : 0 < t)
    {s : S} (hFz : AnalyticOnNhd ℂ (fun z ↦ F (z, s)) (ball 0 R))
    (hres : ∀ k : ℕ, IsUnit (constantReductionOperator q (F (0, s)) k))
    (hbound : ∀ n : ℕ, ‖constantReductionFamilyCoeff q F n s‖ * t ^ n ≤ ‖(1 : A)‖) :
    ∀ z ∈ ball (0 : ℂ) (min R t),
      constantReductionFamily q F (q * z, s) * F (0, s) =
        F (z, s) * constantReductionFamily q F (z, s) := by
  have huOn := hasFPowerSeriesOnBall_constantReductionFamily_slice ht hbound
  have hHa : AnalyticOnNhd ℂ (fun z ↦ constantReductionFamily q F (z, s)) (ball 0 t) :=
    fun z hz ↦ huOn.analyticOnNhd z (by simpa only [Metric.eball_ofReal] using hz)
  have heq : (fun z ↦ constantReductionFamily q F (q * z, s) * F (0, s)) =ᶠ[𝓝 0]
      fun z ↦ F (z, s) * constantReductionFamily q F (z, s) := by
    obtain ⟨p, hp⟩ := hFz 0 (mem_ball_self hR)
    have hcoeff_eq : (fun j ↦ PowerSeries.coeff j (taylorSeries (fun z ↦ F (z, s)) 0)) =
        p.coeff := funext hp.coeff_taylorSeries
    have huAt : HasFPowerSeriesAt (fun z ↦ constantReductionFamily q F (z, s))
        (mkPiRingSeries ℂ (constantReductionCoeff
          (fun k ↦ Ring.inverse (constantReductionOperator q (F (0, s)) k)) p.coeff)) 0 := by
      simpa only [constantReductionFamilyCoeff, hcoeff_eq] using huOn.hasFPowerSeriesAt
    exact hp.eventually_comp_mul_mul_eq_mul_of_constantReductionCoeff hres huAt
  have hmin : 0 < min R t := lt_min hR ht
  have hLHS : AnalyticOnNhd ℂ (fun z ↦ constantReductionFamily q F (q * z, s) * F (0, s))
      (ball 0 (min R t)) := fun z hz ↦ by
    have hqz : q * z ∈ ball (0 : ℂ) t := by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hq.le).trans_lt
        ((mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _))
    exact ((hHa (q * z) hqz).comp (analyticAt_const.mul analyticAt_id)).mul analyticAt_const
  have hRHS : AnalyticOnNhd ℂ (fun z ↦ F (z, s) * constantReductionFamily q F (z, s))
      (ball 0 (min R t)) := fun z hz ↦
    (hFz z (ball_subset_ball (min_le_left _ _) hz)).mul
      (hHa z (ball_subset_ball (min_le_right _ _) hz))
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS
    (convex_ball (0 : ℂ) (min R t)).isPreconnected (mem_ball_self hmin) heq

private theorem exists_differentiableOn_constantReductionFamily_of_analyticOnNhd
    {F : ℂ × E → A} {s₀ : E} {q : ℂ} {R : ℝ} {V : Set E}
    (hR : 0 < R) (hV : IsOpen V) (hsV : s₀ ∈ V) (hq : ‖q‖ < 1)
    (hFaV : AnalyticOnNhd ℂ F (ball (0 : ℂ) R ×ˢ V))
    (hFb : ∀ z ∈ ball (0 : ℂ) R, ∀ s ∈ V, ‖F (z, s)‖ ≤ ‖F (0, s₀)‖ + 1)
    {K : ℝ} (hK : ∀ s ∈ V, ∀ k : ℕ,
      IsUnit (constantReductionOperator q (F (0, s)) k) ∧
        ‖Ring.inverse (constantReductionOperator q (F (0, s)) k)‖ ≤ K) :
    ∃ r > 0, ∃ U ⊆ V, IsOpen U ∧ s₀ ∈ U ∧
      DifferentiableOn ℂ (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      DifferentiableOn ℂ (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U,
        constantReductionFamily q F (q * z, s) * F (0, s) =
          F (z, s) * constantReductionFamily q F (z, s)) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U, IsUnit (constantReductionFamily q F (z, s))) := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans ((hK s₀ hsV 0).2)
  have hF_slice (s : E) (hs : s ∈ V) :
      DifferentiableOn ℂ (fun z ↦ F (z, s)) (ball 0 R) := fun z hz ↦
    (hFaV (z, s) ⟨hz, hs⟩).curry_left.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hbound⟩ := exists_pos_norm_constantReductionFamilyCoeff_mul_pow_le hR
    (by positivity : 0 ≤ ‖F (0, s₀)‖ + 1) hK₀
    (fun s hs ↦ (hF_slice s hs).norm_coeff_taylorSeries_le_of_forall_mem_ball_norm_le hR
      (fun z hz ↦ hFb z hz s hs))
    (fun s hs k ↦ (hK s hs k).2)
  have hHdiff := differentiableOn_constantReductionFamily_of_bound hV ht
    (differentiableOn_constantReductionFamilyCoeff hR hV hFaV fun s hs k ↦ (hK s hs k).1)
    hbound
  have hcont : ContinuousAt (constantReductionFamily q F) (0, s₀) :=
    (hHdiff.differentiableAt ((isOpen_ball.prod hV).mem_nhds ⟨mem_ball_self ht, hsV⟩)).continuousAt
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont.eventually (Units.isOpen.mem_nhds (by simp)))
  let r := min r₀ (min R t)
  let U := V ∩ ball s₀ r₀
  have hr : 0 < r := lt_min hr₀ (lt_min hR ht)
  have hU : IsOpen U := hV.inter isOpen_ball
  have hsub : ball (0 : ℂ) r ×ˢ U ⊆ ball (0 : ℂ) t ×ˢ V :=
    Set.prod_mono (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))) inter_subset_left
  have hsub₀ : ball (0 : ℂ) r ×ˢ U ⊆ ball ((0 : ℂ), s₀) r₀ :=
    (Set.prod_mono (ball_subset_ball (min_le_left _ _)) Set.inter_subset_right).trans_eq
      (ball_prod_same 0 s₀ r₀)
  have hHdiff' := hHdiff.mono hsub
  have hHunit : ∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U, IsUnit (constantReductionFamily q F (z, s)) :=
    fun z hz s hs ↦ hr₀_sub (z, s) (hsub₀ ⟨hz, hs⟩)
  refine ⟨r, hr, U, inter_subset_left, hU, ⟨hsV, mem_ball_self hr₀⟩, hHdiff', fun p hp ↦ ?_,
    fun z hz s hs ↦ ?_, hHunit⟩
  · have hda := hHdiff'.differentiableAt ((isOpen_ball.prod hU).mem_nhds hp)
    exact ((analyticAt_inverse (hHunit p.1 hp.1 p.2 hp.2).unit).differentiableAt.comp
      p hda).differentiableWithinAt
  · have hFz : AnalyticOnNhd ℂ (fun w ↦ F (w, s)) (ball 0 R) := fun w hw ↦
      (hFaV (w, s) ⟨hw, hs.1⟩).curry_left
    exact constantReductionFamily_mul_eq_on_ball hq hR ht hFz (fun k ↦ (hK s hs.1 k).1)
      (fun n ↦ hbound s hs.1 n) z (ball_subset_ball (min_le_right r₀ (min R t)) hz)

/-- **Analytic parameter dependence of local constant reduction (normed parameter space).**
If `F : ℂ × E → A` is analytic at `(0, s₀)`, `F(0, s₀)` is a unit, `‖q‖ < 1`, and the
positive-degree constant-reduction operators at `F(0, s₀)` are bijective, then on a common
product `ball 0 r ×ˢ U`, `constantReductionFamily q F` is jointly holomorphic, invertible with
jointly holomorphic inverse, equal to `1` at `z = 0`, and solves
`H(q z, s) * F(0, s) = F(z, s) * H(z, s)`. -/
theorem _root_.AnalyticAt.exists_differentiableOn_constantReductionFamily
    {F : ℂ × E → A} {s₀ : E} {q : ℂ}
    (hF : AnalyticAt ℂ F (0, s₀)) (hC : IsUnit (F (0, s₀))) (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m → Bijective (fun X : A ↦ q ^ m • (X * F (0, s₀)) - F (0, s₀) * X)) :
    ∃ r > 0, ∃ U : Set E, IsOpen U ∧ s₀ ∈ U ∧
      DifferentiableOn ℂ (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      DifferentiableOn ℂ (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U,
        constantReductionFamily q F (q * z, s) * F (0, s) =
          F (z, s) * constantReductionFamily q F (z, s)) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U, IsUnit (constantReductionFamily q F (z, s))) := by
  have hres₀ := forall_isUnit_constantReductionOperator_iff_bijective.mpr hres
  have hF0_cont : ContinuousAt (fun s ↦ F (0, s)) s₀ := hF.curry_right.continuousAt
  obtain ⟨U₁, hU₁, K, hK⟩ :=
    exists_nhds_isUnit_norm_inverse_constantReductionOperator_le hq hF0_cont hC hres₀
  have hloc := hF.eventually_analyticAt.and
    (hF.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖F (0, s₀)‖)))
  rw [Metric.eventually_nhds_iff_ball] at hloc
  obtain ⟨R, hR, hball⟩ := hloc
  obtain ⟨W, hW_sub, hW_open, hsW⟩ := _root_.mem_nhds_iff.mp hU₁
  have hsub : ball (0 : ℂ) R ×ˢ (W ∩ ball s₀ R) ⊆ ball ((0 : ℂ), s₀) R :=
    (Set.prod_mono Set.Subset.rfl Set.inter_subset_right).trans_eq (ball_prod_same 0 s₀ R)
  obtain ⟨r, hr, U, -, hU, hsU, hH, hHinv, heq, hunit⟩ :=
    exists_differentiableOn_constantReductionFamily_of_analyticOnNhd hR
      (hW_open.inter isOpen_ball) ⟨hsW, mem_ball_self hR⟩ hq
      (fun p hp ↦ (hball p (hsub hp)).1)
      (fun z hz s hs ↦ (hball (z, s) (hsub ⟨hz, hs⟩)).2.le)
      (fun s hs k ↦ ((hK s (hW_sub hs.1)).2 k))
  exact ⟨r, hr, U, hU, hsU, hH, hHinv, heq, hunit⟩

/-- **Joint analyticity on finite-dimensional normed parameter spaces.** Under the hypotheses of
`AnalyticAt.exists_differentiableOn_constantReductionFamily`, when `E` is finite-dimensional, both
`constantReductionFamily q F` and its inverse are jointly analytic (`AnalyticOnNhd`) on
`ball 0 r ×ˢ U`. -/
theorem _root_.AnalyticAt.exists_analyticOnNhd_constantReductionFamily [FiniteDimensional ℂ E]
    {F : ℂ × E → A} {s₀ : E} {q : ℂ}
    (hF : AnalyticAt ℂ F (0, s₀)) (hC : IsUnit (F (0, s₀))) (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m → Bijective (fun X : A ↦ q ^ m • (X * F (0, s₀)) - F (0, s₀) * X)) :
    ∃ r > 0, ∃ U : Set E, IsOpen U ∧ s₀ ∈ U ∧
      AnalyticOnNhd ℂ (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      AnalyticOnNhd ℂ (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U,
        constantReductionFamily q F (q * z, s) * F (0, s) =
          F (z, s) * constantReductionFamily q F (z, s)) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U, IsUnit (constantReductionFamily q F (z, s))) := by
  obtain ⟨r, hr, U, hU, hs₀, hH, hHinv, heq, hunit⟩ :=
    hF.exists_differentiableOn_constantReductionFamily hC hq hres
  exact ⟨r, hr, U, hU, hs₀, hH.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod hU),
    hHinv.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod hU), heq, hunit⟩

end NormedSpace

end TauCeti
