/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Analysis.Analytic.DilationEquation.ConstantReduction.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import TauCeti.Analysis.Calculus.IteratedFDeriv.Parametric
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Geometry.Manifold.Complex.Analytic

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
holomorphic inverse, and natural under holomorphic pullback in `s`.

The proof works in charts over a finite-dimensional complex normed space, where Cauchy estimates
for the Taylor coefficients of `F(·, s)` combine with the uniform operator-norm bound on the
inverses of `constantReductionOperator q (F (0, s)) n` near `s₀` to yield a common positive radius
of convergence and uniform domination on compact concentric subdiscs.

## Main results

* `TauCeti.isOpen_isUnit_and_forall_isUnit_constantReductionOperator`: openness of the locus where
  `C(s)` is invertible and every `constantReductionOperator q (C s) n` is a unit.
* `TauCeti.constantReductionFamily`: the canonical normalized gauge family `H(z, s)` defined by
  the coefficient recurrence `constantReductionFamilyCoeff`.
* `TauCeti.eqOn_of_differentiableOn_comp_mul_mul_eq_mul`: fiberwise uniqueness of normalized
  holomorphic solutions on a common disc.
* `TauCeti.exists_differentiableOn_constantReductionFamily` and
  `TauCeti.exists_analyticOnNhd_constantReductionFamily`: joint holomorphy and analyticity over a
  complex normed parameter space.
* `TauCeti.exists_mdifferentiableOn_constantReductionFamily`: joint holomorphy (`MDifferentiableOn`
  and `ContMDiffOn _ _ ω`) and unitness over a finite-dimensional complex manifold.
* `TauCeti.eventuallyEq_comp_prodMap_of_mdifferentiableAt`: naturality of the normalized gauge
  under holomorphic pullback in the parameter.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §§1.1.1 and 1.1.3,
  <https://www.numdam.org/item/AIF_2000__50_4_1021_0/>.
-/

public noncomputable section

open Filter Finset Function Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

/-! ### Openness and uniform inverse bounds for the nonresonance locus -/

section NonresonanceLocus

variable {𝕜 A S : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [TopologicalSpace S]

/-- The degree-`n + 1` constant-reduction operator is a unit iff it is bijective. -/
theorem isUnit_constantReductionOperator_iff_bijective [CompleteSpace A] (q : 𝕜) (C : A) (n : ℕ) :
    IsUnit (constantReductionOperator q C n) ↔
      Bijective (fun X : A ↦ q ^ (n + 1) • (X * C) - C * X) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.trans ?_
  have hfun : ⇑(constantReductionOperator q C n) =
      fun X : A ↦ q ^ (n + 1) • (X * C) - C * X :=
    funext fun X ↦ constantReductionOperator_apply q C X n
  rw [hfun]

private def constantReductionOperatorCLM (q : 𝕜) (n : ℕ) : A →L[𝕜] (A →L[𝕜] A) :=
  q ^ (n + 1) • (ContinuousLinearMap.mul 𝕜 A).flip - ContinuousLinearMap.mul 𝕜 A

private theorem constantReductionOperatorCLM_apply (q : 𝕜) (n : ℕ) (C : A) :
    constantReductionOperatorCLM q n C = constantReductionOperator q C n := by
  ext X
  simp [constantReductionOperatorCLM, constantReductionOperator_apply,
    ContinuousLinearMap.mul_apply']

/-- On a compact parameter set where `C` is continuous, the constant-reduction operators
`n ↦ constantReductionOperator q (C s) n` converge uniformly to
`-ContinuousLinearMap.mul 𝕜 A (C s)`. -/
theorem tendstoUniformlyOn_constantReductionOperator {q : 𝕜} (hq : ‖q‖ < 1)
    {C : S → A} {K : Set S} (hK : IsCompact K) (hC : ContinuousOn C K) :
    TendstoUniformlyOn (fun n s ↦ constantReductionOperator q (C s) n)
      (fun s ↦ -ContinuousLinearMap.mul 𝕜 A (C s)) atTop K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hC
  have hpow : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) *
      (‖(ContinuousLinearMap.mul 𝕜 A).flip‖ * M)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (tendsto_add_atTop_nat 1)).mul_const (‖(ContinuousLinearMap.mul 𝕜 A).flip‖ * M)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn s hs
  have hdiff : -ContinuousLinearMap.mul 𝕜 A (C s) - constantReductionOperator q (C s) n =
      -(q ^ (n + 1) • (ContinuousLinearMap.mul 𝕜 A).flip (C s)) := by
    ext X
    simp [constantReductionOperator_apply, ContinuousLinearMap.mul_apply', sub_eq_add_neg,
      add_left_comm, add_comm]
  rw [dist_eq_norm, hdiff, norm_neg, norm_smul, norm_pow]
  calc
    ‖q‖ ^ (n + 1) * ‖(ContinuousLinearMap.mul 𝕜 A).flip (C s)‖
      ≤ ‖q‖ ^ (n + 1) * (‖(ContinuousLinearMap.mul 𝕜 A).flip‖ * ‖C s‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ ‖q‖ ^ (n + 1) * (‖(ContinuousLinearMap.mul 𝕜 A).flip‖ * M) := by gcongr; exact hM s hs
    _ < ε := hn

omit [TopologicalSpace S] in
private theorem dist_constantReductionOperator_lt
    {q : 𝕜} {C : S → A} {s₀ s : S} {δ : ℝ} {n : ℕ}
    (h1 : ‖C s‖ ≤ ‖C s₀‖ + 1)
    (h2 : dist (ContinuousLinearMap.mul 𝕜 A (C s)) (ContinuousLinearMap.mul 𝕜 A (C s₀)) < δ / 2)
    (h3 : ‖q‖ ^ (n + 1) * (‖(ContinuousLinearMap.mul 𝕜 A).flip‖ * (‖C s₀‖ + 1)) < δ / 2) :
    dist (constantReductionOperator q (C s) n) (-ContinuousLinearMap.mul 𝕜 A (C s₀)) < δ := by
  have hdiff : constantReductionOperator q (C s) n - (-ContinuousLinearMap.mul 𝕜 A (C s₀)) =
      q ^ (n + 1) • (ContinuousLinearMap.mul 𝕜 A).flip (C s) -
        (ContinuousLinearMap.mul 𝕜 A (C s) - ContinuousLinearMap.mul 𝕜 A (C s₀)) := by
    ext X
    simp [constantReductionOperator_apply, ContinuousLinearMap.mul_apply']
    abel
  rw [dist_eq_norm, hdiff]
  calc
    ‖q ^ (n + 1) • (ContinuousLinearMap.mul 𝕜 A).flip (C s) -
        (ContinuousLinearMap.mul 𝕜 A (C s) - ContinuousLinearMap.mul 𝕜 A (C s₀))‖
      ≤ ‖q ^ (n + 1) • (ContinuousLinearMap.mul 𝕜 A).flip (C s)‖ +
          ‖ContinuousLinearMap.mul 𝕜 A (C s) - ContinuousLinearMap.mul 𝕜 A (C s₀)‖ :=
        norm_sub_le _ _
    _ ≤ ‖q‖ ^ (n + 1) * (‖(ContinuousLinearMap.mul 𝕜 A).flip‖ * (‖C s₀‖ + 1)) +
          dist (ContinuousLinearMap.mul 𝕜 A (C s)) (ContinuousLinearMap.mul 𝕜 A (C s₀)) := by
        rw [norm_smul, norm_pow, dist_eq_norm]
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    _ < δ / 2 + δ / 2 := add_lt_add h3 h2
    _ = δ := add_halves δ

private theorem exists_nhds_tail_constantReductionOperator_le [CompleteSpace A]
    {q : 𝕜} (hq : ‖q‖ < 1) {C : S → A} {s₀ : S} (hC_cont : ContinuousAt C s₀)
    (hC : IsUnit (C s₀)) :
    ∃ U ∈ 𝓝 s₀, ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ U, IsUnit (C s) ∧ ∀ n ≥ N,
      IsUnit (constantReductionOperator q (C s) n) ∧
        ‖Ring.inverse (constantReductionOperator q (C s) n)‖ ≤ K := by
  let L₀ : A →L[𝕜] A := -ContinuousLinearMap.mul 𝕜 A (C s₀)
  have hL₀ : IsUnit L₀ := by
    refine (ContinuousLinearMap.isUnit_iff_bijective.mpr ?_).neg
    have hcoe : ⇑(ContinuousLinearMap.mul 𝕜 A (C s₀)) = (C s₀ * ·) :=
      funext (ContinuousLinearMap.mul_apply' 𝕜 A (C s₀))
    rw [hcoe]
    exact IsUnit.isUnit_iff_mulLeft_bijective.mp hC
  have hinv_cont : ContinuousAt (fun T : A →L[𝕜] A ↦ ‖Ring.inverse T‖) L₀ := by
    simpa only [IsUnit.unit_spec] using (NormedRing.inverse_continuousAt hL₀.unit).norm
  have hinv : ∀ᶠ T in 𝓝 L₀, IsUnit T ∧ ‖Ring.inverse T‖ ≤ ‖Ring.inverse L₀‖ + 1 :=
    Filter.Eventually.and (Units.isOpen.mem_nhds hL₀)
      ((hinv_cont.eventually (gt_mem_nhds (lt_add_one ‖Ring.inverse L₀‖))).mono fun _ h ↦ h.le)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hinv
  have hLcont : ContinuousAt (fun s ↦ ContinuousLinearMap.mul 𝕜 A (C s)) s₀ :=
    (ContinuousLinearMap.mul 𝕜 A).continuous.continuousAt.comp hC_cont
  have hU₁ : ∀ᶠ s in 𝓝 s₀, IsUnit (C s) ∧ ‖C s‖ ≤ ‖C s₀‖ + 1 ∧
      dist (ContinuousLinearMap.mul 𝕜 A (C s)) (ContinuousLinearMap.mul 𝕜 A (C s₀)) < δ / 2 :=
    Filter.Eventually.and (hC_cont.eventually (Units.isOpen.mem_nhds hC))
      (Filter.Eventually.and
        ((hC_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖C s₀‖))).mono fun _ h ↦ h.le)
        (Metric.tendsto_nhds.mp hLcont (δ / 2) (half_pos hδpos)))
  have hpow : Tendsto (fun n : ℕ ↦
      ‖q‖ ^ (n + 1) * (‖(ContinuousLinearMap.mul 𝕜 A).flip‖ * (‖C s₀‖ + 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (tendsto_add_atTop_nat 1)).mul_const
        (‖(ContinuousLinearMap.mul 𝕜 A).flip‖ * (‖C s₀‖ + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds (half_pos hδpos)))
  exact ⟨_, hU₁, N, ‖Ring.inverse L₀‖ + 1, by positivity, fun s hs ↦ ⟨hs.1, fun n hn ↦
    hδ _ (dist_constantReductionOperator_lt hs.2.1 hs.2.2 (hN n hn))⟩⟩

/-- Near a parameter `s₀` where `C s₀` is a unit and every `constantReductionOperator q (C s₀) n`
is a unit, both conditions persist on a neighbourhood and the inverse operator norms admit a
common uniform bound. -/
theorem exists_nhds_isUnit_norm_inverse_constantReductionOperator_le [CompleteSpace A]
    {q : 𝕜} (hq : ‖q‖ < 1) {C : S → A} {s₀ : S} (hC_cont : ContinuousAt C s₀)
    (hC : IsUnit (C s₀)) (hres : ∀ n : ℕ, IsUnit (constantReductionOperator q (C s₀) n)) :
    ∃ U ∈ 𝓝 s₀, ∃ K : ℝ, ∀ s ∈ U, IsUnit (C s) ∧ ∀ n : ℕ,
      IsUnit (constantReductionOperator q (C s) n) ∧
        ‖Ring.inverse (constantReductionOperator q (C s) n)‖ ≤ K := by
  obtain ⟨U₀, hU₀, N, K₀, _, htail⟩ := exists_nhds_tail_constantReductionOperator_le hq hC_cont hC
  let fsup : ℕ → ℝ := fun k ↦ ‖Ring.inverse (constantReductionOperator q (C s₀) k)‖ + 1
  let K : ℝ := max K₀ (∑ k ∈ range N, fsup k)
  have hhead : ∀ n ∈ range N, ∀ᶠ s in 𝓝 s₀, IsUnit (constantReductionOperator q (C s) n) ∧
      ‖Ring.inverse (constantReductionOperator q (C s) n)‖ ≤ fsup n := by
    intro n _
    have hcont : ContinuousAt (fun s ↦ constantReductionOperator q (C s) n) s₀ := by
      simpa only [Function.comp_def, constantReductionOperatorCLM_apply] using
        (constantReductionOperatorCLM q n).continuous.continuousAt.comp hC_cont
    have hinv0 : ContinuousAt (fun T : A →L[𝕜] A ↦ ‖Ring.inverse T‖)
        (constantReductionOperator q (C s₀) n) := by
      simpa only [IsUnit.unit_spec] using (NormedRing.inverse_continuousAt (hres n).unit).norm
    exact Filter.Eventually.and (hcont.eventually (Units.isOpen.mem_nhds (hres n)))
      (((hinv0.comp (f := fun s ↦ constantReductionOperator q (C s) n) hcont).eventually
        (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le)
  have hfin : ∀ᶠ s in 𝓝 s₀, ∀ n ∈ range N, IsUnit (constantReductionOperator q (C s) n) ∧
      ‖Ring.inverse (constantReductionOperator q (C s) n)‖ ≤ fsup n :=
    (eventually_all_finset (range N)).mpr hhead
  refine ⟨U₀ ∩ {s | ∀ n ∈ range N, IsUnit (constantReductionOperator q (C s) n) ∧
      ‖Ring.inverse (constantReductionOperator q (C s) n)‖ ≤ fsup n},
    inter_mem hU₀ hfin, K, fun s ⟨hs₀, hs₁⟩ ↦ ⟨(htail s hs₀).1, fun n ↦ ?_⟩⟩
  by_cases hn : n < N
  · obtain ⟨hu, hb⟩ := hs₁ n (mem_range.mpr hn)
    exact ⟨hu, hb.trans ((Finset.single_le_sum (fun _ _ ↦ by positivity)
      (mem_range.mpr hn)).trans (le_max_right _ _))⟩
  · obtain ⟨hu, hb⟩ := (htail s hs₀).2 n (not_lt.mp hn)
    exact ⟨hu, hb.trans (le_max_left _ _)⟩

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

/-! ### Canonical parametric constant-reduction series and fiberwise uniqueness -/

section ParametricSeries

variable {S S' A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The `n`-th Taylor coefficient (in `z` at `0`) of the normalized constant-reduction gauge for
the family `F : ℂ × S → A` and dilation `q : ℂ`. -/
def constantReductionFamilyCoeff (q : ℂ) (F : ℂ × S → A) (n : ℕ) (s : S) : A :=
  constantReductionCoeff (fun k ↦ Ring.inverse (constantReductionOperator q (F (0, s)) k))
    (fun j ↦ PowerSeries.coeff j (taylorSeries (fun z ↦ F (z, s)) 0)) n

/-- The degree-zero coefficient of the parametric constant-reduction gauge is `1`. -/
@[simp]
theorem constantReductionFamilyCoeff_zero (q : ℂ) (F : ℂ × S → A) (s : S) :
    constantReductionFamilyCoeff q F 0 s = 1 :=
  constantReductionCoeff_zero _ _

/-- The degree-`n + 1` coefficient of the parametric constant-reduction gauge satisfies the
constant-reduction recurrence at each parameter `s`. -/
theorem constantReductionFamilyCoeff_succ (q : ℂ) (F : ℂ × S → A) (n : ℕ) (s : S) :
    constantReductionFamilyCoeff q F (n + 1) s =
      Ring.inverse (constantReductionOperator q (F (0, s)) n)
        (∑ j ∈ range (n + 1), PowerSeries.coeff (j + 1) (taylorSeries (fun z ↦ F (z, s)) 0) *
          constantReductionFamilyCoeff q F (n - j) s) :=
  constantReductionCoeff_succ _ _ n

/-- Pulling back the parameter commutes with forming `constantReductionFamilyCoeff`. -/
@[simp]
theorem constantReductionFamilyCoeff_comp (q : ℂ) (F : ℂ × S → A) (g : S' → S) (n : ℕ)
    (s' : S') :
    constantReductionFamilyCoeff q (fun p ↦ F (p.1, g p.2)) n s' =
      constantReductionFamilyCoeff q F n (g s') :=
  (rfl)

/-- If two families agree near `(0, s)` in the `z`-variable, their gauge coefficients at `s`
agree. -/
theorem constantReductionFamilyCoeff_congr (q : ℂ) {F G : ℂ × S → A} {s : S}
    (h : (fun z ↦ F (z, s)) =ᶠ[𝓝 0] fun z ↦ G (z, s)) (n : ℕ) :
    constantReductionFamilyCoeff q F n s = constantReductionFamilyCoeff q G n s := by
  simp only [constantReductionFamilyCoeff, h.self_of_nhds, taylorSeries_congr h]

/-- The canonical normalized constant-reduction gauge family `H(z, s) = ∑' n, z ^ n • cₙ(s)`
attached to `F : ℂ × S → A` and dilation `q : ℂ`. -/
def constantReductionFamily (q : ℂ) (F : ℂ × S → A) (p : ℂ × S) : A :=
  ∑' n : ℕ, p.1 ^ n • constantReductionFamilyCoeff q F n p.2

/-- Unfolding of `TauCeti.constantReductionFamily`. -/
theorem constantReductionFamily_def (q : ℂ) (F : ℂ × S → A) (p : ℂ × S) :
    constantReductionFamily q F p = ∑' n : ℕ, p.1 ^ n • constantReductionFamilyCoeff q F n p.2 :=
  (rfl)

/-- At `z = 0`, the canonical constant-reduction gauge family takes the value `1`. -/
@[simp]
theorem constantReductionFamily_zero (q : ℂ) (F : ℂ × S → A) (s : S) :
    constantReductionFamily q F (0, s) = 1 := by
  rw [constantReductionFamily_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Pulling back the parameter commutes with `constantReductionFamily`. -/
@[simp]
theorem constantReductionFamily_comp (q : ℂ) (F : ℂ × S → A) (g : S' → S) (p : ℂ × S') :
    constantReductionFamily q (fun x ↦ F (x.1, g x.2)) p =
      constantReductionFamily q F (p.1, g p.2) :=
  (rfl)

/-- At a fixed parameter `s`, `constantReductionFamily` depends only on the germ of `F(·, s)`
at `0`. -/
theorem constantReductionFamily_congr (q : ℂ) {F G : ℂ × S → A} {s : S}
    (h : (fun z ↦ F (z, s)) =ᶠ[𝓝 0] fun z ↦ G (z, s)) (z : ℂ) :
    constantReductionFamily q F (z, s) = constantReductionFamily q G (z, s) := by
  simp only [constantReductionFamily_def]
  congr 1 with n
  rw [constantReductionFamilyCoeff_congr q h n]

/-- At a fixed parameter `s`, `constantReductionFamily q F (z, s)` is the sum of the one-variable
power series `mkPiRingSeries ℂ (fun n ↦ constantReductionFamilyCoeff q F n s)`. -/
theorem mkPiRingSeries_constantReductionFamilyCoeff_sum (q : ℂ) (F : ℂ × S → A) (z : ℂ) (s : S) :
    (mkPiRingSeries ℂ (fun n ↦ constantReductionFamilyCoeff q F n s)).sum z =
      constantReductionFamily q F (z, s) := by
  simp only [FormalMultilinearSeries.sum, mkPiRingSeries_apply_pi, prod_const, Finset.card_univ,
    Fintype.card_fin, constantReductionFamily_def]

/-- **Fiberwise uniqueness of holomorphic constant-reduction gauges.** Two families `H, G` that
are holomorphic in `z` on `ball 0 r`, agree at `z = 0`, and satisfy
`H(q z, s) F(0, s) = F(z, s) H(z, s)` on `ball 0 r` coincide throughout `ball 0 r ×ˢ U` when the
constant-reduction operators at `F(0, s)` are injective in every positive degree. -/
theorem eqOn_of_differentiableOn_comp_mul_mul_eq_mul [CompleteSpace A]
    {F H G : ℂ × S → A} {r : ℝ} {U : Set S} {q : ℂ}
    (hF : ∀ s ∈ U, DifferentiableOn ℂ (fun z ↦ F (z, s)) (ball 0 r))
    (hH : ∀ s ∈ U, DifferentiableOn ℂ (fun z ↦ H (z, s)) (ball 0 r))
    (hG : ∀ s ∈ U, DifferentiableOn ℂ (fun z ↦ G (z, s)) (ball 0 r))
    (hres : ∀ s ∈ U, ∀ m : ℕ, 0 < m →
      Injective (fun X : A ↦ q ^ m • (X * F (0, s)) - F (0, s) * X))
    (h₀ : ∀ s ∈ U, H (0, s) = G (0, s))
    (hHeq : ∀ s ∈ U, ∀ z ∈ ball 0 r, H (q * z, s) * F (0, s) = F (z, s) * H (z, s))
    (hGeq : ∀ s ∈ U, ∀ z ∈ ball 0 r, G (q * z, s) * F (0, s) = F (z, s) * G (z, s)) :
    EqOn H G (ball (0 : ℂ) r ×ˢ U) := by
  rintro ⟨z, s⟩ ⟨hz, hs⟩
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hFa := (hF s hs).analyticOnNhd isOpen_ball
  have hHa := (hH s hs).analyticOnNhd isOpen_ball
  have hGa := (hG s hs).analyticOnNhd isOpen_ball
  have hnhds : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) r := isOpen_ball.mem_nhds h0mem
  have hev : (fun w ↦ H (w, s)) =ᶠ[𝓝 0] fun w ↦ G (w, s) :=
    AnalyticAt.eventuallyEq_of_comp_mul_mul_eq_mul (hFa 0 h0mem) (hHa 0 h0mem) (hGa 0 h0mem)
      (hres s hs) (h₀ s hs)
      (hnhds.mono fun w hw ↦ hHeq s hs w hw)
      (hnhds.mono fun w hw ↦ hGeq s hs w hw)
  exact hHa.eqOn_of_preconnected_of_eventuallyEq hGa (convex_ball (0 : ℂ) r).isPreconnected
    h0mem hev hz

private theorem norm_constantReductionFamilyCoeff_mul_pow_le
    {F : ℂ × S → A} {U : Set S} {q : ℂ} {R M K : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ s ∈ U, ∀ j : ℕ, ‖PowerSeries.coeff j (taylorSeries (fun z ↦ F (z, s)) 0)‖ ≤ M / R ^ j)
    (hB : ∀ s ∈ U, ∀ k : ℕ, ‖Ring.inverse (constantReductionOperator q (F (0, s)) k)‖ ≤ K) :
    ∃ t : ℝ, 0 < t ∧ ∀ s ∈ U, ∀ n : ℕ,
      ‖constantReductionFamilyCoeff q F n s‖ * t ^ n ≤ ‖(1 : A)‖ := by
  let t : ℝ≥0 := ⟨(1 + K * M)⁻¹ * (R / 2),
    mul_nonneg (inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg hK hM))) (half_pos hR).le⟩
  have htpos : 0 < (t : ℝ) :=
    mul_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hK hM))) (half_pos hR)
  refine ⟨t, htpos, fun s hs n ↦
    norm_constantReductionCoeff_mul_pow_le _ (hB s hs) _ t (fun m ↦ ?_) n⟩
  calc
    K * ∑ j ∈ range (m + 1),
        ‖PowerSeries.coeff (j + 1) (taylorSeries (fun z ↦ F (z, s)) 0)‖ * (t : ℝ) ^ (j + 1)
      ≤ K * ∑ j ∈ range (m + 1), (M / R ^ (j + 1)) * (t : ℝ) ^ (j + 1) := by
          gcongr with j _; exact ha s hs (j + 1)
    _ = K * M * ∑ j ∈ range (m + 1), (1 + K * M)⁻¹ ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) := by
          simp_rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          have htval : (t : ℝ) = (1 + K * M)⁻¹ * (R / 2) := rfl
          have hRne : R ≠ 0 := hR.ne'
          rw [htval, mul_pow, div_pow, div_pow]; field_simp [hRne]; simp
    _ ≤ K * M * ∑ j ∈ range (m + 1), (1 + K * M)⁻¹ * (1 / 2 : ℝ) ^ (j + 1) := by
          gcongr with j _
          have hle1 : (1 + K * M)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hK hM))
          rw [pow_succ']
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hle1)
    _ = (K * M / (1 + K * M)) * ∑ j ∈ range (m + 1), (1 / 2 : ℝ) ^ (j + 1) := by
          rw [← mul_sum]; ring
    _ ≤ 1 * 1 := by
          gcongr
          · exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
          · have hgeom : ∑ j ∈ range (m + 1), (1 / 2 : ℝ) ^ (j + 1) =
                1 - (1 / 2 : ℝ) ^ (m + 1) := by
              induction m with
              | zero => norm_num
              | succ m ihm => rw [sum_range_succ, ihm]; ring
            linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (m + 1)]
    _ = 1 := one_mul 1

end ParametricSeries

/-! ### Parametric constant reduction on a complex normed space -/

section NormedSpace

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem differentiableOn_coeff_taylorSeries_of_analyticOnNhd
    {F : ℂ × E → A} {R : ℝ} {V : Set E} (hR : 0 < R) (hV : IsOpen V)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R ×ˢ V)) (j : ℕ) :
    DifferentiableOn ℂ (fun s ↦ PowerSeries.coeff j (taylorSeries (fun z ↦ F (z, s)) 0)) V := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hswap : ∀ s ∈ V, ContDiffAt ℂ ω (uncurry fun s z ↦ F (z, s)) (s, 0) := fun s hs ↦
    (hF (0, s) ⟨h0, hs⟩).contDiffAt.comp (s, 0) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hiter : DifferentiableOn ℂ (fun s ↦ iteratedFDeriv ℂ j (fun z ↦ F (z, s)) 0) V :=
    fun s hs ↦ ((ContDiffAt.iteratedFDeriv (hswap s hs) contDiffAt_const
      (le_top : (1 : ℕ∞ω) + j ≤ ω)).differentiableAt one_ne_zero).differentiableWithinAt
  have hcoeff : EqOn (fun s ↦ PowerSeries.coeff j (taylorSeries (fun z ↦ F (z, s)) 0))
      (fun s ↦ (j.factorial : ℂ)⁻¹ •
        ContinuousMultilinearMap.apply ℂ (fun _ : Fin j ↦ ℂ) A (fun _ ↦ 1)
          (iteratedFDeriv ℂ j (fun z ↦ F (z, s)) 0)) V := by
    intro s hs
    have hFz : AnalyticAt ℂ (fun z ↦ F (z, s)) 0 :=
      (hF (0, s) ⟨h0, hs⟩).comp₂ analyticAt_id analyticAt_const
    dsimp only
    rw [hFz.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv, iteratedDeriv_eq_iteratedFDeriv]
    rfl
  refine DifferentiableOn.congr (fun s hs ↦ ?_) hcoeff
  have happ : Differentiable ℂ
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin j ↦ ℂ) A (fun _ ↦ 1)) :=
    ContinuousLinearMap.differentiable _
  exact ((happ.differentiableAt.comp s
    ((hiter s hs).differentiableAt (hV.mem_nhds hs))).const_smul
    (j.factorial : ℂ)⁻¹).differentiableWithinAt

private theorem norm_coeff_taylorSeries_le_of_analyticOnNhd
    {F : ℂ × E → A} {R M : ℝ} {V : Set E} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R ×ˢ V))
    (hM : ∀ z ∈ ball (0 : ℂ) R, ∀ s ∈ V, ‖F (z, s)‖ ≤ M) (s : E) (hs : s ∈ V) (j : ℕ) :
    ‖PowerSeries.coeff j (taylorSeries (fun z ↦ F (z, s)) 0)‖ ≤ M / R ^ j := by
  have hFz : AnalyticOnNhd ℂ (fun z ↦ F (z, s)) (ball 0 R) := fun z hz ↦
    (hF (z, s) ⟨hz, hs⟩).comp₂ analyticAt_id analyticAt_const
  have ha0 : AnalyticAt ℂ (fun z ↦ F (z, s)) 0 := hFz 0 (mem_ball_self hR)
  have hle := hFz.differentiableOn.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le hR
    (fun z hz ↦ hM z hz s hs) j
  rw [ha0.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv, norm_smul, norm_inv,
    Complex.norm_natCast]
  calc
    (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j (fun z ↦ F (z, s)) 0‖
      ≤ (j.factorial : ℝ)⁻¹ * (j.factorial * M / R ^ j) := by gcongr
    _ = M / R ^ j := by field_simp

private theorem differentiableOn_constantReductionFamilyCoeff
    {F : ℂ × E → A} {R : ℝ} {U : Set E} {q : ℂ} (hR : 0 < R) (hU : IsOpen U)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R ×ˢ U))
    (hres : ∀ s ∈ U, ∀ k : ℕ, IsUnit (constantReductionOperator q (F (0, s)) k)) (n : ℕ) :
    DifferentiableOn ℂ (constantReductionFamilyCoeff q F n) U := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [show constantReductionFamilyCoeff q F 0 = fun _ ↦ 1 from
        funext (constantReductionFamilyCoeff_zero q F)]
      exact differentiableOn_const 1
    have hF0 : DifferentiableOn ℂ (fun s ↦ F (0, s)) U := fun s hs ↦
      ((hF (0, s) ⟨mem_ball_self hR, hs⟩).differentiableAt.comp s
        ((differentiableAt_const 0).prodMk differentiableAt_id)).differentiableWithinAt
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
      exact (differentiableOn_coeff_taylorSeries_of_analyticOnNhd hR hU hF (j + 1)).mul
        (ih (n - j) (Nat.lt_succ_of_le (Nat.sub_le n j)))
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
    refine tendstoUniformlyOn_tsum_nat hsumm fun n ⟨z, s⟩ ⟨hz, hs⟩ ↦ ?_
    have hr₁_eq : r₁ ^ n = t ^ n * (r₁ / t) ^ n := by
      dsimp only [r₁]; rw [div_pow, div_pow, mul_div_cancel₀ _ (pow_ne_zero n ht.ne'), ← div_pow]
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
    rw [ENNReal.ofReal_eq_coe_nnreal ht.le]
    refine FormalMultilinearSeries.le_radius_of_bound u ‖(1 : A)‖ fun n ↦ ?_
    rw [norm_mkPiRingSeries]; exact hbound n
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  exact ((u.hasFPowerSeriesOnBall (lt_of_lt_of_le hpos hrad)).mono hpos hrad).congr
    (fun w _ ↦ mkPiRingSeries_constantReductionFamilyCoeff_sum q F w s)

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
    fun z hz ↦ huOn.analyticOnNhd z (by simpa [Metric.mem_eball, edist_zero_right,
      ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff ht] using mem_ball_zero_iff.mp hz)
  have heq : (fun z ↦ constantReductionFamily q F (q * z, s) * F (0, s)) =ᶠ[𝓝 0]
      fun z ↦ F (z, s) * constantReductionFamily q F (z, s) := by
    obtain ⟨p, hp⟩ := hFz 0 (mem_ball_self hR)
    refine (hp.eventually_comp_mul_mul_eq_mul_iff huOn.hasFPowerSeriesAt q).mpr ⟨?_, fun n ↦ ?_⟩
    · simp only [constantReductionFamily_zero, Commute.one_left]
    · simp only [coeff_mkPiRingSeries, constantReductionFamilyCoeff_succ,
        ← constantReductionOperator_apply]
      rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hres n), one_apply_eq_self]
      simp_rw [hp.coeff_taylorSeries]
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
  obtain ⟨t, ht, hbound⟩ := norm_constantReductionFamilyCoeff_mul_pow_le hR
    (by positivity : 0 ≤ ‖F (0, s₀)‖ + 1) hK₀
    (fun s hs j ↦ norm_coeff_taylorSeries_le_of_analyticOnNhd hR hFaV hFb s hs j)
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
  have hsub₀ : ball (0 : ℂ) r ×ˢ U ⊆ ball ((0 : ℂ), s₀) r₀ := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_zero_right] using
        (mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _), mem_ball.mp hs.2⟩
  have hHdiff' := hHdiff.mono hsub
  have hHunit : ∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U, IsUnit (constantReductionFamily q F (z, s)) :=
    fun z hz s hs ↦ hr₀_sub (z, s) (hsub₀ ⟨hz, hs⟩)
  refine ⟨r, hr, U, inter_subset_left, hU, ⟨hsV, mem_ball_self hr₀⟩, hHdiff', fun p hp ↦ ?_,
    fun z hz s hs ↦ ?_, hHunit⟩
  · have hda := hHdiff'.differentiableAt ((isOpen_ball.prod hU).mem_nhds hp)
    exact ((analyticAt_inverse (hHunit p.1 hp.1 p.2 hp.2).unit).differentiableAt.comp
      p hda).differentiableWithinAt
  · have hFz : AnalyticOnNhd ℂ (fun w ↦ F (w, s)) (ball 0 R) := fun w hw ↦
      (hFaV (w, s) ⟨hw, hs.1⟩).comp₂ analyticAt_id analyticAt_const
    exact constantReductionFamily_mul_eq_on_ball hq hR ht hFz (fun k ↦ (hK s hs.1 k).1)
      (fun n ↦ hbound s hs.1 n) z (ball_subset_ball (min_le_right r₀ (min R t)) hz)

/-- **Analytic parameter dependence of local constant reduction (normed parameter space).**
If `F : ℂ × E → A` is analytic at `(0, s₀)`, `F(0, s₀)` is a unit, `‖q‖ < 1`, and the
positive-degree constant-reduction operators at `F(0, s₀)` are bijective, then on a common
product `ball 0 r ×ˢ U`, `constantReductionFamily q F` is jointly holomorphic, invertible with
jointly holomorphic inverse, equal to `1` at `z = 0`, and solves
`H(q z, s) * F(0, s) = F(z, s) * H(z, s)`. -/
theorem exists_differentiableOn_constantReductionFamily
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
  have hres₀ : ∀ n : ℕ, IsUnit (constantReductionOperator q (F (0, s₀)) n) := fun n ↦
    (isUnit_constantReductionOperator_iff_bijective q (F (0, s₀)) n).mpr
      (hres (n + 1) (Nat.succ_pos n))
  have hF0_cont : ContinuousAt (fun s ↦ F (0, s)) s₀ :=
    hF.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨U₁, hU₁, K, hK⟩ :=
    exists_nhds_isUnit_norm_inverse_constantReductionOperator_le hq hF0_cont hC hres₀
  have hloc := hF.eventually_analyticAt.and
    (hF.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖F (0, s₀)‖)))
  rw [Metric.eventually_nhds_iff_ball] at hloc
  obtain ⟨R, hR, hball⟩ := hloc
  obtain ⟨W, hW_sub, hW_open, hsW⟩ := _root_.mem_nhds_iff.mp hU₁
  have hsub : ball (0 : ℂ) R ×ˢ (W ∩ ball s₀ R) ⊆ ball ((0 : ℂ), s₀) R := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_zero_right] using mem_ball_zero_iff.mp hz, mem_ball.mp hs.2⟩
  obtain ⟨r, hr, U, -, hU, hsU, hH, hHinv, heq, hunit⟩ :=
    exists_differentiableOn_constantReductionFamily_of_analyticOnNhd hR
      (hW_open.inter isOpen_ball) ⟨hsW, mem_ball_self hR⟩ hq
      (fun p hp ↦ (hball p (hsub hp)).1)
      (fun z hz s hs ↦ (hball (z, s) (hsub ⟨hz, hs⟩)).2.le)
      (fun s hs k ↦ ((hK s (hW_sub hs.1)).2 k))
  exact ⟨r, hr, U, hU, hsU, hH, hHinv, heq, hunit⟩

/-- **Joint analyticity on finite-dimensional normed parameter spaces.** Under the hypotheses of
`exists_differentiableOn_constantReductionFamily`, when `E` is finite-dimensional, both
`constantReductionFamily q F` and its inverse are jointly analytic (`AnalyticOnNhd`) on
`ball 0 r ×ˢ U`. -/
theorem exists_analyticOnNhd_constantReductionFamily [FiniteDimensional ℂ E]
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
    exists_differentiableOn_constantReductionFamily hF hC hq hres
  exact ⟨r, hr, U, hU, hs₀, hH.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod hU),
    hHinv.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod hU), heq, hunit⟩

end NormedSpace

/-! ### Complex manifolds and naturality under holomorphic pullback -/

section Manifold

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℂ E H_M} [I.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_M S] [IsManifold I 1 S]

private theorem exists_differentiableOn_constantReductionFamily_in_chart
    {F : ℂ × S → A} {s₀ : S} {q : ℂ}
    (hF : ∀ᶠ p in 𝓝 ((0 : ℂ), s₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) F p)
    (hC : IsUnit (F (0, s₀))) (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m → Bijective (fun X : A ↦ q ^ m • (X * F (0, s₀)) - F (0, s₀) * X)) :
    ∃ r > 0, ∃ V : Set E, IsOpen V ∧ extChartAt I s₀ s₀ ∈ V ∧
      DifferentiableOn ℂ (constantReductionFamily q
        (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))) (ball (0 : ℂ) r ×ˢ V) ∧
      DifferentiableOn ℂ (Ring.inverse ∘ constantReductionFamily q
        (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))) (ball (0 : ℂ) r ×ˢ V) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ V,
        constantReductionFamily q (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))
            (q * z, x) * F (0, (extChartAt I s₀).symm x) =
          F (z, (extChartAt I s₀).symm x) *
            constantReductionFamily q (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))
              (z, x)) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ V,
        IsUnit (constantReductionFamily q
          (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2)) (z, x))) := by
  let e := extChartAt I s₀
  have hnhds := hF.and ((continuous_snd.tendsto ((0 : ℂ), s₀)).eventually
    (extChartAt_source_mem_nhds (I := I) s₀))
  rw [nhds_prod_eq] at hnhds
  obtain ⟨R, hR, pa, hpa, hprop⟩ := Metric.eventually_nhds_prod_iff.mp hnhds
  obtain ⟨W, hW_sub, hW_open, hsW⟩ := _root_.mem_nhds_iff.mp hpa
  have hW_src : W ⊆ e.source := fun s hs ↦
    (hprop (Metric.mem_ball.mp (mem_ball_self hR)) (hW_sub hs)).2
  have hsub : ball (0 : ℂ) R ×ˢ W ⊆ (extChartAt (𝓘(ℂ).prod I) ((0 : ℂ), s₀)).source :=
    fun _ hp ↦ by simpa [extChartAt_prod, e] using hW_src hp.2
  have himgW : extChartAt (𝓘(ℂ).prod I) ((0 : ℂ), s₀) '' (ball (0 : ℂ) R ×ˢ W) =
      ball (0 : ℂ) R ×ˢ (e '' W) := by
    ext ⟨z, x⟩
    simp only [extChartAt_prod, PartialEquiv.prod_coe, Set.mem_image, mem_prod, Prod.exists,
      Prod.mk.injEq, extChartAt_self_apply, modelWithCornersSelf_coe, id_eq]
    exact ⟨fun ⟨_, s, ⟨hz, hs⟩, rfl, h⟩ ↦ ⟨hz, s, hs, h⟩,
      fun ⟨hz, s, hs, h⟩ ↦ ⟨z, s, ⟨hz, hs⟩, rfl, h⟩⟩
  have hsymm : extChartAt 𝓘(ℂ, A) (0 : A) ∘ F ∘
      (extChartAt (𝓘(ℂ).prod I) ((0 : ℂ), s₀)).symm =
      fun p : ℂ × E ↦ F (p.1, e.symm p.2) := by
    ext ⟨z, x⟩
    simp only [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe_symm,
      extChartAt_self_apply, modelWithCornersSelf_coe, id_eq]
    simp [e]
  have hdiff_chart : DifferentiableOn ℂ (fun p : ℂ × E ↦ F (p.1, e.symm p.2))
      (ball (0 : ℂ) R ×ˢ (e '' W)) := by
    rw [← hsymm, ← himgW]
    exact (mdifferentiableOn_iff_of_subset_source' hsub (fun _ _ ↦ by simp)).mp
      fun p hp ↦ (hprop (Metric.mem_ball.mp hp.1) (hW_sub hp.2)).1.mdifferentiableWithinAt
  have heW_eq : e '' W = e.target ∩ e.symm ⁻¹' W := by
    ext x
    exact ⟨fun ⟨s, hs, hx⟩ ↦ hx ▸ ⟨e.map_source (hW_src hs),
        by rw [Set.mem_preimage, e.left_inv (hW_src hs)]; exact hs⟩,
      fun ⟨h1, h2⟩ ↦ ⟨e.symm x, h2, e.right_inv h1⟩⟩
  have heW_open : IsOpen (e '' W) := by
    rw [heW_eq]
    exact (continuousOn_extChartAt_symm s₀).isOpen_inter_preimage
      (isOpen_extChartAt_target s₀) hW_open
  have hF_an : AnalyticAt ℂ (fun p : ℂ × E ↦ F (p.1, e.symm p.2)) (0, e s₀) :=
    (hdiff_chart.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod heW_open))
      (0, e s₀) ⟨mem_ball_self hR, mem_image_of_mem e hsW⟩
  exact exists_differentiableOn_constantReductionFamily hF_an
    (by simpa [e.left_inv (mem_extChartAt_source s₀)] using hC) hq
    (by simpa [e.left_inv (mem_extChartAt_source s₀)] using hres)

/-- **Analytic parameter dependence of local constant reduction (complex manifold parameter
space).**
If `F : ℂ × S → A` is holomorphic near `(0, s₀)` on `ℂ × S` where `S` is a complex manifold,
`F(0, s₀)` is a unit, `‖q‖ < 1`, and the positive-degree constant-reduction operators at `F(0, s₀)`
are bijective, then on a common product `ball 0 r ×ˢ U`, `constantReductionFamily q F` is jointly
holomorphic (`MDifferentiableOn` and `ContMDiffOn _ _ ω`), invertible with jointly holomorphic
inverse, equal to `1` at `z = 0`, and solves `H(q z, s) * F(0, s) = F(z, s) * H(z, s)`. -/
theorem exists_mdifferentiableOn_constantReductionFamily
    {F : ℂ × S → A} {s₀ : S} {q : ℂ}
    (hF : ∀ᶠ p in 𝓝 ((0 : ℂ), s₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) F p)
    (hC : IsUnit (F (0, s₀))) (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m → Bijective (fun X : A ↦ q ^ m • (X * F (0, s₀)) - F (0, s₀) * X)) :
    ∃ r > 0, ∃ U : Set S, IsOpen U ∧ s₀ ∈ U ∧
      MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
        (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      ContMDiffOn (𝓘(ℂ).prod I) 𝓘(ℂ, A) ω
        (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
        (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      ContMDiffOn (𝓘(ℂ).prod I) 𝓘(ℂ, A) ω
        (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U,
        constantReductionFamily q F (q * z, s) * F (0, s) =
          F (z, s) * constantReductionFamily q F (z, s)) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U, IsUnit (constantReductionFamily q F (z, s))) := by
  let e := extChartAt I s₀
  obtain ⟨r, hr, V, hV_open, hxV, hH_chart, hHinv_chart, heq_chart, hunit_chart⟩ :=
    exists_differentiableOn_constantReductionFamily_in_chart hF hC hq hres
  let U := e.source ∩ e ⁻¹' (V ∩ e.target)
  have hU_open : IsOpen U := (continuousOn_extChartAt s₀).isOpen_inter_preimage
    (isOpen_extChartAt_source s₀) (hV_open.inter (isOpen_extChartAt_target s₀))
  have hU_sub : ball (0 : ℂ) r ×ˢ U ⊆ (extChartAt (𝓘(ℂ).prod I) ((0 : ℂ), s₀)).source :=
    fun _ hp ↦ by simpa [extChartAt_prod, e] using hp.2.1
  have himgU : extChartAt (𝓘(ℂ).prod I) ((0 : ℂ), s₀) '' (ball (0 : ℂ) r ×ˢ U) =
      ball (0 : ℂ) r ×ˢ (V ∩ e.target) := by
    ext ⟨z, x⟩
    simp only [extChartAt_prod, PartialEquiv.prod_coe, Set.mem_image, mem_prod, Prod.exists,
      Prod.mk.injEq, extChartAt_self_apply, modelWithCornersSelf_coe, id_eq]
    refine ⟨fun ⟨_, _, ⟨hz, _, hsV⟩, rfl, h⟩ ↦ ⟨hz, h ▸ hsV⟩, fun ⟨hz, hxV, hxt⟩ ↦
      ⟨z, e.symm x, ⟨hz, e.map_target hxt, ?_⟩, rfl, e.right_inv hxt⟩⟩
    dsimp only [e]; simp only [Set.mem_preimage, Set.mem_inter_iff, (extChartAt I s₀).right_inv hxt]
    exact ⟨hxV, hxt⟩
  have hsymm : ∀ (G : ℂ × S → A),
      extChartAt 𝓘(ℂ, A) (0 : A) ∘ G ∘ (extChartAt (𝓘(ℂ).prod I) ((0 : ℂ), s₀)).symm =
        fun p : ℂ × E ↦ G (p.1, e.symm p.2) := by
    intro G
    ext ⟨z, x⟩
    simp only [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe_symm,
      extChartAt_self_apply, modelWithCornersSelf_coe, id_eq]
    simp [e]
  have hH_mdiff : MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
      (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) := by
    rw [mdifferentiableOn_iff_of_subset_source' (y := (0 : A)) hU_sub (fun _ _ ↦ by simp),
      himgU, hsymm]
    exact (hH_chart.mono (Set.prod_mono Subset.rfl inter_subset_left)).congr fun p _ ↦ rfl
  have hHinv_mdiff : MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
      (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) := by
    rw [mdifferentiableOn_iff_of_subset_source' (y := (0 : A)) hU_sub (fun _ _ ↦ by simp),
      himgU, hsymm]
    exact (hHinv_chart.mono (Set.prod_mono Subset.rfl inter_subset_left)).congr fun p _ ↦ rfl
  have hopen : IsOpen (ball (0 : ℂ) r ×ˢ U) := isOpen_ball.prod hU_open
  refine ⟨r, hr, U, hU_open, ⟨mem_extChartAt_source s₀, hxV, mem_extChartAt_target s₀⟩,
    hH_mdiff, hH_mdiff.contMDiffOn hopen, hHinv_mdiff, hHinv_mdiff.contMDiffOn hopen,
    fun z hz s hs ↦ ?_, fun z hz s hs ↦ ?_⟩
  · have heq := heq_chart z hz (e s) hs.2.1
    dsimp only [e] at heq
    simp_rw [constantReductionFamily_comp, (extChartAt I s₀).left_inv hs.1] at heq
    exact heq
  · have hunit := hunit_chart z hz (e s) hs.2.1
    dsimp only [e] at hunit
    simp_rw [constantReductionFamily_comp, (extChartAt I s₀).left_inv hs.1] at hunit
    exact hunit

omit [FiniteDimensional ℂ E] [I.Boundaryless] [IsManifold I 1 S] in
/-- **Naturality under holomorphic pullback.** If `φ : S' → S` is holomorphic near `s'₀`, `F` is
holomorphic near `(0, φ s'₀)` with invertible nonresonant constant term `F(0, φ s'₀)`, and `H`,
`H'` are local holomorphic normalized constant-reduction gauges for `F` near `(0, φ s'₀)` and for
`F ∘ Prod.map id φ` near `(0, s'₀)`, then `(z, s') ↦ H (z, φ s')` is holomorphic near `(0, s'₀)`
and agrees with `H'` on a neighbourhood of `(0, s'₀)`. -/
theorem eventuallyEq_comp_prodMap_of_mdifferentiableAt
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {H_M' : Type*} [TopologicalSpace H_M'] {I' : ModelWithCorners ℂ E' H_M'}
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace H_M' S']
    {φ : S' → S} {s'₀ : S'} {q : ℂ}
    (hφ : ∀ᶠ s' in 𝓝 s'₀, MDifferentiableAt I' I φ s')
    {F H : ℂ × S → A} {H' : ℂ × S' → A}
    (hF : ∀ᶠ p in 𝓝 ((0 : ℂ), φ s'₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) F p)
    (hC : IsUnit (F (0, φ s'₀))) (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m →
      Bijective (fun X : A ↦ q ^ m • (X * F (0, φ s'₀)) - F (0, φ s'₀) * X))
    (hH : ∀ᶠ p in 𝓝 ((0 : ℂ), φ s'₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) H p)
    (hH₀ : ∀ᶠ s in 𝓝 (φ s'₀), H (0, s) = 1)
    (hHeq : ∀ᶠ p in 𝓝 ((0 : ℂ), φ s'₀), H (q * p.1, p.2) * F (0, p.2) = F p * H p)
    (hH' : ∀ᶠ p in 𝓝 ((0 : ℂ), s'₀), MDifferentiableAt (𝓘(ℂ).prod I') 𝓘(ℂ, A) H' p)
    (hH'₀ : ∀ᶠ s' in 𝓝 s'₀, H' (0, s') = 1)
    (hH'eq : ∀ᶠ p in 𝓝 ((0 : ℂ), s'₀),
      H' (q * p.1, p.2) * F (0, φ p.2) = F (p.1, φ p.2) * H' p) :
    (∀ᶠ p in 𝓝 ((0 : ℂ), s'₀),
        MDifferentiableAt (𝓘(ℂ).prod I') 𝓘(ℂ, A) (fun p ↦ H (p.1, φ p.2)) p) ∧
      H' =ᶠ[𝓝 ((0 : ℂ), s'₀)] fun p ↦ H (p.1, φ p.2) := by
  have hφ_cont : ContinuousAt φ s'₀ := hφ.self_of_nhds.continuousAt
  have hsnd := continuous_snd.tendsto ((0 : ℂ), s'₀)
  have hmap : Tendsto (fun p : ℂ × S' ↦ (p.1, φ p.2)) (𝓝 (0, s'₀)) (𝓝 (0, φ s'₀)) :=
    continuousAt_fst.prodMk (hφ_cont.comp continuousAt_snd)
  have hcomp_of {G : ℂ × S → A}
      (hG : ∀ᶠ p in 𝓝 ((0 : ℂ), φ s'₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) G p) :=
    ((hmap.eventually hG).and (hsnd.eventually hφ)).mono fun p ⟨hpG, hpφ⟩ ↦
      hpG.comp p ((mdifferentiableAt_fst (I := 𝓘(ℂ))).prodMk (hpφ.comp p mdifferentiableAt_snd))
  have hcomp_diff := hcomp_of hH
  have hres₀ : ∀ n : ℕ, IsUnit (constantReductionOperator q (F (0, φ s'₀)) n) := fun n ↦
    (isUnit_constantReductionOperator_iff_bijective q (F (0, φ s'₀)) n).mpr
      (hres (n + 1) (Nat.succ_pos n))
  have hF0_cont : ContinuousAt (fun s' ↦ F (0, φ s')) s'₀ :=
    (hF.self_of_nhds.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).comp hφ_cont
  obtain ⟨U₁, hU₁, _, hres_loc⟩ :=
    exists_nhds_isUnit_norm_inverse_constantReductionOperator_le hq hF0_cont hC hres₀
  have hall := (hcomp_of hF).and (hH'.and (hcomp_diff.and ((hsnd.eventually hU₁).and
    ((hsnd.eventually hH'₀).and (((hφ_cont.tendsto.comp hsnd).eventually hH₀).and
    (hH'eq.and (hmap.eventually hHeq)))))))
  rw [nhds_prod_eq] at hall
  obtain ⟨r, hr, pa, hpa, hprop⟩ := Metric.eventually_nhds_prod_iff.mp hall
  obtain ⟨V₀, hV₀_sub, hV₀_open, hs'V₀⟩ := _root_.mem_nhds_iff.mp hpa
  have hslice : ∀ {G : ℂ × S' → A},
      (∀ z ∈ ball (0 : ℂ) r, ∀ s' ∈ V₀, MDifferentiableAt (𝓘(ℂ).prod I') 𝓘(ℂ, A) G (z, s')) →
      ∀ s' ∈ V₀, DifferentiableOn ℂ (fun z ↦ G (z, s')) (ball (0 : ℂ) r) :=
    fun hG s' hs' z hz ↦ (mdifferentiableAt_iff_differentiableAt.mp ((hG z hz s' hs').comp z
      ((mdifferentiableAt_id (I := 𝓘(ℂ))).prodMk mdifferentiableAt_const))).differentiableWithinAt
  have hEq : EqOn H' (fun p ↦ H (p.1, φ p.2)) (ball (0 : ℂ) r ×ˢ V₀) :=
    eqOn_of_differentiableOn_comp_mul_mul_eq_mul (F := fun p ↦ F (p.1, φ p.2))
      (hslice fun z hz s' hs' ↦ (hprop (Metric.mem_ball.mp hz) (hV₀_sub hs')).1)
      (hslice fun z hz s' hs' ↦ (hprop (Metric.mem_ball.mp hz) (hV₀_sub hs')).2.1)
      (hslice fun z hz s' hs' ↦ (hprop (Metric.mem_ball.mp hz) (hV₀_sub hs')).2.2.1)
      (fun s' hs' m hm ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        have hu := ((hres_loc s' (hprop (Metric.mem_ball.mp (mem_ball_self hr))
          (hV₀_sub hs')).2.2.2.1).2 k).1
        exact (isUnit_constantReductionOperator_iff_bijective q (F (0, φ s')) k).mp hu |>.injective)
      (fun s' hs' ↦ (hprop (Metric.mem_ball.mp (mem_ball_self hr)) (hV₀_sub hs')).2.2.2.2.1.trans
        (hprop (Metric.mem_ball.mp (mem_ball_self hr)) (hV₀_sub hs')).2.2.2.2.2.1.symm)
      (fun s' hs' z hz ↦ (hprop (Metric.mem_ball.mp hz) (hV₀_sub hs')).2.2.2.2.2.2.1)
      (fun s' hs' z hz ↦ (hprop (Metric.mem_ball.mp hz) (hV₀_sub hs')).2.2.2.2.2.2.2)
  exact ⟨hcomp_diff, eventually_nhds_iff.mpr ⟨ball (0 : ℂ) r ×ˢ V₀, hEq,
    isOpen_ball.prod hV₀_open, mem_ball_self hr, hs'V₀⟩⟩

end Manifold

end TauCeti

