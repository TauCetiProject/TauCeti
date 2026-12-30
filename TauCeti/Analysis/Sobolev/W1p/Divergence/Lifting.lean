/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Divergence.TestFunction
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Distribution.TestFunction.MeanZero
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.Lp.MeanZero
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Localizing the divergence equation with zero boundary values

The continuous inf-sup condition for the Stokes equations asks for a bounded lift of
each pressure of integral zero to a velocity with zero boundary values. We work with
one scalar Sobolev function per velocity component. The product norm controls each
component, so a bound in this norm also controls the sum of squared gradient norms.

For a connected open set of finite measure and a finite exponent, it suffices to lift
smooth compactly supported data of integral zero on each patch of a finite open cover.
Each velocity lift must be smooth and compactly supported in its patch, with its Lᵖ
derivative norm bounded by a patch-dependent constant times the Lᵖ norm of the data.
The local choices need not be linear. Density and successive approximation give
zero-boundary Sobolev lifts for all mean-zero Lᵖ data on each patch. We split the pressure
into such data by correcting the integrals on overlaps, then extend the Sobolev lifts
by zero and sum them to obtain a velocity whose divergence is the given pressure.
The open mapping theorem then lets us choose global lifts with a uniform bound.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer (2011), Lemmas III.3.1 and III.3.2.
* A. Ern and J.-L. Guermond, *Finite Elements II*, Springer (2021), Lemma 53.9, p. 409.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace TauCeti.W1p0

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

variable {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A uniform bound for lifting tests of integral zero suffices for all compatible Lᵖ
data. Neither linearity of the lifts nor convergence of the chosen velocities is required. -/
theorem exists_divergenceL_eq_of_testFunction (hp : p ≠ ∞)
    (hμ : μ Ω ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ φ : 𝓓(Ω, ℝ), (∫ x, φ x ∂μ) = 0 → ∃ v : ι → W1p0 μ Ω p,
      divergenceL v = TestFunction.ambientToLp ℝ p (μ.restrict Ω) φ ∧
      ‖v‖ ≤ C * ‖TestFunction.ambientToLp ℝ p (μ.restrict Ω) φ‖)
    (q : Lp ℝ p (μ.restrict Ω)) (hq : ∫ x in Ω, q x ∂μ = 0) :
    ∃ v : ι → W1p0 μ Ω p, divergenceL v = q ∧ ‖v‖ ≤ 3 * C * ‖q‖ := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hμ
  let I : Lp ℝ p (μ.restrict Ω) →L[ℝ] ℝ := univ.setIntegralLp (measure_lt_top _ _)
  have hI (f : Lp ℝ p (μ.restrict Ω)) : I f = ∫ x in Ω, f x ∂μ := by simp [I]
  let D : (ι → W1p0 μ Ω p) →L[ℝ] I.ker :=
    divergenceL.codRestrict I.ker fun v ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hI, setIntegral_divergenceL_eq_zero hμ]
  -- Approximate half-way in the kernel, so the residual again has integral zero.
  have ha (y : I.ker) : ∃ v, dist (D v) y ≤ (1 / 2 : ℝ) * ‖y‖ ∧
      ‖v‖ ≤ (3 * C / 2) * ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp, by simp⟩
    have hy₀ := (hI y).symm.trans y.property
    obtain ⟨φ, hφ, hdist⟩ := TestFunction.exists_integral_eq_zero_dist_lt (n := ⊤) hp
      hy₀ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (norm_pos_iff.mpr hy))
    obtain ⟨v, hv, hvb⟩ := ht φ hφ
    refine ⟨v, ?_, hvb.trans ?_⟩
    · rw [Subtype.dist_eq, ContinuousLinearMap.coe_codRestrict_apply, hv]
      exact hdist.le
    · refine (mul_le_mul_of_nonneg_left (norm_le_norm_add_const_of_dist_le hdist.le) hC).trans ?_
      rw [Submodule.norm_coe]
      exact le_of_eq (by ring)
  obtain ⟨v, hv, hvb⟩ := D.exists_preimage_norm_le_of_approx (by norm_num) ha
    ⟨q, (hI q).trans hq⟩
  refine ⟨v, congrArg Subtype.val hv, ?_⟩
  rw [show 3 * C / 2 / (1 - 1 / 2) = 3 * C by ring] at hvb
  exact hvb

/-- If every mean-zero Lᵖ datum on each patch of a finite open cover admits a
zero-boundary divergence lift, then all mean-zero Lᵖ data on the connected union
admit uniformly bounded lifts. No estimates on the patchwise lifts are needed. -/
theorem _root_.IsConnected.exists_divergenceL_eq_of_iUnion {κ : Type*} [Finite κ]
    (hc : IsConnected (Ω : Set X)) (hμ : μ Ω ≠ ∞)
    {V : κ → Opens X} (hV : (⋃ j, (V j : Set X)) = Ω)
    (hloc : ∀ j, ∀ q : Lp ℝ p (μ.restrict (V j)),
      (∫ x in V j, q x ∂μ) = 0 → ∃ v : ι → W1p0 μ (V j) p, divergenceL v = q) :
    ∃ C > (0 : ℝ), ∀ q : Lp ℝ p (μ.restrict Ω), (∫ x in Ω, q x ∂μ) = 0 →
      ∃ v : ι → W1p0 μ Ω p, divergenceL v = q ∧ ‖v‖ ≤ C * ‖q‖ := by
  let := Fintype.ofFinite κ
  obtain ⟨_, _, T, hT⟩ := hc.exists_sum_extendByZeroLpₗᵢ_of_integral_eq_zero
    (E := ℝ) (p := p) hμ (fun j ↦ (V j).isOpen) hV
  have hsub (j) : V j ≤ Ω := SetLike.coe_subset_coe.mp
    ((subset_iUnion (fun j ↦ (V j : Set X)) j).trans hV.subset)
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hμ
  let I : Lp ℝ p (μ.restrict Ω) →L[ℝ] ℝ := univ.setIntegralLp (measure_lt_top _ _)
  have hI (f : Lp ℝ p (μ.restrict Ω)) : I f = ∫ x in Ω, f x ∂μ := by simp [I]
  let D : (ι → W1p0 μ Ω p) →L[ℝ] I.ker :=
    divergenceL.codRestrict I.ker fun v ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hI, setIntegral_divergenceL_eq_zero hμ]
  have hsurj : Function.Surjective D := by
    intro q
    obtain ⟨hzero, heq, _⟩ := hT q ((hI q).symm.trans q.property)
    choose v hv using fun j ↦ hloc j (T j q) (hzero j)
    let w (j : κ) (i : ι) := extendByZeroL (hsub j) (v j i)
    refine ⟨∑ j, w j, Subtype.ext ?_⟩
    rw [ContinuousLinearMap.coe_codRestrict_apply, map_sum, ← heq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [w, divergenceL_extendByZeroL, hv]
  obtain ⟨C, hC, hsolve⟩ := D.exists_preimage_norm_le (E := ι → W1p0 μ Ω p) hsurj
  refine ⟨C, hC, fun q hq ↦ ?_⟩
  obtain ⟨v, hv, hvb⟩ := hsolve ⟨q, (hI q).trans hq⟩
  exact ⟨v, congrArg Subtype.val hv, hvb⟩

/-- **From classical to Sobolev lifts.** Suppose every test of integral zero has a
compactly supported smooth divergence lift whose derivative in Lᵖ is bounded by a
fixed multiple of the norm of the test. Then all mean-zero Lᵖ data have uniformly
bounded lifts in the zero-boundary Sobolev space. -/
theorem exists_divergenceL_eq_of_divergenceCLM (hp : p ≠ ∞)
    (hμ : μ Ω ≠ ∞) {A : ℝ≥0}
    (ht : ∀ φ : 𝓓(Ω, ℝ), (∫ x, φ x ∂μ) = 0 → ∃ w : 𝓓(Ω, X),
      TestFunction.divergenceCLM w = φ ∧
      eLpNorm (fderiv ℝ (w : X → X)) p μ ≤ A * eLpNorm φ p μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Lp ℝ p (μ.restrict Ω), (∫ x in Ω, q x ∂μ) = 0 →
      ∃ v : ι → W1p0 μ Ω p, divergenceL v = q ∧ ‖v‖ ≤ C * ‖q‖ := by
  have hS : ∃ S : ℝ≥0, ∀ (v : ι → W1p0 μ Ω p) i,
      ‖v i‖ₑ ≤ S * ‖W1p.gradient (v i : W1p μ Ω p)‖ₑ := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨0, fun _ i ↦ isEmptyElim i⟩
    | inr h =>
      obtain ⟨S, hS⟩ := W1p.exists_forall_enorm_le_mul_enorm_gradient_of_measure_ne_top
        (mu := μ) hp hμ
      exact ⟨S, fun v i ↦ hS _ (v i).property⟩
  obtain ⟨S, hS⟩ := hS
  refine ⟨3 * (↑(S * A) : ℝ), by positivity, exists_divergenceL_eq_of_testFunction hp hμ
    (by positivity) ?_⟩
  intro φ hφ
  obtain ⟨w, hw, hd⟩ := ht φ hφ
  obtain ⟨v, hv, hg⟩ := w.exists_divergenceL_eq_ambientToLp (μ := μ) (p := p)
  refine ⟨v, hv.trans (congrArg _ hw), (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  apply (enorm_le_coe_mul_enorm_iff _ _ (S * A)).mp
  have hLp : TestFunction.ambientToLp ℝ p (μ.restrict Ω) φ = testFunctionLp p φ :=
    Lp.ext ((TestFunction.coeFn_ambientToLp φ).trans (.symm (testFunctionLp_apply_ae p φ)))
  rw [hLp, enorm_testFunctionLp_eq_eLpNorm, ENNReal.coe_mul, mul_assoc]
  exact (hS v i).trans (mul_le_mul_right ((hg i).2.trans hd) (S : ℝ≥0∞))

/-- **Local criterion for the continuous Stokes inf-sup condition.** On a connected
open set of finite measure, it suffices to solve the classical divergence equation on a finite
open cover, for smooth compactly supported data of integral zero on each patch. The velocity must
be smooth and compactly supported in the same patch, with a uniform Lᵖ derivative bound
relative to the Lᵖ norm of the data on that patch. The resulting constant works
for every mean-zero pressure and controls the root sum of squared gradient norms. -/
theorem exists_divergence_ae_eq_of_divergenceCLM_on_cover {κ : Type*} [Finite κ]
    (hp : p ≠ ∞) (hμ : μ Ω ≠ ∞) (hc : IsConnected (Ω : Set X))
    {V : κ → Opens X} (hV : (⋃ j, (V j : Set X)) = Ω)
    (hloc : ∀ j, ∃ A : ℝ≥0, ∀ φ : 𝓓(V j, ℝ), (∫ x, φ x ∂μ) = 0 →
      ∃ w : 𝓓(V j, X), TestFunction.divergenceCLM w = φ ∧
        eLpNorm (fderiv ℝ (w : X → X)) p μ ≤ A * eLpNorm φ p μ) :
    ∃ β > (0 : ℝ), ∀ q : Lp ℝ p (μ.restrict Ω), (∫ x in Ω, q x ∂μ) = 0 →
      ∃ v : ι → W1p0 μ Ω p, (fun x ↦ ∑ i, W1p.gradient (v i : W1p μ Ω p) x i) =ᵐ[μ.restrict Ω] q ∧
        β * √(∑ i, ‖W1p.gradient (v i : W1p μ Ω p)‖ ^ 2) ≤ ‖q‖ := by
  have hμV (j) : μ (V j) ≠ ∞ :=
    measure_ne_top_of_subset ((subset_iUnion (fun j ↦ (V j : Set X)) j).trans hV.subset) hμ
  obtain ⟨C, hC, hsolve⟩ := hc.exists_divergenceL_eq_of_iUnion (p := p) (μ := μ)
    hμ hV fun j q hq ↦ by
      obtain ⟨A, hA⟩ := hloc j
      obtain ⟨_, _, hlift⟩ := exists_divergenceL_eq_of_divergenceCLM hp (hμV j) hA
      obtain ⟨v, hv, _⟩ := hlift q hq
      exact ⟨v, hv⟩
  refine ⟨(√(Fintype.card ι : ℝ) * C + 1)⁻¹, by positivity, fun q hq ↦ ?_⟩
  obtain ⟨v, hv, hvb⟩ := hsolve q hq
  rw [divergenceL_apply] at hv
  refine ⟨v, hv ▸ (W1p.coeFn_divergenceL _).symm, ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h := PiLp.norm_le_sqrt_card_mul_of_forall_norm_le
    (x := WithLp.toLp 2 (fun i ↦ W1p.gradient (v i : W1p μ Ω p))) (c := C * ‖q‖)
    fun i ↦ (W1p.norm_gradient_le _).trans ((norm_le_pi_norm v i).trans hvb)
  rw [PiLp.norm_eq_of_L2, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end TauCeti.W1p0
