/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Distribution.TestFunction.MeanZero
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
smooth data of integral zero on the members of a finite open cover.
The local choices need not be linear. The zero extensions of their divergences sum to
the given pressure because the localization corrects the integrals on overlaps.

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
  {Ω U : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Divergence of a Sobolev vector field with zero boundary values, as an Lᵖ class. -/
def divergenceL : (ι → W1p0 μ Ω p) →L[ℝ] Lp ℝ p (μ.restrict Ω) :=
  ∑ i : ι, (EuclideanSpace.proj (ι := ι) (𝕜 := ℝ) i).compLpL p (μ.restrict Ω) ∘L
    ((W1p.gradient (mu := μ) (Omega := Ω) (p := p)).comp (W1p0 μ Ω p).subtypeL) ∘L
      (ContinuousLinearMap.proj i : (ι → W1p0 μ Ω p) →L[ℝ] W1p0 μ Ω p)

/-- Divergence is the sum of the diagonal weak derivatives. -/
theorem divergenceL_apply (v : ι → W1p0 μ Ω p) :
    divergenceL v = ∑ i, (EuclideanSpace.proj (ι := ι) (𝕜 := ℝ) i).compLpL p (μ.restrict Ω)
      (W1p.gradient (v i : W1p μ Ω p)) := by
  simp [divergenceL]

/-- The pointwise formula for divergence holds almost everywhere. -/
theorem coeFn_divergenceL (v : ι → W1p0 μ Ω p) :
    divergenceL v =ᵐ[μ.restrict Ω] fun x ↦ ∑ i, W1p.gradient (v i : W1p μ Ω p) x i := by
  rw [divergenceL_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  apply Filter.Eventually.mono (ae_all_iff.mpr (fun i ↦
    (EuclideanSpace.proj (ι := ι) (𝕜 := ℝ) i).coeFn_compLpL (W1p.gradient (v i : W1p μ Ω p))))
  exact fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ hx i

/-- Extending a zero-boundary field by zero produces no boundary contribution to
its divergence. -/
@[simp]
theorem divergenceL_extendByZeroL (h : U ≤ Ω) (v : ι → W1p0 μ U p) :
    divergenceL (fun i ↦ extendByZeroL h (v i)) =
      extendByZeroLpₗᵢ ℝ μ U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (divergenceL v) := by
  rw [divergenceL_apply, divergenceL_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_extendByZeroL]
  apply Lp.ext
  let P : X →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (P.coeFn_compLpL _).trans (coeFn_extendByZeroLpₗᵢ_comp ℝ _ _ P
    (map_zero P) (P.coeFn_compLpL _)).symm

/-- On a set of finite measure, the divergence of every zero-boundary velocity
has integral zero. -/
@[simp]
theorem setIntegral_divergenceL_eq_zero (hμ : μ Ω ≠ ∞)
    (v : ι → W1p0 μ Ω p) : ∫ x in Ω, divergenceL v x ∂μ = 0 := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hμ
  have : p.conjExponent.HolderConjugate p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have h := W1p.setIntegral_sum_gradient_mul_value_eq_neg
    (W1p.const 1 : W1p μ Ω p.conjExponent) v
  rw [W1p.gradient_const] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
  · filter_upwards [coeFn_divergenceL v,
      W1p.value_const_ae (mu := μ) (Omega := Ω) (p := p.conjExponent) 1] with x hx h1
    rw [hx, h1, mul_one]
  · rw [neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero X p.conjExponent (μ.restrict Ω)] with x hx
    simp only [hx, Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero]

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
      hμ hy₀ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (norm_pos_iff.mpr hy))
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

/-- A finite open cover of a connected set transfers bounded divergence lifting from
the patches to the union. Each patch can have its own bound. -/
theorem exists_divergenceL_eq_of_iUnion {κ : Type*} [Finite κ]
    (hc : IsConnected (Ω : Set X)) (hμ : μ Ω ≠ ∞)
    {V : κ → Opens X} (hV : (⋃ j, (V j : Set X)) = Ω)
    (hloc : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Lp ℝ p (μ.restrict (V j)),
      (∫ x in V j, q x ∂μ) = 0 → ∃ v : ι → W1p0 μ (V j) p,
        divergenceL v = q ∧ ‖v‖ ≤ C * ‖q‖) :
    ∃ C > (0 : ℝ), ∀ q : Lp ℝ p (μ.restrict Ω), (∫ x in Ω, q x ∂μ) = 0 →
      ∃ v : ι → W1p0 μ Ω p, divergenceL v = q ∧ ‖v‖ ≤ C * ‖q‖ := by
  let := Fintype.ofFinite κ
  choose C hC hsolve using hloc
  obtain ⟨A, hA, T, hT⟩ := hc.exists_sum_extendByZeroLpₗᵢ_of_integral_eq_zero
    (E := ℝ) (p := p) hμ (fun j ↦ (V j).isOpen) hV
  have hsub (j) : V j ≤ Ω := SetLike.coe_subset_coe.mp
    ((subset_iUnion (fun j ↦ (V j : Set X)) j).trans hV.subset)
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hC j
  refine ⟨(∑ j, C j) * A + 1, by positivity, fun q hq ↦ ?_⟩
  obtain ⟨hzero, heq, hb⟩ := hT q hq
  choose v hv hvb using fun j ↦ hsolve j (T j q) (hzero j)
  let w (j : κ) (i : ι) := extendByZeroL (hsub j) (v j i)
  refine ⟨∑ j, w j, ?_, ?_⟩
  · rw [map_sum, ← heq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [w, divergenceL_extendByZeroL, hv]
  · calc
      _ ≤ ∑ j, C j * (A * ‖q‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have ht := (Finset.single_le_sum (fun l _ ↦ norm_nonneg (T l q))
          (Finset.mem_univ j)).trans hb
        refine le_trans ?_ ((hvb j).trans (mul_le_mul_of_nonneg_left ht (hC j)))
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
        simp only [w, norm_extendByZeroL]
        exact norm_le_pi_norm _ _
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- The coordinate functions of a test vector field belong to the zero-boundary
space. Their divergence agrees with the classical one and their gradient norms are
controlled by the Lᵖ norm of the Fréchet derivative in operator norm. -/
theorem _root_.TestFunction.exists_divergenceL_eq_ambientToLp (w : 𝓓(Ω, X)) :
    ∃ v : ι → W1p0 μ Ω p,
      divergenceL v = TestFunction.ambientToLp ℝ p (μ.restrict Ω)
        (TestFunction.divergenceCLM w) ∧
      ∀ i, W1p.value (v i : W1p μ Ω p) =ᵐ[μ.restrict Ω] (fun x ↦ w x i) ∧
        ‖W1p.gradient (v i : W1p μ Ω p)‖ₑ ≤ eLpNorm (fderiv ℝ (w : X → X)) p μ := by
  classical
  let f (i : ι) := TestFunction.postcompCLM (EuclideanSpace.proj (ι := ι) (𝕜 := ℝ) i) w
  have hf (i : ι) : ⇑(f i) = fun x ↦ w x i := by
    ext x
    simp [f, TestFunction.postcompCLM_apply, EuclideanSpace.proj]
  let v (i : ι) : W1p0 μ Ω p :=
    ⟨W1p.ofTestFunctionₗ μ Ω p (f i), W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
  have hg (i) : W1p.gradient (v i : W1p μ Ω p) =
      gradientTestFunctionLp (mu := μ) p (f i) := W1p.gradient_ofTestFunctionₗ _
  refine ⟨v, Lp.ext ((coeFn_divergenceL v).trans ?_), fun i ↦ ⟨?_, ?_⟩⟩
  · refine Filter.EventuallyEq.trans ?_ (TestFunction.coeFn_ambientToLp _).symm
    filter_upwards [ae_all_iff.mpr fun i ↦ gradientTestFunctionLp_apply_ae (mu := μ) p (f i)]
      with x hx
    rw [TestFunction.divergenceCLM_apply, trace_fderiv_eq_sum_fderiv_apply_single
      (w.contDiff.differentiable (by simp) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hg, hx, hf, ← inner_gradient_left]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  · rw [← hf]
    exact W1p.value_ofTestFunctionₗ_ae _
  · rw [hg, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
    refine eLpNorm_mono ((f i).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
      fun x ↦ ?_
    let P : X →L[ℝ] ℝ := EuclideanSpace.proj i
    have hd := P.hasFDerivAt.comp x (w.contDiff.differentiable (by simp) x).hasFDerivAt
    simp only [f, TestFunction.postcompCLM_apply]
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    exact (PiLp.norm_apply_le (fderiv ℝ (w : X → X) x y) i).trans
      ((fderiv ℝ (w : X → X) x).le_opNorm y)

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
  have h := (hS v i).trans (mul_le_mul_right ((hg i).2.trans hd) (S : ℝ≥0∞))
  rw [← mul_assoc, ← ENNReal.coe_mul, ← enorm_testFunctionLp_eq_eLpNorm] at h
  have he : testFunctionLp (mu := μ) p φ = TestFunction.ambientToLp ℝ p (μ.restrict Ω) φ :=
    Lp.ext (Filter.EventuallyEq.trans (testFunctionLp_apply_ae p φ)
      (TestFunction.coeFn_ambientToLp φ).symm)
  rw [he] at h
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) h

/-- **Local criterion for the continuous Stokes inf-sup condition.** On a connected
open set of finite measure, it suffices to solve the classical divergence equation on a finite
open cover, for smooth compactly supported data of integral zero on each patch. Only
the derivative of the local solution needs an estimate. The resulting constant works
for every mean-zero pressure and controls the root sum of squared gradient norms. -/
theorem exists_divergence_eq_of_divergenceCLM_on_cover {κ : Type*} [Finite κ]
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
  obtain ⟨C, hC, hsolve⟩ := exists_divergenceL_eq_of_iUnion (p := p) (μ := μ)
    hc hμ hV fun j ↦ by
      obtain ⟨A, hA⟩ := hloc j
      exact exists_divergenceL_eq_of_divergenceCLM hp (hμV j) hA
  refine ⟨(√(Fintype.card ι : ℝ) * C + 1)⁻¹, by positivity, fun q hq ↦ ?_⟩
  obtain ⟨v, hv, hvb⟩ := hsolve q hq
  refine ⟨v, hv ▸ (coeFn_divergenceL v).symm, ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ √(∑ _i : ι, (C * ‖q‖) ^ 2) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      exact (W1p.norm_gradient_le _).trans ((norm_le_pi_norm v i).trans hvb)
    _ = √(Fintype.card ι : ℝ) * C * ‖q‖ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end TauCeti.W1p0
