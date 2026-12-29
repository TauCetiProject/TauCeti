/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.FirstChaos.Equiv
import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.MomentBound.Rademacher

/-!
# Square-summable coefficients in the first chaos

For an orthonormal family of scalar functions in `L²`, the closed span of the random sums
with coefficients in a Hilbert space `H` is isometric to `ℓ²(ι; H)`. The elementary tensors
at distinct indices form mutually orthogonal copies of `H`. Mathlib's
`IsHilbertSum.linearIsometryEquiv` identifies the sum with its coefficients.

For independent coordinates with a common centered law of second absolute moment one,
`ProbabilityTheory.iIndepFun.firstChaos_equiv_lp_two` transports this identification to `Lᵖ`
via `ProbabilityTheory.iIndepFun.firstChaos_changeExponent`. The two moment multipliers
bound the norms of coefficient extraction and synthesis. The expansion is unconditional,
also for uncountable index sets. For signs, phases and standard Gaussians the real and
complex versions give explicit bounds for every finite Banach exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–29.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap TauCeti
open scoped ENNReal NNReal InnerProductSpace

variable {Ω ι 𝕜 H : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {μ : Measure Ω}

/-- The inner product of two elementary random sums factors into the scalar and vector
inner products. -/
theorem TauCeti.inner_chaosTerm (a : ι → Lp 𝕜 2 μ) (i j : ι) (x y : H) :
    ⟪chaosTerm a i x, chaosTerm a j y⟫_𝕜 = ⟪a i, a j⟫_𝕜 * ⟪x, y⟫_𝕜 := by
  rw [Submodule.coe_inner, coe_chaosTerm, coe_chaosTerm, L2.inner_def, L2.inner_def,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(toSpanSingleton 𝕜 x).coeFn_compLp (a i),
    (toSpanSingleton 𝕜 y).coeFn_compLp (a j)] with ω hx hy
  simp only [hx, hy, toSpanSingleton_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply, mul_assoc]

variable [CompleteSpace H]

/-- For orthonormal scalar coordinates, extraction of Hilbert-space coefficients is a
linear isometry onto the square-summable families. It identifies exactly the coefficients
of every unconditional expansion, without independence or a common law. -/
theorem Orthonormal.firstChaos_linearIsometryEquiv {a : ι → Lp 𝕜 2 μ} (ha : Orthonormal 𝕜 a) :
    ∃ T : firstChaos a H ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ H) 2,
      ∀ (F : firstChaos a H) (x : ι → H),
        HasSum (fun i ↦ chaosTerm a i (x i)) F ↔ x = ⇑(T F) := by
  let V (i : ι) : H →ₗᵢ[𝕜] firstChaos a H :=
    { (chaosTerm a i).toLinearMap with
      norm_map' := fun x ↦ by
        rw [coe_coe, ← Submodule.norm_coe, coe_chaosTerm, Lp.norm_toSpanSingleton_compLp,
          ha.1 i, one_mul] }
  have hV : OrthogonalFamily 𝕜 (fun _ : ι ↦ H) V := by
    intro i j hij x y
    simp only [V, LinearIsometry.coe_mk, coe_coe, inner_chaosTerm, ha.2 hij, zero_mul]
  have hsum : IsHilbertSum 𝕜 (fun _ : ι ↦ H) V := by
    apply IsHilbertSum.mk hV
    intro F hF
    clear hF
    induction F using firstChaos.induction_on with
    | zero => exact Submodule.zero_mem _
    | add _ _ h g => exact Submodule.add_mem _ h g
    | term i x =>
      exact Submodule.le_topologicalClosure _ ((le_iSup (fun j ↦
        LinearMap.range (V j).toLinearMap) i) (LinearMap.mem_range_self _ x))
    | closed => exact Submodule.isClosed_topologicalClosure _
  let T := hsum.linearIsometryEquiv
  have hexp (u : lp (fun _ : ι ↦ H) 2) :
      HasSum (fun i ↦ chaosTerm a i (u i)) (T.symm u) :=
    hsum.hasSum_linearIsometryEquiv_symm u
  refine ⟨T, fun F x ↦ ⟨fun hx ↦ ?_, fun h ↦ ?_⟩⟩
  · have hx' : Memℓp x 2 := by
      rw [memℓp_gen_iff (by simp)]
      simpa using (hV.summable_iff_norm_sq_summable x).1 hx.summable
    exact congrArg DFunLike.coe (T.symm_apply_eq.mp ((hexp ⟨x, hx'⟩).unique hx))
  · subst x
    simpa using hexp (T F)

namespace ProbabilityTheory.iIndepFun

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ}

/-- With independent centered coordinates of a common law of second absolute moment one,
two moment comparisons identify the Hilbert-valued first chaos with `ℓ²(ι; H)`. The
multiplier from `p` to `2` bounds coefficient extraction and the reverse multiplier
bounds synthesis. -/
theorem firstChaos_equiv_lp_two (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    {A B : ℝ≥0} (hA : MomentBound ν H 2 p A) (hB : MomentBound ν H p 2 B) :
    ∃ T : firstChaos a H ≃L[𝕜] lp (fun _ : ι ↦ H) 2,
      ‖T.toContinuousLinearMap‖₊ ≤ A ∧ ‖T.symm.toContinuousLinearMap‖₊ ≤ B ∧
      ∀ (F : firstChaos a H) (x : ι → H),
        HasSum (fun i ↦ chaosTerm a i (x i)) F ↔ x = ⇑(T F) := by
  classical
  have hm : MemLp id 2 ν :=
    aestronglyMeasurable_id.memLp_two_of_integral_norm_sq_ne_zero (by simp [h2])
  let b (i : ι) := ((ha i).memLp hm).toLp (a i)
  have he (i : ι) : b i =ᵐ[μ] a i := ((ha i).memLp hm).coeFn_toLp
  have hj : iIndepFun (fun i ↦ ⇑(b i)) μ := hi.congr fun i ↦ (he i).symm
  have hb (i : ι) : HasLaw (b i) ν μ := (ha i).congr (he i)
  have ho : Orthonormal 𝕜 b := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    have h := integral_mul_star_eq_ite_of_pairwise_indepFun
      (fun _ _ hij ↦ hj.indepFun hij) (fun k ↦ (hb k).aemeasurable)
      (fun k ↦ (hb k).integral_eq.trans h0)
      (fun k ↦ ((hb k).integral_comp (f := fun z : 𝕜 ↦ ‖z‖ ^ 2) (by fun_prop)).trans h2) j i
    simpa only [L2.inner_def, RCLike.inner_apply, RCLike.star_def, eq_comm] using h
  obtain ⟨S, hS, hS', -, hs⟩ := hi.firstChaos_changeExponent hj ha hb hA hB
  obtain ⟨U, hu⟩ := ho.firstChaos_linearIsometryEquiv (H := H)
  refine ⟨S.trans U.toContinuousLinearEquiv, NNReal.coe_le_coe.mp ?_,
    NNReal.coe_le_coe.mp ?_, fun F x ↦ ?_⟩
  · refine opNorm_le_bound _ A.coe_nonneg fun F ↦ ?_
    simpa using S.toContinuousLinearMap.le_of_opNorm_le (NNReal.coe_le_coe.mpr hS) F
  · refine opNorm_le_bound _ B.coe_nonneg fun u ↦ ?_
    simpa using S.symm.toContinuousLinearMap.le_of_opNorm_le (NNReal.coe_le_coe.mpr hS') (U.symm u)
  · rw [← firstChaos.hasSum_coe_iff, hs, firstChaos.hasSum_coe_iff, hu]
    rfl

open TauCeti.Probability

/-- For independent real signs or standard real Gaussians and `1 ≤ p < ∞`, coefficient
extraction identifies the first chaos with the square-summable families. Kahane's constants
bound the operator norms in both directions. -/
theorem firstChaos_equiv_lp_two_real [InnerProductSpace ℝ H]
    {a : ι → Lp ℝ p μ} {ν : Measure ℝ} (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν = rademacherMeasure ∨ ν = gaussianReal 0 1)
    (hp : p ≠ ∞) :
    ∃ T : firstChaos a H ≃L[ℝ] lp (fun _ : ι ↦ H) 2,
      ‖T.toContinuousLinearMap‖₊ ≤ kahaneConst p.toReal 2 ∧
      ‖T.symm.toContinuousLinearMap‖₊ ≤ kahaneConst 2 p.toReal ∧
      ∀ (F : firstChaos a H) (x : ι → H),
        HasSum (fun i ↦ chaosTerm a i (x i)) F ↔ x = ⇑(T F) := by
  have hp₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hK {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
      MomentBound ν H (.ofReal s) (.ofReal r) (kahaneConst r s) := by
    rcases hν with rfl | rfl
    · exact momentBound_rademacherMeasure hr hs
    · refine momentBound_iff.2 fun n x ↦ ?_
      simpa only [← Measure.lawNorm_gaussianReal, Measure.lawNorm_def] using
        eLpNorm_gaussianSumCLM_le_kahaneConst_mul (q := s) hr x
  obtain ⟨h0, h2⟩ : (∫ z, z ∂ν) = 0 ∧ (∫ z, ‖z‖ ^ 2 ∂ν) = 1 := by
    rcases hν with rfl | rfl
    · have h := Measure.isUnitLaw_rademacherMeasure
      exact ⟨h.integral_id, h.integral_norm_sq⟩
    · have h := Measure.isStandardGaussianLaw_gaussianReal
      exact ⟨h.integral_id, h.integral_norm_sq⟩
  exact hi.firstChaos_equiv_lp_two ha h0 h2
    (by simpa [hp] using hK hp₀ zero_lt_two) (by simpa [hp] using hK zero_lt_two hp₀)

/-- For independent uniform phases or standard circular Gaussians and `1 ≤ p < ∞`,
coefficient extraction identifies the first chaos with the square-summable families,
with explicit dimension-independent bounds in both directions. -/
theorem firstChaos_equiv_lp_two_complex [InnerProductSpace ℂ H]
    {a : ι → Lp ℂ p μ} {ν : Measure ℂ} (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν = phaseLaw ∨ ν = properComplexGaussianScalar)
    (hp : p ≠ ∞) :
    ∃ T : firstChaos a H ≃L[ℂ] lp (fun _ : ι ↦ H) 2,
      ‖T.toContinuousLinearMap‖₊ ≤ 4 * kahaneConst p.toReal 2 ∧
      ‖T.symm.toContinuousLinearMap‖₊ ≤ 4 * kahaneConst 2 p.toReal ∧
      ∀ (F : firstChaos a H) (x : ι → H),
        HasSum (fun i ↦ chaosTerm a i (x i)) F ↔ x = ⇑(T F) := by
  have : IsProbabilityMeasure ν := by rcases hν with rfl | rfl <;> infer_instance
  have h : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw :=
    hν.imp Measure.isUnitLaw_iff_eq_phaseLaw.2
      Measure.isStandardGaussianLaw_iff_eq_properComplexGaussianScalar.2
  have hp₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hK {r s : ℝ} (hr : 0 < r) :=
    momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := H) h (q := s) hr (s := 2) one_le_two
  exact hi.firstChaos_equiv_lp_two ha (h.elim (·.integral_id) (·.integral_id))
    (h.elim (·.integral_norm_sq) (·.integral_norm_sq))
    (by simpa [hp, kahaneConst_self] using hK (s := 2) hp₀)
    (by simpa [hp, kahaneConst_self] using hK (s := p.toReal) zero_lt_two)

end ProbabilityTheory.iIndepFun
