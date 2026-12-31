/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Bogovskii.TestFunction
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.Lp.MeanZero
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Testing a pressure in a single coordinate direction

On a bounded connected Lipschitz domain, the action of the distributional partial
derivatives on scalar tests controls the L² norm of a mean-zero pressure. In particular,
a Stokes velocity test can be chosen smooth with only one active component.

We estimate the pairing against each piece of the mean-zero decomposition of Galdi,
*An Introduction to the Mathematical Theory of the Navier–Stokes Equations*, 2nd ed.,
Lemmas III.3.1–III.3.2. The local Bogovskii operators are used only on smooth tests.
The estimate passes to L² by continuity of the pairing, using
`Submodule.closure_inf_eq_of_dense` for the kernel of integration.
-/

public section

open MeasureTheory TopologicalSpace TauCeti Set
open scoped Distributions Gradient NNReal RealInnerProductSpace

variable {d : ℕ} {Ω U : Opens (EuclideanSpace ℝ (Fin d))}

local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "Y" U:max => Lp ℝ 2 (volume.restrict (U : Set X))
local notation "G" φ:max => gradientTestFunctionLp (mu := volume) 2 φ

namespace TauCeti

-- A bound on scalar tests controls the pairing against the divergence of a patch field.
private theorem integral_mul_divergenceCLM_le_of_gradient {q : Y Ω} {D : ℝ} (hD : 0 ≤ D)
    (ht : ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)),
      (∫ x in Ω, q x * ∇ (φ : X → ℝ) x i) ≤ D * ‖G φ‖)
    (hU : U ≤ Ω) (w : 𝓓(U, X)) {A : ℝ≥0} {b : Y U}
    (hw : eLpNorm (fderiv ℝ (w : X → X)) 2 volume ≤ A * ‖b‖ₑ) :
    (∫ x in Ω, q x * TestFunction.divergenceCLM w x) ≤ d * (D * (A * ‖b‖)) := by
  let φ (i : Fin d) : 𝓓(Ω, ℝ) :=
    TestFunction.monoCLM ℝ (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) w)
  have hφ (i) : ⇑(φ i) = fun x ↦ w x i := by
    ext x
    simp [φ, TestFunction.monoCLM_apply, hU, TestFunction.postcompCLM_apply, EuclideanSpace.proj]
  have hdiv (x : X) : TestFunction.divergenceCLM w x = ∑ i, ∇ (φ i : X → ℝ) x i := by
    rw [TestFunction.divergenceCLM_apply, trace_fderiv_eq_sum_fderiv_apply_single
      (w.contDiff.differentiable (by simp) x)]
    simp only [hφ, gradient_apply_eq_fderiv_apply_single]
  have hint (i) : Integrable (fun x ↦ q x * ∇ (φ i : X → ℝ) x i) (volume.restrict Ω) :=
    (Lp.memLp q).integrable_mul ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
      (memLp_gradient_testFunction 2 (φ i)))
  simp_rw [hdiv, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine (Finset.sum_le_sum fun i _ ↦ (ht i (φ i)).trans
    (mul_le_mul_of_nonneg_left (c := A * ‖b‖) ?_ hD)).trans_eq (by simp)
  apply (enorm_le_coe_mul_enorm_iff _ _ A).mp
  rw [Lp.eNorm_def, eLpNorm_congr_ae (gradientTestFunctionLp_apply_ae 2 (φ i)), hφ]
  exact (eLpNorm_restrict_le _ _ _ _).trans ((eLpNorm_gradient_piLp_apply_le_eLpNorm_fderiv
    (Filter.Eventually.of_forall (w.contDiff.differentiable (by simp))) 2 i).trans hw)

-- Extend the scalar bound to arbitrary mean-zero L² data on this patch.
private theorem inner_extendByZeroLp_le_of_gradient {q : Y Ω} {D : ℝ} (hD : 0 ≤ D)
    (ht : ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)),
      (∫ x in Ω, q x * ∇ (φ : X → ℝ) x i) ≤ D * ‖G φ‖)
    (hU : U ≤ Ω) [IsFiniteMeasure (volume.restrict (U : Set X))]
    {A : ℝ≥0} (hB : ∀ f : 𝓓(U, ℝ), (∫ x, f x) = 0 → ∃ w : 𝓓(U, X),
      TestFunction.divergenceCLM w = f ∧ eLpNorm (fderiv ℝ ⇑w) 2 volume ≤ A * eLpNorm f 2 volume)
    (b : Y U) (hb : ∫ x in U, b x = 0) :
    ⟪q, extendByZeroLpₗᵢ ℝ volume U.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hU) b⟫ ≤ d * (D * (A * ‖b‖)) := by
  let I : Y U →L[ℝ] ℝ := univ.setIntegralLp (measure_lt_top _ _)
  let T : 𝓓(U, ℝ) →L[ℝ] Y U := TestFunction.ambientToLp ℝ 2 (volume.restrict (U : Set X))
  have : FiniteDimensional ℝ (Y U ⧸ I.ker) := I.toLinearMap.quotKerEquivRange.symm.finiteDimensional
  have hd : DenseRange T := TestFunction.denseRange_ambientToLp_restrict (by simp)
  have hmem : b ∈ closure (↑(I.ker ⊓ T.range) : Set (Y U)) := by
    rw [Submodule.closure_inf_eq_of_dense (D := T.range) I.isClosed_ker hd]
    simp [I, hb]
  let J : Y U →ₗᵢ[ℝ] Y Ω :=
    extendByZeroLpₗᵢ ℝ volume U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU)
  refine closure_minimal ?_ (isClosed_le (f := fun z ↦ ⟪q, J z⟫)
    (g := fun z ↦ d * (D * (A * ‖z‖))) (by fun_prop) (by fun_prop)) hmem
  rintro _ ⟨hz, f, rfl⟩
  have hf : ⇑(T f) =ᵐ[volume.restrict U] f := TestFunction.coeFn_ambientToLp f
  have hzero : (∫ x, f x) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set X))
      (fun _ hx ↦ f.zero_on_compl hx), ← integral_congr_ae hf]
    simpa [I] using hz
  obtain ⟨w, hwf, hw⟩ := hB f hzero
  rw [← enorm_testFunctionLp_eq_eLpNorm, ← Lp.ext (hf.trans
    (Filter.EventuallyEq.symm (testFunctionLp_apply_ae 2 f)))] at hw
  have he := integral_mul_divergenceCLM_le_of_gradient hD ht hU w hw
  rw [hwf] at he
  exact (L2.inner_eq_integral_mul (coeFn_extendByZeroLpₗᵢ_of_ae_eq ℝ
    U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU)
    (Filter.Eventually.of_forall fun _ hx ↦ f.zero_on_compl hx) hf)).trans_le he

end TauCeti

/-- **Pressure estimate by scalar tests.** On a bounded connected Lipschitz domain,
if each distributional derivative of a mean-zero pressure acts on scalar tests with
bound `D` in the gradient seminorm, its L² norm is at most `C D` for a domain constant
`C`. Testing both signs of a function makes the one-sided bound sufficient. -/
theorem Set.IsLipschitzDomain.exists_norm_le_of_forall_integral_mul_gradient_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : (Ω : Set X).IsLipschitzDomain E) (hb : Bornology.IsBounded (Ω : Set X))
    (hc : IsPreconnected (Ω : Set X)) :
    ∃ C > (0 : ℝ), ∀ (q : Y Ω), (∫ x in Ω, q x) = 0 → ∀ D ≥ (0 : ℝ),
      (∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)),
        (∫ x in Ω, q x * ∇ (φ : X → ℝ) x i) ≤ D * ‖G φ‖) → ‖q‖ ≤ C * D := by
  rcases (Ω : Set X).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun q _ D hD _ ↦ ?_⟩
    have hq : q = 0 := Lp.ext (by simp [he, Filter.EventuallyEq])
    simpa [hq] using hD
  have hconn : IsConnected (Ω : Set X) := ⟨hne, hc⟩
  obtain ⟨n, U, hU, A, hsolve⟩ := hΩ.exists_finite_cover_divergenceCLM hb
  obtain ⟨K, hK, T, hT⟩ := hconn.exists_sum_extendByZeroLpₗᵢ_of_integral_eq_zero
    (E := ℝ) (p := 2) (μ := volume) hb.measure_lt_top.ne (fun i ↦ (U i).isOpen) hU
  refine ⟨d * (A * K) + 1, by positivity, fun q hq D hD ht ↦ ?_⟩
  obtain ⟨hz, he, hsum⟩ := hT q hq
  by_cases h : q = 0
  · rw [h, norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  calc
    ‖q‖ * ‖q‖ = ⟪q, q⟫ := by rw [real_inner_self_eq_norm_sq, sq]
    _ = ∑ i, ⟪q, extendByZeroLpₗᵢ ℝ volume (U i).isOpen.nullMeasurableSet
        ((subset_iUnion (fun j ↦ (U j : Set X)) i).trans hU.subset) (T i q)⟫ := by
      rw [← inner_sum, he]
    _ ≤ ∑ i, d * (D * (A * ‖T i q‖)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : U i ≤ Ω := SetLike.coe_subset_coe.mp
        ((subset_iUnion (fun j ↦ (U j : Set X)) i).trans hU.subset)
      have : IsFiniteMeasure (volume.restrict (U i : Set X)) :=
        isFiniteMeasure_restrict.mpr (hb.subset (SetLike.coe_subset_coe.mpr hi)).measure_lt_top.ne
      obtain ⟨B, hB⟩ := hsolve i
      exact inner_extendByZeroLp_le_of_gradient hD ht hi
        (fun f hf ↦ ⟨B f, (hB f).1.mpr hf, (hB f).2⟩) _ (hz i)
    _ ≤ d * (D * (A * (K * ‖q‖))) := by
      simp only [← Finset.mul_sum]
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hD (norm_nonneg q)]

/-- **A single-coordinate test for a nonzero pressure.** On a bounded preconnected Lipschitz
domain `Ω` there is a constant `β > 0` such that for every nonzero mean-zero `q ∈ L²(Ω)` and
every `r > 0`, some coordinate `i` and smooth compactly supported scalar test `φ` on `Ω`
satisfy `‖∇φ‖₂ = r` and `β ‖q‖₂ r < ∫_Ω q ∂ᵢφ`. -/
theorem Set.IsLipschitzDomain.exists_lt_integral_mul_gradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : (Ω : Set X).IsLipschitzDomain E) (hb : Bornology.IsBounded (Ω : Set X))
    (hc : IsPreconnected (Ω : Set X)) :
    ∃ β > (0 : ℝ), ∀ (q : Y Ω), (∫ x in Ω, q x) = 0 → q ≠ 0 →
      ∀ r > (0 : ℝ), ∃ (i : Fin d) (φ : 𝓓(Ω, ℝ)), ‖G φ‖ = r ∧
        β * ‖q‖ * r < ∫ x in Ω, q x * ∇ (φ : X → ℝ) x i := by
  obtain ⟨C, hC, h⟩ := hΩ.exists_norm_le_of_forall_integral_mul_gradient_le hb hc
  let β := (C + 1)⁻¹
  have hβ : 0 < β := by unfold β; positivity
  refine ⟨β, hβ, fun q hq hne r hr ↦ ?_⟩
  have hlt : C * (β * ‖q‖) < ‖q‖ := by
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hne)
      ((mul_inv_lt_iff₀ (by positivity : 0 < C + 1)).mpr (by simp))
  have ht := mt (h q hq (β * ‖q‖) (by positivity)) hlt.not_ge
  push Not at ht
  obtain ⟨i, φ, hφ⟩ := ht
  have hg : 0 < ‖G φ‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hzero : (∫ x in Ω, q x * ∇ (φ : X → ℝ) x i) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
        Lp.eq_zero_iff_ae_eq_zero.mp hz] with x hx hx'
      simp [← hx, hx']
    simp [hz, hzero] at hφ
  let c := r / ‖G φ‖
  have hc' : 0 < c := div_pos hr hg
  have he : c * ‖G φ‖ = r := div_mul_cancel₀ _ hg.ne'
  refine ⟨i, c • φ, by rw [gradientTestFunctionLp_smul, norm_smul, Real.norm_of_nonneg hc'.le, he],
    ?_⟩
  simp only [FunLike.coe_smul, gradient_const_smul, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (q _) c]
  rw [integral_const_mul]
  exact lt_of_eq_of_lt (by rw [mul_left_comm c, he]) (mul_lt_mul_of_pos_left hφ hc')
