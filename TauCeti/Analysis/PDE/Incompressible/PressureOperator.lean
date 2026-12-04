/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Fourier.RieszTransform.Distribution
import TauCeti.Analysis.InnerProductSpace.Harmonic.LiouvilleLp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The pressure operator

Let `E` be a finite-dimensional real inner product space of dimension `d`. For a matrix field
`F : E → (E →L[ℝ] E)` in `Lᵖ`, `1 < p < ∞`, with entries `Fⱼₖ = ⟪eⱼ, F eₖ⟫` in an orthonormal
basis, the **pressure operator** is

`Π F = ∑ⱼₖ Rⱼ Rₖ Fⱼₖ`,

where the `Rⱼ` are the Riesz transforms. It solves the Poisson equation `-Δ(ΠF) = ∂ⱼ∂ₖFⱼₖ` in
distributions. The pressure of an incompressible flow with velocity `u` solves this equation for
`F = u ⊗ u`, and `Π` is also the nonlocal part of the Leray projection on `Lᵖ`.

## The argument

On `L²`, the Riesz transforms act on real functions through the complex ones, and the `Lᵖ` bound
for the Riesz transforms extends `Π` from `L² ∩ Lᵖ` to `Lᵖ`. The Poisson equation holds on
`L²` (`TauCeti.integral_laplacian_smul_rieszTransform_rieszTransform`), and both of its sides are
continuous on `Lᵖ`, so it holds there too. Paired with a test function `φ`, the right-hand side
`∂ⱼ∂ₖFⱼₖ` is the integral of `∑ⱼₖ ∂ⱼ∂ₖφ Fⱼₖ = tr (D(∇φ) F)`, which does not refer to a basis
(`TestFunction.trace_fderiv_gradient_comp_eq_sum`).

For `E` nontrivial, solutions of the Poisson equation in Lebesgue spaces are unique, even when
they lie in different spaces (`MeasureTheory.MemLp.ae_eq_of_integral_laplacian_smul_eq`). So `ΠF`
is characterized by its equation (`TauCeti.ae_eq_pressureOperator_iff`). It follows that `ΠF`
depends neither on the exponent nor on the basis, and that explicit pressures can be checked by
differentiation.

## Main declarations

* `TauCeti.pressureOperator`: the pressure operator `Π` on `Lᵖ`, `1 < p < ∞`.
* `TauCeti.integral_laplacian_mul_pressureOperator`: `-Δ(ΠF) = ∂ⱼ∂ₖFⱼₖ` in distributions.
* `TauCeti.ae_eq_pressureOperator_iff`: for `E` nontrivial, `ΠF` is the only solution in a
  Lebesgue space `Lʳ`, `1 ≤ r < ∞`; `TauCeti.ae_eq_pressureOperator_rankOne_iff` is the case
  `F = v ⊗ u` with `v` constant.
* `TauCeti.pressureOperator_ae_eq`: the pressure operators on different `Lᵖ` agree.
* `TauCeti.pressureOperator_smul_id`: `Π(f · 1) = -f` for `E` nontrivial.
* `TauCeti.pressureOperator_translateLp` and `TauCeti.HasWeakLineDerivOn.pressureOperator`: `Π`
  commutes with translations, hence with weak derivatives.
* `TauCeti.integral_laplacian_mul_pressureOperator_of_hasWeakLineDerivOn`: the Poisson equation
  for the pressure `Π(∂_v F)` of a weak derivative, tested against `Δψ`.
* `TauCeti.ofRealLI_pressureOperator_eq_sum_rieszTransform`: on `L²`,
  `ΠF = ∑ⱼₖ Rⱼ Rₖ Fⱼₖ` in every orthonormal basis.
* `TauCeti.norm_pressureOperator_le_of_ae_eq_rankOne` and
  `TauCeti.norm_pressureOperator_two_le_of_ae_eq_rankOne`: Hölder bounds for `Π(u ⊗ v)`; for
  `u, v ∈ L⁴`, `‖Π(u ⊗ v)‖₂ ≤ d² ‖u‖₄ ‖v‖₄`.

## References

* T. Tao, *254A, Notes 2: Weak solutions of the Navier–Stokes equations*, 2018.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, §1.3.
-/

public section

noncomputable section

open InnerProductSpace Laplacian LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions ENNReal NNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞}

/-! ### Construction -/

/-- The entry `A ↦ ⟪v, A w⟫` of an operator on `E`. -/
private def entryCLM (v w : E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  innerSL ℝ v ∘L ContinuousLinearMap.apply ℝ E w

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem entryCLM_apply (v w : E) (A : E →L[ℝ] E) : entryCLM v w A = ⟪v, A w⟫ := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_entryCLM_apply_le {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (A : E →L[ℝ] E) :
    ‖entryCLM v w A‖ ≤ ‖A‖ := by
  rw [entryCLM_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  simpa [hv, hw] using A.le_opNorm w

/-- The composition `R_v R_w` of two Riesz transforms, as an operator on real functions. -/
private def realRieszTransform₂ (v w : E) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  Lp.reCLM ℂ 2 volume ∘L (rieszTransform ℂ v ∘L rieszTransform ℂ w).restrictScalars ℝ ∘L
    (Lp.ofRealLI ℂ 2 volume).toContinuousLinearMap

private theorem realRieszTransform₂_apply (v w : E) (f : Lp ℝ 2 (volume : Measure E)) :
    realRieszTransform₂ v w f = Lp.reCLM ℂ 2 volume
      (rieszTransform ℂ v (rieszTransform ℂ w (Lp.ofRealLI ℂ 2 volume f))) := by
  simp [realRieszTransform₂]

/-- `R_v R_w` maps real functions to real functions: for real `f`, the complex function `R_v R_w f`
equals its real part, `realRieszTransform₂ v w f`. -/
private theorem ofRealLI_realRieszTransform₂ (v w : E) (f : Lp ℝ 2 (volume : Measure E)) :
    Lp.ofRealLI ℂ 2 volume (realRieszTransform₂ v w f) =
      rieszTransform ℂ v (rieszTransform ℂ w (Lp.ofRealLI ℂ 2 volume f)) := by
  rw [realRieszTransform₂_apply]
  exact Lp.ofRealLI_reCLM_of_mem_selfAdjoint ⟨_, by simp [selfAdjoint.mem_iff]⟩

variable {ι : Type*} [Fintype ι]

/-- The pressure operator `F ↦ ∑ⱼₖ RⱼRₖFⱼₖ` on `L²`, in an orthonormal basis. -/
private def pressureOperatorTwo (b : OrthonormalBasis ι ℝ E) :
    Lp (E →L[ℝ] E) 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  ∑ j, ∑ k, realRieszTransform₂ (b j) (b k) ∘L (entryCLM (b j) (b k)).compLpL 2 volume

/-- `‖R_v R_w f‖_p ≤ C ‖f‖_p` for unit vectors `v` and `w` and real `f`. -/
private theorem exists_eLpNorm_realRieszTransform₂_le [Nontrivial E] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {v w : E}, ‖v‖ = 1 → ‖w‖ = 1 → ∀ f : Lp ℝ 2 (volume : Measure E),
      eLpNorm (realRieszTransform₂ v w f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) hp₁ hp
  refine ⟨C * C, fun {v w} hv hw f ↦ ?_⟩
  have hunit {z : E} (hz : ‖z‖ = 1) (g : Lp ℂ 2 (volume : Measure E)) :
      eLpNorm (rieszTransform ℂ z g) p volume ≤ C * eLpNorm g p volume := by
    have hz' : ‖z‖₊ = 1 := NNReal.eq hz
    simpa [hz'] using hC z g
  set g := Lp.ofRealLI ℂ 2 volume f
  calc eLpNorm (realRieszTransform₂ v w f) p volume
      ≤ eLpNorm (rieszTransform ℂ v (rieszTransform ℂ w g)) p volume := by
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Lp.coeFn_reCLM (rieszTransform ℂ v (rieszTransform ℂ w g))] with x hx
        rw [realRieszTransform₂_apply, hx]
        exact RCLike.norm_re_le_norm _
    _ ≤ C * (C * eLpNorm g p volume) := (hunit hv _).trans (by gcongr; exact hunit hw g)
    _ ≤ (C * C : ℝ≥0) * eLpNorm f p volume := by
        rw [ENNReal.coe_mul, mul_assoc]
        gcongr
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) f] with x hx
        simp [g, hx]

/-- `‖ΠF‖_p ≤ C ‖F‖_p` for `F ∈ L²`. -/
private theorem exists_eLpNorm_pressureOperatorTwo_le (b : OrthonormalBasis ι ℝ E)
    (hp₁ : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ F : Lp (E →L[ℝ] E) 2 (volume : Measure E),
      eLpNorm (pressureOperatorTwo b F) p volume ≤ C * eLpNorm F p volume := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, fun F ↦ ?_⟩
    have hF : F = 0 := ((subsingleton_Lp_iff two_ne_zero ENNReal.ofNat_ne_top).2
      (.inl inferInstance)).elim _ _
    rw [hF, map_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 volume), eLpNorm_zero]
    exact zero_le
  obtain ⟨C, hC⟩ := exists_eLpNorm_realRieszTransform₂_le (E := E) hp₁ hp
  refine ⟨∑ _j : ι, ∑ _k : ι, C, fun F ↦ ?_⟩
  have hterm (j k) : eLpNorm (realRieszTransform₂ (b j) (b k)
      ((entryCLM (b j) (b k)).compLpL 2 volume F)) p volume ≤ C * eLpNorm F p volume := by
    refine (hC (b.norm_eq_one j) (b.norm_eq_one k) _).trans ?_
    gcongr
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(entryCLM (b j) (b k)).coeFn_compLpL F] with x hx
    rw [hx]
    exact norm_entryCLM_apply_le (b.norm_eq_one j) (b.norm_eq_one k) _
  have hsum : pressureOperatorTwo b F =ᵐ[volume] ∑ j, ∑ k,
      ⇑(realRieszTransform₂ (b j) (b k) ((entryCLM (b j) (b k)).compLpL 2 volume F)) := by
    simp only [pressureOperatorTwo, sum_apply, ContinuousLinearMap.comp_apply]
    exact (Lp.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum fun j _ ↦ Lp.coeFn_finsetSum _ _)
  rw [eLpNorm_congr_ae hsum]
  push_cast [Finset.sum_mul]
  exact (eLpNorm_sum_le hp₁.le).trans (Finset.sum_le_sum fun j _ ↦
    (eLpNorm_sum_le hp₁.le).trans (Finset.sum_le_sum fun k _ ↦ hterm j k))

/-- The **pressure operator** `Π F = ∑ⱼₖ Rⱼ Rₖ Fⱼₖ` on matrix fields in `Lᵖ`, `1 < p < ∞`. It is
the continuous extension from `L² ∩ Lᵖ` of this sum of compositions of Riesz transforms, and
`TauCeti.ae_eq_pressureOperator_iff` characterizes it without reference to a basis or to `L²`. -/
def pressureOperator [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    Lp (E →L[ℝ] E) p (volume : Measure E) →L[ℝ] Lp ℝ p (volume : Measure E) :=
  ContinuousLinearMap.strongTypeExtension
    (pressureOperatorTwo (stdOrthonormalBasis ℝ E))
    (exists_eLpNorm_pressureOperatorTwo_le (stdOrthonormalBasis ℝ E) hp₁ hp).choose
    (fun F _ ↦ (exists_eLpNorm_pressureOperatorTwo_le _ hp₁ hp).choose_spec F) hp

/-! ### The Poisson equation -/

/-- `Δ (R_v R_w f) = -∂_v ∂_w f` in distributions, for real `f ∈ L²`. -/
private theorem integral_laplacian_mul_realRieszTransform₂ (v w : E)
    (f : Lp ℝ 2 (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * realRieszTransform₂ v w f x = -∫ x, (∂_{v} (∂_{w} φ)) x * f x := by
  set g := Lp.ofRealLI ℂ 2 volume f
  set G := rieszTransform ℂ v (rieszTransform ℂ w g)
  have h := congrArg Complex.reCLM
    (integral_laplacian_smul_rieszTransform_rieszTransform v w g φ)
  rw [map_neg, ← Complex.reCLM.integral_comp_comm
      (φ.integrable_laplacian_smul_of_memLp le_top (Lp.memLp G)),
    ← Complex.reCLM.integral_comp_comm
      ((∂_{v} (∂_{w} φ)).integrable_smul_of_memLp (Lp.memLp g))] at h
  refine (integral_congr_ae ?_).trans (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [Lp.coeFn_reCLM G] with x hx
    simp [realRieszTransform₂_apply, g, G, hx]
  · filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) f] with x hx
    simp [g, hx]

variable [Fact (1 ≤ p)]

/-- The functional `F ↦ ∑ⱼₖ ∫ ∂ⱼ∂ₖφ Fⱼₖ`, the pairing of `∂ⱼ∂ₖFⱼₖ` with the test function `φ`. -/
private def hessianPairingCLM (b : OrthonormalBasis ι ℝ E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Lp (E →L[ℝ] E) p (volume : Measure E) →L[ℝ] ℝ :=
  ∑ j, ∑ k, TestFunction.lpPairingCLM (.mul ℝ ℝ) p volume (∂_{b j} (∂_{b k} φ)) ∘L
    (entryCLM (b j) (b k)).compLpL p volume

/-- The pairing of `∂ⱼ∂ₖFⱼₖ` with a test function does not depend on the basis. -/
private theorem hessianPairingCLM_apply (b : OrthonormalBasis ι ℝ E) (φ : 𝓓((⊤ : Opens E), ℝ))
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    hessianPairingCLM b φ F =
      ∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L F x : E →L[ℝ] E) := by
  have hint (j k) : Integrable fun x ↦ (∂_{b j} (∂_{b k} φ)) x * ⟪b j, F x (b k)⟫ := by
    simpa only [smul_eq_mul, Function.comp_apply, entryCLM_apply] using
      (∂_{b j} (∂_{b k} φ)).integrable_smul_of_memLp
        ((entryCLM (b j) (b k)).comp_memLp' (Lp.memLp F))
  simp only [TestFunction.trace_fderiv_gradient_comp_eq_sum b]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
  simp only [hessianPairingCLM, sum_apply, ContinuousLinearMap.comp_apply,
    TestFunction.lpPairingCLM_apply, ContinuousLinearMap.mul_apply']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint j k]
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
  filter_upwards [(entryCLM (b j) (b k)).coeFn_compLpL F] with x hx
  rw [hx, entryCLM_apply]

/-- The Poisson equation for the pressure operator on `L²`. -/
private theorem integral_laplacian_mul_pressureOperatorTwo (b : OrthonormalBasis ι ℝ E)
    (F : Lp (E →L[ℝ] E) 2 (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * pressureOperatorTwo b F x = -hessianPairingCLM b φ F := by
  suffices h : TestFunction.lpPairingCLM (.mul ℝ ℝ) 2 volume (laplacianCLM ℝ E _ φ)
      (pressureOperatorTwo b F) = -hessianPairingCLM b φ F by simpa using h
  simp only [pressureOperatorTwo, hessianPairingCLM, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, TestFunction.lpPairingCLM_apply,
    ContinuousLinearMap.mul_apply', TestFunction.laplacianCLM_apply,
    integral_laplacian_mul_realRieszTransform₂, Finset.sum_neg_distrib]

/-- On `L² ∩ Lᵖ`, the pressure operator is the one defined on `L²`. -/
private theorem coeFn_pressureOperator_of_memLp_two (hp₁ : 1 < p) (hp : p ≠ ∞)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) (hF : MemLp F 2 volume) :
    pressureOperator hp₁ hp F =ᵐ[volume]
      pressureOperatorTwo (stdOrthonormalBasis ℝ E) (hF.toLp F) := by
  have hFp : MemLp (hF.toLp F) p volume := (Lp.memLp F).ae_eq hF.coeFn_toLp.symm
  have h : hFp.toLp (hF.toLp F) = F := Lp.ext (hFp.coeFn_toLp.trans hF.coeFn_toLp)
  conv_lhs => rw [← h]
  exact ContinuousLinearMap.strongTypeExtension_apply_of_memLp _ _ _ hp _ hFp

/-- **The Poisson equation for the pressure.** For `F ∈ Lᵖ`, `-Δ(ΠF) = ∂ⱼ∂ₖFⱼₖ` in distributions:
`∫ Δφ ΠF = -∫ tr (D(∇φ) F)` for every test function `φ`, where `tr (D(∇φ) F) = ∑ⱼₖ ∂ⱼ∂ₖφ Fⱼₖ`
in every orthonormal basis (`TestFunction.trace_fderiv_gradient_comp_eq_sum`). -/
theorem integral_laplacian_mul_pressureOperator (hp₁ : 1 < p) (hp : p ≠ ∞)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * pressureOperator hp₁ hp F x =
      -∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L F x : E →L[ℝ] E) := by
  -- Both sides are continuous in `F ∈ Lᵖ`, so `F ∈ L²` suffices.
  suffices h : ⇑(TestFunction.lpPairingCLM (.mul ℝ ℝ) p volume (laplacianCLM ℝ E _ φ) ∘L
      pressureOperator hp₁ hp) = ⇑(-hessianPairingCLM (p := p) (stdOrthonormalBasis ℝ E) φ) by
    simpa [hessianPairingCLM_apply] using congrFun h F
  refine Continuous.ext_on (dense_lpTwoSubmodule hp) (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) fun G hG ↦ ?_
  have hG₂ : MemLp G 2 volume := (mem_lpTwoSubmodule G).1 hG
  have h := integral_laplacian_mul_pressureOperatorTwo (stdOrthonormalBasis ℝ E) (hG₂.toLp G) φ
  rw [hessianPairingCLM_apply] at h
  simp only [ContinuousLinearMap.comp_apply, neg_apply, TestFunction.lpPairingCLM_apply,
    ContinuousLinearMap.mul_apply', TestFunction.laplacianCLM_apply, hessianPairingCLM_apply]
  rw [integral_congr_ae ((coeFn_pressureOperator_of_memLp_two hp₁ hp G hG₂).mono
      fun x hx ↦ congrArg _ hx), h]
  exact congrArg Neg.neg (integral_congr_ae (hG₂.coeFn_toLp.mono fun x hx ↦ by simp only [hx]))

/-- **The pressure is characterized by its Poisson equation.** For `E` nontrivial and `F ∈ Lᵖ`,
the pressure `ΠF` is the only function in a Lebesgue space `Lʳ`, `1 ≤ r < ∞`, that solves
`-Δq = ∂ⱼ∂ₖFⱼₖ` in distributions. The exponent `r` need not be `p`. -/
theorem ae_eq_pressureOperator_iff [Nontrivial E] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) {q : E → ℝ} {r : ℝ≥0∞} (hr₁ : 1 ≤ r)
    (hr : r ≠ ∞) (hq : MemLp q r volume) :
    q =ᵐ[volume] pressureOperator hp₁ hp F ↔ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x * q x =
        -∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L F x : E →L[ℝ] E) := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ ?_⟩
  · rw [← integral_laplacian_mul_pressureOperator hp₁ hp F φ]
    exact integral_congr_ae (h.mono fun x hx ↦ congrArg _ hx)
  · exact hq.ae_eq_of_integral_laplacian_smul_eq hr₁ hr Fact.out hp (Lp.memLp _) fun φ ↦
      (h φ).trans (integral_laplacian_mul_pressureOperator hp₁ hp F φ).symm

/-- **The pressure does not depend on the exponent**: if `F ∈ Lᵖ ∩ L^q`, then the pressure
operators on `Lᵖ` and on `L^q` send `F` to the same function. -/
theorem pressureOperator_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (hp₁ : 1 < p) (hp : p ≠ ∞) (hq₁ : 1 < q)
    (hq : q ≠ ∞) {F : Lp (E →L[ℝ] E) p (volume : Measure E)}
    {G : Lp (E →L[ℝ] E) q (volume : Measure E)} (hFG : F =ᵐ[volume] G) :
    pressureOperator hp₁ hp F =ᵐ[volume] pressureOperator hq₁ hq G := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hF : F = 0 :=
      ((subsingleton_Lp_iff (zero_lt_one.trans hp₁).ne' hp).2 (.inl inferInstance)).elim _ _
    have hG : G = 0 :=
      ((subsingleton_Lp_iff (zero_lt_one.trans hq₁).ne' hq).2 (.inl inferInstance)).elim _ _
    rw [hF, hG, map_zero, map_zero]
    exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  refine (ae_eq_pressureOperator_iff hq₁ hq G Fact.out hp (Lp.memLp _)).2 fun φ ↦ ?_
  rw [integral_laplacian_mul_pressureOperator]
  exact congrArg Neg.neg (integral_congr_ae (hFG.mono fun x hx ↦ by simp only [hx]))

/-- **The pressure of a scalar multiple of the identity** is `Π(f · 1) = ∑ⱼ Rⱼ Rⱼ f = -f`, for `E`
nontrivial. -/
theorem pressureOperator_smul_id [Nontrivial E] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure E)) :
    pressureOperator hp₁ hp
      ((ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ E)).compLp f) = -f := by
  refine (Lp.ext ?_).symm
  refine (ae_eq_pressureOperator_iff hp₁ hp _ Fact.out hp (Lp.memLp _)).2 fun φ ↦ ?_
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg f, (ContinuousLinearMap.toSpanSingleton ℝ
    (ContinuousLinearMap.id ℝ E)).coeFn_compLp f] with x h₁ h₂
  rw [h₁, h₂, laplacian_eq_trace_iteratedGradientChain_one]
  simp [mul_comm]

/-- **The pressure of `v ⊗ u`, for a constant vector `v`.** For `E` nontrivial and `u ∈ Lᵖ`, the
function `Π (v ⊗ u) = ∑ₖ R_v Rₖ uₖ` is the only function in a Lebesgue space `Lʳ`, `1 ≤ r < ∞`,
that solves `-Δq = ∂_v (div u)` in distributions, that is, `∫ Δφ q = -∫ ⟪u, ∇(∂_v φ)⟫` for every
test function `φ`. -/
theorem ae_eq_pressureOperator_rankOne_iff [Nontrivial E] (hp₁ : 1 < p) (hp : p ≠ ∞) (v : E)
    (u : Lp E p (volume : Measure E)) {q : E → ℝ} {r : ℝ≥0∞} (hr₁ : 1 ≤ r) (hr : r ≠ ∞)
    (hq : MemLp q r volume) :
    q =ᵐ[volume] pressureOperator hp₁ hp
        ((rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).compLp u) ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, Δ (φ : E → ℝ) x * q x =
        -∫ x, ⟪u x, ∇ (∂_{v} φ : 𝓓((⊤ : Opens E), ℝ)) x⟫ := by
  rw [ae_eq_pressureOperator_iff hp₁ hp _ hr₁ hr hq]
  refine forall_congr' fun φ ↦ ?_
  have h : ∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L
      (rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).compLp u x : E →L[ℝ] E) =
      ∫ x, ⟪u x, ∇ (∂_{v} φ : 𝓓((⊤ : Opens E), ℝ)) x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [(rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).coeFn_compLp u] with x hx
    rw [hx, comp_rankOne, trace_rankOne,
      TestFunction.fderiv_gradient_apply]
  rw [h]

/-! ### Translations and weak derivatives -/

/-- **The pressure operator commutes with translations**: `Π (F (· + a)) = (Π F) (· + a)`. -/
theorem pressureOperator_translateLp (hp₁ : 1 < p) (hp : p ≠ ∞) (a : E)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    pressureOperator hp₁ hp (volume.translateLp p a F) =
      volume.translateLp p a (pressureOperator hp₁ hp F) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton (Lp (E →L[ℝ] E) p (volume : Measure E)) :=
      (subsingleton_Lp_iff (zero_lt_one.trans hp₁).ne' hp).2 (.inl inferInstance)
    rw [Subsingleton.elim F 0, map_zero, map_zero, map_zero]
  -- `(ΠF)(· + a)` solves the Poisson equation for `F (· + a)`: test the equation for `F` against
  -- the translate `φ (· - a)` and change variables.
  refine (Lp.ext ((ae_eq_pressureOperator_iff hp₁ hp _ Fact.out hp (Lp.memLp _)).2
    fun φ ↦ ?_)).symm
  let ψ : 𝓓((⊤ : Opens E), ℝ) := translateTestFunction (h := a) (fun _ _ ↦ Opens.mem_top _) φ
  have hΔ (y : E) : Δ (ψ : E → ℝ) y = Δ (φ : E → ℝ) (y - a) := by
    rw [show (ψ : E → ℝ) = fun y ↦ φ (y - a) from funext (translateTestFunction_apply _ φ)]
    simpa only [← sub_eq_add_neg] using congrFun (laplacian_comp_add_right (φ : E → ℝ) (-a)) y
  have hD (y : E) : fderiv ℝ (∇ (ψ : E → ℝ)) y = fderiv ℝ (∇ (φ : E → ℝ)) (y - a) :=
    fderiv_gradient_translateTestFunction _ φ y
  have h := integral_laplacian_mul_pressureOperator hp₁ hp F ψ
  simp only [hΔ, hD] at h
  have h₁ := Measure.integral_translateLp (fun x (y : ℝ) ↦ Δ (φ : E → ℝ) x * y) a
    (pressureOperator hp₁ hp F)
  have h₂ := Measure.integral_translateLp
    (fun x (A : E →L[ℝ] E) ↦ LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L A : E →L[ℝ] E))
    a F
  rw [h₁, h₂, h]

/-- **The pressure operator commutes with weak derivatives**: if `F ∈ Lᵖ` has weak derivative
`F' ∈ Lᵖ` in the direction `v` on the whole space, then `ΠF` has weak derivative `ΠF'`. -/
theorem HasWeakLineDerivOn.pressureOperator (hp₁ : 1 < p) (hp : p ≠ ∞)
    {F F' : Lp (E →L[ℝ] E) p (volume : Measure E)} {v : E}
    (h : HasWeakLineDerivOn volume ⊤ F F' v) :
    HasWeakLineDerivOn volume ⊤ (TauCeti.pressureOperator hp₁ hp F)
      (TauCeti.pressureOperator hp₁ hp F') v :=
  h.map_of_translateLp _ (pressureOperator_translateLp hp₁ hp) hp hp

/-- **The pressure of a weak derivative**: if `F'` is the weak derivative of `F` in the direction
`v`, then `∫ Δψ Π(F') = -∫ Δ(∂_v ψ) ΠF = ∫ tr (D(∇ ∂_v ψ) F)` for every test function `ψ`. -/
theorem integral_laplacian_mul_pressureOperator_of_hasWeakLineDerivOn (hp₁ : 1 < p)
    (hp : p ≠ ∞) {F F' : Lp (E →L[ℝ] E) p (volume : Measure E)} {v : E}
    (h : HasWeakLineDerivOn volume ⊤ F F' v) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (ψ : E → ℝ) x * pressureOperator hp₁ hp F' x =
      ∫ x, LinearMap.trace ℝ E
        (fderiv ℝ (∇ (∂_{v} ψ : 𝓓((⊤ : Opens E), ℝ))) x ∘L F x : E →L[ℝ] E) := by
  have h₁ := (h.pressureOperator hp₁ hp).integral_lineDeriv_smul_eq_neg_integral_smul
    (laplacianCLM ℝ E _ ψ)
  simp_rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_laplacianCLM,
    TestFunction.laplacianCLM_apply, smul_eq_mul, integral_laplacian_mul_pressureOperator] at h₁
  rw [integral_laplacian_mul_pressureOperator]
  linarith

/-! ### The Riesz transforms -/

/-- The pressure operator on `L²` can be computed in every orthonormal basis. -/
private theorem pressureOperator_two_eq (b : OrthonormalBasis ι ℝ E) :
    pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top = pressureOperatorTwo b := by
  refine ContinuousLinearMap.ext fun F ↦ ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hF : F = 0 := ((subsingleton_Lp_iff two_ne_zero ENNReal.ofNat_ne_top).2
      (.inl inferInstance)).elim _ _
    rw [hF, map_zero, map_zero]
  refine (Lp.ext ((ae_eq_pressureOperator_iff ENNReal.one_lt_two ENNReal.ofNat_ne_top F one_le_two
    ENNReal.ofNat_ne_top (Lp.memLp _)).2 fun φ ↦ ?_)).symm
  simpa only [hessianPairingCLM_apply] using integral_laplacian_mul_pressureOperatorTwo b F φ

/-- **The pressure operator in terms of the Riesz transforms.** For `F ∈ L²` and every
orthonormal basis `eⱼ`, `ΠF = ∑ⱼₖ Rⱼ Rₖ Fⱼₖ` with `Fⱼₖ = ⟪eⱼ, F eₖ⟫`. The Riesz transforms act on
complex functions, and this identity of complex functions includes the statement that the sum
is real. -/
theorem ofRealLI_pressureOperator_eq_sum_rieszTransform (b : OrthonormalBasis ι ℝ E)
    (F : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
    Lp.ofRealLI ℂ 2 volume (pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top F) =
      ∑ j, ∑ k, rieszTransform ℂ (b j) (rieszTransform ℂ (b k) (Lp.ofRealLI ℂ 2 volume
        ((innerSL ℝ (b j) ∘L ContinuousLinearMap.apply ℝ E (b k)).compLp F))) := by
  simp only [pressureOperator_two_eq b, pressureOperatorTwo, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply,
    ofRealLI_realRieszTransform₂, entryCLM]

/-- The operator norm of the pressure operator on `L²` is at most `d²`, where `d` is the
dimension of `E`. -/
theorem norm_pressureOperator_two_le :
    ‖pressureOperator (E := E) ENNReal.one_lt_two ENNReal.ofNat_ne_top‖ ≤
      Module.finrank ℝ E ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have hR {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (f : Lp ℝ 2 (volume : Measure E)) :
      ‖realRieszTransform₂ v w f‖ ≤ ‖f‖ := by
    have hunit {z : E} (hz : ‖z‖ = 1) (g : Lp ℂ 2 (volume : Measure E)) :
        ‖rieszTransform ℂ z g‖ ≤ ‖g‖ := by
      simpa [hz] using (rieszTransform ℂ z).le_of_opNorm_le (norm_rieszTransform_le z) g
    rw [← (Lp.ofRealLI ℂ 2 volume).norm_map, ofRealLI_realRieszTransform₂,
      ← (Lp.ofRealLI ℂ 2 volume).norm_map f]
    exact (hunit hv _).trans (hunit hw _)
  rw [pressureOperator_two_eq b]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  have hterm (j k) : ‖realRieszTransform₂ (b j) (b k)
      ((entryCLM (b j) (b k)).compLpL 2 volume F)‖ ≤ ‖F‖ := by
    refine (hR (b.norm_eq_one j) (b.norm_eq_one k) _).trans (Lp.norm_le_norm_of_ae_le ?_)
    filter_upwards [(entryCLM (b j) (b k)).coeFn_compLpL F] with x hx
    rw [hx]
    exact norm_entryCLM_apply_le (b.norm_eq_one j) (b.norm_eq_one k) _
  simp only [pressureOperatorTwo, sum_apply, ContinuousLinearMap.comp_apply]
  refine (norm_sum_le_of_le _ fun j _ ↦ norm_sum_le_of_le _ fun k _ ↦ hterm j k).trans_eq ?_
  simp [sq, mul_assoc]

/-- **Hölder's inequality for the pressure of a tensor product**: if `u ∈ Lʳ`, `v ∈ Lˢ` and
`1/p = 1/r + 1/s`, then `‖Π(u ⊗ v)‖_p ≤ ‖Π‖ ‖u‖_r ‖v‖_s`. Here `‖Π‖` is the operator norm of `Π` on
`Lᵖ`, which depends only on `E` and `p`. -/
theorem norm_pressureOperator_le_of_ae_eq_rankOne (hp₁ : 1 < p) (hp : p ≠ ∞) {r s : ℝ≥0∞}
    [r.HolderTriple s p] (u : Lp E r (volume : Measure E))
    (v : Lp E s (volume : Measure E)) {F : Lp (E →L[ℝ] E) p (volume : Measure E)}
    (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (u x) (v x)) :
    ‖pressureOperator hp₁ hp F‖ ≤ ‖pressureOperator (E := E) hp₁ hp‖ * (‖u‖ * ‖v‖) := by
  refine ContinuousLinearMap.le_opNorm_of_le (f := pressureOperator (E := E) hp₁ hp) ?_
  -- `F` is the Hölder product of `u` and `v` under the bilinear map `rankOne`, of norm `≤ 1`.
  -- Instance search finds the norm on `E →L[ℝ] E →L[ℝ] (E →L[ℝ] E)` only once the normed
  -- structure of the codomain `E →L[ℝ] E` is a local instance.
  let : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  set B : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := rankOne ℝ
  have hB : ‖B‖ ≤ 1 :=
    B.opNorm_le_bound₂ zero_le_one fun x y ↦ by simpa only [one_mul] using (norm_rankOne x y).le
  rw [Lp.ext (hF.trans (B.coeFn_holder u v).symm)]
  -- `norm_nonneg` needs `Fact (1 ≤ r)`, which a Hölder triple does not provide.
  have hu : 0 ≤ ‖u‖ := Lp.coe_nnNorm u ▸ ‖u‖₊.coe_nonneg
  have hv : 0 ≤ ‖v‖ := Lp.coe_nnNorm v ▸ ‖v‖₊.coe_nonneg
  exact (B.norm_holder_apply_apply_le u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hu hB) hv)

/-- **The pressure of a tensor product of `L⁴` fields** is square integrable:
`‖Π(u ⊗ v)‖₂ ≤ d² ‖u‖₄ ‖v‖₄`, where `d` is the dimension of `E`. -/
theorem norm_pressureOperator_two_le_of_ae_eq_rankOne
    (u v : Lp E 4 (volume : Measure E)) {F : Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (u x) (v x)) :
    ‖pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top F‖ ≤
      Module.finrank ℝ E ^ 2 * (‖u‖ * ‖v‖) := by
  have : (4 : ℝ≥0∞).HolderTriple 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  refine (norm_pressureOperator_le_of_ae_eq_rankOne _ _ u v hF).trans ?_
  exact mul_le_mul_of_nonneg_right norm_pressureOperator_two_le
    (mul_nonneg (Lp.coe_nnNorm u ▸ ‖u‖₊.coe_nonneg) (Lp.coe_nnNorm v ▸ ‖v‖₊.coe_nonneg))

end TauCeti
