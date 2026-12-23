/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.HessianMultiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Basic
import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
import TauCeti.Analysis.PDE.HeatKernel.Core
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TestFunction.Lp

/-!
# Weak second derivatives from bounded Hessian multipliers

A bounded realization of the Hessian symbol sends the distributional Laplacian of an
`Lᵖ` function to its second directional derivative. Smooth compactly supported graph
approximation makes this identification without assuming that any first derivative exists.
The estimate retains the multiplier constant and uses the existing iterated weak-derivative API.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Proposition 5.5.4 and Lemma 5.5.5.
* The same authors, [Erratum to Lemma 5.5.5](https://fa.ewi.tudelft.nl/~neerven/ABS/errata-vol1.pdf).
-/

public noncomputable section

open MeasureTheory Filter TopologicalSpace InnerProductSpace FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap Laplacian LineDeriv Topology Distributions

namespace ContinuousLinearMap

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A realization of the Hessian multiplier sends the Laplacian of a Schwartz function to
its second directional derivative, at every exponent at least one. -/
theorem apply_laplacian_eq_lineDerivOp_lineDerivOp_of_hessianSymbol
    (T : Lp X p (volume : Measure E) →L[ℂ] Lp X p (volume : Measure E)) (v w : E)
    (hT : ∀ (a : E → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : E → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ TauCeti.hessianSymbol v w ξ • a ξ)) (u : 𝓢(E, X)) :
    T ((Δ u).toLp p volume) = (∂_{v} (∂_{w} u)).toLp p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have heq : (fun ξ ↦ TauCeti.hessianSymbol v w ξ • 𝓕 ((Δ u : 𝓢(E, X)) : E → X) ξ) =
      𝓕 ((∂_{v} (∂_{w} u) : 𝓢(E, X)) : E → X) := by
    ext ξ
    simpa only [SchwartzMap.fourier_coe] using
      (u.fourier_lineDerivOp_lineDerivOp_apply_eq_hessianSymbol_smul v w ξ).symm
  have hout := TauCeti.fourierMultiplier_apply_schwartz_of_frequency
    (m := fun ξ ↦ TauCeti.hessianSymbol v w ξ • ContinuousLinearMap.id ℂ X) hT (Δ u)
  simp only [smul_apply, id_apply] at hout
  rw [heq, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    fourierInv_fourier_eq] at hout
  exact Lp.ext (hout.trans ((∂_{v} (∂_{w} u)).coeFn_toLp hp0 volume).symm)

end ContinuousLinearMap

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A bounded Hessian multiplier applied to a weak Laplacian is the weak second directional
derivative. Neither intermediate first derivative is assumed to belong to `Lᵖ`. -/
theorem hasWeakIteratedLineDerivOn_of_hessianSymbol
    (hp : p ≠ ∞) (v w : E)
    (T : Lp X p (volume : Measure E) →L[ℂ] Lp X p (volume : Measure E))
    (hT : ∀ (a : E → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : E → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ hessianSymbol v w ξ • a ξ))
    {f g : Lp X p (volume : Measure E)} (hfg : (f, g) ∈ (weakLaplacianLp E X p).graph) :
    HasWeakIteratedLineDerivOn volume ⊤ (f : E → X) (T g : E → X) ![w, v] := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine hasWeakIteratedLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    ((Lp.memLp f).locallyIntegrable (Fact.out : 1 ≤ p)).locallyIntegrableOn _,
    ((Lp.memLp (T g)).locallyIntegrable (Fact.out : 1 ≤ p)).locallyIntegrableOn _, fun φ ↦ ?_⟩
  simp only [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_fin_zero,
    Matrix.cons_val_zero, Fin.tail_vecCons, neg_one_sq, one_smul]
  let L : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] Lp X p (volume : Measure E) →L[ℝ] X :=
    TestFunction.lpPairingCLM (ContinuousLinearMap.lsmul ℝ ℝ) p volume
  have hparts (u : 𝓢(E, X)) :
      L (∂_{w} (∂_{v} φ)) (u.toLp p volume) = L φ (T ((Δ u).toLp p volume)) := by
    simp only [L, TestFunction.lpPairingCLM_apply, ContinuousLinearMap.lsmul_apply]
    rw [T.apply_laplacian_eq_lineDerivOp_lineDerivOp_of_hessianSymbol v w hT]
    have hl := integral_congr_ae ((u.coeFn_toLp hp0 volume).mono fun x hx ↦
      congrArg ((∂_{w} (∂_{v} φ)) x • ·) hx)
    have hr := integral_congr_ae (((∂_{v} (∂_{w} u)).coeFn_toLp hp0 volume).mono fun x hx ↦
      congrArg (φ x • ·) hx)
    rw [hl, hr]
    have hrev : (![w, v] : Fin 2 → E) ∘ Fin.rev = ![v, w] := by
      ext i
      fin_cases i <;> rfl
    have hb := SchwartzMap.integral_bilinear_iteratedLineDerivOp_left_eq_neg_one_pow_smul_right
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) ![w, v]
      (TestFunction.toSchwartzMapCLM ℝ φ) u
    simpa only [hrev, LineDeriv.iteratedLineDerivOp_succ_left,
      Matrix.cons_val_zero, Fin.tail_vecCons, LineDeriv.iteratedLineDerivOp_fin_zero,
      ← TestFunction.toSchwartzMapCLM_lineDerivOp, TestFunction.coe_toSchwartzMapCLM,
      ContinuousLinearMap.lsmul_apply, neg_one_sq, one_smul] using hb
  let S := LinearMap.range (TestFunction.ambientToLp ℝ p (volume : Measure E) :
    𝓓((⊤ : Opens E), X) →L[ℝ] Lp X p (volume : Measure E)).toLinearMap
  let P := {q : Lp X p (volume : Measure E) × Lp X p (volume : Measure E) |
    L (∂_{w} (∂_{v} φ)) q.1 = L φ (T q.2)}
  have hclosed : IsClosed P := isClosed_eq
    ((L _).continuous.comp continuous_fst)
    ((L _).continuous.comp (T.continuous.comp continuous_snd))
  have hsub : (((weakLaplacianLp E X p).domRestrict S).graph : Set _) ⊆ P := by
    intro q hq
    obtain ⟨u, rfl⟩ := graph_weakLaplacianLp_domRestrict_subset_range_toLp_laplacian hq
    exact hparts u
  have hcore := weakLaplacianLp_hasCore_range_ambientToLp (E := E) (F := X) hp
  have h := hcore.graph_subset_of_isClosed hclosed hsub hfg
  simpa only [P, Set.mem_ofPred_eq, L, TestFunction.lpPairingCLM_apply,
    ContinuousLinearMap.lsmul_apply] using h

/-- A finite Hessian multiplier bound gives an `Lᵖ` weak second directional derivative of
every function whose weak Laplacian belongs to `Lᵖ`, with the same bound. -/
theorem FourierMultiplierBound.exists_hasWeakIteratedLineDerivOn_of_mem_graph_weakLaplacianLp
    (hp : p ≠ ∞) {v w : E} {C : ℝ≥0}
    (h : FourierMultiplierBound p
      (fun ξ ↦ hessianSymbol v w ξ • ContinuousLinearMap.id ℂ X) C)
    {f g : Lp X p (volume : Measure E)} (hfg : (f, g) ∈ (weakLaplacianLp E X p).graph) :
    ∃ d : Lp X p (volume : Measure E), ‖d‖ ≤ C * ‖g‖ ∧
      HasWeakIteratedLineDerivOn volume ⊤ (f : E → X) (d : E → X) ![w, v] := by
  obtain ⟨T, hnorm, hT, _⟩ := exists_fourierMultiplier_extension hp
    (fun _ ha _ ↦ h.isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ (h.memLp_and_eLpNorm_le ha hap).2)
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hT
  refine ⟨T g, (T.le_opNorm g).trans ?_,
    hasWeakIteratedLineDerivOn_of_hessianSymbol hp v w T hT hfg⟩
  exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg g)

end TauCeti
