/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Normalized
public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Characterization
import TauCeti.Analysis.Normed.Module.UMD.FiniteRepresentability
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The sharp UMD test on normalized Haar polynomials of the line

On any one compatible grid, testing phases on arbitrary finite sums of normalized
Haar functions with vector coefficients gives exactly the Paley–Walsh cube bounds.
The forward implication allows all multipliers in the scalar unit disk.

As in `TauCeti.UMD.CubeBound.eLpNorm_sum_haarFun_smul_le` on the unit interval,
we compute the integrals in the completion. For the converse, continuity of finite
synthesis extends the polynomial test to that completion. The projection formula
then gives the hypothesis of `cubeBound_iff_gridHaarProjectionFamily_phase_bound`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, Theorem 4.2.13, pp. 287–290.
-/

public noncomputable section

open MeasureTheory UniformSpace
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} {C : ℝ≥0} {b : ℤ → ℝ}

private theorem eLpNorm_sum_gridHaarFun_completion (p : ℝ≥0∞) (b : ℤ → ℝ)
    (s : Finset (ℤ × ℤ)) (v : ℤ × ℤ → E) :
    eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • (v i : Completion E)) p volume =
      eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • v i) p volume := by
  let R := (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E)
  rw [← R.eLpNorm_comp (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • v i) p volume]
  simp only [map_sum, map_smul]
  simp only [R, Completion.coe_toComplₗᵢ]

/-- A UMD cube bound controls every finite multiplier in the closed unit disk on
normalized Haar polynomials on a compatible grid, with the same constant. -/
theorem CubeBound.eLpNorm_sum_gridHaarFun_smul_le (hC : CubeBound 𝕜 E p C)
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hb : IsDyadicOffset b)
    (s : Finset (ℤ × ℤ)) (v : ℤ × ℤ → E) (a : ℤ × ℤ → 𝕜) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • a i • v i) p volume ≤
      C * eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • v i) p volume := by
  let J := (Completion.toComplₗᵢ : E →ₗᵢ[𝕜] Completion E)
  let f : ℝ → Completion E := fun x ↦ ∑ i ∈ s, gridHaarFun b i x • J (v i)
  have hf : Integrable f := integrable_finsetSum s fun i _ ↦
    (memLp_one_iff_integrable.mp (memLp_gridHaarFun 1 b i)).smul_const _
  have h := (cubeBound_completion_iff.mpr hC).eLpNorm_sum_smul_gridPiece_le
    hp1 hp b hb hf.locallyIntegrable s a ha
  have he : (fun x ↦ ∑ i ∈ s, a i • gridPiece b i f x) =
      fun x ↦ ∑ i ∈ s, gridHaarFun b i x • J (a i • v i) := by
    funext x
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hf.integrableOn.gridPiece_eq_gridHaarFun_smul_integral, map_smul, smul_comm]
    simp only [f, hb.integral_gridHaarFun_smul_sum, ite_eq_left hi]
  rw [he] at h
  simpa only [f, J, Completion.coe_toComplₗᵢ, eLpNorm_sum_gridHaarFun_completion] using h

private theorem gridHaarFun_bound_completion [Fact (1 ≤ p)]
    (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → 𝕜)
    (h : ∀ v : ℤ × ℤ → E,
      eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • a i • v i) p volume ≤
        C * eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • v i) p volume)
    (v : ℤ × ℤ → Completion E) :
    eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • a i • v i) p volume ≤
      C * eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • v i) p volume := by
  have hc : Continuous (fun w : ℤ × ℤ → Completion E ↦
      eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • w i) p volume) := by
    have hm : ∀ i : s, MemLp (gridHaarFun b i) p volume := fun i ↦ memLp_gridHaarFun p b i
    let r : (ℤ × ℤ → Completion E) → (s → Completion E) := fun w i ↦ w i
    have hr : Continuous r := continuous_pi fun i ↦ continuous_apply _
    have hs := ((continuous_synthesisLp hm).comp hr).eNorm
    simp only [Function.comp_def, enorm_synthesisLp, jointSumNorm_def, r] at hs
    convert hs using 1
    funext w
    exact congrArg (eLpNorm · p volume)
      (funext fun x ↦ (Finset.sum_coe_sort s fun i ↦ gridHaarFun b i x • w i).symm)
  let J := (Completion.toComplₗᵢ : E →ₗᵢ[𝕜] Completion E)
  have hd : DenseRange (fun w : ℤ × ℤ → E ↦ fun i ↦ J (w i)) := by
    simp only [J, Completion.coe_toComplₗᵢ]
    exact DenseRange.piMap fun _ ↦ Completion.denseRange_coe
  have ha : Continuous (fun w : ℤ × ℤ → Completion E ↦ fun i ↦ a i • w i) := by fun_prop
  refine hd.induction_on v (isClosed_le (hc.comp ha)
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp hc)) fun w ↦ ?_
  simp only [← J.map_smul]
  simpa only [J, Completion.coe_toComplₗᵢ, eLpNorm_sum_gridHaarFun_completion] using h w

/-- On any fixed compatible grid of the line, finite phase tests on normalized Haar
polynomials characterize the admissible UMD constants, even for incomplete fibres. -/
theorem cubeBound_iff_gridHaarFun_phase_bound (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hb : IsDyadicOffset b) :
    CubeBound 𝕜 E p C ↔
      ∀ (s : Finset (ℤ × ℤ)) (v : ℤ × ℤ → E) (a : ℤ × ℤ → 𝕜), (∀ i ∈ s, ‖a i‖ = 1) →
        eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • a i • v i) p volume ≤
          C * eLpNorm (fun x ↦ ∑ i ∈ s, gridHaarFun b i x • v i) p volume := by
  refine ⟨fun h s v a ha ↦ h.eLpNorm_sum_gridHaarFun_smul_le hp1 hp hb s v a
    (fun i hi ↦ (ha i hi).le), fun h ↦ ?_⟩
  have : Fact (1 ≤ p) := ⟨hp1⟩
  rw [← cubeBound_completion_iff, cubeBound_iff_gridHaarProjectionFamily_phase_bound hp hb]
  intro s f a ha
  have hf := (Lp.memLp f).locallyIntegrable hp1
  let v (i : ℤ × ℤ) := ∫ y, gridHaarFun b i y • f y
  have he (i : ℤ × ℤ) (x : ℝ) : gridPiece b i f x = gridHaarFun b i x • v i :=
    (hf.integrableOn_dyadicGridCell b i.1 i.2).gridPiece_eq_gridHaarFun_smul_integral x
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm, ofReal_norm,
    Lp.eNorm_def, Lp.eNorm_def,
    eLpNorm_congr_ae (gridHaarProjectionFamily_sum_smul_component_ae_eq hb s f a),
    eLpNorm_congr_ae (gridHaarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) hb s f)]
  simp only [he, smul_comm (_ : 𝕜) (_ : ℝ)]
  exact gridHaarFun_bound_completion s a (fun w ↦ h s w a (fun i _ ↦ ha i)) v

end TauCeti.UMD
