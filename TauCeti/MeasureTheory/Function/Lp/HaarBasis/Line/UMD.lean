/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Martingale
import TauCeti.Analysis.Normed.Module.UMD.Predictable.TwoSided

/-!
# UMD multiplier bounds for Haar projections on the line

Every finite multiplier of the cancellative Haar projections on a compatible shifted
dyadic grid has Lᵖ seminorm at most the UMD cube bound times the input seminorm.
Coefficients lie in the closed scalar unit disk and may vary between cells in the same
generation. The bound is uniform in the grid, the selected cells and their generations.

The grid averages form a martingale on a cover for Lebesgue measure. Its predictable
coefficient on a cell is that cell's multiplier, with zero used for unselected cells.
Suppressing the initial average and applying the predictable transform estimate retains
the cube constant exactly. This is the finite estimate used to construct the unconditional
Haar decomposition of Bochner Lᵖ on the line.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- A UMD cube bound controls every finite Haar multiplier on a compatible shifted
dyadic grid of the line, with the same constant. Coefficients in the scalar unit disk
may differ between cells of the same generation. It is enough for the input to be
locally integrable; no global integrability or finite Lᵖ seminorm is required. -/
theorem CubeBound.eLpNorm_sum_smul_gridPiece_le (hC : CubeBound 𝕜 E p C)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (b : ℤ → ℝ) (hb : IsDyadicOffset b)
    {f : ℝ → E} (hf : LocallyIntegrable f volume) (s : Finset (ℤ × ℤ))
    (a : ℤ × ℤ → 𝕜) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    eLpNorm (fun x ↦ ∑ i ∈ s, a i • gridPiece b i f x) p volume ≤
      C * eLpNorm f p volume := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let K := s.inf' hs Prod.fst
  let L := s.sup' hs Prod.fst + 1
  have hwin (i : ℤ × ℤ) (hi : i ∈ s) : K ≤ i.1 ∧ i.1 < L := by
    have hlo := Finset.inf'_le Prod.fst hi
    have hhi := Finset.le_sup' Prod.fst hi
    constructor <;> dsimp only [K, L] <;> omega
  have hKL : K ≤ L := by obtain ⟨i, hi⟩ := hs; have := hwin i hi; omega
  let F := dyadicGridFiltration b hb
  let v (j : ℤ) (x : ℝ) : 𝕜 :=
    if (j - 1, dyadicGridIndex b (j - 1) x) ∈ s then
      a (j - 1, dyadicGridIndex b (j - 1) x) else 0
  have hv (j : ℤ) : StronglyMeasurable[F (j - 1)] (v j) := by
    rw [dyadicGridFiltration_apply]
    exact (StronglyMeasurable.of_discrete (f := fun i : ℤ ↦
      if (j - 1, i) ∈ s then a (j - 1, i) else 0) :
        StronglyMeasurable[⊤] _).comp_measurable
      (comap_measurable (m := ⊤) (dyadicGridIndex b (j - 1)))
  have hB (j : ℤ) : eLpNorm (v j) ∞ volume ≤ 1 := by
    rw [eLpNorm_exponent_top ((hv j).mono (F.le (j - 1))).aestronglyMeasurable]
    apply (eLpNormEssSup_le_of_ae_bound (μ := volume) (.of_forall fun x ↦ ?_)).trans_eq
      ENNReal.ofReal_one
    dsimp only [v]
    split_ifs with hi
    · exact ha _ hi
    · simp
  have ht := hC.eLpNorm_add_sum_Ioc_smul_predictable_le
    (martingaleOnCover_dyadicGridAvg b hb hf) hp hptop hKL (fun _ ↦ 0) v
    aestronglyMeasurable_const (by simp) (fun j _ ↦ (hv j).aestronglyMeasurable)
    (fun j _ ↦ hB j)
  simp only [zero_smul, zero_add] at ht
  have heq : (fun x ↦ ∑ i ∈ s, a i • gridPiece b i f x) =
      fun x ↦ ∑ j ∈ Finset.Ioc K L,
        v j x • (dyadicGridAvg b j f x - dyadicGridAvg b (j - 1) f x) :=
    funext fun x ↦ hb.sum_smul_gridPiece_eq s a
      (fun i _ ↦ hf.integrableOn_dyadicGridCell b i.1 i.2) hwin x
  rw [← heq] at ht
  exact ht.trans (mul_le_mul_right ((isRelativeCondExp_dyadicGridAvg b hb L
    (fun j ↦ hf.integrableOn_dyadicGridCell b L j)).eLpNorm_le hp) _)

end TauCeti.UMD
