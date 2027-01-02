/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Martingale
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Projection
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
public import TauCeti.Analysis.Normed.Module.RademacherSum.Coordinate
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Convergence
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.MeasureTheory.Function.Lp.Unconditional

/-!
# Randomized Haar sums on shifted line grids

Each one-sided randomized martingale bound gives the corresponding bound for finite
Banach-valued Haar sums on every compatible shifted dyadic grid, with exactly the same
constant. Signs are assigned independently to individual cells, including cells of the
same generation. The upper and lower estimates are proved separately and do not assume
that the fibre is UMD.

The dyadic expectations of a finite Haar polynomial form a finite martingale. At a fixed
spatial point at most one cell of each generation contributes, so grouping the pieces by
generation preserves the randomized seminorm. This identifies the Haar tests with the
martingale difference tests without changing either one-sided constant.

For `1 < p < ∞` and finite upper and lower bounds, the independently signed Haar expansion
of a Bochner function on the line converges unconditionally in the Bochner `Lᵖ` space of
`Lᵖ(ℝ; E)`-valued random variables, with one Rademacher coordinate for each cell. Its sum `F`
satisfies `‖F‖ ≤ B * ‖f‖` and `‖f‖ ≤ A * ‖F‖`, where `B` and `A` are the upper and lower
constants. The finite estimates are relative to the Haar partial sums of `f`, which
converge unconditionally to `f` but need not be contractive on the line.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, Theorem 4.2.13, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {b : ℤ → ℝ} (hb : IsDyadicOffset b) (f : ℝ → E) (s : Finset (ℤ × ℤ))
  {p : ℝ≥0∞}

omit [CompleteSpace E] in
private theorem gridPolynomial_fiber_eq (K : ℤ) (N : ℕ) (φ : s → Fin N)
    (hφ : ∀ i : s, K + (φ i : ℤ) = i.val.1) (j : Fin N) (x : ℝ) :
    (∑ i : s with φ i = j, gridPiece b i f x) =
      ∑ i ∈ s with i.1 = K + j, gridPiece b i f x := by
  have hφ' (i : s) : φ i = j ↔ i.val.1 = K + j := by
    rw [← hφ i, add_right_inj, Nat.cast_inj, Fin.val_inj]
  simp only [sum_filter, hφ']
  exact Finset.sum_coe_sort s (fun i ↦ if i.1 = K + j then gridPiece b i f x else 0)

omit [CompleteSpace E] in
private theorem gridPolynomial_random_norm (K : ℤ) (N : ℕ) (φ : s → Fin N)
    (hφ : ∀ i : s, K + (φ i : ℤ) = i.val.1) :
    rademacherELpNorm
      (fun j : Fin N ↦ fun x ↦ ∑ i ∈ s with i.1 = K + j, gridPiece b i f x) p volume =
        rademacherELpNorm (fun i : s ↦ gridPiece b i f) p volume := by
  have heq := gridPolynomial_fiber_eq (b := b) f s K N φ hφ
  simp_rw [← heq]
  apply rademacherELpNorm_sum_fiberwise _ _ _ φ
    (fun i ↦ by simpa only [gridPiece_def] using
      (memLp_haarPiece p _ _ f).aestronglyMeasurable)
  exact .of_forall fun x i hi j hj hij ↦ by
    have hgen : i.val.1 = j.val.1 := by rw [← hφ i, ← hφ j, hij]
    have hmem {a : s} (ha : gridPiece b a f x ≠ 0) :
        x ∈ dyadicGridCell b a.val.1 a.val.2 := by
      by_contra hn
      exact ha (gridPiece_of_notMem hn f)
    apply Subtype.ext
    apply Prod.ext hgen
    exact (dyadicGridIndex_eq_iff.mpr (hmem hi)).symm.trans
      (by simpa only [hgen] using dyadicGridIndex_eq_iff.mpr (hmem hj))

namespace UMD

/-- Each upper or lower randomized martingale bound controls the corresponding finite
Haar sum on every compatible shifted line grid, with the same constant. Signs are
independent for individual cells. No bound in the opposite direction is assumed,
and no integrability assumption is needed on the input of the Haar projections. -/
theorem RandomBound.le_sum_gridPiece {upper : Bool} {C : ℝ≥0}
    (hC : RandomBound E upper p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hb : IsDyadicOffset b) (f : ℝ → E) (s : Finset (ℤ × ℤ)) :
    (if upper then rademacherELpNorm (fun i : s ↦ gridPiece b i f) p volume
      else eLpNorm (fun x ↦ ∑ i ∈ s, gridPiece b i f x) p volume) ≤
      C * (if upper then eLpNorm (fun x ↦ ∑ i ∈ s, gridPiece b i f x) p volume
        else rademacherELpNorm (fun i : s ↦ gridPiece b i f) p volume) := by
  classical
  obtain ⟨K, hK⟩ := Finite.exists_ge (fun i : s ↦ i.val.1)
  obtain ⟨M, hM⟩ := Finite.exists_le (fun i : s ↦ (i.val.1 - K).toNat)
  let N := M + 1
  let φ : s → Fin N := fun i ↦ ⟨(i.val.1 - K).toNat, Nat.lt_succ_of_le (hM i)⟩
  have hφ (i : s) : K + (φ i : ℤ) = i.val.1 := by
    have := hK i
    dsimp only [φ]
    omega
  have hplain : (fun x ↦ ∑ j : Fin N,
      ∑ i ∈ s with i.1 = K + j, gridPiece b i f x) =
        fun x ↦ ∑ i ∈ s, gridPiece b i f x := by
    funext x
    have hsums := Finset.sum_fiberwise (s := Finset.univ) φ
      (fun i : s ↦ gridPiece b i f x)
    simp only [gridPolynomial_fiber_eq (b := b) f s K N φ hφ] at hsums
    exact hsums.trans (Finset.sum_coe_sort s (fun i ↦ gridPiece b i f x))
  have h := hC.le_of_lpDifferences (hb.lpDifferences_sum_gridPiece f s K N hp) hp hptop
  rwa [hplain, gridPolynomial_random_norm f s K N φ hφ] at h

variable [Fact (1 ≤ p)]

/-- Finite sums of bounded line Haar projections satisfy each one-sided randomized bound,
with the Rademacher moment of the projected pieces on one side and the norm of their sum on
the other. -/
private theorem gridHaarProjection_random_bound {upper : Bool} {C : ℝ≥0}
    (hC : RandomBound E upper p C) (hp : p ≠ ∞) (hb : IsDyadicOffset b)
    (f : Lp E p (volume : Measure ℝ)) (s : Finset (ℤ × ℤ)) :
    (if upper then rademacherMoment p.toReal (fun i : s ↦ gridHaarProjection ℝ E p b i f)
      else ‖∑ i ∈ s, gridHaarProjection ℝ E p b i f‖) ≤
      C * (if upper then ‖∑ i ∈ s, gridHaarProjection ℝ E p b i f‖
        else rademacherMoment p.toReal (fun i : s ↦ gridHaarProjection ℝ E p b i f)) := by
  have hr := ofReal_rademacherMoment_toLp hp
    (fun i : s ↦ Lp.memLp (gridHaarProjection ℝ E p b i f))
  simp only [Lp.toLp_coeFn] at hr
  rw [rademacherELpNorm_congr_ae _ _ _ fun i : s ↦ gridHaarProjection_ae_eq b i.val f] at hr
  have hsum := gridHaarProjectionFamily_partialSum_ae_eq (𝕜 := ℝ) hb s f
  simp only [ProjectionFamily.partialSum_apply, gridHaarProjectionFamily_component] at hsum
  have h := hC.le_sum_gridPiece Fact.out hp hb f s
  rw [← hr, ← eLpNorm_congr_ae hsum] at h
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, Lp.norm_def,
      ENNReal.toReal_ofReal (rademacherMoment_nonneg _ _)] using
        ENNReal.toReal_mono (by finiteness) h

/-- For `1 < p < ∞`, finite upper and lower randomized martingale bounds make the
independently signed Haar expansion of a Bochner function on the line converge
unconditionally in the Bochner `Lᵖ` space of `Lᵖ(ℝ; E)`-valued random variables, on every
compatible shifted dyadic grid. Each cell carries its own Rademacher sign, also for cells of
the same generation. For input `f` and randomized sum `F`, the two bounds are
`‖F‖ ≤ B * ‖f‖` and `‖f‖ ≤ A * ‖F‖`, with the upper constant `B` and the lower constant `A`
retained separately. -/
theorem exists_hasSum_randomized_gridHaarProjection {A B : ℝ≥0}
    (hA : RandomBound E false p A) (hB : RandomBound E true p B)
    (hp1 : 1 < p) (hp : p ≠ ∞) (hb : IsDyadicOffset b) (f : Lp E p (volume : Measure ℝ)) :
    ∃ F : Lp (Lp E p (volume : Measure ℝ)) p
        (Measure.infinitePi fun _ : ℤ × ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set ℤˣ)),
      HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ
        (gridHaarProjection ℝ E p b i f)).compLp (rademacherCoordinateLp p i)) F ∧
        ‖F‖ ≤ B * ‖f‖ ∧ ‖f‖ ≤ A * ‖F‖ := by
  let ν := Measure.infinitePi fun _ : ℤ × ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set ℤˣ)
  have hf := ((hB.cubeBound hA).gridHaarProjectionFamily_unconditional hp1 hp hb).hasSum f
  simp only [gridHaarProjectionFamily_component] at hf
  have hR := hf.summable.compLp_toSpanSingleton_of_dominated (rademacherCoordinateLp p)
    (G := Lp.const p ν (1 : ℝ)) fun i ↦ by
      filter_upwards [norm_rademacherCoordinateLp_ae p i, Lp.coeFn_const p ν (1 : ℝ)]
        with ε hn hG
      rw [hn, hG]
      simp
  have hmoment (s : Finset (ℤ × ℤ)) :
      ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℝ
        (gridHaarProjection ℝ E p b i f)).compLp (rademacherCoordinateLp p i)‖ =
        rademacherMoment p.toReal (fun i : s ↦ gridHaarProjection ℝ E p b i f) := by
    rw [← Finset.sum_coe_sort s]
    exact norm_sum_compLp_rademacherCoordinateLp
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp (Function.Embedding.subtype _)
      (fun i : s ↦ gridHaarProjection ℝ E p b i f)
  refine ⟨_, hR.hasSum, ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' hR.hasSum.norm (hf.norm.const_mul (B : ℝ)) fun s ↦ ?_
    rw [hmoment]
    exact gridHaarProjection_random_bound hB hp hb f s
  · refine le_of_tendsto_of_tendsto' hf.norm (hR.hasSum.norm.const_mul (A : ℝ)) fun s ↦ ?_
    rw [hmoment]
    exact gridHaarProjection_random_bound hA hp hb f s

end UMD

end TauCeti
