/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Compression
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.MeasureTheory.Integral.RankOne
import TauCeti.Probability.Determinantal.Kernel.FiniteRank

/-!
# Jacobi's formula for the Fredholm determinants of Gram kernels

Let `a : X → E` be a map into a separable real Hilbert space, square-integrable with respect to a
measure `μ`. The kernel `K(x, y) = ⟪a x, a y⟫` on `L²(μ)` is `T T†` for the operator
`T f = ⟪a ·, f⟫`, while `T† T` is the operator `G = ∫ a(x) ⊗ a(x) dμ(x)` on `E`. So the Fredholm
determinant of `K` on `L²(μ)` should only depend on `G`, as the determinant of `1 - G`.

This file proves the corresponding form of Jacobi's formula. Let `G_t`, `α ≤ t ≤ β`, be a curve of
operators of norm less than `1` which joins the operators `G_α` and `G_β` of two measures `μ` and
`ν`, with a derivative `G_t' = ∑ⱼ c_j(t) ⊗ d_j(t)` of finite rank. Then

`det(1 - K)_{L²(ν)} = det(1 - K)_{L²(μ)} exp(-∫_α^β ∑ⱼ ⟪d_j(t), (1 - G_t)⁻¹ c_j(t)⟫ dt)`.

The case of interest is that of Lebesgue measure on an interval which grows with `t`, where
`G_t' = ∑ ±a(x) ⊗ a(x)` over the endpoints `x` of the interval. The integrand is then a signed sum
of the values `⟪a x, (1 - G_t)⁻¹ (a x)⟫` of the resolvent kernel of `K` at the endpoints.

## Proof

Expanding `a` in a Hilbert basis `b` and keeping the coordinates in a finite set `S` gives a
finite-rank kernel, whose Fredholm determinant on `L²(μ)` is the determinant of the matrix `1 - Γ`,
`Γ = [⟪bᵢ, G bⱼ⟫]` (`TauCeti.fredholmDet_sum_mul`, `HilbertBasis.coordMatrix`). Jacobi's formula
for matrices and the scalar linear equation `D' = -r D` give the result for this kernel. The formula
for `K` follows on letting `S` exhaust the basis, by the continuity of the Fredholm determinant in
the kernel and dominated convergence. The convergence of the resolvents is
`HilbertBasis.tendsto_inner_ringInverse_one_sub_compression_projection`.

## Main results

* `TauCeti.fredholmDet_inner_eq_mul_exp`: the formula above.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.4 and §3.6.
-/

open MeasureTheory Set Filter Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal Ring

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Jacobi's formula for the compressions

Below `P` is the coordinate projection `b.projection S` onto the span of the basis vectors indexed
by the finite set `S`, and `PGP` is the compression `G.compression (b.projection S)`. -/

section Compression

variable {ι : Type*} {b : HilbertBasis ι ℝ E} {S : Finset ι} [CompleteSpace E]
variable {κ : Type*} [Fintype κ] {G : ℝ → E →L[ℝ] E} {c d : κ → ℝ → E} {J : Set ℝ} {t : ℝ}

private theorem continuousOn_sum_inner_ringInverse_compression (hG : ContinuousOn G J)
    (hG1 : ∀ t ∈ J, ‖G t‖ < 1) (hc : ∀ j, ContinuousOn (c j) J) (hd : ∀ j, ContinuousOn (d j) J) :
    ContinuousOn (fun t ↦
      ∑ j, ⟪d j t, (1 - (G t).compression (b.projection S))⁻¹ʳ (b.projection S (c j t))⟫) J := by
  have hR : ContinuousOn (fun t ↦ (1 - (G t).compression (b.projection S))⁻¹ʳ) J :=
    NormedRing.continuousOn_inverse.comp (continuousOn_const.sub (hG.compression _))
      fun t ht ↦ b.isUnit_one_sub_compression_projection S (hG1 t ht)
  exact continuousOn_finsetSum _ fun j _ ↦ (hd j).inner (𝕜 := ℝ)
    (hR.clm_apply ((b.projection (S : Set ι)).continuous.comp_continuousOn (hc j)))

/-- **Jacobi's formula** for the determinants of the compressions. -/
private theorem hasDerivWithinAt_det_one_sub_coordMatrix [DecidableEq ι] (hG1 : ‖G t‖ < 1)
    (hG : HasDerivWithinAt G (∑ j, rankOne ℝ (c j t) (d j t)) J t) :
    HasDerivWithinAt (fun t ↦ (1 - b.coordMatrix S (G t)).det)
      (-(∑ j, ⟪d j t, (1 - (G t).compression (b.projection S))⁻¹ʳ (b.projection S (c j t))⟫) *
        (1 - b.coordMatrix S (G t)).det) J t := by
  have hent (i j : S) : HasDerivWithinAt (fun t ↦ (1 - b.coordMatrix S (G t)) i j)
      ((-∑ k, vecMulVec (fun i : S ↦ ⟪b i, c k t⟫) (fun i : S ↦ ⟪d k t, b i⟫)) i j) J t := by
    have h := ((innerSL ℝ (b i : E)).hasFDerivAt.comp_hasDerivWithinAt t
      (hG.clm_apply (hasDerivWithinAt_const t J (b j : E)))).const_sub ((1 : Matrix S S ℝ) i j)
    simp only [Matrix.sub_apply, HilbertBasis.coordMatrix_apply]
    refine h.congr_deriv ?_
    simp [vecMulVec_apply, Matrix.sum_apply, mul_comm]
  refine (hasDerivWithinAt_det_of_entries hent
    (b.isUnit_det_one_sub_coordMatrix S hG1)).congr_deriv ?_
  simp only [b.inner_ringInverse_one_sub_compression_projection S hG1, mul_neg, trace_neg,
    Matrix.mul_sum, trace_sum, mul_vecMulVec, trace_vecMulVec, neg_mul,
    mul_comm (1 - b.coordMatrix S (G t)).det, dotProduct_comm]

variable (b) in
/-- The integrated resolvent forms of the compressions converge. -/
private theorem tendsto_intervalIntegral_sum_inner_ringInverse_compression [Countable ι] {α β : ℝ}
    (hG : ContinuousOn G (uIcc α β)) (hG1 : ∀ t ∈ uIcc α β, ‖G t‖ < 1)
    (hc : ∀ j, ContinuousOn (c j) (uIcc α β)) (hd : ∀ j, ContinuousOn (d j) (uIcc α β)) :
    Tendsto (fun S : Finset ι ↦ ∫ t in α..β,
        ∑ j, ⟪d j t, (1 - (G t).compression (b.projection S))⁻¹ʳ (b.projection S (c j t))⟫) atTop
      (𝓝 (∫ t in α..β, ∑ j, ⟪d j t, (1 - G t)⁻¹ʳ (c j t)⟫)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ∑ j, ‖d j t‖ * ((1 - ‖G t‖)⁻¹ * ‖c j t‖)) (.of_forall fun S ↦ ?_)
    (.of_forall fun S ↦ .of_forall fun t ht ↦ ?_) ?_ (.of_forall fun t ht ↦ ?_)
  · exact ((continuousOn_sum_inner_ringInverse_compression hG hG1 hc hd).mono
      uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      b.norm_inner_ringInverse_one_sub_compression_projection_le S
        (hG1 t (uIoc_subset_uIcc ht)) _ _)
  · refine ContinuousOn.intervalIntegrable (continuousOn_finsetSum _ fun j _ ↦ ?_)
    exact (hd j).norm.mul (((continuousOn_const.sub hG.norm).inv₀ fun t ht ↦
      (sub_pos.2 (hG1 t ht)).ne').mul (hc j).norm)
  · exact tendsto_finsetSum _ fun j _ ↦
      b.tendsto_inner_ringInverse_one_sub_compression_projection (hG1 t (uIoc_subset_uIcc ht)) _ _

/-! ### The finite-rank approximations of a Gram kernel -/

variable {X : Type*} [MeasurableSpace X] {a : X → E} {ν : Measure X} [SigmaFinite ν]

/-- The Fredholm determinant of the approximation `∑_{i ∈ S} ⟪bᵢ, a x⟫ ⟪bᵢ, a y⟫` of the Gram
kernel is the determinant of the matrix `1 - Γ` of the compression. -/
private theorem fredholmDet_sum_inner_mul_inner [DecidableEq ι] (ha : MemLp a 2 ν) :
    fredholmDet (fun x y ↦ ∑ i : S, ⟪b i, a x⟫ * ⟪b i, a y⟫) ν =
      (1 - b.coordMatrix S (∫ x, rankOne ℝ (a x) (a x) ∂ν)).det := by
  have hm (i : S) := MemLp.const_inner (𝕜 := ℝ) (b i) ha
  rw [fredholmDet_sum_mul fun i j ↦ (hm i).integrable_mul (hm j)]
  congr 2
  ext i j
  rw [of_apply, HilbertBasis.coordMatrix_apply,
    inner_integral_rankOne_apply (ha.integrable_rankOne ha)]
  simp only [real_inner_comm, mul_comm]

omit [CompleteSpace E] in
variable (b) in
/-- The Fredholm determinants of the approximations converge to that of the Gram kernel. -/
private theorem tendsto_fredholmDet_sum_inner_mul_inner [Countable ι] (ha : MemLp a 2 ν) :
    Tendsto (fun S : Finset ι ↦ fredholmDet (fun x y ↦ ∑ i : S, ⟪b i, a x⟫ * ⟪b i, a y⟫) ν) atTop
      (𝓝 (fredholmDet (fun x y ↦ ⟪a x, a y⟫) ν)) := by
  wlog ham : StronglyMeasurable a generalizing a
  · -- Replace `a` by a strongly measurable map which agrees with it almost everywhere.
    have hm := ha.aestronglyMeasurable
    have h := this (ha.ae_eq hm.ae_eq_mk) hm.stronglyMeasurable_mk
    have hae : ∀ᵐ x ∂ν, x ∈ {x | a x = hm.mk a x} := hm.ae_eq_mk
    have hcongr (f : E → E → ℝ) : fredholmDet (fun x y ↦ f (a x) (a y)) ν =
        fredholmDet (fun x y ↦ f (hm.mk a x) (hm.mk a y)) ν :=
      fredholmDet_congr hae fun x hx y hy ↦ by
        rw [mem_ofPred_eq] at hx hy
        rw [hx, hy]
    rw [hcongr fun u v ↦ ⟪u, v⟫]
    exact h.congr fun S ↦ (hcongr fun u v ↦ ∑ i : S, ⟪b i, u⟫ * ⟪b i, v⟫).symm
  have hK (S : Finset ι) (x y : X) :
      ∑ i : S, ⟪b i, a x⟫ * ⟪b i, a y⟫ = ⟪b.projection S (a x), a y⟫ := by
    simp only [b.projection_eq_sum, sum_inner, real_inner_smul_left, ← Finset.sum_coe_sort S]
  have hw := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero (by simp) ha.eLpNorm_lt_top
  refine tendsto_fredholmDet_of_norm_le_mul (w := fun x ↦ ‖a x‖₊) (c := 1) (s := univ)
    ham.nnNorm.measurable.aemeasurable (by simpa [eNorm_eq_nnNorm] using hw.ne) (by simp)
    (.of_forall fun S ↦ ?_) (.of_forall fun S x _ y _ ↦ ?_) fun x _ y _ ↦ ?_
  · refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
    have hi := (stronglyMeasurable_const (b := (b i : E)) |>.inner (𝕜 := ℝ) ham).measurable
    exact (hi.comp measurable_fst).mul (hi.comp measurable_snd)
  · rw [hK]
    simpa using (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_right (b.norm_projection_apply_le S (a x)) (norm_nonneg (a y)))
  · simp only [hK]
    exact (b.tendsto_projection_apply tendsto_id (a x)).inner tendsto_const_nhds

end Compression

/-! ### The formula for Gram kernels -/

/-- **Jacobi's formula for the Fredholm determinants of a Gram kernel.** Let `a : X → E` be a map
into a separable real Hilbert space which is square-integrable with respect to two σ-finite measures
`μ` and `ν`. Let `G` be a differentiable curve of operators on `E` which joins
`G_α = ∫ a(x) ⊗ a(x) dμ(x)` to `G_β = ∫ a(x) ⊗ a(x) dν(x)`. Suppose that `‖G_t‖ < 1` for all `t`
between `α` and `β`, and that the derivative `G_t' = ∑ⱼ c_j(t) ⊗ d_j(t)` has finite rank, for
continuous curves `c_j` and `d_j`. Then the Fredholm determinant of the kernel `⟪a x, a y⟫` on
`L²(ν)` is the one on `L²(μ)` times `exp(-∫_α^β ∑ⱼ ⟪d_j(t), (1 - G_t)⁻¹ c_j(t)⟫ dt)`. The order of
`α` and `β` does not matter. -/
public theorem fredholmDet_inner_eq_mul_exp [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {X κ : Type*} [MeasurableSpace X] [Fintype κ] {a : X → E} {μ ν : Measure X} [SigmaFinite μ]
    [SigmaFinite ν] {G : ℝ → E →L[ℝ] E} {c d : κ → ℝ → E} {α β : ℝ} (hμ : MemLp a 2 μ)
    (hν : MemLp a 2 ν) (hGα : G α = ∫ x, rankOne ℝ (a x) (a x) ∂μ)
    (hGβ : G β = ∫ x, rankOne ℝ (a x) (a x) ∂ν) (hG1 : ∀ t ∈ uIcc α β, ‖G t‖ < 1)
    (hc : ∀ j, ContinuousOn (c j) (uIcc α β)) (hd : ∀ j, ContinuousOn (d j) (uIcc α β))
    (hG : ∀ t ∈ uIcc α β,
      HasDerivWithinAt G (∑ j, rankOne ℝ (c j t) (d j t)) (uIcc α β) t) :
    fredholmDet (fun x y ↦ ⟪a x, a y⟫) ν = fredholmDet (fun x y ↦ ⟪a x, a y⟫) μ *
      Real.exp (-∫ t in α..β, ∑ j, ⟪d j t, (1 - G t)⁻¹ʳ (c j t)⟫) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  have : Countable w := b.separableSpace_iff_countable.1 ‹_›
  have hGc : ContinuousOn G (uIcc α β) := fun t ht ↦ (hG t ht).continuousWithinAt
  -- The determinants of the finite-rank approximations solve a scalar linear equation.
  have hsol (S : Finset w) := eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_uIcc
    (continuousOn_sum_inner_ringInverse_compression (b := b) (S := S) hGc hG1 hc hd).neg
    (fun t ht ↦ hasDerivWithinAt_det_one_sub_coordMatrix (hG1 t ht) (hG t ht))
    left_mem_uIcc right_mem_uIcc
  simp only [hGα, hGβ, ← fredholmDet_sum_inner_mul_inner hμ, ← fredholmDet_sum_inner_mul_inner hν,
    Pi.neg_apply, intervalIntegral.integral_neg, smul_eq_mul] at hsol
  refine tendsto_nhds_unique (tendsto_fredholmDet_sum_inner_mul_inner b hν) ?_
  simp only [hsol]
  rw [mul_comm]
  exact ((Real.continuous_exp.tendsto _).comp
    (tendsto_intervalIntegral_sum_inner_ringInverse_compression b hGc hG1 hc hd).neg).mul
      (tendsto_fredholmDet_sum_inner_mul_inner b hμ)

end TauCeti
