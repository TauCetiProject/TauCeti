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
import TauCeti.Analysis.InnerProductSpace.Compression
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Spectrum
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
`Γ = [⟪bᵢ, G bⱼ⟫]` (`TauCeti.fredholmDet_sum_mul`). Jacobi's formula for matrices and the scalar
linear equation `D' = -r D` give the result for this kernel. The formula for `K` follows on letting
`S` exhaust the basis, by the continuity of the Fredholm determinant in the kernel and dominated
convergence.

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

/-! ### Compressions to finitely many coordinates

Below `P` is the coordinate projection `b.projection S` onto the span of the basis vectors indexed
by the finite set `S`, and `PGP` is the compression `G.compression (b.projection S)`. -/

section Compression

variable {ι : Type*} (b : HilbertBasis ι ℝ E) (S : Finset ι)

/-- The matrix of `G` on the basis vectors indexed by `S`. -/
private noncomputable def coordMatrix (G : E →L[ℝ] E) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ ⟪b i, G (b j)⟫

variable {b S} {G : E →L[ℝ] E}

private theorem inner_linearCombination (y : S → ℝ) (i : S) :
    ⟪b i, Fintype.linearCombination ℝ (fun i : S ↦ b i) y⟫ = y i := by
  rw [Fintype.linearCombination_apply]
  exact (b.orthonormal.comp _ Subtype.val_injective).inner_right_fintype y i

private theorem inner_linearCombination_left (y : S → ℝ) (z : E) :
    ⟪Fintype.linearCombination ℝ (fun i : S ↦ b i) y, z⟫ = ∑ i, y i * ⟪b i, z⟫ := by
  simp only [Fintype.linearCombination_apply, sum_inner, real_inner_smul_left]

private theorem projection_eq_linearCombination (z : E) :
    b.projection S z = Fintype.linearCombination ℝ (fun i : S ↦ b i) fun i ↦ ⟪b i, z⟫ := by
  rw [b.projection_eq_sum, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]

private theorem projection_linearCombination (y : S → ℝ) :
    b.projection S (Fintype.linearCombination ℝ (fun i : S ↦ b i) y) =
      Fintype.linearCombination ℝ (fun i : S ↦ b i) y := by
  simp only [projection_eq_linearCombination, inner_linearCombination]

private theorem norm_projection_apply_le (x : E) : ‖b.projection S x‖ ≤ ‖x‖ :=
  ((b.projection (S : Set ι)).le_of_opNorm_le (b.norm_projection_le _) x).trans_eq (one_mul _)

variable [CompleteSpace E]

private theorem norm_compression_projection_le : ‖G.compression (b.projection S)‖ ≤ ‖G‖ :=
  (G.norm_compression_le _).trans <| mul_le_of_le_one_left (norm_nonneg G) <|
    pow_le_one₀ (norm_nonneg _) (b.norm_projection_le _)

/-- The resolvents `(1 - PGP)⁻¹` are bounded uniformly in the compression. -/
private theorem norm_ringInverse_one_sub_compression_le (hG : ‖G‖ < 1) :
    ‖(1 - G.compression (b.projection S))⁻¹ʳ‖ ≤ (1 - ‖G‖)⁻¹ := by
  simpa [ContinuousLinearMap.ringInverse_eq_inverse] using
    ContinuousLinearMap.norm_inverse_one_sub_le
      (norm_compression_projection_le (b := b) (S := S)) hG

/-- The quadratic forms of the resolvents `(1 - PGP)⁻¹` are bounded uniformly in the
compression. -/
private theorem abs_inner_ringInverse_compression_le (hG : ‖G‖ < 1) (c d : E) :
    |⟪d, (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c)⟫| ≤
      ‖d‖ * ((1 - ‖G‖)⁻¹ * ‖c‖) :=
  (abs_real_inner_le_norm _ _).trans <| by
    gcongr
    exact ((1 - G.compression (b.projection S))⁻¹ʳ).le_of_opNorm_le_of_le
      (norm_ringInverse_one_sub_compression_le hG) (norm_projection_apply_le c)

/-- In the basis indexed by `S`, the operator `1 - PGP` is the matrix `1 - Γ`. -/
private theorem one_sub_compression_linearCombination [DecidableEq ι] (y : S → ℝ) :
    (1 - G.compression (b.projection S)) (Fintype.linearCombination ℝ (fun i : S ↦ b i) y) =
      Fintype.linearCombination ℝ (fun i : S ↦ b i) ((1 - coordMatrix b S G) *ᵥ y) := by
  have hG (i : S) : ⟪b i, G (Fintype.linearCombination ℝ (fun i : S ↦ b i) y)⟫ =
      (coordMatrix b S G *ᵥ y) i := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, inner_sum, inner_smul_right,
      mulVec, dotProduct, coordMatrix, of_apply, mul_comm]
  have hC : G.compression (b.projection S) (Fintype.linearCombination ℝ (fun i : S ↦ b i) y) =
      Fintype.linearCombination ℝ (fun i : S ↦ b i) (coordMatrix b S G *ᵥ y) := by
    rw [ContinuousLinearMap.compression_apply, b.adjoint_projection, projection_linearCombination]
    simp only [projection_eq_linearCombination, hG]
  rw [sub_apply, one_apply_eq_self, hC, sub_mulVec, one_mulVec, map_sub]

private theorem isUnit_one_sub_compression (hG : ‖G‖ < 1) :
    IsUnit (1 - G.compression (b.projection S)) :=
  isUnit_one_sub_of_norm_lt_one (norm_compression_projection_le.trans_lt hG)

private theorem isUnit_det_one_sub_coordMatrix [DecidableEq ι] (hG : ‖G‖ < 1) :
    IsUnit (1 - coordMatrix b S G).det := by
  refine isUnit_iff_ne_zero.2 fun h ↦ ?_
  obtain ⟨y, hy, hy0⟩ := exists_mulVec_eq_zero_iff.2 h
  set z := Fintype.linearCombination ℝ (fun i : S ↦ b i) y with hz
  have h0 : (1 - G.compression (b.projection S)) z = 0 := by
    rw [one_sub_compression_linearCombination, hy0, map_zero]
  have hz0 : z = 0 :=
    (ContinuousLinearMap.ringInverse_apply_apply (isUnit_one_sub_compression hG) z).symm.trans
      (by rw [h0, map_zero])
  refine hy (funext fun i ↦ ?_)
  rw [← inner_linearCombination (b := b) y i, ← hz, hz0, inner_zero_right, Pi.zero_apply]

/-- The approximation `⟪d, (1 - PGP)⁻¹ P c⟫` of the resolvent form is the matrix form
`d ⬝ᵥ (1 - Γ)⁻¹ c` in the coordinates indexed by `S`. -/
private theorem inner_ringInverse_compression [DecidableEq ι] (hG : ‖G‖ < 1) (c d : E) :
    ⟪d, (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c)⟫ =
      (fun i : S ↦ ⟪b i, d⟫) ⬝ᵥ ((1 - coordMatrix b S G)⁻¹ *ᵥ fun i : S ↦ ⟪b i, c⟫) := by
  set y := (1 - coordMatrix b S G)⁻¹ *ᵥ fun i : S ↦ ⟪b i, c⟫ with hy
  have h1 : (1 - G.compression (b.projection S))
      (Fintype.linearCombination ℝ (fun i : S ↦ b i) y) = b.projection S c := by
    rw [one_sub_compression_linearCombination, hy, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_det_one_sub_coordMatrix hG), one_mulVec,
      projection_eq_linearCombination]
  have h2 : (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c) =
      Fintype.linearCombination ℝ (fun i : S ↦ b i) y := by
    rw [← h1, ContinuousLinearMap.ringInverse_apply_apply (isUnit_one_sub_compression hG)]
  rw [h2, real_inner_comm, inner_linearCombination_left, dotProduct_comm, dotProduct]

variable (b) in
/-- The approximations of the resolvent form converge to it. -/
private theorem tendsto_inner_ringInverse_compression (hG : ‖G‖ < 1) (c d : E) :
    Tendsto (fun S : Finset ι ↦ ⟪d, (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c)⟫)
      atTop (𝓝 ⟪d, (1 - G)⁻¹ʳ c⟫) := by
  set ψ := (1 - G)⁻¹ʳ c
  have hP (x : E) : Tendsto (fun S : Finset ι ↦ b.projection S x) atTop (𝓝 x) :=
    b.tendsto_projection_apply tendsto_id x
  have hψ : ψ - G ψ = c :=
    ContinuousLinearMap.apply_ringInverse_apply (isUnit_one_sub_of_norm_lt_one hG) c
  -- The compressions converge to `G` on `ψ`.
  have hC : Tendsto (fun S : Finset ι ↦ G.compression (b.projection S) ψ) atTop (𝓝 (G ψ)) := by
    simp only [ContinuousLinearMap.compression_apply, b.adjoint_projection]
    exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      (.of_forall fun S ↦ b.norm_projection_le _) (hP (G ψ))
      ((G.continuous.tendsto ψ).comp (hP ψ))
  -- The error is the resolvent applied to the residual `P c - (1 - PGP) ψ`.
  have hres : Tendsto (fun S : Finset ι ↦ b.projection S c - (ψ - G.compression (b.projection S) ψ))
      atTop (𝓝 0) := by
    simpa [hψ] using (hP c).sub (hC.const_sub ψ)
  have heq (S : Finset ι) : (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c) - ψ =
      (1 - G.compression (b.projection S))⁻¹ʳ
        (b.projection S c - (ψ - G.compression (b.projection S) ψ)) := by
    have h : (1 - G.compression (b.projection S))⁻¹ʳ (ψ - G.compression (b.projection S) ψ) = ψ :=
      ContinuousLinearMap.ringInverse_apply_apply (isUnit_one_sub_compression hG) ψ
    rw [map_sub _ (b.projection S c), h]
  have herr : Tendsto (fun S : Finset ι ↦
      (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c) - ψ) atTop (𝓝 0) := by
    simp only [heq]
    exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le (z := 0) (w := 0)
      (.of_forall fun S ↦ norm_ringInverse_one_sub_compression_le hG)
      (by simp only [map_zero, tendsto_const_nhds]) hres
  exact tendsto_const_nhds.inner (tendsto_sub_nhds_zero_iff.1 herr)

/-! ### Jacobi's formula for the compressions -/

variable {κ : Type*} [Fintype κ] {G : ℝ → E →L[ℝ] E} {c d : κ → ℝ → E} {J : Set ℝ} {t : ℝ}

private theorem continuousOn_compression (hG : ContinuousOn G J) :
    ContinuousOn (fun t ↦ (G t).compression (b.projection S)) J := by
  simp only [ContinuousLinearMap.compression_def]
  exact continuousOn_const.clm_comp (hG.clm_comp continuousOn_const)

private theorem continuousOn_sum_inner_ringInverse_compression (hG : ContinuousOn G J)
    (hG1 : ∀ t ∈ J, ‖G t‖ < 1) (hc : ∀ j, ContinuousOn (c j) J) (hd : ∀ j, ContinuousOn (d j) J) :
    ContinuousOn (fun t ↦
      ∑ j, ⟪d j t, (1 - (G t).compression (b.projection S))⁻¹ʳ (b.projection S (c j t))⟫) J := by
  have hR : ContinuousOn (fun t ↦ (1 - (G t).compression (b.projection S))⁻¹ʳ) J :=
    NormedRing.continuousOn_inverse.comp (continuousOn_const.sub (continuousOn_compression hG))
      fun t ht ↦ isUnit_one_sub_compression (hG1 t ht)
  exact continuousOn_finsetSum _ fun j _ ↦ (hd j).inner (𝕜 := ℝ)
    (hR.clm_apply ((b.projection (S : Set ι)).continuous.comp_continuousOn (hc j)))

/-- **Jacobi's formula** for the determinants of the compressions. -/
private theorem hasDerivWithinAt_det_one_sub_coordMatrix [DecidableEq ι] (hG1 : ‖G t‖ < 1)
    (hG : HasDerivWithinAt G (∑ j, rankOne ℝ (c j t) (d j t)) J t) :
    HasDerivWithinAt (fun t ↦ (1 - coordMatrix b S (G t)).det)
      (-(∑ j, ⟪d j t, (1 - (G t).compression (b.projection S))⁻¹ʳ (b.projection S (c j t))⟫) *
        (1 - coordMatrix b S (G t)).det) J t := by
  have hent (i j : S) : HasDerivWithinAt (fun t ↦ (1 - coordMatrix b S (G t)) i j)
      ((-∑ k, vecMulVec (fun i : S ↦ ⟪b i, c k t⟫) (fun i : S ↦ ⟪b i, d k t⟫)) i j) J t := by
    have h := ((innerSL ℝ (b i : E)).hasFDerivAt.comp_hasDerivWithinAt t
      (hG.clm_apply (hasDerivWithinAt_const t J (b j : E)))).const_sub ((1 : Matrix S S ℝ) i j)
    refine h.congr_deriv ?_
    simp [vecMulVec_apply, Matrix.sum_apply, real_inner_comm, mul_comm]
  refine (hasDerivWithinAt_det_of_entries hent
    (isUnit_det_one_sub_coordMatrix hG1)).congr_deriv ?_
  simp only [inner_ringInverse_compression hG1, mul_neg, trace_neg, Matrix.mul_sum, trace_sum,
    mul_vecMulVec, trace_vecMulVec, neg_mul, mul_comm (1 - coordMatrix b S (G t)).det,
    dotProduct_comm]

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
      abs_inner_ringInverse_compression_le (hG1 t (uIoc_subset_uIcc ht)) _ _)
  · refine ContinuousOn.intervalIntegrable (continuousOn_finsetSum _ fun j _ ↦ ?_)
    exact (hd j).norm.mul (((continuousOn_const.sub hG.norm).inv₀ fun t ht ↦
      (sub_pos.2 (hG1 t ht)).ne').mul (hc j).norm)
  · exact tendsto_finsetSum _ fun j _ ↦ tendsto_inner_ringInverse_compression b
      (hG1 t (uIoc_subset_uIcc ht)) _ _

/-! ### The finite-rank approximations of a Gram kernel -/

variable {X : Type*} [MeasurableSpace X] {a : X → E} {ν : Measure X} [SigmaFinite ν]

/-- The Fredholm determinant of the approximation `∑_{i ∈ S} ⟪bᵢ, a x⟫ ⟪bᵢ, a y⟫` of the Gram
kernel is the determinant of the matrix `1 - Γ` of the compression. -/
private theorem fredholmDet_sum_inner_mul_inner [DecidableEq ι] (ha : MemLp a 2 ν) :
    fredholmDet (fun x y ↦ ∑ i : S, ⟪b i, a x⟫ * ⟪b i, a y⟫) ν =
      (1 - coordMatrix b S (∫ x, rankOne ℝ (a x) (a x) ∂ν)).det := by
  have hm (i : S) := MemLp.const_inner (𝕜 := ℝ) (b i) ha
  rw [fredholmDet_sum_mul fun i j ↦ (hm i).integrable_mul (hm j)]
  congr 2
  ext i j
  rw [coordMatrix, of_apply, of_apply, inner_integral_rankOne_apply (ha.integrable_rankOne ha)]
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
    rw [projection_eq_linearCombination, inner_linearCombination_left]
  have hw := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero (by simp) ha.eLpNorm_lt_top
  refine tendsto_fredholmDet_of_norm_le_mul (w := fun x ↦ ‖a x‖₊) (c := 1) (s := univ)
    ham.nnNorm.measurable.aemeasurable (by simpa [eNorm_eq_nnNorm] using hw.ne) (by simp)
    (.of_forall fun S ↦ ?_) (.of_forall fun S x _ y _ ↦ ?_) fun x _ y _ ↦ ?_
  · refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
    have hi := (stronglyMeasurable_const (b := (b i : E)) |>.inner (𝕜 := ℝ) ham).measurable
    exact (hi.comp measurable_fst).mul (hi.comp measurable_snd)
  · rw [hK]
    simpa using (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_right (norm_projection_apply_le (a x)) (norm_nonneg (a y)))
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
