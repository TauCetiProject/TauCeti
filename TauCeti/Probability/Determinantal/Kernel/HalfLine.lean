/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Integral
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Spectrum
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RankOne
import TauCeti.Probability.Determinantal.Kernel.FiniteRank

/-!
# Fredholm determinants of Gram kernels on half-lines

Let `a : ℝ → E` be a continuous curve in a separable real Hilbert space which is square-integrable
on `(s, ∞)`, and let `G_t = ∫ₜ^∞ a(x) ⊗ a(x) dx`. The kernel `K(x, y) = ⟪a x, a y⟫` on `L²(t, ∞)`
is `T T†` for the operator `T f = ⟪a ·, f⟫`, while `G_t = T† T`, so the resolvent kernel
`R_t = K (1 - K)⁻¹` on `L²(t, ∞)` is `R_t(x, y) = ⟪a x, (1 - G_t)⁻¹ a y⟫`. If `‖G_s‖ < 1`, the
Fredholm determinant on `L²(s, ∞)` is recovered from the diagonal of the resolvents:

`det(I - K) = exp(-∫ₛ^∞ R_t(t, t) dt)`.

The Airy kernel, where `a t` is the translate `Ai(· + t)` in `L²(0, ∞)`, is the motivating example.

## Proof

Expanding `a` in a Hilbert basis `b` and keeping the coordinates in a finite set `S` gives a
finite-rank kernel, whose Fredholm determinant on `L²(t, ∞)` is the determinant of the matrix
`1 - Γ_t`, `Γ_t = [∫ₜ^∞ ⟪bᵢ, a x⟫ ⟪bⱼ, a x⟫ dx]` (`TauCeti.fredholmDet_sum_mul`). The matrix
`1 - Γ_t` is positive definite, and `d/dt Γ_t = -c cᵀ` for `c = [⟪bᵢ, a t⟫]`, so Jacobi's formula
gives `d/dt log det (1 - Γ_t) = c ⬝ (1 - Γ_t)⁻¹ c`, which is integrated from `∞`. The formula for
`K` follows on letting `S` exhaust the basis, by the continuity of the Fredholm determinant in the
kernel and dominated convergence.

## Main results

* `TauCeti.fredholmDet_inner_restrict_Ioi`: the Fredholm determinant of `⟪a x, a y⟫` on `L²(s, ∞)`
  is the exponential of minus the integral of the diagonal resolvent kernel.

## References

* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  159 (1994), 151–174.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.4 and §3.8.
-/

open MeasureTheory Set Filter Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal Ring

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator `∫_t^∞ a(x) ⊗ a(x) dx`. -/
private noncomputable def tailGram (a : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  ∫ x in Ioi t, rankOne ℝ (a x) (a x)

variable {a : ℝ → E} {s t : ℝ}

private theorem integrable_tail (ha : MemLp a 2 (volume.restrict (Ioi s))) (hst : s ≤ t) :
    Integrable (fun x ↦ rankOne ℝ (a x) (a x)) (volume.restrict (Ioi t)) :=
  have h := ha.mono_measure (Measure.restrict_mono_set volume (Ioi_subset_Ioi hst))
  h.integrable_rankOne h

private theorem norm_tailGram_le (ha : MemLp a 2 (volume.restrict (Ioi s))) (hst : s ≤ t) :
    ‖tailGram a t‖ ≤ ‖tailGram a s‖ := by
  refine ContinuousLinearMap.norm_le_norm_of_nonneg_of_le
    (ContinuousLinearMap.nonneg_iff_isPositive.2 (ContinuousLinearMap.isPositive_integral
      fun x ↦ isPositive_rankOne_self _)) ?_
  rw [ContinuousLinearMap.le_def, tailGram, tailGram,
    ← setIntegral_sdiff measurableSet_Ioi (integrable_tail ha le_rfl) (Ioi_subset_Ioi hst)]
  exact ContinuousLinearMap.isPositive_integral fun x ↦ isPositive_rankOne_self _

section FiniteRank

variable {ι : Type*} (b : HilbertBasis ι ℝ E) (S : Finset ι)

/-- The Gram matrix `∫_t^∞ ⟪bᵢ, a(x)⟫ ⟪bⱼ, a(x)⟫ dx` on the basis vectors indexed by `S`. -/
private noncomputable def gramMatrix (a : ℝ → E) (t : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ioi t, ⟪b i, a x⟫ * ⟪b j, a x⟫

/-- The compression of `tailGram a t` to the span of the basis vectors indexed by `S`. -/
private noncomputable def compressedGram (a : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  b.projection S ∘L tailGram a t ∘L b.projection S

variable {b S}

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

private theorem norm_compressedGram_le (ha : MemLp a 2 (volume.restrict (Ioi s))) (hst : s ≤ t) :
    ‖compressedGram b S a t‖ ≤ ‖tailGram a s‖ := by
  have hP := b.norm_projection_le (S : Set ι)
  calc ‖compressedGram b S a t‖
      ≤ ‖b.projection S‖ * (‖tailGram a t‖ * ‖b.projection S‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 * (‖tailGram a t‖ * 1) := by gcongr
    _ ≤ ‖tailGram a s‖ := by simpa using norm_tailGram_le ha hst

/-- The resolvents `(1 - PGP)⁻¹` of the compressions are bounded uniformly in the compression. -/
private theorem norm_ringInverse_one_sub_compressedGram_le
    (ha : MemLp a 2 (volume.restrict (Ioi s))) (hs : ‖tailGram a s‖ < 1) (hst : s ≤ t) :
    ‖(1 - compressedGram b S a t)⁻¹ʳ‖ ≤ (1 - ‖tailGram a s‖)⁻¹ := by
  simpa [ContinuousLinearMap.ringInverse_eq_inverse] using
    ContinuousLinearMap.norm_inverse_one_sub_le (norm_compressedGram_le ha hst) hs

variable [CompleteSpace E] [DecidableEq ι]

/-- In the basis indexed by `S`, the operator `1 - PGP` is the matrix `1 - Γ`. -/
private theorem one_sub_compressedGram_linearCombination (ha : MemLp a 2 (volume.restrict (Ioi t)))
    (y : S → ℝ) :
    (1 - compressedGram b S a t) (Fintype.linearCombination ℝ (fun i : S ↦ b i) y) =
      Fintype.linearCombination ℝ (fun i : S ↦ b i) ((1 - gramMatrix b S a t) *ᵥ y) := by
  have hG (i : S) : ⟪b i, tailGram a t (Fintype.linearCombination ℝ (fun i : S ↦ b i) y)⟫ =
      (gramMatrix b S a t *ᵥ y) i := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, inner_sum, inner_smul_right,
      mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tailGram, inner_integral_rankOne_apply (ha.integrable_rankOne ha), mul_comm]
    simp only [gramMatrix, of_apply, real_inner_comm, mul_comm]
  have hC : compressedGram b S a t (Fintype.linearCombination ℝ (fun i : S ↦ b i) y) =
      Fintype.linearCombination ℝ (fun i : S ↦ b i) (gramMatrix b S a t *ᵥ y) := by
    simp only [compressedGram, ContinuousLinearMap.comp_apply, projection_linearCombination]
    simp only [projection_eq_linearCombination, hG]
  rw [sub_apply, one_apply_eq_self, hC, sub_mulVec, one_mulVec, map_sub]

private theorem posDef_one_sub_gramMatrix (ha : MemLp a 2 (volume.restrict (Ioi s)))
    (hs : ‖tailGram a s‖ < 1) (hst : s ≤ t) : (1 - gramMatrix b S a t).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun y hy ↦ ?_⟩
  · refine isHermitian_one.sub (Matrix.ext fun i j ↦ ?_)
    simp [gramMatrix, mul_comm]
  have ha' := ha.mono_measure (Measure.restrict_mono_set volume (Ioi_subset_Ioi hst))
  set z := Fintype.linearCombination ℝ (fun i : S ↦ b i) y with hz
  have hne : z ≠ 0 := by
    refine fun h ↦ hy (funext fun i ↦ ?_)
    rw [← inner_linearCombination (b := b) y i, ← hz, h, inner_zero_right, Pi.zero_apply]
  have hinner : y ⬝ᵥ ((1 - gramMatrix b S a t) *ᵥ y) =
      ⟪z, (1 - compressedGram b S a t) z⟫ := by
    rw [one_sub_compressedGram_linearCombination ha', inner_linearCombination_left]
    simp only [inner_linearCombination, dotProduct]
  rw [star_trivial, hinner]
  have h1 := real_inner_le_norm z (compressedGram b S a t z)
  have h2 := (compressedGram b S a t).le_opNorm z
  have h3 := (norm_compressedGram_le (b := b) (S := S) ha hst).trans_lt hs
  have h4 := norm_pos_iff.2 hne
  simp only [_root_.sub_apply, one_apply_eq_self, inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [mul_pos h4 h4]

/-- The finite-rank approximation `⟪a(t), (1 - PGP)⁻¹ P a(t)⟫` of the resolvent quadratic form is
the matrix quadratic form `c ⬝ᵥ (1 - Γ)⁻¹ c` with `cᵢ = ⟪bᵢ, a(t)⟫`. -/
private theorem inner_ringInverse_compressedGram (ha : MemLp a 2 (volume.restrict (Ioi s)))
    (hs : ‖tailGram a s‖ < 1) (hst : s ≤ t) :
    ⟪a t, (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))⟫ =
      (fun i : S ↦ ⟪b i, a t⟫) ⬝ᵥ ((1 - gramMatrix b S a t)⁻¹ *ᵥ fun i : S ↦ ⟪b i, a t⟫) := by
  set c : S → ℝ := fun i ↦ ⟪b i, a t⟫
  set y := (1 - gramMatrix b S a t)⁻¹ *ᵥ c with hy
  have ha' := ha.mono_measure (Measure.restrict_mono_set volume (Ioi_subset_Ioi hst))
  have hdet : IsUnit (1 - gramMatrix b S a t).det :=
    (posDef_one_sub_gramMatrix ha hs hst).det_pos.ne'.isUnit
  have h1 : (1 - compressedGram b S a t) (Fintype.linearCombination ℝ (fun i : S ↦ b i) y) =
      b.projection S (a t) := by
    rw [one_sub_compressedGram_linearCombination ha', hy, mulVec_mulVec, mul_nonsing_inv _ hdet,
      one_mulVec, projection_eq_linearCombination]
  have h2 := Ring.inverse_mul_cancel _
    (isUnit_one_sub_of_norm_lt_one ((norm_compressedGram_le (b := b) (S := S) ha hst).trans_lt hs))
  have h3 : (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t)) =
      Fintype.linearCombination ℝ (fun i : S ↦ b i) y := by
    rw [← h1]
    exact congr($h2 (Fintype.linearCombination ℝ (fun i : S ↦ b i) y))
  rw [h3, real_inner_comm, inner_linearCombination_left, dotProduct_comm, dotProduct]

/-- **Jacobi's formula** for the determinant of the finite-rank approximation. -/
private theorem hasDerivAt_det_one_sub_gramMatrix (hac : Continuous a)
    (ha : MemLp a 2 (volume.restrict (Ioi s))) (hs : ‖tailGram a s‖ < 1) (hst : s < t) :
    HasDerivAt (fun t ↦ (1 - gramMatrix b S a t).det) ((1 - gramMatrix b S a t).det *
      ⟪a t, (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))⟫) t := by
  have hdet := (posDef_one_sub_gramMatrix (b := b) (S := S) ha hs hst.le).det_pos
  have hent (i j : S) : HasDerivAt (fun t ↦ (1 - gramMatrix b S a t) i j)
      (vecMulVec (fun i : S ↦ ⟪b i, a t⟫) (fun i : S ↦ ⟪b i, a t⟫) i j) t := by
    have hint : IntegrableOn (fun x ↦ ⟪b i, a x⟫ * ⟪b j, a x⟫) (Ioi s) :=
      (MemLp.const_inner (𝕜 := ℝ) (b i) ha).integrable_mul (MemLp.const_inner (𝕜 := ℝ) (b j) ha)
    have h := (hint.hasDerivAt_integral_Ioi (t := t) (by fun_prop) hst).const_sub
      ((1 : Matrix S S ℝ) i j)
    simpa [gramMatrix, vecMulVec_apply] using h
  convert hasDerivAt_det_of_entries hent hdet.ne'.isUnit using 2
  rw [inner_ringInverse_compressedGram ha hs hst.le, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm]

omit [CompleteSpace E] [DecidableEq ι] in
/-- The resolvent quadratic forms of the finite-rank approximations are bounded by a constant times
`‖a(t)‖ ^ 2`, uniformly in the approximation. -/
private theorem abs_inner_ringInverse_compressedGram_le (ha : MemLp a 2 (volume.restrict (Ioi s)))
    (hs : ‖tailGram a s‖ < 1) (hst : s ≤ t) :
    |⟪a t, (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))⟫| ≤
      (1 - ‖tailGram a s‖)⁻¹ * ‖a t‖ ^ 2 := by
  have hR := norm_ringInverse_one_sub_compressedGram_le (b := b) (S := S) ha hs hst
  have hP : ‖b.projection S (a t)‖ ≤ ‖a t‖ :=
    (b.projection (S : Set ι)).le_of_opNorm_le (b.norm_projection_le _) _ |>.trans_eq (one_mul _)
  calc _ ≤ ‖a t‖ * ‖(1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖a t‖ * ((1 - ‖tailGram a s‖)⁻¹ * ‖a t‖) := by
        gcongr
        exact ((1 - compressedGram b S a t)⁻¹ʳ).le_of_opNorm_le_of_le hR hP
    _ = _ := by ring

/-- The determinant of a finite-rank approximation is the exponential of an integral. -/
private theorem det_one_sub_gramMatrix_eq_exp (hac : Continuous a)
    (ha : MemLp a 2 (volume.restrict (Ioi s))) (hs : ‖tailGram a s‖ < 1) :
    AEStronglyMeasurable (fun t ↦ ⟪a t, (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))⟫)
      (volume.restrict (Ioi s)) ∧
    (1 - gramMatrix b S a s).det =
      Real.exp (-∫ t in Ioi s, ⟪a t, (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))⟫) := by
  set r : ℝ → ℝ := fun t ↦ ⟪a t, (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))⟫
  set L : ℝ → ℝ := fun t ↦ Real.log (1 - gramMatrix b S a t).det
  have hpos (t : ℝ) (ht : s ≤ t) := (posDef_one_sub_gramMatrix (b := b) (S := S) ha hs ht).det_pos
  have hL (t : ℝ) (ht : t ∈ Ioi s) : HasDerivAt L (r t) t := by
    have hne := (hpos t (le_of_lt ht)).ne'
    convert (hasDerivAt_det_one_sub_gramMatrix (b := b) (S := S) hac ha hs ht).log hne using 1
    rw [mul_div_cancel_left₀ _ hne]
  have hmeas : AEStronglyMeasurable r (volume.restrict (Ioi s)) :=
    (stronglyMeasurable_deriv L).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hL t ht).deriv)
  refine ⟨hmeas, ?_⟩
  have hint : IntegrableOn r (Ioi s) :=
    (ha.integrable_norm_pow two_ne_zero |>.const_mul (1 - ‖tailGram a s‖)⁻¹).mono' hmeas
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        abs_inner_ringInverse_compressedGram_le ha hs (le_of_lt ht))
  have hentry (i j : S) : IntegrableOn (fun x ↦ ⟪b i, a x⟫ * ⟪b j, a x⟫) (Ioi s) :=
    (MemLp.const_inner (𝕜 := ℝ) (b i) ha).integrable_mul (MemLp.const_inner (𝕜 := ℝ) (b j) ha)
  have hcont : ContinuousWithinAt L (Ici s) s := by
    refine ContinuousWithinAt.log ?_ (hpos s le_rfl).ne'
    refine (continuous_id.matrix_det.continuousAt).comp_continuousWithinAt
      (continuousWithinAt_const.sub (continuousWithinAt_pi.2 fun i ↦ continuousWithinAt_pi.2
        fun j ↦ ?_))
    exact (hentry i j).continuousOn_Ici_primitive_Ioi s self_mem_Ici
  have hlim : Tendsto L atTop (𝓝 0) := by
    have hΓ : Tendsto (fun t ↦ 1 - gramMatrix b S a t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦
        tendsto_integral_Ioi_zero tendsto_id)
    rw [sub_zero] at hΓ
    have h := (continuous_id.matrix_det.tendsto (1 : Matrix S S ℝ)).comp hΓ
    simpa [L, Function.comp_def] using (Real.continuousAt_log (by simp)).tendsto.comp h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hL hint hlim, zero_sub, neg_neg,
    Real.exp_log (hpos s le_rfl)]

variable (b) in
omit [DecidableEq ι] in
/-- The resolvent quadratic forms of the finite-rank approximations converge to that of the full
kernel. -/
private theorem tendsto_inner_ringInverse_compressedGram
    (ha : MemLp a 2 (volume.restrict (Ioi s))) (hs : ‖tailGram a s‖ < 1) (hst : s ≤ t) :
    Tendsto (fun S : Finset ι ↦ ⟪a t, (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))⟫) atTop
      (𝓝 ⟪a t, (1 - tailGram a t)⁻¹ʳ (a t)⟫) := by
  set ψ := (1 - tailGram a t)⁻¹ʳ (a t)
  have hP (x : E) : Tendsto (fun S : Finset ι ↦ b.projection S x) atTop (𝓝 x) :=
    b.tendsto_projection_apply tendsto_id x
  have hψ : ψ - tailGram a t ψ = a t := by
    have h := congr($(Ring.mul_inverse_cancel _
      (isUnit_one_sub_of_norm_lt_one ((norm_tailGram_le ha hst).trans_lt hs))) (a t))
    simpa using h
  -- The compressions converge to `tailGram a t` on `ψ`.
  have hC : Tendsto (fun S : Finset ι ↦ compressedGram b S a t ψ) atTop (𝓝 (tailGram a t ψ)) := by
    simp only [compressedGram, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      (.of_forall fun S ↦ b.norm_projection_le _) (hP (tailGram a t ψ))
      (((tailGram a t).continuous.tendsto ψ).comp (hP ψ))
  -- The error is the resolvent applied to the residual `P a - (1 - PGP) ψ`.
  have hres : Tendsto (fun S : Finset ι ↦
      b.projection S (a t) - (ψ - compressedGram b S a t ψ)) atTop (𝓝 0) := by
    simpa [hψ] using (hP (a t)).sub (hC.const_sub ψ)
  have heq (S : Finset ι) : (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t)) - ψ =
      (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t) - (ψ - compressedGram b S a t ψ)) := by
    have hS := (norm_compressedGram_le (b := b) (S := S) ha hst).trans_lt hs
    have h : (1 - compressedGram b S a t)⁻¹ʳ (ψ - compressedGram b S a t ψ) = ψ := by
      simpa using congr($(Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hS)) ψ)
    rw [map_sub _ (b.projection S (a t)), h]
  have herr : Tendsto (fun S : Finset ι ↦
      (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t)) - ψ) atTop (𝓝 0) := by
    simp only [heq]
    exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le (z := 0) (w := 0)
      (.of_forall fun S ↦ norm_ringInverse_one_sub_compressedGram_le ha hs hst)
      (by simp only [map_zero, tendsto_const_nhds]) hres
  exact tendsto_const_nhds.inner (tendsto_sub_nhds_zero_iff.1 herr)

end FiniteRank

/-- **The Fredholm determinant of a Gram kernel on a half-line.** Let `a` be a continuous curve in
a separable real Hilbert space, square-integrable on `(s, ∞)`, and put
`G_t = ∫ₜ^∞ a(x) ⊗ a(x) dx`. If `‖G_s‖ < 1`, then the Fredholm determinant of the kernel
`⟪a x, a y⟫` on `L²(s, ∞)` is `exp(-∫ₛ^∞ ⟪a t, (1 - G_t)⁻¹ (a t)⟫ dt)`. The integrand is the value
at `(t, t)` of the resolvent kernel of `⟪a x, a y⟫` on `L²(t, ∞)`. -/
public theorem fredholmDet_inner_restrict_Ioi [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hac : Continuous a) (ha : MemLp a 2 (volume.restrict (Ioi s)))
    (hs : ‖∫ x in Ioi s, rankOne ℝ (a x) (a x)‖ < 1) :
    fredholmDet (fun x y ↦ ⟪a x, a y⟫) (volume.restrict (Ioi s)) =
      Real.exp (-∫ t in Ioi s,
        ⟪a t, (1 - ∫ x in Ioi t, rankOne ℝ (a x) (a x))⁻¹ʳ (a t)⟫) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  have : Countable w := b.separableSpace_iff_countable.1 ‹_›
  have hPle (S : Finset w) (x : E) : ‖b.projection S x‖ ≤ ‖x‖ :=
    ((b.projection (S : Set w)).le_of_opNorm_le (b.norm_projection_le _) x).trans_eq (one_mul _)
  -- The finite-rank approximations of the kernel.
  let K (S : Finset w) (x y : ℝ) : ℝ := ∑ i : S, ⟪b i, a x⟫ * ⟪b i, a y⟫
  have hK (S : Finset w) (x y : ℝ) : K S x y = ⟪b.projection S (a x), a y⟫ := by
    rw [projection_eq_linearCombination, inner_linearCombination_left]
  have hdet (S : Finset w) : fredholmDet (K S) (volume.restrict (Ioi s)) =
      Real.exp (-∫ t in Ioi s,
        ⟪a t, (1 - compressedGram b S a t)⁻¹ʳ (b.projection S (a t))⟫) := by
    rw [← (det_one_sub_gramMatrix_eq_exp hac ha hs).2]
    exact fredholmDet_sum_mul fun i j ↦
      (MemLp.const_inner (𝕜 := ℝ) (b i) ha).integrable_mul (MemLp.const_inner (𝕜 := ℝ) (b j) ha)
  have hleft : Tendsto (fun S ↦ fredholmDet (K S) (volume.restrict (Ioi s))) atTop
      (𝓝 (fredholmDet (fun x y ↦ ⟪a x, a y⟫) (volume.restrict (Ioi s)))) := by
    have hw := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero (by simp) ha.eLpNorm_lt_top
    refine tendsto_fredholmDet_of_norm_le_mul (w := fun x ↦ ‖a x‖₊) (c := 1) (s := univ)
      hac.nnNorm.measurable.aemeasurable (by simpa [eNorm_eq_nnNorm] using hw.ne) (by simp)
      (.of_forall fun S ↦ ?_) (.of_forall fun S x _ y _ ↦ ?_) fun x _ y _ ↦ ?_
    · exact Continuous.measurable (by fun_prop)
    · rw [hK]
      simpa using (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul_of_nonneg_right (hPle S (a x)) (norm_nonneg (a y)))
    · simp only [hK]
      exact (b.tendsto_projection_apply tendsto_id (a x)).inner tendsto_const_nhds
  refine tendsto_nhds_unique hleft ?_
  simp only [hdet]
  refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ (1 - ‖tailGram a s‖)⁻¹ * ‖a t‖ ^ 2)
    (.of_forall fun S ↦ (det_one_sub_gramMatrix_eq_exp hac ha hs).1)
    (.of_forall fun S ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      abs_inner_ringInverse_compressedGram_le ha hs (le_of_lt ht))
    ((ha.integrable_norm_pow two_ne_zero).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      tendsto_inner_ringInverse_compressedGram b ha hs (le_of_lt ht))

end TauCeti
