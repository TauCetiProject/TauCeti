/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Kernel
public import TauCeti.Combinatorics.Tiling.Lozenge.SineWeights
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Determinantal
public import TauCeti.Combinatorics.Tiling.Lozenge.IncompleteBeta
import TauCeti.Probability.Gibbs.Dimer.Lozenge.Mixing
import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Ergodic

/-!
# The incomplete beta process

For `ξ` in the upper half-plane, the incomplete beta process `μ_ξ`
(`TauCeti.incompleteBetaProcess`) is the determinantal lozenge measure `μ^w` of the weights
`w = (|1 − ξ|, |ξ|, 1)`, the sides of the triangle `0, 1, ξ` opposite its vertices `0`, `1` and
`ξ`. Its correlations are those of Okounkov and Reshetikhin's incomplete beta kernel `K_ξ`
(`TauCeti.incompleteBetaKernel`): if `X(M)` is the set of positions `v` of the type-`1` lozenges
`(v, 0)` of a tiling `M`, then for pairwise distinct `v₁, …, v_m ∈ ℤ²`

`μ_ξ {v₁, …, v_m ∈ X(M)} = det [K_ξ(v_i; v_j)]`

(`TauCeti.incompleteBetaProcess_real_setOf_forall_eq`). This is the measure in Aggarwal's
universality theorem for the local statistics of uniformly random lozenge tilings. It is an ergodic
translation-invariant lozenge Gibbs measure
(`TauCeti.incompleteBetaProcess_mem_lozengeGibbsInvariant`,
`TauCeti.ergodicVAdd_incompleteBetaProcess`) of slope `(arg ξ / π, −arg (1 − ξ) / π)`
(`TauCeti.lozengeSlope_incompleteBetaProcess`). Along a row its correlations are determinants of
the discrete sine kernel `S_s(m) = sin(πsm) / (πm)`, `S_s(0) = s`, for the density `s = arg ξ / π`
(`TauCeti.incompleteBetaProcess_real_setOf_forall_row`).

The correlation formula comes from the comparison of the inverse Kasteleyn kernel `G_w` with `K_ξ`
(`TauCeti.det_mul_lozengeKernel_eq_det_incompleteBetaKernel`): the inner edge of the lozenge
`(v, 0)` joins the white face `W(v)` to the black face `B(v − e₂)`, so the correlation matrix of
`μ^w` at `(v_i, 0)` is `[w₁ G_w(v_i − v_j − e₂)]`, which is conjugate to the transpose of
`[K_ξ(v_i; v_j)]`.

Every measure `μ^w` of liquid weights is an incomplete beta process, because `μ^w` depends only on
the ratios of the weights: `μ^w = μ_ξ` for every `w` proportional to `(|1 − ξ|, |ξ|, 1)`
(`TauCeti.incompleteBetaProcess_eq_lozengeLiquidMeasure`), in particular for the sine weights of
the slope `(s, t)` and `ξ = ξ(s, t)` (`TauCeti.incompleteBetaProcess_complexSlope`), and every
liquid `w` is of this form
(`TauCeti.IsLiquidWeights.lozengeLiquidMeasure_eq_incompleteBetaProcess`).

## Main definitions

* `TauCeti.incompleteBetaProcess ξ hξ`: the incomplete beta process `μ_ξ`.

## Main statements

* `TauCeti.incompleteBetaProcess_real_setOf_forall_eq`: the correlations of the type-`1` lozenges
  are the determinants of `K_ξ`.
* `TauCeti.incompleteBetaProcess_real_setOf_forall_row`: along a row they are the determinants of
  the discrete sine kernel.
* `TauCeti.incompleteBetaProcess_mem_lozengeGibbsInvariant`,
  `TauCeti.ergodicVAdd_incompleteBetaProcess`, `TauCeti.lozengeSlope_incompleteBetaProcess`: `μ_ξ`
  is an ergodic translation-invariant Gibbs measure of slope `(arg ξ / π, −arg (1 − ξ) / π)`.
* `TauCeti.incompleteBetaProcess_eq_lozengeLiquidMeasure`,
  `TauCeti.incompleteBetaProcess_complexSlope`,
  `TauCeti.IsLiquidWeights.lozengeLiquidMeasure_eq_incompleteBetaProcess`: the determinantal
  measures of liquid weights are exactly the incomplete beta processes.

## References

* A. Okounkov and N. Reshetikhin, *Correlation function of Schur process with application to local
  geometry of a random 3-dimensional Young diagram*, J. Amer. Math. Soc. 16 (2003), Theorem 2.
* A. Aggarwal, *Universality for lozenge tiling local statistics*, Ann. of Math. 198 (2023),
  Definition 1.3 and equation (1.2).
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Corollary 13.16.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

variable {ξ : ℂ}

/-- The weights `(|1 − ξ|, |ξ|, 1)` of a point `ξ` of the upper half-plane are liquid. -/
private theorem isLiquidWeights_norm (hξ : 0 < ξ.im) :
    IsLiquidWeights (![‖1 - ξ‖, ‖ξ‖, 1] 0) (![‖1 - ξ‖, ‖ξ‖, 1] 1) (![‖1 - ξ‖, ‖ξ‖, 1] 2) :=
  isLiquidWeights_of_eq_mul_norm hξ (by simp) (by simp) (by simp)

/-- **The incomplete beta process** `μ_ξ` of a point `ξ` of the upper half-plane: the determinantal
lozenge measure `μ^w` of the weights `w = (|1 − ξ|, |ξ|, 1)`. Pairwise distinct type-`1` lozenges
at `v₁, …, v_m` all occur with probability `det [K_ξ(v_i; v_j)]`
(`TauCeti.incompleteBetaProcess_real_setOf_forall_eq`). -/
def incompleteBetaProcess (ξ : ℂ) (hξ : 0 < ξ.im) : ProbabilityMeasure (TriEdge → Bool) :=
  lozengeLiquidMeasure ![‖1 - ξ‖, ‖ξ‖, 1] (isLiquidWeights_norm hξ)

/-- **`μ_ξ` is the determinantal measure of all weights proportional to `(|1 − ξ|, |ξ|, 1)`**:
`μ_ξ = μ^w` for liquid weights `w` with `w₁ = w₃ |1 − ξ|` and `w₂ = w₃ |ξ|`. -/
theorem incompleteBetaProcess_eq_lozengeLiquidMeasure (hξ : 0 < ξ.im) {w : Fin 3 → ℝ}
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) (h₁ : w 0 = w 2 * ‖1 - ξ‖)
    (h₂ : w 1 = w 2 * ‖ξ‖) : incompleteBetaProcess ξ hξ = lozengeLiquidMeasure w hw := by
  have hw' : w = fun k => w 2 * ![‖1 - ξ‖, ‖ξ‖, 1] k := by
    ext k
    fin_cases k <;> simp [h₁, h₂]
  rw [incompleteBetaProcess, ← lozengeLiquidMeasure_const_mul (isLiquidWeights_norm hξ) hw.pos_thd]
  congr 1
  exact hw'.symm

/-- **`μ_ξ(s, t)` is the determinantal measure of the sine weights** of an interior slope `(s, t)`:
for `ξ = ξ(s, t)` it is `μ^w` for `w = (sin πs, sin πt, sin π(1 − s − t))`. -/
theorem incompleteBetaProcess_complexSlope {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    incompleteBetaProcess (complexSlope s t) (im_complexSlope_pos hs ht hst) =
      lozengeLiquidMeasure (lozengeSineWeights s t)
        (isLiquidWeights_lozengeSineWeights hs ht hst) :=
  incompleteBetaProcess_eq_lozengeLiquidMeasure _ _
    (by simpa using sin_pi_mul_eq_mul_norm_one_sub_complexSlope hs ht hst)
    (by simpa using sin_pi_mul_eq_mul_norm_complexSlope hs ht hst)

/-- **Every determinantal measure of liquid weights is an incomplete beta process**: for liquid
weights `w`, `μ^w = μ_ξ` for `ξ = ξ(θ₁/π, θ₂/π)`, where `θ₁`, `θ₂` are the angles opposite `w₁`,
`w₂` in the triangle with sides `w₁, w₂, w₃`. -/
theorem IsLiquidWeights.lozengeLiquidMeasure_eq_incompleteBetaProcess {w : Fin 3 → ℝ}
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    lozengeLiquidMeasure w hw = incompleteBetaProcess
      (complexSlope (lozengeTriangleAngle (w 0) (w 1) (w 2) / π)
        (lozengeTriangleAngle (w 1) (w 0) (w 2) / π)) hw.eq_mul_norm_complexSlope.1 :=
  (incompleteBetaProcess_eq_lozengeLiquidMeasure _ hw hw.eq_mul_norm_complexSlope.2.1
    hw.eq_mul_norm_complexSlope.2.2).symm

/-! ### Correlations -/

/-- **The correlations of the incomplete beta process.** For pairwise distinct `v₁, …, v_m ∈ ℤ²`,
the probability under `μ_ξ` that the type-`1` lozenges `(v_i, 0)` all occur is
`det [K_ξ(v_i; v_j)]`. -/
theorem incompleteBetaProcess_real_setOf_forall_eq (hξ : 0 < ξ.im) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {v : ι → ℤ × ℤ} (hv : Function.Injective v) :
    (((incompleteBetaProcess ξ hξ : Measure (TriEdge → Bool)).real
        {ω | ∀ i, ω ⟨v i, 0⟩ = true} : ℝ) : ℂ) =
      (Matrix.of fun i j => incompleteBetaKernel ξ (v i) (v j)).det := by
  have he : Function.Injective fun i => (⟨v i, 0⟩ : TriEdge) :=
    fun i j h => hv (congrArg TriEdge.v h)
  rw [incompleteBetaProcess, lozengeLiquidMeasure_real_setOf_forall_eq _ he,
    ← pow_card_mul_det_lozengeKernel_eq_det_incompleteBetaKernel hξ one_pos
      (one_mul _).symm (one_mul _).symm v]
  simp [sub_right_comm]

/-- **The correlations of `μ_ξ` along a row are determinants of the discrete sine kernel.** For
pairwise distinct integers `x₁, …, x_m` and a row `y`, the probability under `μ_ξ` that the type-`1`
lozenges `((x_i, y), 0)` all occur is `det [S_s(x_i − x_j)]`, where `s = arg ξ / π` and
`S_s(m) = s sinc(πsm)` is the discrete sine kernel: `S_s(m) = sin(πsm) / (πm)` for `m ≠ 0` and
`S_s(0) = s`. -/
theorem incompleteBetaProcess_real_setOf_forall_row (hξ : 0 < ξ.im) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → ℤ} (hx : Function.Injective x) (y : ℤ) :
    (incompleteBetaProcess ξ hξ : Measure (TriEdge → Bool)).real
        {ω | ∀ i, ω ⟨(x i, y), 0⟩ = true} =
      (Matrix.of fun i j => arg ξ / π * Real.sinc (arg ξ * (x i - x j))).det := by
  have hξ₀ : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by simp [h] at hξ
  set S : Matrix ι ι ℝ := Matrix.of fun i j => arg ξ / π * Real.sinc (arg ξ * (x i - x j))
  -- The kernel matrix along the row is `diag(|ξ|^(-x)) Sᵀ diag(|ξ|^x)`, with determinant `det S`.
  have hK : (Matrix.of fun i j => incompleteBetaKernel ξ (x i, y) (x j, y)) =
      (Matrix.of fun i j => ‖ξ‖ ^ x j * (‖ξ‖ ^ (-x i) * S j i)).map Complex.ofRealHom := by
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
      incompleteBetaKernel_row_eq_sinc (mem_slitPlane_iff.2 (.inr hξ.ne')),
      Complex.ofRealHom_eq_coe]
    simp only [S, Matrix.of_apply, Int.cast_sub]
    rw [sub_eq_add_neg (x j), zpow_add₀ hξ₀, mul_assoc]
  have hrow := Matrix.det_mul_row (fun j => ‖ξ‖ ^ x j) (Matrix.of fun i j => ‖ξ‖ ^ (-x i) * S j i)
  have hcol := Matrix.det_mul_column (fun i => ‖ξ‖ ^ (-x i)) S.transpose
  simp only [Matrix.of_apply, Matrix.transpose_apply] at hrow hcol
  have hdet : (Matrix.of fun i j => ‖ξ‖ ^ x j * (‖ξ‖ ^ (-x i) * S j i)).det = S.det := by
    rw [hrow, hcol, Matrix.det_transpose, ← mul_assoc, ← Finset.prod_mul_distrib]
    simp [mul_inv_cancel₀ (zpow_ne_zero _ hξ₀)]
  have h := incompleteBetaProcess_real_setOf_forall_eq hξ
    (v := fun i => (x i, y)) fun i j h => hx (congrArg Prod.fst h)
  rw [hK, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, Complex.ofRealHom_eq_coe] at h
  exact_mod_cast h

/-! ### Gibbs property, ergodicity and slope -/

/-- **`μ_ξ` is a translation-invariant lozenge Gibbs measure.** -/
theorem incompleteBetaProcess_mem_lozengeGibbsInvariant (hξ : 0 < ξ.im) :
    (incompleteBetaProcess ξ hξ : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant :=
  lozengeLiquidMeasure_mem_lozengeGibbsInvariant _

/-- `μ_ξ` is invariant under the translations of the lattice. -/
instance instVAddInvariantMeasureIncompleteBetaProcess (hξ : 0 < ξ.im) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool)
      (incompleteBetaProcess ξ hξ : Measure (TriEdge → Bool)) :=
  instVAddInvariantMeasureLozengeLiquidMeasure _

/-- **`μ_ξ` is ergodic** under the translations of the lattice. -/
theorem ergodicVAdd_incompleteBetaProcess (hξ : 0 < ξ.im) :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool)
      (incompleteBetaProcess ξ hξ : Measure (TriEdge → Bool)) :=
  ergodicVAdd_lozengeLiquidMeasure _

/-- **The slope of `μ_ξ` is `(arg ξ / π, −arg (1 − ξ) / π)`**: the angles of the triangle
`0, 1, ξ` at `0` and at `1`, divided by `π`. -/
theorem lozengeSlope_incompleteBetaProcess (hξ : 0 < ξ.im) :
    lozengeSlope (incompleteBetaProcess ξ hξ) = (arg ξ / π, -arg (1 - ξ) / π) := by
  obtain ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩ := bijOn_complexSlope.surjOn hξ
  rw [incompleteBetaProcess_complexSlope hs ht hst,
    lozengeSlope_lozengeLiquidMeasure_lozengeSineWeights hs ht hst, arg_complexSlope hs ht hst,
    arg_one_sub_complexSlope hs ht hst, neg_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero,
    mul_div_cancel_left₀ _ Real.pi_ne_zero]

end TauCeti
