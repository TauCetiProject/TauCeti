/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Pseudoholomorphic discs and linear changes of coordinates

The Beltrami disc `u_{Q, ξ}` of a small coefficient `Q : F → (F →L[ℝ] F)` on a finite-dimensional
complex normed space `F` (`TauCeti.beltramiDisc`) is the solution of `\bar∂u = Q(u) ∂u` near `0`
with `u(0) = 0` and `∂ₛu(0) = ξ` selected by a contraction on `1/2`-Hölder sources supported in the
unit disc. The contraction uses the norm of `F` to measure sources, but the equation, the Cauchy
transform and the radial cutoff do not involve it. This file shows that the selected solution does
not depend on linear coordinates either. For a complex-linear isomorphism `A : F ≃ F'` which
carries `Q` to `Q'`, `Q'(A x) (A v) = A (Q(x) v)`, one has

`u_{Q', A ξ} = A ∘ u_{Q, ξ}`

as soon as both coefficients are small, with a smallness that depends only on `F` and a bound for
`A` and `A⁻¹` (`TauCeti.exists_pos_forall_beltramiDisc_apply_eq`).

The isomorphism `A` need not be an isometry, and the smallness is uniform in the space `F'`. On the
fibres of a complex vector bundle with a continuous fibre norm, such as the restriction of the
tangent bundle of an almost complex manifold to a pseudoholomorphic curve, the discs of a family of
fibrewise coefficients can therefore be read in any local trivialization, unitary or not.

## Proof

If `h` is the source of `u_{Q, ξ}`, then `A ∘ h` is a fixed point of the contraction for `Q'` and
`A ξ`, because the Cauchy transform and the Wirtinger derivatives commute with `A`. The source `h`
is of the order of the size of `Q`, so `A ∘ h` is small when `Q` is, and it is the source of
`u_{Q', A ξ}` since the contraction has a single small fixed point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Complex Metric Set Function Filter
open scoped NNReal Topology

namespace TauCeti

open NormalizedDisc

universe u v

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {F' : Type v} [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-- The image `z ↦ A (f z)` of a source under a complex-linear isomorphism `A`. -/
private def mapSource (A : F ≃L[ℂ] F') (f : Source F) : Source F' :=
  ⟨HolderSpace.compLeftL ((A : F →L[ℂ] F').restrictScalars ℝ) f.val,
    mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by
      simp [HolderSpace.compLeftL_apply, mem_supportedHolderSubmodule_iff.mp f.property z hz]⟩

private theorem mapSource_apply (A : F ≃L[ℂ] F') (f : Source F) (z : ℂ) :
    (mapSource A f).val z = A (f.val z) := by
  simp [mapSource, HolderSpace.compLeftL_apply]

private theorem norm_mapSource_le {A : F ≃L[ℂ] F'} {M : ℝ} (hA : ‖(A : F →L[ℂ] F')‖ ≤ M)
    (f : Source F) : ‖mapSource A f‖ ≤ M * ‖f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe f]
  refine ((HolderSpace.compLeftL _).le_opNorm _).trans ?_
  gcongr
  exact (HolderSpace.norm_compLeftL_le _).trans
    ((ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (A : F →L[ℂ] F')).trans_le hA)

private theorem cauchyTransform_mapSource (A : F ≃L[ℂ] F') (f : Source F) :
    cauchyTransform ⇑(mapSource A f).val = fun w ↦ A (cauchyTransform ⇑f.val w) := by
  rw [show (⇑(mapSource A f).val : ℂ → F') = fun z ↦ A (f.val z) from
    funext (mapSource_apply A f)]
  exact funext (A.cauchyTransform_comp_comm _)

/-- Postcomposition with a complex-linear isomorphism commutes with the real derivative. -/
private theorem fderiv_equiv_comp (A : F ≃L[ℂ] F') (u : ℂ → F) (z : ℂ) :
    fderiv ℝ (fun w ↦ A (u w)) z = ((A : F →L[ℂ] F').restrictScalars ℝ).comp (fderiv ℝ u z) := by
  simpa [Function.comp_def] using (A.restrictScalars' ℝ).comp_fderiv (f := u) (x := z)

private theorem discMap_mapSource (A : F ≃L[ℂ] F') (ξ : F) (f : Source F) (w : ℂ) :
    discMap (A ξ) ⇑(mapSource A f).val w = A (discMap ξ ⇑f.val w) := by
  simp only [discMap_apply, cauchyTransform_mapSource, fderiv_equiv_comp]
  simp

section FiniteDimensional

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']

/-- The derivative operators of two isomorphic spaces are conjugate, so their norms are
comparable. -/
private theorem norm_derivOp_le {A : F ≃L[ℂ] F'} {M : ℝ} (hA : ‖(A : F →L[ℂ] F')‖ ≤ M)
    (hA' : ‖(A.symm : F' →L[ℂ] F)‖ ≤ M) : ‖derivOp F'‖ ≤ M ^ 2 * ‖derivOp F‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  refine (derivOp F').opNorm_le_bound (by positivity) fun f ↦ ?_
  set A' : F →L[ℝ] F' := ((A : F →L[ℂ] F').restrictScalars ℝ)
  have hA'n : ‖A'‖ ≤ M :=
    (ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (A : F →L[ℂ] F')).trans_le hA
  -- `D f = A ∘ D (A⁻¹ ∘ f)`.
  have h : derivOp F' f = HolderSpace.compLeftL (ContinuousLinearMap.compL ℝ ℂ F F' A')
      (derivOp F (mapSource A.symm f)) := by
    refine HolderSpace.ext fun z ↦ ?_
    rw [HolderSpace.compLeftL_apply, derivOp_apply, derivOp_apply, cauchyTransform_mapSource,
      fderiv_equiv_comp]
    ext
    simp [A']
  have hL : ‖ContinuousLinearMap.compL ℝ ℂ F F' A'‖ ≤ M :=
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A') fun L ↦
      ContinuousLinearMap.opNorm_comp_le A' L).trans hA'n
  calc ‖derivOp F' f‖ ≤ M * ‖derivOp F (mapSource A.symm f)‖ := by
        rw [h]
        exact ((HolderSpace.compLeftL _).le_opNorm _).trans
          (by gcongr; exact (HolderSpace.norm_compLeftL_le _).trans hL)
    _ ≤ M * (‖derivOp F‖ * (M * ‖f‖)) := by
        gcongr
        exact ((derivOp F).le_opNorm _).trans (by gcongr; exact norm_mapSource_le hA' f)
    _ = M ^ 2 * ‖derivOp F‖ * ‖f‖ := by ring

/-- `A` carries the fixed source of the disc of `Q` with first jet `ξ` to that of the disc of the
transported coefficient `Q'` with first jet `A ξ`, if the image source is small. -/
private theorem discSource_map_eq {A : F ≃L[ℂ] F'} {Q : F → F →L[ℝ] F} {Q' : F' → F' →L[ℝ] F'}
    {ξ : F} (hξ : ‖ξ‖ ≤ 1) (hξ' : ‖A ξ‖ ≤ 1) (hQ : SmallCoeff F Q) (hQ' : SmallCoeff F' Q')
    (hQQ' : ∀ x ∈ closedBall (0 : F) 2, ∀ v, Q' (A x) (A v) = A (Q x v))
    (hs : 2 * ‖derivOp F'‖ * ‖mapSource A (discSource (wirtingerAtOne F) Q ξ)‖ ≤ 1) :
    discSource (wirtingerAtOne F') Q' (A ξ) =
      mapSource A (discSource (wirtingerAtOne F) Q ξ) := by
  obtain ⟨hmem, hfix⟩ := discSource_spec norm_wirtingerAtOne_le hξ hQ
  have hf := small_of_mem_closedBall hmem
  set f := discSource (wirtingerAtOne F) Q ξ
  refine discSource_eq norm_wirtingerAtOne_le hξ' hQ' hs
    (Subtype.ext (HolderSpace.ext fun z ↦ ?_))
  by_cases hz : z ∈ closedBall (0 : ℂ) 1
  · have hW : wirtingerAtOne F' (fderiv ℝ (discMap (A ξ) ⇑(mapSource A f).val) z) =
        A (wirtingerAtOne F (fderiv ℝ (discMap ξ ⇑f.val) z)) := by
      rw [funext (discMap_mapSource A ξ f), fderiv_equiv_comp, wirtingerAtOne_apply,
        wirtingerAtOne_apply, ContinuousLinearMap.complexLinearPart_apply,
        ContinuousLinearMap.complexLinearPart_apply]
      simp [← Complex.coe_smul]
    rw [fixedPointMap_apply_of_small hξ' hQ' hs hz, mapSource_apply, hW, discMap_mapSource,
      hQQ' _ (mem_closedBall_zero_iff.2 (norm_discMap_le hξ hf hz))]
    conv_rhs => rw [← hfix, fixedPointMap_apply_of_small hξ hQ hf hz]
    simp [← Complex.coe_smul]
  · rw [mem_supportedHolderSubmodule_iff.mp (fixedPointMap _ _ _ _).property z hz,
      mem_supportedHolderSubmodule_iff.mp (mapSource A f).property z hz]

variable (F) in
/-- **Beltrami discs are natural under complex-linear isomorphisms.** For every bound `M` there is
`η > 0`, depending only on `F` and `M`, with the following property. Let `A : F ≃ F'` be a
complex-linear isomorphism of finite-dimensional complex normed spaces with `‖A‖ ≤ M` and
`‖A⁻¹‖ ≤ M`, and let `Q` and `Q'` be coefficients on `F` and `F'`, corresponding to each other under
`A`, `Q'(A x) (A v) = A (Q(x) v)` for `‖x‖ ≤ 2`, such that `Q(0) = 0` and, on the closed balls of
radius `4`, both are differentiable with derivative bounded by `η` and `η`-Lipschitz. Then the
Beltrami discs (`TauCeti.beltramiDisc`) correspond to each other: `u_{Q', A ξ} = A ∘ u_{Q, ξ}`
whenever `‖ξ‖ ≤ 1` and `‖A ξ‖ ≤ 1`. -/
theorem exists_pos_forall_beltramiDisc_apply_eq (M : ℝ) :
    ∃ η > 0, ∀ {F' : Type v} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
      (A : F ≃L[ℂ] F'), ‖(A : F →L[ℂ] F')‖ ≤ M → ‖(A.symm : F' →L[ℂ] F)‖ ≤ M →
      ∀ (Q : F → F →L[ℝ] F) (Q' : F' → F' →L[ℝ] F'), Q 0 = 0 →
      (∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ Q x) →
      (∀ x ∈ closedBall (0 : F') 4, DifferentiableAt ℝ Q' x) →
      (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ Q x‖ ≤ η) →
      (∀ x ∈ closedBall (0 : F') 4, ‖fderiv ℝ Q' x‖ ≤ η) →
      (∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
        ‖fderiv ℝ Q x - fderiv ℝ Q y‖ ≤ η * ‖x - y‖) →
      (∀ x ∈ closedBall (0 : F') 4, ∀ y ∈ closedBall (0 : F') 4,
        ‖fderiv ℝ Q' x - fderiv ℝ Q' y‖ ≤ η * ‖x - y‖) →
      (∀ x ∈ closedBall (0 : F) 2, ∀ v, Q' (A x) (A v) = A (Q x v)) →
      ∀ ξ : F, ‖ξ‖ ≤ 1 → ‖A ξ‖ ≤ 1 →
        ∀ w, beltramiDisc Q' (A ξ) w = A (beltramiDisc Q ξ w) := by
  set D := ‖derivOp F‖
  set X := ‖cutoffHolder‖
  refine ⟨min (smallness F) (640 * (X + 1) * (M ^ 2 * D + 1) * (|M| + 1))⁻¹,
    lt_min smallness_pos (by positivity),
    fun {F'} _ _ _ A hA hA' Q Q' hQ0 hd hd' h1 h1' h2 h2' hQQ' ξ hξ hξ' w ↦ ?_⟩
  set η := min (smallness F) (640 * (X + 1) * (M ^ 2 * D + 1) * (|M| + 1))⁻¹
  have hQ0' : Q' 0 = 0 := by
    ext v
    simpa [hQ0] using hQQ' 0 (mem_closedBall_self zero_le_two) (A.symm v)
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  have hMa : |M| = M := abs_of_nonneg hM
  have hD' : ‖derivOp F'‖ ≤ M ^ 2 * D := norm_derivOp_le hA hA'
  -- `η` is at most the smallness for `F'` as well.
  have hη' : η ≤ smallness F' := (min_le_right _ _).trans <| by
    rw [smallness]
    refine inv_anti₀ (by positivity) ?_
    calc 640 * (X + 1) * (‖derivOp F'‖ + 1) ≤ 640 * (X + 1) * (M ^ 2 * D + 1) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg M])
  have hη : η ≤ smallness F := min_le_left _ _
  have hQ : SmallCoeff F Q := ⟨hQ0, hd, fun x hx ↦ (h1 x hx).trans hη, fun x hx y hy ↦
    (h2 x hx y hy).trans (by gcongr)⟩
  have hQ' : SmallCoeff F' Q' := ⟨hQ0', hd', fun x hx ↦ (h1' x hx).trans hη', fun x hx y hy ↦
    (h2' x hx y hy).trans (by gcongr)⟩
  -- The source of the disc of `Q` has norm at most `16 X η`, so its image under `A` is small.
  obtain ⟨hmem, hfix⟩ := discSource_spec norm_wirtingerAtOne_le hξ hQ
  have hf : ‖discSource (wirtingerAtOne F) Q ξ‖ ≤ X * (16 * η) := by
    conv_lhs => rw [← hfix]
    exact (norm_fixedPointMap_le _).trans (by
      gcongr
      exact norm_gField_le norm_wirtingerAtOne_le hξ hQ0 hd h1 (small_of_mem_closedBall hmem))
  have hs : 2 * ‖derivOp F'‖ * ‖mapSource A (discSource (wirtingerAtOne F) Q ξ)‖ ≤ 1 := by
    have hηr : η * (640 * (X + 1) * (M ^ 2 * D + 1) * (M + 1)) ≤ 1 := by
      have h := min_le_right (smallness F) (640 * (X + 1) * (M ^ 2 * D + 1) * (|M| + 1))⁻¹
      rw [hMa, ← one_div, le_div_iff₀ (by positivity)] at h
      simpa only [η, hMa, one_div] using h
    have hη0 : 0 ≤ η := (lt_min smallness_pos (by positivity)).le
    calc 2 * ‖derivOp F'‖ * ‖mapSource A (discSource (wirtingerAtOne F) Q ξ)‖
        ≤ 2 * (M ^ 2 * D) * (M * (X * (16 * η))) := by
          gcongr
          exact (norm_mapSource_le hA _).trans (by gcongr)
      _ = η * (32 * X * (M ^ 2 * D) * M) := by ring
      _ ≤ η * (640 * (X + 1) * (M ^ 2 * D + 1) * (M + 1)) := by
          gcongr
          · norm_num
          all_goals linarith
      _ ≤ 1 := hηr
  rw [beltramiDisc, beltramiDisc, discSource_map_eq hξ hξ' hQ hQ' hQQ' hs, discMap_mapSource]

end FiniteDimensional

end TauCeti
