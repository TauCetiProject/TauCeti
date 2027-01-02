/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Covectors
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Transgression
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.TwoForm

/-!
# The transgression three-form in coordinates

Let `A` be a smooth one-form on an open subset `U` of a normed space `E`, with values in a space
`𝔨` with a continuous bilinear bracket `β`, and let `f(X, Y) = B X Y` be a symmetric bilinear form
on `𝔨`. The transgression form (`TauCeti.gaugeTransgression`) of `A` is the three-form
`T_f(A) = B(A ∧ (dA + ⅓ [A ∧ A]))`. This file writes it out, first on three vectors and then in the
linear coordinates `xʲ` of a basis `b` of `E`: with `A_j = A(b_j)`,

`T_f(A) = ∑ j k l, (B(A_j, ∂_k A_l) + ⅓ B(A_j, β(A_k, A_l))) dxʲ ∧ dxᵏ ∧ dxˡ`.

The sum is over all triples of indices, not only the increasing ones, so the coefficient of
`dxʲ ∧ dxᵏ ∧ dxˡ` is not the value of `T_f(A)` on `(b_j, b_k, b_l)`; that value is the signed sum of
the coefficients over the six orderings of `j, k, l`.

## Main results

* `TauCeti.gaugeTransgression_smoothOneFormOfContDiffOn_apply`: the value on three vectors.
* `TauCeti.gaugeTransgression_smoothOneFormOfContDiffOn_eq_sum`: the coordinate formula.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Lemma 6.7.
-/

public section

noncomputable section

open ContinuousAlternatingMap (wedgeCovectors)
open ContinuousMultilinearMap (symmetric)
open Module TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E 𝔨 W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] {U : Opens E} (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) {f : 𝔨 [×2]→L[ℝ] W}
  {B : 𝔨 →L[ℝ] 𝔨 →L[ℝ] W} {A : E → E →L[ℝ] 𝔨}

/-- **The transgression form of a bilinear map on three vectors**: `T_f(A)(u, v, w)` is
`B(A(u), Φ(v, w)) - B(A(v), Φ(u, w)) + B(A(w), Φ(u, v))` for the two-form `Φ = dA + ⅓ [A ∧ A]`. Here
`dA(v, w) = ∂ᵥA(w) - ∂_wA(v)` and `[A ∧ A](v, w) = β(A(v), A(w)) - β(A(w), A(v))`. -/
theorem gaugeTransgression_smoothOneFormOfContDiffOn_apply (hf : f ∈ symmetric ℝ 𝔨 W (Fin 2))
    (hB : ∀ v, f v = B (v 0) (v 1)) (hA : ContDiffOn ℝ ∞ A U) (x : U) (u v w : E) :
    (gaugeTransgression (k := 1) β f (smoothOneFormOfContDiffOn hA)).val x ![u, v, w] =
      B (A x u) (fderiv ℝ A x v w - fderiv ℝ A x w v +
          (3 : ℝ)⁻¹ • (β (A x v) (A x w) - β (A x w) (A x v))) -
        B (A x v) (fderiv ℝ A x u w - fderiv ℝ A x w u +
          (3 : ℝ)⁻¹ • (β (A x u) (A x w) - β (A x w) (A x u))) +
        B (A x w) (fderiv ℝ A x u v - fderiv ℝ A x v u +
          (3 : ℝ)⁻¹ • (β (A x u) (A x v) - β (A x v) (A x u))) := by
  have hsymm (X Y : 𝔨) : B X Y = B Y X := by
    have h := ContinuousMultilinearMap.mem_symmetric.1 hf ![Y, X] (Equiv.swap 0 1)
    simpa [hB] using h
  set a := smoothOneFormOfContDiffOn hA
  have ha (v : E) : a.val x ![v] = A x v := smoothOneFormOfContDiffOn_apply hA x v
  -- The two-form `dA + ⅓ [A ∧ A]`, which is paired with `A`.
  let Φ : SmoothForm 𝓘(ℝ, E) U 𝔨 2 :=
    mextDerivₗ 𝓘(ℝ, E) 1 a + (3 : ℝ)⁻¹ • SmoothForm.wedgeWith β a a
  have hΦ (v w : E) : Φ.val x ![v, w] = fderiv ℝ A x v w - fderiv ℝ A x w v +
      (3 : ℝ)⁻¹ • (β (A x v) (A x w) - β (A x w) (A x v)) := by
    refine congrArg₂ (fun X Y ↦ X + (3 : ℝ)⁻¹ • Y)
      ((DFunLike.congr_fun (congrFun (mextDerivₗ_apply 𝓘(ℝ, E) 1 a) x) _).trans
        (mextDeriv_smoothOneFormOfContDiffOn_apply hA x v w))
      ((SmoothForm.wedgeWith_apply_one_one β a a x v w).trans ?_)
    rw [ha, ha]
  have hT : gaugeTransgression (k := 1) β f a = SmoothForm.wedgeWith B Φ a := by
    rw [gaugeTransgression_eq_of_bilinear β hf hB, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
  rw [hT]
  refine (SmoothForm.wedgeWith_apply_two_one B Φ a x u v w).trans ?_
  rw [hΦ, hΦ, hΦ, ha, ha, ha, hsymm _ (A x u), hsymm _ (A x v), hsymm _ (A x w)]
  abel

/-- **The transgression form of a bilinear map in coordinates.** For a basis `b` of `E` with
coordinates `xʲ`, and `A_j = A(b_j)`, the three-form `T_f(A)` is
`∑ j k l, (B(A_j, ∂_k A_l) + ⅓ B(A_j, β(A_k, A_l))) dxʲ ∧ dxᵏ ∧ dxˡ`, the sum being over all triples
of indices. -/
theorem gaugeTransgression_smoothOneFormOfContDiffOn_eq_sum [FiniteDimensional ℝ E] {ι : Type*}
    [Fintype ι] (b : Basis ι ℝ E) (hf : f ∈ symmetric ℝ 𝔨 W (Fin 2))
    (hB : ∀ v, f v = B (v 0) (v 1)) (hA : ContDiffOn ℝ ∞ A U) (x : U) :
    (gaugeTransgression (k := 1) β f (smoothOneFormOfContDiffOn hA)).val x =
      ∑ j, ∑ k, ∑ l, (wedgeCovectors ![LinearMap.toContinuousLinearMap (b.coord j),
          LinearMap.toContinuousLinearMap (b.coord k),
          LinearMap.toContinuousLinearMap (b.coord l)]).smulRight
        (B (A x (b j)) (fderiv ℝ (fun y ↦ A y (b l)) x (b k)) +
          (3 : ℝ)⁻¹ • B (A x (b j)) (β (A x (b k)) (A x (b l)))) := by
  have hdA (k l : ι) : fderiv ℝ (fun y ↦ A y (b l)) x (b k) = fderiv ℝ A x (b k) (b l) :=
    fderiv_clm_apply_const_apply ((hA.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt
      (by simp)) _ _
  -- The coefficient is `B(A(u), C(v, w))` at `(u, v, w) = (b j, b k, b l)`.
  let C : E →L[ℝ] E →L[ℝ] 𝔨 := fderiv ℝ A x + (3 : ℝ)⁻¹ • β.bilinearComp (A x) (A x)
  have hC (v w : E) : C v w = fderiv ℝ A x v w + (3 : ℝ)⁻¹ • β (A x v) (A x w) := by simp [C]
  have hcoeff (j k l : ι) : B (A x (b j)) (fderiv ℝ (fun y ↦ A y (b l)) x (b k)) +
      (3 : ℝ)⁻¹ • B (A x (b j)) (β (A x (b k)) (A x (b l))) =
        B (A x (b j)) (C (b k) (b l)) := by
    rw [hdA, hC, map_add, map_smul]
  have hskew (v w : E) : fderiv ℝ A x v w - fderiv ℝ A x w v +
      (3 : ℝ)⁻¹ • (β (A x v) (A x w) - β (A x w) (A x v)) = C v w - C w v := by
    rw [hC, hC]
    module
  simp only [hcoeff]
  refine ContinuousAlternatingMap.ext fun m ↦ ?_
  obtain ⟨u, v, w, rfl⟩ : ∃ u v w : E, m = ![u, v, w] :=
    ⟨m 0, m 1, m 2, (FinVec.etaExpand_eq m).symm⟩
  refine (gaugeTransgression_smoothOneFormOfContDiffOn_apply β hf hB hA x u v w).trans ?_
  rw [hskew, hskew, hskew]
  exact (ContinuousAlternatingMap.sum_wedgeCovectors_smulRight_apply b (B ∘L A x) C u v w).symm

end TauCeti
