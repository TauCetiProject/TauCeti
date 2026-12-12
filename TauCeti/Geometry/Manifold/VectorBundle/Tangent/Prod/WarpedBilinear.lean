/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Warped sums of tangent bilinear forms on a product manifold

Given fields `b₁` and `b₂` of continuous bilinear forms on the tangent spaces of manifolds `M`
and `N` and a function `f : M → ℝ`, their *warped sum* is the field of continuous bilinear forms
on the tangent spaces of `M × N` which pairs `(v₁, v₂)` and `(w₁, w₂)` at `(x, y)` as

`b₁ x v₁ w₁ + f(x)² b₂ y v₂ w₂`.

It is the pairing of a warped product metric, of any signature, and with `f = 1` that of the
orthogonal product metric. This file proves that the warped sum is a `C^n` section when `b₁`,
`b₂` and `f` are `C^n`, including when the second field depends jointly on both base points.
Where `f` does not vanish, it is
symmetric, nondegenerate or invertible as a map into the continuous dual when both factors are,
and in finite dimensions its inertia indices are the sums of those of the factors.

## Main definitions and results

* `TauCeti.Manifold.warpedProdTangentSpaceBilinear`: the warped sum of two fields of tangent
  bilinear forms.
* `TauCeti.Manifold.contMDiff_warpedProdTangentSpaceBilinear`: the warped sum of `C^n` fields with
  a `C^n` warping function is a `C^n` section.
* `TauCeti.Manifold.contMDiff_warpedProdTangentSpaceBilinear_of_family`: the same regularity holds
  for a jointly `C^n` second field that also depends on the first base point.
* `TauCeti.Manifold.toBilinForm_warpedProdTangentSpaceBilinear`: at a point, the warped sum is the
  product form `LinearMap.BilinForm.prod` of the first factor and the rescaled second factor.
* `TauCeti.Manifold.nondegenerate_warpedProdTangentSpaceBilinear`,
  `TauCeti.Manifold.isInvertible_warpedProdTangentSpaceBilinear`: nondegeneracy and invertibility
  are inherited from the factors where `f` does not vanish.
* `TauCeti.Manifold.sigPos_warpedProdTangentSpaceBilinear`,
  `TauCeti.Manifold.sigNeg_warpedProdTangentSpaceBilinear`: where `f` does not vanish, the inertia
  indices of the warped sum are the sums of those of the factors.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Definition 33.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The warped sum of a field `b₁` of continuous bilinear forms on the tangent spaces of `M` and a
field `b₂` on those of `N`, with warping function `f : M → ℝ`: the field of continuous bilinear
forms on the tangent spaces of `M × N` pairing `(v₁, v₂)` and `(w₁, w₂)` at `(x, y)` as
`b₁ x v₁ w₁ + f(x)² b₂ y v₂ w₂`. -/
def warpedProdTangentSpaceBilinear (b₁ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (f : M → ℝ) (b₂ : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (p : M × N) :
    TangentSpace (I.prod J) p →L[ℝ] TangentSpace (I.prod J) p →L[ℝ] ℝ :=
  let e := tangentSpaceProdEquiv (I := I) (J := J) p
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
      ((b₁ p.1).prodMap (f p.1 ^ 2 • b₂ p.2)))

variable {b₁ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {f : M → ℝ}
  {b₂ : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}

/-- The warped sum pairs tangent vectors factor by factor, with the second factor rescaled by the
square of the warping function. -/
@[simp]
theorem warpedProdTangentSpaceBilinear_apply (p : M × N) (v w : TangentSpace (I.prod J) p) :
    warpedProdTangentSpaceBilinear b₁ f b₂ p v w =
      b₁ p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        f p.1 ^ 2 * b₂ p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 :=
  (rfl)

/-- The warped sum is jointly `C^n` when the second field of bilinear forms depends smoothly
on the first factor as a parameter. -/
theorem contMDiff_warpedProdTangentSpaceBilinear_of_family
    [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞ω}
    {b : M → (y : N) → TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
    (hb₁ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (b₁ x))
    (hf : ContMDiff I 𝓘(ℝ) n f)
    (hb₂ : ContMDiff (I.prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      fun p : M × N ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) p.2 (b p.1 p.2)) :
    ContMDiff (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F →L[ℝ] E × F →L[ℝ] ℝ)) n
      fun p ↦
        TotalSpace.mk' (E × F →L[ℝ] E × F →L[ℝ] ℝ) p
          (warpedProdTangentSpaceBilinear b₁ f (b p.1) p) :=
  fun p₀ ↦ by
    rw [contMDiffAt_section_iff]
    have h₁ := hb₁ p₀.1
    have h₂ := (contMDiffAt_totalSpace_iff.mp (hb₂ p₀)).2
    rw [contMDiffAt_section_iff] at h₁
    have hf₂ : ContMDiffAt (I.prod J) 𝓘(ℝ) n (fun q : M × N ↦ f q.1 ^ 2) p₀ :=
      ((hf p₀.1).comp p₀ contMDiffAt_fst).pow 2
    have h := contMDiffAt_const (c := (ContinuousLinearMap.coprodEquivL ℝ :
        ((E →L[ℝ] ℝ) × (F →L[ℝ] ℝ)) ≃L[ℝ] (E × F →L[ℝ] ℝ)).toContinuousLinearMap)
      |>.clm_comp ((h₁.comp p₀ contMDiffAt_fst).clm_prodMap
        (hf₂.smul h₂))
    apply h.congr_of_eventuallyEq
    filter_upwards [(trivializationAt (E × F) (TangentSpace (I.prod J) : M × N → Type _)
      p₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (E × F)
        (TangentSpace (I.prod J) : M × N → Type _) p₀)] with q hq
    have hq₁ : q.1 ∈ (trivializationAt E (TangentSpace I : M → Type _) p₀.1).baseSet := by
      simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢
      exact hq.1
    have hq₂ : q.2 ∈ (trivializationAt F (TangentSpace J : N → Type _) p₀.2).baseSet := by
      simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢
      exact hq.2
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hq hq (by simp)]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe, Prod.map_fst, Prod.map_snd,
      ContinuousLinearMap.coprodEquivL_apply_apply, Pi.smul_apply', smul_apply, smul_eq_mul]
    rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp), inCoordinates_apply_eq₂ hq₂ hq₂ (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply, warpedProdTangentSpaceBilinear_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
      ← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁,
      ← Trivialization.symmL_apply (R := ℝ) _ hq₂, ← Trivialization.symmL_apply (R := ℝ) _ hq₂]
    have hq' : q ∈ (chartAt (ModelProd H G) p₀).source := by simpa using hq
    rw [tangentSpaceProdEquiv_symmL_trivializationAt hq',
      tangentSpaceProdEquiv_symmL_trivializationAt hq']

/-- The warped sum of `C^n` fields of tangent bilinear forms with a `C^n` warping function is a
`C^n` section of the bundle of tangent bilinear forms of `M × N`. No nonvanishing hypothesis on
the warping function is needed. -/
theorem contMDiff_warpedProdTangentSpaceBilinear [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞ω}
    (hb₁ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (b₁ x))
    (hf : ContMDiff I 𝓘(ℝ) n f)
    (hb₂ : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (b₂ y)) :
    ContMDiff (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F →L[ℝ] E × F →L[ℝ] ℝ)) n
      fun p ↦
        TotalSpace.mk' (E × F →L[ℝ] E × F →L[ℝ] ℝ) p
          (warpedProdTangentSpaceBilinear b₁ f b₂ p) := by
  have h : ContMDiff (I.prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p : M × N ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) p.2 (b₂ p.2)) :=
    hb₂.comp contMDiff_snd
  exact contMDiff_warpedProdTangentSpaceBilinear_of_family
    (b₁ := b₁) (f := f) (b := fun _ ↦ b₂) hb₁ hf h

/-! ### Pointwise algebra -/

/-- At a point, the warped sum is the product of the first form and the second form rescaled by
the square of the warping function, read through the identification of the tangent space of
`M × N` with the product of the tangent spaces. -/
theorem toBilinForm_warpedProdTangentSpaceBilinear (p : M × N) :
    (warpedProdTangentSpaceBilinear b₁ f b₂ p).toBilinForm =
      LinearMap.BilinForm.congr (tangentSpaceProdEquiv (I := I) (J := J) p).symm.toLinearEquiv
        ((b₁ p.1).toBilinForm.prod (f p.1 ^ 2 • (b₂ p.2).toBilinForm)) := by
  ext v w
  rw [LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.prod_apply]
  simp

/-- The warped sum of symmetric forms is symmetric. -/
theorem isSymm_warpedProdTangentSpaceBilinear {p : M × N} (h₁ : (b₁ p.1).toBilinForm.IsSymm)
    (h₂ : (b₂ p.2).toBilinForm.IsSymm) :
    (warpedProdTangentSpaceBilinear b₁ f b₂ p).toBilinForm.IsSymm :=
  ⟨fun v w ↦ by simpa using congrArg₂ (· + f p.1 ^ 2 * ·) (h₁.eq _ _) (h₂.eq _ _)⟩

/-- The warped sum of nondegenerate forms is nondegenerate where the warping function does not
vanish. -/
theorem nondegenerate_warpedProdTangentSpaceBilinear {p : M × N} (hf : f p.1 ≠ 0)
    (h₁ : (b₁ p.1).toBilinForm.Nondegenerate) (h₂ : (b₂ p.2).toBilinForm.Nondegenerate) :
    (warpedProdTangentSpaceBilinear b₁ f b₂ p).toBilinForm.Nondegenerate := by
  rw [toBilinForm_warpedProdTangentSpaceBilinear, LinearMap.BilinForm.nondegenerate_congr_iff,
    LinearMap.BilinForm.nondegenerate_prod_iff,
    TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero (pow_ne_zero 2 hf))]
  exact ⟨h₁, h₂⟩

/-- The warped sum of forms which are invertible as maps into the continuous dual is invertible
where the warping function does not vanish. -/
theorem isInvertible_warpedProdTangentSpaceBilinear {p : M × N} (hf : f p.1 ≠ 0)
    (h₁ : (b₁ p.1).IsInvertible) (h₂ : (b₂ p.2).IsInvertible) :
    (warpedProdTangentSpaceBilinear b₁ f b₂ p).IsInvertible := by
  let e := tangentSpaceProdEquiv (I := I) (J := J) p
  -- Unfolded, the warped sum is the product map of the two factors between equivalences.
  let c : ((TangentSpace I p.1 →L[ℝ] ℝ) × (TangentSpace J p.2 →L[ℝ] ℝ)) ≃L[ℝ]
      (TangentSpace I p.1 × TangentSpace J p.2 →L[ℝ] ℝ) := ContinuousLinearMap.coprodEquivL ℝ
  let a : (TangentSpace I p.1 × TangentSpace J p.2 →L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace (I.prod J) p →L[ℝ] ℝ) := e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have h : warpedProdTangentSpaceBilinear b₁ f b₂ p =
      a.toContinuousLinearMap ∘L c.toContinuousLinearMap ∘L
        (b₁ p.1).prodMap (f p.1 ^ 2 • b₂ p.2) ∘L e.toContinuousLinearMap := by
    ext v w
    simp [a, c, e, -tangentSpaceProdEquiv_apply]
  rw [h, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv, ContinuousLinearMap.isInvertible_prodMap_iff,
    ContinuousLinearMap.isInvertible_smul_iff (pow_ne_zero 2 hf)]
  exact ⟨h₁, h₂⟩

/-- At a point, the quadratic form of the warped sum is equivalent to the product of the
quadratic forms of the first form and of the rescaled second form. -/
private theorem equivalent_toQuadraticMap_warpedProdTangentSpaceBilinear (p : M × N) :
    QuadraticMap.Equivalent (warpedProdTangentSpaceBilinear b₁ f b₂ p).toBilinForm.toQuadraticMap
      ((b₁ p.1).toBilinForm.toQuadraticMap.prod
        (f p.1 ^ 2 • (b₂ p.2).toBilinForm.toQuadraticMap)) :=
  ⟨{ toLinearEquiv := (tangentSpaceProdEquiv (I := I) (J := J) p).toLinearEquiv
     map_app' := fun v ↦ by
       rw [QuadraticMap.prod_apply]
       simp }⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Where the warping function does not vanish, the positive inertia index of the warped sum is the
sum of those of the factors. -/
theorem sigPos_warpedProdTangentSpaceBilinear {p : M × N} (hf : f p.1 ≠ 0) :
    sigPos (warpedProdTangentSpaceBilinear b₁ f b₂ p).toBilinForm.toQuadraticMap =
      sigPos (b₁ p.1).toBilinForm.toQuadraticMap + sigPos (b₂ p.2).toBilinForm.toQuadraticMap := by
  rw [(equivalent_toQuadraticMap_warpedProdTangentSpaceBilinear p).sigPos_eq,
    QuadraticForm.sigPos_prod, QuadraticForm.sigPos_smul_of_pos _ (even_two.pow_pos hf)]

/-- Where the warping function does not vanish, the negative inertia index of the warped sum is the
sum of those of the factors. -/
theorem sigNeg_warpedProdTangentSpaceBilinear {p : M × N} (hf : f p.1 ≠ 0) :
    sigNeg (warpedProdTangentSpaceBilinear b₁ f b₂ p).toBilinForm.toQuadraticMap =
      sigNeg (b₁ p.1).toBilinForm.toQuadraticMap + sigNeg (b₂ p.2).toBilinForm.toQuadraticMap := by
  rw [(equivalent_toQuadraticMap_warpedProdTangentSpaceBilinear p).sigNeg_eq,
    QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_smul_of_pos _ (even_two.pow_pos hf)]

end TauCeti.Manifold
