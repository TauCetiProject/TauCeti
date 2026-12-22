/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Splitting

/-!
# Restricting a real Cauchy–Riemann operator to a complex subbundle

Let `D` be an operator on the sections of a complex vector bundle `W`, let `i : V → W` be a
fibrewise complex linear map of bundles, and let `r x : W x → V x` be complex linear maps. The
*compression* of `D` to `V` is the operator `σ ↦ r ∘ D (i σ)` on the sections of `V`
(`TauCeti.operatorCompression`). If `r i = 1` and `D` is a real Cauchy–Riemann operator, then so is
its compression (`TauCeti.IsRealCauchyRiemannOperator.compression`); no regularity of `r` in `x` is
needed, because `r x` is applied after differentiating.

When `D` maps a section `i σ` to a one-form with values in the image of `i`, the compression does
not depend on `r`, and `i ∘ (r ∘ D (i σ)) = D (i σ)`
(`TauCeti.comp_operatorCompression`): the compression is the restriction of `D` to the subbundle
`V`. If this holds for all smooth `σ`, and `D` and `i` are smooth, then the restriction is a smooth
operator (`TauCeti.contMDiffCovariantDerivativeOn_operatorCompression`).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section Pointwise

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  (i : Π x : M, V x →L[ℂ] W x) (r : Π x : M, W x →L[ℂ] V x)
  (D : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x)

/-- The **compression** `σ ↦ r ∘ D (i σ)` of an operator `D` on the sections of `W` to the sections
of `V`, for fibrewise complex linear maps `i : V → W` and `r : W → V`. -/
def operatorCompression (σ : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  ((r x).restrictScalars ℝ).comp (D (fun y ↦ i y (σ y)) x)

@[simp]
theorem operatorCompression_apply (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    operatorCompression i r D σ x v = r x (D (fun y ↦ i y (σ y)) x v) :=
  (rfl)

variable {i r D}

/-- Where `D (i σ)` takes values in the image of `i`, the compression of `D` along a left inverse
`r` of `i` is the restriction of `D`: it is the one-form whose image under `i` is `D (i σ)`. -/
theorem comp_operatorCompression (hr : ∀ x v, r x (i x v) = v) {σ : Π x : M, V x} {x : M}
    (h : ∀ v, D (fun y ↦ i y (σ y)) x v ∈ range (i x)) :
    ((i x).restrictScalars ℝ).comp (operatorCompression i r D σ x) =
      D (fun y ↦ i y (σ y)) x := by
  ext v
  obtain ⟨w, hw⟩ := h v
  simp [← hw, hr]

end Pointwise

section Bundle

variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {i : Π x : M, V x →L[ℂ] W x} {r : Π x : M, W x →L[ℂ] V x}
  {D : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}

/-- **Compressions of real Cauchy–Riemann operators.** Let `D` be a real Cauchy–Riemann operator on
`W`, let `i : V → W` be fibrewise complex linear and preserve differentiability of sections at
points, and let `r x` be a complex linear left inverse of `i x` at every `x`. Then `σ ↦ r ∘ D (i σ)`
is a real Cauchy–Riemann operator on `V`. -/
theorem IsRealCauchyRiemannOperator.compression (hD : IsRealCauchyRiemannOperator G j D)
    (hi : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → MDiffAt (T% fun y ↦ i y (σ y)) x)
    (hr : ∀ x v, r x (i x v) = v) :
    IsRealCauchyRiemannOperator F j (operatorCompression i r D) where
  isZeroOneForm σ x := (hD.isZeroOneForm _ x).restrictScalars_comp (r x)
  add {σ σ' x} hσ hσ' := by
    have h := hD.add (hi hσ) (hi hσ')
    ext v
    have hsum : (fun y ↦ i y ((σ + σ') y)) = (fun y ↦ i y (σ y)) + fun y ↦ i y (σ' y) :=
      funext fun y ↦ map_add _ _ _
    rw [operatorCompression_apply, hsum, h]
    simp
  leibniz {σ g x} hσ hg := by
    have h := hD.leibniz (hi hσ) hg
    have hsmul : (fun y ↦ i y ((g • σ) y)) = g • fun y ↦ i y (σ y) :=
      funext fun y ↦ (i y).map_smul_of_tower (g y) (σ y)
    have hL := restrictScalars_comp_dbarSMulRight (j := j) r g (fun y ↦ i y (σ y)) x
    simp only [hr] at hL
    rw [← hL]
    ext v
    rw [operatorCompression_apply, hsmul, h]
    simp

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W I]

/-- **The restriction of a smooth operator to an invariant subbundle is smooth.** Let `D` be a
smooth operator on `W` and let `i : V → W` be a smooth bundle map, complex linear with left inverse
`r x` in every fibre, such that `D (i σ)` takes values in the image of `i` for every smooth
section `σ` of `V`. Then `σ ↦ r ∘ D (i σ)` is a smooth operator on `V`, although `r` need not be
smooth. -/
theorem contMDiffCovariantDerivativeOn_operatorCompression
    (hDs : ContMDiffCovariantDerivativeOn G ∞ D univ)
    (hi : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x ((i x).restrictScalars ℝ))
    (hr : ∀ x v, r x (i x v) = v)
    (hinv : ∀ ⦃σ : Π x : M, V x⦄, CMDiff ∞ (T% σ) →
      ∀ x v, D (fun y ↦ i y (σ y)) x v ∈ range (i x)) :
    ContMDiffCovariantDerivativeOn F ∞ (operatorCompression i r D) univ where
  contMDiff {σ} hσ := by
    have hσ' : CMDiff ∞ (T% σ) := (contMDiffOn_univ.1 hσ).of_le le_self_add
    obtain ⟨r', hr', hri⟩ := hi.exists_contMDiff_clm_bundle_complexLeftInverse (n := ⊤)
      fun x ↦ Function.LeftInverse.injective (g := r x) (hr x)
    have hiσ : CMDiff ∞ (T% fun y ↦ i y (σ y)) := ContMDiff.clm_bundle_apply hi hσ'
    -- On the image of `i` the left inverses `r` and `r'` agree.
    refine ContMDiffOn.congr (fun x _ ↦ (hr' x).contMDiffWithinAt.clm_bundle_comp
      (V₁ := TangentSpace I) (hDs.contMDiff (hiσ.of_le (by simp)).contMDiffOn x (mem_univ x)))
      fun x _ ↦ ?_
    refine congrArg (TotalSpace.mk x) (ContinuousLinearMap.ext fun v ↦ ?_)
    obtain ⟨w, hw⟩ := hinv hσ' x v
    simp [← hw, hr, hri]

end Bundle

end TauCeti
