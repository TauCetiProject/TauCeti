/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# Conjugation in cut-off frames of a complexified bundle

Let `V` be a real vector bundle with model fibre `F` and `t` a trivialization of `V` in its atlas.
The complexified frame `t.complexification` of `ℂ ⊗ V` reads fibrewise conjugation as the
conjugation of the model fibre `F_ℂ` (`TauCeti.Complexification.conj`). So conjugation of sections
carries the cut-off frame section `x ↦ ψ(x) t⁻¹ₓ v` to the one of `conj v`
(`Bundle.Trivialization.conjEquiv_cutoffFrameSection_complexification`), and the cut-off frame
coefficient of `conj s` along a functional `ℓ` on `F_ℂ` is the conjugate of the coefficient of `s`
along the conjugate functional `w ↦ conj (ℓ (conj w))`
(`Bundle.Trivialization.cutoffFrameCoeff_complexification_conjEquiv`).

## Main definitions

* `TauCeti.Complexification.conjFunctional`: the conjugate `w ↦ conj (ℓ (conj w))` of a
  complex-linear functional on a complexification.
-/

public noncomputable section

open Bundle ContMDiffSection TauCeti
open scoped ComplexConjugate ContDiff Manifold TensorProduct

namespace TauCeti.Complexification

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **conjugate functional** `w ↦ conj (ℓ (conj w))` of a continuous complex-linear functional
`ℓ` on the complexification of a real normed space, again complex-linear. -/
def conjFunctional (ℓ : Complexification F →L[ℂ] ℂ) : Complexification F →L[ℂ] ℂ :=
  (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp (ℓ.comp (conjCLE F).toContinuousLinearMap)

@[simp]
theorem conjFunctional_apply (ℓ : Complexification F →L[ℂ] ℂ) (w : Complexification F) :
    conjFunctional ℓ w = conj (ℓ (Complexification.conj F w)) := by
  simp [conjFunctional]

@[simp]
theorem conjFunctional_conjFunctional (ℓ : Complexification F →L[ℂ] ℂ) :
    conjFunctional (conjFunctional ℓ) = ℓ :=
  ContinuousLinearMap.ext fun w ↦ by simp

end TauCeti.Complexification

namespace Bundle.Trivialization

/-- Over the base set of `t`, the fibre vector with coordinates `conj v` in the complexified frame
`t.complexification` is the conjugate of the one with coordinates `v`. -/
theorem complexification_symm_conj {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)]
    [∀ x, IsComplexificationTopology (E x)]
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t] {x : B}
    (hx : x ∈ t.baseSet) (v : Complexification F) :
    t.complexification.symm x (Complexification.conj F v) =
      tmulConj (E x) (t.complexification.symm x v) := by
  rw [complexification_symm_apply t hx, complexification_symm_apply t hx]
  simp [← t.symmL_apply (R := ℝ) hx, TensorProduct.tmul_neg, TensorProduct.neg_tmul]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle n F V I]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]

/-- **Conjugation of cut-off frame sections.** Conjugation carries the cut-off frame section
`x ↦ ψ(x) t⁻¹ₓ v` of a complexified frame to that of the vector `conj v`. -/
theorem conjEquiv_cutoffFrameSection_complexification (ψ : C^n⟮I, M; ℝ⟯)
    (hψ : tsupport ψ ⊆ t.complexification.baseSet) (v : Complexification F) :
    conjEquiv I F n V (t.complexification.cutoffFrameSection ψ hψ v) =
      t.complexification.cutoffFrameSection ψ hψ (Complexification.conj F v) :=
  ContMDiffSection.ext fun x ↦ by
    by_cases hx : x ∈ t.baseSet
    · simp [complexification_symm_conj t hx]
    · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (by simpa using hψ h)
      simp [hψx]

/-- **Cut-off frame coefficients of a conjugate section.** In a complexified frame, the coefficient
of `conj s` along the functional `ℓ` is the conjugate of the coefficient of `s` along the conjugate
functional `w ↦ conj (ℓ (conj w))`. -/
theorem cutoffFrameCoeff_complexification_conjEquiv (χ : C^n⟮I, M; ℝ⟯)
    (hχ : tsupport χ ⊆ t.complexification.baseSet) (ℓ : Complexification F →L[ℂ] ℂ)
    (s : Cₛ^n⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    t.complexification.cutoffFrameCoeff χ hχ ℓ (conjEquiv I F n V s) =
      ContMDiffMap.conj
        (t.complexification.cutoffFrameCoeff χ hχ (Complexification.conjFunctional ℓ) s) :=
  ContMDiffMap.ext fun x ↦ by simp

end Bundle.Trivialization
