/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Lie.RightInvariantVectorField
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Lie.Tangent.Hom
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Frame.Complete
import TauCeti.Geometry.Manifold.VectorField.Frame.Operations

/-!
# Invariant vector fields form a global frame

Left translation identifies the Lie algebra of a Lie group `G` with every tangent space
(`TauCeti.mulInvariantVectorFieldEquiv`). Hence the left-invariant vector fields of a basis of the
Lie algebra form a basis of the tangent space at every point, and they are smooth
(`contMDiff_mulInvariantVectorField_infty`): they are a smooth global frame of `G`. The same holds
for the right-invariant vector fields, with right translation
(`mulRightInvariantVectorFieldEquiv`) in place of left translation.

## Main results

* `TauCeti.isLocalFrameOn_mulInvariantVectorField`: the invariant vector fields of a basis of the
  Lie algebra are a smooth frame of the tangent bundle on all of `G`.
* `TauCeti.isLocalFrameOn_mulRightInvariantVectorField`: the same for the right-invariant vector
  fields.
* `TauCeti.exists_contMDiff_tendstoUniformlyOn_frameDerivWord_mulInvariantVectorField`: a net of
  smooth functions on a real Lie group whose iterated derivatives along the invariant vector fields
  of a basis are uniformly Cauchy on compact sets converges to a smooth function, together with
  these derivatives.
-/

public section

open Filter
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {ι : Type*}

variable [ContMDiffMul I ∞ G]

/-- **Invariant vector fields form a global frame.** The invariant vector fields of a basis of
the Lie algebra are a smooth frame of the tangent bundle on all of `G`. -/
theorem isLocalFrameOn_mulInvariantVectorField (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G)) :
    IsLocalFrameOn I E ∞ (fun j ↦ mulInvariantVectorField (b j)) Set.univ := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  exact .of_linearEquiv b (fun g ↦ (mulInvariantVectorFieldEquiv I g).toLinearEquiv)
    (fun g _ v ↦ mulInvariantVectorFieldEquiv_apply g (b v))
    fun j ↦ (contMDiff_mulInvariantVectorField_infty (b j)).contMDiffOn

/-- **Right-invariant vector fields form a global frame.** The right-invariant vector fields of a
basis of the Lie algebra are a smooth frame of the tangent bundle on all of `G`. -/
theorem isLocalFrameOn_mulRightInvariantVectorField (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G)) :
    IsLocalFrameOn I E ∞ (fun j ↦ mulRightInvariantVectorField (b j)) Set.univ := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  exact .of_linearEquiv b (fun g ↦ (mulRightInvariantVectorFieldEquiv I g).toLinearEquiv)
    (fun g _ v ↦ mulRightInvariantVectorFieldEquiv_apply g (b v))
    fun j ↦ (contMDiff_mulRightInvariantVectorField_infty (b j)).contMDiffOn

/-- **Smooth limits along the invariant vector fields.** Let `f a` be a net of smooth functions on a
finite-dimensional real Lie group with values in a Banach space, whose iterated derivatives
`L_w (f a)` along the invariant vector fields of a basis of the Lie algebra are uniformly Cauchy on
compact sets, for every word `w`. Then there is a smooth function `h` such that `L_w (f a)`
converges to `L_w h` uniformly on compact sets, for every `w`. The model with corners need not be
boundaryless. -/
theorem exists_contMDiff_tendstoUniformlyOn_frameDerivWord_mulInvariantVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Type*} {l : Filter A} (b : Module.Basis ι ℝ (GroupLieAlgebra I G))
    {f : A → G → F}
    (hf : ∀ a, ContMDiff I 𝓘(ℝ, F) ∞ (f a))
    (hc : ∀ (w : List ι) (K : Set G), IsCompact K → UniformCauchySeqOn
      (fun a ↦ frameDerivWord I (fun j ↦ mulInvariantVectorField (b j)) w (f a)) l K) :
    ∃ h : G → F, ContMDiff I 𝓘(ℝ, F) ∞ h ∧ ∀ (w : List ι) (K : Set G), IsCompact K →
      TendstoUniformlyOn (fun a ↦ frameDerivWord I (fun j ↦ mulInvariantVectorField (b j)) w (f a))
        (frameDerivWord I (fun j ↦ mulInvariantVectorField (b j)) w h) l K := by
  obtain rfl | _ := l.eq_or_neBot
  · exact ⟨0, contMDiff_const, fun w K _ u _ ↦ Filter.eventually_bot⟩
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := instFiniteDimensionalTangentSpace
  have : Finite ι := Module.Finite.finite_basis b
  have : IsManifold I 1 G := .of_le (n := ∞) (by simp)
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : ChartedSpace E (BoundarylessModel I G) := BoundarylessModel.interiorChartedSpace I
  have : LieGroup 𝓘(ℝ, E) 1 (BoundarylessModel I G) := .of_le (n := ∞) (by simp)
  -- Let `φ` be the identity from the copy of `G` with charts in `E`. Pull the functions back.
  let φ : BoundarylessModel I G →* G :=
    (BoundarylessModel.fromInteriorModelHom I (n := ∞)).toMonoidHom
  let ψ : G ≃ₜ BoundarylessModel I G := BoundarylessModel.homeomorph I G
  have hφψ : ⇑φ = ψ.symm := BoundarylessModel.coe_fromInteriorModelHom I
  have hφ : ContMDiff 𝓘(ℝ, E) I ∞ φ :=
    (BoundarylessModel.fromInteriorModelHom I (n := ∞)).contMDiff_toFun
  have hψ : ContMDiff I 𝓘(ℝ, E) ∞ ψ := by
    simpa only [BoundarylessModel.coe_interiorDiffeomorph] using
      (BoundarylessModel.interiorDiffeomorph I (M := G) ∞).contMDiff
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I 1 φ 1 := by
    have h := (BoundarylessModel.interiorDiffeomorph I (M := G) 1).symm.isLocalDiffeomorph 1
    rwa [BoundarylessModel.coe_interiorDiffeomorph_symm, ← hφψ] at h
  let e := φ.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hloc one_ne_zero
  have he (v : GroupLieAlgebra I G) : φ.groupLieAlgebraMap 𝓘(ℝ, E) I (e.symm v) = v := by
    rw [← φ.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt hloc one_ne_zero]
    exact e.apply_symm_apply v
  let b' := b.map e.symm.toLinearEquiv
  have hV (j : ι) (x : BoundarylessModel I G) :
      mfderiv 𝓘(ℝ, E) I φ x (mulInvariantVectorField (b' j) x) =
        mulInvariantVectorField (b j) (φ x) := by
    rw [φ.mfderiv_mulInvariantVectorField_eq_mulInvariantVectorField]
    simp [b', he]
  have hword (w : List ι) {g : G → F} (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) :
      frameDerivWord 𝓘(ℝ, E) (fun j ↦ mulInvariantVectorField (b' j)) w (g ∘ φ) =
        frameDerivWord I (fun j ↦ mulInvariantVectorField (b j)) w g ∘ φ := by
    simpa using frameDerivWord_comp (fun j ↦ contMDiff_mulInvariantVectorField_infty (b j)) id hg
      (hφ.mdifferentiable (by simp)) hV w
  obtain ⟨h, hh, hlim⟩ := (isLocalFrameOn_mulInvariantVectorField b')
    |>.exists_contMDiff_tendstoUniformlyOn_frameDerivWord (l := l) (f := fun a ↦ f a ∘ φ)
      (fun a ↦ (hf a).comp hφ) fun w K hK ↦ by
        simp only [hword w (hf _)]
        exact ((hc w _ (hK.image hφ.continuous)).comp φ).mono (Set.subset_preimage_image φ K)
  have hhψ : (h ∘ ψ) ∘ φ = h := by rw [Function.comp_assoc, hφψ, ψ.self_comp_symm, Function.comp_id]
  refine ⟨h ∘ ψ, hh.comp hψ, fun w K hK ↦ ?_⟩
  have := (hlim w _ (hK.image hψ.continuous)).comp ψ
  rw [← hhψ, hword w (hh.comp hψ)] at this
  simp only [hword w (hf _)] at this
  simpa [Function.comp_def, hφψ] using this.mono (Set.subset_preimage_image ψ K)

end TauCeti
