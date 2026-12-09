/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.Positive.Similarity
import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Gram operators of local frames of Hermitian bundles

Let `E` be a `C^n` complex vector bundle whose fibres carry Hermitian inner products depending
`C^n` on the base point, that is, whose underlying real inner products `Re ⟪·, ·⟫_ℂ` make `E` a
`C^n` Riemannian bundle. A trivialization `t` of `E` and an identification `L` of the model fibre
with `ℂʳ` give a frame `a ↦ tₓ⁻¹ (L⁻¹ a)` of the fibres over the base set of `t`. Its Gram operator
`K(x)` on `ℂʳ` (`TauCeti.gramOperator`), with `⟪a, K(x) b⟫ = ⟪tₓ⁻¹ (L⁻¹ a), tₓ⁻¹ (L⁻¹ b)⟫`,
depends `C^n` on `x` (`Bundle.Trivialization.exists_contMDiffOn_gram`): its matrix entries are the
Hermitian inner products of the frame sections, which are `C^n` since the metric is
(`ContMDiffOn.extendRCLike_innerₗ_bundle`). At a point `x` of the base set, `K(x)` is the Gram
operator `(T⁻¹)† T⁻¹` of the inverse of the frame `T = L ∘ tₓ : E_x ≃ ℂʳ`
(`Bundle.Trivialization.gram_symm_continuousLinearEquivAt_trans`), so it reads the Hermitian
structure of the fibre in the frame. Likewise the matrix of a fibre map `a : E_x → E'_x` in `t`
and a trivialization `t'` of another bundle is `a` conjugated by the frames
(`Bundle.Trivialization.arrowCongr_eq_comp_continuousLinearEquivAt_trans`). For the real metric
of a tangent bundle, the Gram matrix in the frame of a chart is
`Riemannian.Tensor.chartGramMatrix`.
-/

public section

open Bundle ContinuousLinearMap
open scoped InnerProductSpace Manifold

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F E I]

/-- **The Gram operator of a local frame of a Hermitian bundle is `C^n`.** For a trivialization
`t` of `E` in its atlas and an identification `L` of the model fibre with `ℂʳ`, there is a family
`K(x)` of operators on `ℂʳ`, `C^n` on the base set of `t`, which is the Gram operator of the frame
`a ↦ tₓ⁻¹ (L⁻¹ a)` there: `⟪a, K(x) b⟫ = ⟪tₓ⁻¹ (L⁻¹ a), tₓ⁻¹ (L⁻¹ b)⟫`. The Hermitian metric of `E`
is assumed `C^n` in the sense that its real part makes `E` a `C^n` Riemannian bundle. -/
theorem exists_contMDiffOn_gram
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle I n F E)
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t] {r : ℕ}
    (L : F ≃L[ℂ] EuclideanSpace ℂ (Fin r)) :
    ∃ K : B → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r),
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) n K
        t.baseSet ∧ ∀ x ∈ t.baseSet, ∀ a b,
          ⟪a, K x b⟫_ℂ = ⟪t.symm x (L.symm a), t.symm x (L.symm b)⟫_ℂ := by
  set Bs := EuclideanSpace.basisFun (Fin r) ℂ
  set v := fun (x : B) (j : Fin r) ↦ t.symm x (L.symm (Bs j))
  have hG : ∀ j k, ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ ⟪v x j, v x k⟫_ℂ) t.baseSet := fun j k ↦ by
    -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
    let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    have : IsContMDiffRiemannianBundle I n F E := hE
    exact ((t.contMDiffOn_section_symm subset_rfl contMDiffOn_const).extendRCLike_innerₗ_bundle
      (t.contMDiffOn_section_symm subset_rfl contMDiffOn_const)).congr fun x _ ↦
        (TauCeti.extendRCLike_innerₗ_eq_inner _ _).symm
  -- The Gram operator of the frame `v x` is the sum of its matrix entries times matrix units.
  have hK (x : B) : (TauCeti.gramOperator ℂ (v x)).toContinuousLinearMap =
      ∑ j, ∑ k, ⟪v x j, v x k⟫_ℂ • (innerSL ℂ (Bs k)).smulRight (Bs j) := by
    ext a i
    simp [Bs, EuclideanSpace.inner_single_left, Pi.single_apply]
  refine ⟨fun x ↦ (TauCeti.gramOperator ℂ (v x)).toContinuousLinearMap,
    (contMDiffOn_finsetSum fun j _ ↦ contMDiffOn_finsetSum fun k _ ↦
      ((ContinuousLinearMap.lsmul ℝ ℂ).flip ((innerSL ℂ (Bs k)).smulRight (Bs j))).contMDiff
        |>.comp_contMDiffOn (hG j k)).congr fun x _ ↦ hK x,
    fun x hx a b ↦ ?_⟩
  -- Synthesis in the frame `v x` is `tₓ⁻¹ ∘ L⁻¹`.
  have hv (c : EuclideanSpace ℂ (Fin r)) :
      TauCeti.synthesisMap ℂ (v x) c = t.symm x (L.symm c) := by
    conv_rhs => rw [← Bs.sum_repr' c]
    simp [v, Bs, EuclideanSpace.inner_single_left, ← t.symmL_apply (R := ℂ) hx]
  rw [LinearMap.coe_toContinuousLinearMap', TauCeti.inner_gramOperator_right, hv, hv]

omit [VectorBundle ℝ F E] in
/-- **The Gram operator of a frame at a point.** At a point `x` of the base set of a trivialization
`t`, an operator `K` on `ℂʳ` whose matrix entries are the inner products of the frame vectors
`tₓ⁻¹ (L⁻¹ a)`, as provided by `Bundle.Trivialization.exists_contMDiffOn_gram`, is the Gram
operator `(T⁻¹)† T⁻¹` of the inverse of the frame `T = L ∘ tₓ : E_x ≃ ℂʳ`. -/
theorem gram_symm_continuousLinearEquivAt_trans (t : Trivialization F (π F E))
    [MemTrivializationAtlas t] {x : B} (hx : x ∈ t.baseSet) {r : ℕ}
    (L : F ≃L[ℂ] EuclideanSpace ℂ (Fin r)) [CompleteSpace (E x)]
    {K : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)}
    (hK : ∀ a b, ⟪a, K b⟫_ℂ = ⟪t.symm x (L.symm a), t.symm x (L.symm b)⟫_ℂ) :
    ((t.continuousLinearEquivAt ℂ x hx).trans L).symm.gram = K := by
  ext1 b
  refine ext_inner_left ℂ fun c ↦ ?_
  rw [hK, ContinuousLinearEquiv.inner_gram_apply]
  simp

omit [VectorBundle ℝ F E] in
/-- **A fibre map read in two frames.** At a point `x` of the base sets of trivializations `t` of
`E` and `t'` of `E'`, let `A v = t'ₓ (a (tₓ⁻¹ v))` be the matrix of a map `a : E_x → E'_x`. Read
through identifications `L`, `L'` of the model fibres, it is `a` conjugated by the frames
`T = L ∘ tₓ` and `T' = L' ∘ t'ₓ`: `L' A L⁻¹ = T' a T⁻¹`. -/
theorem arrowCongr_eq_comp_continuousLinearEquivAt_trans (t : Trivialization F (π F E))
    [MemTrivializationAtlas t] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
    [∀ x, NormedSpace ℂ (E' x)] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    (t' : Trivialization F' (π F' E')) [MemTrivializationAtlas t'] {x : B} (hx : x ∈ t.baseSet)
    (hx' : x ∈ t'.baseSet) {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup G'] [NormedSpace ℂ G'] (L : F ≃L[ℂ] G) (L' : F' ≃L[ℂ] G')
    {A : F →L[ℂ] F'} {a : E x →L[ℂ] E' x}
    (hA : ∀ v, A v = t'.continuousLinearMapAt ℂ x (a (t.symm x v))) :
    L.arrowCongr L' A = ((t'.continuousLinearEquivAt ℂ x hx').trans L' : E' x →L[ℂ] G') ∘L a ∘L
      (((t.continuousLinearEquivAt ℂ x hx).trans L).symm : G →L[ℂ] E x) := by
  ext1 w
  simp [ContinuousLinearEquiv.arrowCongr_apply, hA, Trivialization.coe_linearMapAt_of_mem t' hx']

end Bundle.Trivialization
