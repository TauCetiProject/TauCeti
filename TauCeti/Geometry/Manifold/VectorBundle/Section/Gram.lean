/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.Positive.Similarity
import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Gram

/-!
# Gram operators of local frames of Hermitian bundles

Let `E` be a `C^n` complex vector bundle whose fibres carry Hermitian inner products depending
`C^n` on the base point, that is, whose underlying real inner products `Re ⟪·, ·⟫_ℂ` make `E` a
`C^n` Riemannian bundle. A trivialization `t` of `E` and an identification `L` of the model fibre
with `ℂʳ` give a frame `a ↦ tₓ⁻¹ (L⁻¹ a)` of the fibres over the base set of `t`. Its Gram operator
`K(x)` on `ℂʳ` (`TauCeti.gramOperator`), with `⟪a, K(x) b⟫ = ⟪tₓ⁻¹ (L⁻¹ a), tₓ⁻¹ (L⁻¹ b)⟫`,
depends `C^n` on `x` (`Bundle.Trivialization.exists_contMDiffOn_gram`): its matrix entries are the
Hermitian inner products of the frame sections, which are `C^n` since the metric is
(`ContMDiffOn.extendRCLike_innerₗ_bundle`): the Hermitian pairing `x ↦ ⟪tₓ⁻¹ v, tₓ⁻¹ v'⟫` of two
frame vectors is `C^n` on the base set of `t` (`Bundle.Trivialization.contMDiffOn_inner_symm_symm`).
At a point `x` of the base set, `K(x)` is the Gram operator `(T⁻¹)† T⁻¹` of the inverse of the
frame `T = L ∘ tₓ : E_x ≃ ℂʳ` (`Bundle.Trivialization.gram_symm_continuousLinearEquivAt_trans`), so
it reads the Hermitian structure of the fibre in the frame. For the real metric
of a tangent bundle, the Gram matrix in the frame of a chart is
`Riemannian.Tensor.chartGramMatrix`.

The same holds when the fibres carry `C^n` real inner products invariant under multiplication by
`i`, the real parts of Hermitian metrics, and the frame is read in a model fibre `V` that is itself
a complex inner product space: the operators `G x` on `V` with
`⟪v, G x w⟫_ℂ = ⟪tₓ⁻¹ v, tₓ⁻¹ w⟫_ℂ`, whose continuous existence is
`Bundle.Trivialization.exists_continuousOn_inner_apply_eq`, can be chosen `C^n` on the base set
(`Bundle.Trivialization.exists_contMDiffOn_inner_apply_eq`).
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

/-- **Hermitian pairings of frame vectors are `C^n`.** For a complex vector bundle `E` whose
Hermitian metric is `C^n`, in the sense that its real part is a `C^n` Riemannian metric, the
Hermitian pairing `x ↦ ⟪tₓ⁻¹ v, tₓ⁻¹ v'⟫` of two frame vectors of an atlas trivialization `t` is
`C^n` on the base set of `t`. -/
theorem contMDiffOn_inner_symm_symm
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle I n F E)
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t] (v v' : F) :
    ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ ⟪t.symm x v, t.symm x v'⟫_ℂ) t.baseSet := by
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle I n F E := hE
  exact ((t.contMDiffOn_section_symm subset_rfl (contMDiffOn_const (c := v))
    ).extendRCLike_innerₗ_bundle (t.contMDiffOn_section_symm subset_rfl
      (contMDiffOn_const (c := v')))).congr fun x _ ↦
        (TauCeti.extendRCLike_innerₗ_eq_inner _ _).symm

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
  have hG : ∀ j k, ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ ⟪v x j, v x k⟫_ℂ) t.baseSet := fun j k ↦
    t.contMDiffOn_inner_symm_symm hE _ _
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

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : B → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n V E I] [IsContMDiffRiemannianBundle I n V E]

open scoped RealInnerProductSpace

/-- **The Gram operator of a `C^n` Hermitian metric in a trivialization is `C^n`.** Let the fibres
of the complex vector bundle `E` carry `C^n` real inner products invariant under multiplication by
`i`, and let `t` be a trivialization in the atlas whose model fibre `V` is a finite-dimensional
complex inner product space. There is a family of operators `G x` on `V`, `C^n` on the base set of
`t`, representing the Hermitian metric `⟪u, w⟫_ℂ = ⟪u, w⟫ - i ⟪u, i w⟫` read through `t`:
`⟪v, G x w⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫_ℂ` for all `x` in the base set and `v`, `w ∈ V`. This is the
`C^n` form of `Bundle.Trivialization.exists_continuousOn_inner_apply_eq`. -/
theorem exists_contMDiffOn_inner_apply_eq (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (hE : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫ = ⟪u, w⟫) :
    ∃ G : B → V →L[ℂ] V, ContMDiffOn I 𝓘(ℝ, V →L[ℂ] V) n G t.baseSet ∧ ∀ x ∈ t.baseSet,
      ∀ v w : V, ⟪v, G x w⟫_ℂ =
        Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) (t.symm x v)) (t.symm x w) := by
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
  obtain ⟨G, -, hG⟩ := t.exists_continuousOn_inner_apply_eq hE
  set b := stdOrthonormalBasis ℂ V
  -- The matrix entries `⟪t⁻¹ₓ bᵢ, t⁻¹ₓ bⱼ⟫_ℂ` of `G x` in the basis `b` are `C^n`.
  set c : B → _ → _ → ℂ := fun x i j ↦
    Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) (t.symm x (b i))) (t.symm x (b j))
  have hc (i j) : ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ c x i j) t.baseSet :=
    (t.contMDiffOn_section_symm subset_rfl contMDiffOn_const).extendRCLike_innerₗ_bundle
      (t.contMDiffOn_section_symm subset_rfl contMDiffOn_const)
  -- On the base set, `G x` is the sum of its matrix entries times matrix units.
  have hGc (x : B) (hx : x ∈ t.baseSet) :
      G x = ∑ i, ∑ j, c x i j • (innerSL ℂ (b j)).smulRight (b i) := by
    ext w
    conv_lhs => rw [← b.sum_repr' (G x w)]
    conv_lhs => enter [2, i]; rw [← b.sum_repr' w]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, hG x hx, c, Finset.sum_smul,
      _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  have hS : ContMDiffOn I 𝓘(ℝ, V →L[ℂ] V) n
      (fun x ↦ ∑ i, ∑ j, c x i j • (innerSL ℂ (b j)).smulRight (b i)) t.baseSet :=
    contMDiffOn_finsetSum fun i _ ↦ contMDiffOn_finsetSum fun j _ ↦
      ((ContinuousLinearMap.lsmul ℝ ℂ).flip ((innerSL ℂ (b j)).smulRight (b i))).contMDiff
        |>.comp_contMDiffOn (hc i j)
  exact ⟨G, hS.congr hGc, hG⟩

end Bundle.Trivialization
