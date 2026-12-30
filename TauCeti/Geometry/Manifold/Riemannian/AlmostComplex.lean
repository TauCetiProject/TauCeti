/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.Riemannian.DegreeOne

/-!
# Smooth forms on almost-Hermitian Riemannian manifolds

Let `(M, g)` be a Riemannian manifold equipped with a smooth almost complex structure `J` that is
fibrewise orthogonal (`⟪J_x u, J_x w⟫ = ⟪u, w⟫`). This file bridges the pointwise exterior-power
algebra of `TauCeti.AlmostComplexStructure` (`kahlerForm`, `lieMap`, and Riesz duality) with global
smooth differential forms:

1. Under `Riemannian.Tensor.rieszDual` and `SmoothForm.degreeOneEquiv`, the covector complex
   structure `J.covectorComplexStructure` on smooth one-forms intertwines fibrewise with `J_x`
   (`TauCeti.SmoothAlmostComplexStructure.rieszDual_covectorComplexStructure`).
2. The fibrewise Kähler two-vectors `(J.almostComplexStructureAt x).kahlerForm` assemble into a
   smooth two-form `J.kahlerTwoForm hJ : SmoothForm I M ℝ 2` representing `ω_x(u, w) = ⟪J_x u, w⟫`.
3. Under `(alternatingFormEquiv (TangentSpace I x) 2).symm`, the negative real derivation
   `-J.toEndomorphism.realAlternatingDerivation` on smooth two-forms acts fibrewise as
   `exteriorPower.lieMap 2 (J.almostComplexStructureAt x).toLinearMap`.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm`: the smooth Kähler two-form
  `ω_x(u, w) = ⟪J_x u, w⟫` of an orthogonal smooth almost complex structure `J`.
* `TauCeti.SmoothAlmostComplexStructure.tangentLinearIsometryEquiv`: an orthogonal `J` as
  fibrewise linear isometries, continuous and smooth on the tangent bundle
  (`TauCeti.SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv`,
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_totalSpaceMk_tangentLinearIsometryEquiv`) and
  smooth as a section of its endomorphism bundle
  (`TauCeti.SmoothAlmostComplexStructure.contMDiff_tangentLinearIsometryEquiv`).
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation`: existence at every point of an
  oriented Riemannian four-manifold `(M, g, o)` of a positively oriented unitary orthonormal tangent
  frame `(e₀, e₁, e₂, e₃)` with `J_x e₀ = e₁` and `J_x e₂ = e₃`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.rieszDual_covectorComplexStructure`: Riesz duality
  intertwines `J.covectorComplexStructure` with `J`.
* `TauCeti.SmoothAlmostComplexStructure.isSmoothForm_kahlerForm`: smoothness of the Kähler
  two-form.
* `TauCeti.SmoothAlmostComplexStructure.alternatingFormEquiv_symm_kahlerTwoForm` and
  `SmoothAlmostComplexStructure.alternatingFormEquiv_symm_neg_realAlternatingDerivation_two`:
  fibrewise bivector formulas for `J.kahlerTwoForm` and
  `-J.toEndomorphism.realAlternatingDerivation`.
* `TauCeti.SmoothAlmostComplexStructure.norm_sq_of_inner_eq_kahlerTwoForm` and
  `TauCeti.SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm`: the two-vector
  representing `J.kahlerTwoForm` in an isometric frame has squared norm `dim M / 2`, so norm `√2`
  on a four-manifold.
* `TauCeti.SmoothAlmostComplexStructure.alternatingFormInner_kahlerTwoForm_self` and
  `TauCeti.SmoothAlmostComplexStructure.alternatingFormInner_kahlerTwoForm_self_eq_two`:
  `⟨ω, ω⟩ = dim M / 2` at every point, so `⟨ω, ω⟩ = 2` on a four-manifold.
* `TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm_ne_zero`: the Kähler two-form is nonzero on
  a nonempty manifold modelled on a nonzero space.
* `TauCeti.SmoothAlmostComplexStructure.inner_almostComplexStructureAt_almostComplexStructureAt`:
  fibrewise orthogonality of `J.almostComplexStructureAt x` for an orthogonal `J`.
* `TauCeti.SmoothAlmostComplexStructure.norm_apply`: an orthogonal `J` preserves the norms of
  tangent vectors.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.exists_frame` and
  `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.inner_apply_apply`: fibrewise
  unitary frames and orthogonality for metric- and orientation-compatible smooth almost complex
  structures on four-manifolds.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.hodgeStar_kahlerTwoForm`:
  `⋆ω = ω`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `hodgeStar_eq_self_of_inner_eq_kahlerTwoForm`: the two-vector representing `ω` in an oriented
  isometric frame is self-dual.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 1.2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990.
-/

public section

noncomputable section

open Bundle Module Set exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
/-- A fibrewise orthogonal smooth almost complex structure `J`, restated for the fibrewise
`AlmostComplexStructure` `J.almostComplexStructureAt x`. -/
theorem inner_almostComplexStructureAt_almostComplexStructureAt
    {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M)
    (u w : TangentSpace I x) :
    ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x w⟫ = ⟪u, w⟫ := by
  simpa only [almostComplexStructureAt_apply] using hJ x u w

/-- When `J` is fibrewise orthogonal, `J.covectorComplexStructure` corresponds under the Riesz
isomorphism on `T_x M` to `J_x`. -/
theorem rieszDual_covectorComplexStructure {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (a : SmoothForm I M ℝ 1) (x : M) :
    Riemannian.Tensor.rieszDual (I := I) x
        (SmoothForm.degreeOneEquiv (J.covectorComplexStructure a) x) =
      J x (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv a x)) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hJ' := inner_almostComplexStructureAt_almostComplexStructureAt hJ x
  symm
  rw [Riemannian.Tensor.eq_rieszDual_iff_inner_eq]
  intro w
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, covectorComplexStructure_apply_vec,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, ← Riemannian.Tensor.inner_rieszDual]
  simpa only [almostComplexStructureAt_apply] using
    AlmostComplexStructure.inner_apply_left hJ'
      (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv a x)) w

/-- When `J` is fibrewise orthogonal, `J.covectorComplexStructure` preserves the pointwise inner
product of one-forms: `⟨(J₁ a)_x, (J₁ b)_x⟩ = ⟨a_x, b_x⟩`. -/
theorem alternatingFormInner_covectorComplexStructure {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (a b : SmoothForm I M ℝ 1) (x : M) :
    alternatingFormInner (TangentSpace I x) 1 ((J.covectorComplexStructure a).val x)
        ((J.covectorComplexStructure b).val x) =
      alternatingFormInner (TangentSpace I x) 1 (a.val x) (b.val x) := by
  rw [SmoothForm.alternatingFormInner_eq_inner_rieszDual,
    SmoothForm.alternatingFormInner_eq_inner_rieszDual, rieszDual_covectorComplexStructure hJ,
    rieszDual_covectorComplexStructure hJ, hJ]

/-- When `J` is fibrewise orthogonal, `J.covectorComplexStructure` is skew for the pointwise inner
product of one-forms: `⟨(J₁ a)_x, b_x⟩ = -⟨a_x, (J₁ b)_x⟩`. -/
theorem alternatingFormInner_covectorComplexStructure_left {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (a b : SmoothForm I M ℝ 1) (x : M) :
    alternatingFormInner (TangentSpace I x) 1 ((J.covectorComplexStructure a).val x) (b.val x) =
      -alternatingFormInner (TangentSpace I x) 1 (a.val x)
        ((J.covectorComplexStructure b).val x) := by
  rw [← alternatingFormInner_covectorComplexStructure hJ a (J.covectorComplexStructure b),
    AlmostComplexStructure.apply_apply, Submodule.coe_neg, Pi.neg_apply, LinearMap.map_neg]
  rw [_root_.neg_neg]

/-- Under `(alternatingFormEquiv _ 2).symm`, `-J.toEndomorphism.realAlternatingDerivation` of an
orthogonal `J` acts on smooth two-forms as `exteriorPower.lieMap 2 J_x`. -/
theorem alternatingFormEquiv_symm_neg_realAlternatingDerivation_two
    {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (η : SmoothForm I M ℝ 2) (x : M) :
    (letI : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
     (alternatingFormEquiv (TangentSpace I x) 2).symm
       ((-J.toEndomorphism.realAlternatingDerivation η).val x)) =
      (letI : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
       exteriorPower.lieMap 2 (J.almostComplexStructureAt x).toLinearMap
         ((alternatingFormEquiv (TangentSpace I x) 2).symm (η.val x))) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hJ' := inner_almostComplexStructureAt_almostComplexStructureAt hJ x
  have hskew := AlmostComplexStructure.inner_apply_left hJ'
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  rw [inner_alternatingFormEquiv_symm_ιMulti, inner_lieMap_left hskew,
    lieMap_two_apply_ιMulti, inner_add_right, inner_alternatingFormEquiv_symm_ιMulti,
    inner_alternatingFormEquiv_symm_ιMulti, Submodule.coe_neg, Pi.neg_apply,
    _root_.neg_apply, ContMDiffSection.realAlternatingDerivation_apply,
    Fin.sum_univ_two]
  have hu0 : Function.update ![u, w] 0 (J.toEndomorphism x (![u, w] 0)) = ![J x u, w] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hu1 : Function.update ![u, w] 1 (J.toEndomorphism x (![u, w] 1)) = ![u, J x w] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hJlin (z : TangentSpace I x) :
      (J.almostComplexStructureAt x).toLinearMap z = J x z :=
    almostComplexStructureAt_apply J x z
  rw [hu0, hu1, hJlin u, hJlin w]

section SmoothKahler

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Smoothness of the Kähler two-form** of an orthogonal smooth almost complex structure `J` on a
smooth Riemannian manifold. -/
theorem isSmoothForm_kahlerForm (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) :
    IsSmoothForm I ∞
      (fun x ↦ alternatingFormEquiv (TangentSpace I x) 2
        (J.almostComplexStructureAt x).kahlerForm) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  have hexp (y : M) (w : E) : e.symmL ℝ y w =
      ∑ k, b.repr w k • Riemannian.Tensor.chartLocalFrame (I := I) x k y := by
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Riemannian.Tensor.chartLocalFrame_eq_symmL]
  have hval (y : M) : alternatingFormEquiv (TangentSpace I y) 2
      (J.almostComplexStructureAt y).kahlerForm (e.symmL ℝ y ∘ v) =
      ∑ i, b.repr (v 0) i * ∑ j, b.repr (v 1) j *
        ⟪J y (Riemannian.Tensor.chartLocalFrame (I := I) x i y),
          Riemannian.Tensor.chartLocalFrame (I := I) x j y⟫ := by
    let _ : FiniteDimensional ℝ (TangentSpace I y) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) y
    have hJ' := inner_almostComplexStructureAt_almostComplexStructureAt hJ y
    have hv : e.symmL ℝ y ∘ v = ![e.symmL ℝ y (v 0), e.symmL ℝ y (v 1)] :=
      funext fun k ↦ by fin_cases k <;> rfl
    have hJy (w : TangentSpace I y) : J y w = J.toEndomorphism y w := rfl
    rw [hv, alternatingFormEquiv_apply, AlmostComplexStructure.inner_kahlerForm_ιMulti hJ',
      almostComplexStructureAt_apply, hJy, hexp y (v 0), hexp y (v 1), map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, hJy]
  have hJi (i : Fin (Module.finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y) y
        (J y (Riemannian.Tensor.chartLocalFrame (I := I) x i y))) e.baseSet :=
    J.toEndomorphism.contMDiff.contMDiffOn.clm_bundle_apply
      (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x i)
  have hinner (i j : Fin (Module.finrank ℝ E)) : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ⟪J y (Riemannian.Tensor.chartLocalFrame (I := I) x i y),
        Riemannian.Tensor.chartLocalFrame (I := I) x j y⟫) x :=
    ContMDiffAt.inner_bundle (IB := I) (n := ∞) (F := E) (E := fun y : M ↦ TangentSpace I y)
      ((hJi i).contMDiffAt hbase)
      (Riemannian.Tensor.contMDiffAt_chartLocalFrame (I := I) (n := ∞) x j)
  exact (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦
    (contMDiffAt_const (c := b.repr (v 0) i)).mul <|
    contMDiffAt_finsetSum (t := Finset.univ) fun j _ ↦
      (contMDiffAt_const (c := b.repr (v 1) j)).mul (hinner i j)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simpa only [Pi.mul_apply] using hval y)

/-- **The smooth Kähler two-form** `ω_x(u, w) = ⟪J_x u, w⟫` associated to an orthogonal smooth
almost complex structure `J` on a smooth Riemannian manifold. -/
def kahlerTwoForm (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) :
    SmoothForm I M ℝ 2 :=
  ⟨fun x ↦ alternatingFormEquiv (TangentSpace I x) 2 (J.almostComplexStructureAt x).kahlerForm,
    (J.isSmoothForm_kahlerForm hJ).mem_smoothBundleForms⟩

theorem kahlerTwoForm_apply (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M) :
    (J.kahlerTwoForm hJ).val x =
      (letI : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
       alternatingFormEquiv (TangentSpace I x) 2 (J.almostComplexStructureAt x).kahlerForm) :=
  (rfl)

@[simp]
theorem alternatingFormEquiv_symm_kahlerTwoForm (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M) :
    (letI : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
     (alternatingFormEquiv (TangentSpace I x) 2).symm ((J.kahlerTwoForm hJ).val x)) =
      (letI : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
       (J.almostComplexStructureAt x).kahlerForm) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  exact LinearEquiv.symm_apply_apply _ _

/-- **The squared norm of the Kähler form in an isometric frame.** On a Riemannian manifold with a
fibrewise orthogonal almost complex structure `J`, a two-vector `Ω` representing the Kähler form at
`x` in an isometry `τ : T_x M ≃ U`, `⟪Ω, τ u ∧ τ w⟫ = ω(u, w)`, satisfies `‖Ω‖² = dim U / 2`. -/
theorem norm_sq_of_inner_eq_kahlerTwoForm {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] {x : M}
    {τ : TangentSpace I x ≃ₗᵢ[ℝ] U} {Ω : ⋀[ℝ]^2 U}
    (hΩ : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫ = (J.kahlerTwoForm hJ).val x ![u, w]) :
    ‖Ω‖ ^ 2 = finrank ℝ U / 2 := by
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [← real_inner_self_eq_norm_sq,
    τ.inner_eq_alternatingFormInner_of_inner_ιMulti_eq (forall_inner_ιMulti_two_comp_iff.2 hΩ)
      (forall_inner_ιMulti_two_comp_iff.2 hΩ),
    alternatingFormInner_apply, J.alternatingFormEquiv_symm_kahlerTwoForm,
    real_inner_self_eq_norm_sq,
    AlmostComplexStructure.norm_kahlerForm_sq
      (inner_almostComplexStructureAt_almostComplexStructureAt hJ x),
    τ.toLinearEquiv.finrank_eq]

/-- **The Kähler form in an isometric frame has norm `√2`.** On a Riemannian four-manifold with a
fibrewise orthogonal almost complex structure `J`, a two-vector `Ω` representing the Kähler form at
`x` in an isometry `τ : T_x M ≃ U`, `⟪Ω, τ u ∧ τ w⟫ = ω(u, w)`, satisfies `‖Ω‖² = 2`. -/
theorem norm_sq_eq_two_of_inner_eq_kahlerTwoForm {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [Fact (finrank ℝ U = 4)] {x : M}
    {τ : TangentSpace I x ≃ₗᵢ[ℝ] U} {Ω : ⋀[ℝ]^2 U}
    (hΩ : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫ = (J.kahlerTwoForm hJ).val x ![u, w]) :
    ‖Ω‖ ^ 2 = 2 := by
  rw [norm_sq_of_inner_eq_kahlerTwoForm hJ hΩ, Fact.out (p := finrank ℝ U = 4)]
  norm_num

/-- **The squared norm of the Kähler form**: `⟨ω, ω⟩ = dim M / 2` at every point, for a fibrewise
orthogonal almost complex structure `J`. -/
@[simp]
theorem alternatingFormInner_kahlerTwoForm_self (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M) :
    alternatingFormInner (TangentSpace I x) 2 ((J.kahlerTwoForm hJ).val x)
      ((J.kahlerTwoForm hJ).val x) = finrank ℝ (TangentSpace I x) / 2 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [ContinuousAlternatingMap.alternatingFormInner_self_eq_norm_sq]
  exact norm_sq_of_inner_eq_kahlerTwoForm hJ (τ := .refl ℝ _) fun u w ↦
    inner_alternatingFormEquiv_symm_ιMulti _ _

/-- **The Kähler form has norm `√2` on a four-manifold**: `⟨ω, ω⟩ = 2` at every point, for a
fibrewise orthogonal almost complex structure `J`. -/
theorem alternatingFormInner_kahlerTwoForm_self_eq_two (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M)
    [Fact (finrank ℝ (TangentSpace I x) = 4)] :
    alternatingFormInner (TangentSpace I x) 2 ((J.kahlerTwoForm hJ).val x)
      ((J.kahlerTwoForm hJ).val x) = 2 := by
  rw [alternatingFormInner_kahlerTwoForm_self, Fact.out (p := finrank ℝ (TangentSpace I x) = 4)]
  norm_num

@[simp]
theorem kahlerTwoForm_apply_two (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M)
    (u w : TangentSpace I x) :
    (J.kahlerTwoForm hJ).val x ![u, w] = ⟪J x u, w⟫ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hJ' := inner_almostComplexStructureAt_almostComplexStructureAt hJ x
  rw [kahlerTwoForm_apply, alternatingFormEquiv_apply,
    AlmostComplexStructure.inner_kahlerForm_ιMulti hJ', almostComplexStructureAt_apply]

/-- **The Kähler two-form is nonzero** on a nonempty manifold modelled on a nonzero space, since
`ω_x(u, J_x u) = ‖u‖²`. -/
theorem kahlerTwoForm_ne_zero [Nonempty M] [Nontrivial E] (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) :
    J.kahlerTwoForm hJ ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  intro h
  have hω := (J.kahlerTwoForm_apply_two hJ x u (J x u)).trans (hJ x u u)
  rw [h, ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply] at hω
  exact (inner_self_ne_zero (𝕜 := ℝ) (E := TangentSpace I x)).2 hu hω.symm

end SmoothKahler

section Isometry

omit [FiniteDimensional ℝ E] in
/-- A fibrewise orthogonal smooth almost complex structure, as linear isometries of the tangent
spaces. -/
def tangentLinearIsometryEquiv (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫) (x : M) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x :=
  (J.tangentEquiv x).toLinearEquiv.isometryOfInner fun u v ↦ by simpa using hJ x u v

omit [FiniteDimensional ℝ E] in
/-- The isometry `tangentLinearIsometryEquiv` at `x` acts as `J x`. -/
@[simp]
theorem tangentLinearIsometryEquiv_apply (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫) (x : M)
    (v : TangentSpace I x) : J.tangentLinearIsometryEquiv hJ x v = J x v := by
  simp [tangentLinearIsometryEquiv]

omit [FiniteDimensional ℝ E] in
/-- A fibrewise orthogonal smooth almost complex structure preserves the norms of tangent
vectors. -/
@[simp]
theorem norm_apply (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫) (x : M)
    (v : TangentSpace I x) : ‖J x v‖ = ‖v‖ := by
  simpa using (J.tangentLinearIsometryEquiv hJ x).norm_map v

omit [FiniteDimensional ℝ E] in
/-- The isometries of an orthogonal almost complex structure square to `-1`. -/
theorem tangentLinearIsometryEquiv_apply_apply (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫) (x : M)
    (v : TangentSpace I x) :
    J.tangentLinearIsometryEquiv hJ x (J.tangentLinearIsometryEquiv hJ x v) = -v := by
  rw [tangentLinearIsometryEquiv_apply, tangentLinearIsometryEquiv_apply, apply_apply]

/-- The isometries of a fibrewise orthogonal smooth almost complex structure are continuous on the
tangent bundle: `v ↦ (v.proj, J v)` is continuous. -/
theorem continuous_totalSpaceMk_tangentLinearIsometryEquiv (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫) :
    Continuous fun v : TangentBundle I M ↦
      (⟨v.proj, J.tangentLinearIsometryEquiv hJ v.proj v.snd⟩ : TangentBundle I M) :=
  ((continuous_hom_bundle_iff (fun x ↦ J.toEndomorphism x)).1
    J.toEndomorphism.contMDiff.continuous).congr fun v ↦ by
      rw [tangentLinearIsometryEquiv_apply]

omit [FiniteDimensional ℝ E] in
/-- The isometries of a fibrewise orthogonal smooth almost complex structure are smooth on the
tangent bundle: `v ↦ (v.proj, J v)` is smooth. -/
theorem contMDiff_totalSpaceMk_tangentLinearIsometryEquiv (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫) :
    ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞ fun v : TangentBundle I M ↦
      (⟨v.proj, J.tangentLinearIsometryEquiv hJ v.proj v.snd⟩ : TangentBundle I M) :=
  (J.contMDiff_apply (V := fun v : TangentBundle I M ↦ v.snd) contMDiff_id).congr fun v ↦ by
    rw [tangentLinearIsometryEquiv_apply]

omit [FiniteDimensional ℝ E] in
/-- The isometries of a fibrewise orthogonal smooth almost complex structure form a smooth section
of the endomorphism bundle of the tangent bundle. -/
theorem contMDiff_tangentLinearIsometryEquiv (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (J.tangentLinearIsometryEquiv hJ x : TangentSpace I x →L[ℝ] TangentSpace I x) := by
  refine J.toEndomorphism.contMDiff.congr fun x ↦ ?_
  refine congrArg (TotalSpace.mk' (E →L[ℝ] E)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x) ?_
  ext v
  simp

end Isometry

section FourManifolds

/-- A smooth almost complex structure `J` on an oriented Riemannian four-manifold `(M, g, o)` is
**compatible with the metric and orientation** if every tangent space `T_x M` admits a positively
oriented orthonormal basis `(e₀, e₁, e₂, e₃)` with `J_x e₀ = e₁` and `J_x e₂ = e₃`. -/
def IsCompatibleOrientation (J : SmoothAlmostComplexStructure I M)
    (o : Manifold.Orientation I M (Fin 4)) : Prop :=
  ∀ x : M, ∃ e : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x),
    e.toBasis.orientation = o.orientationAt x ∧ J x (e 0) = e 1 ∧ J x (e 2) = e 3

/-- Pointwise characterization of `J.IsCompatibleOrientation o`. -/
theorem isCompatibleOrientation_iff (J : SmoothAlmostComplexStructure I M)
    (o : Manifold.Orientation I M (Fin 4)) :
    J.IsCompatibleOrientation o ↔
      ∀ x : M, ∃ e : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x),
        e.toBasis.orientation = o.orientationAt x ∧ J x (e 0) = e 1 ∧ J x (e 2) = e 3 :=
  Iff.rfl

/-- Unpacks `J.IsCompatibleOrientation o` at `x : M` in terms of the fibrewise
`AlmostComplexStructure` `J.almostComplexStructureAt x`. -/
theorem IsCompatibleOrientation.exists_frame {J : SmoothAlmostComplexStructure I M}
    {o : Manifold.Orientation I M (Fin 4)} (hJo : J.IsCompatibleOrientation o) (x : M) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x),
      e.toBasis.orientation = o.orientationAt x ∧
        J.almostComplexStructureAt x (e 0) = e 1 ∧
        J.almostComplexStructureAt x (e 2) = e 3 := by
  obtain ⟨e, he, h₀, h₂⟩ := hJo x
  exact ⟨e, he,
    by rwa [almostComplexStructureAt_apply],
    by rwa [almostComplexStructureAt_apply]⟩

/-- A metric- and orientation-compatible smooth almost complex structure is fibrewise orthogonal. -/
theorem IsCompatibleOrientation.inner_apply_apply {J : SmoothAlmostComplexStructure I M}
    {o : Manifold.Orientation I M (Fin 4)} (hJo : J.IsCompatibleOrientation o)
    (x : M) (u w : TangentSpace I x) :
    ⟪J x u, J x w⟫ = ⟪u, w⟫ := by
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, _, h₀, h₂⟩ := hJo.exists_frame x
  simpa only [almostComplexStructureAt_apply] using
    AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂ u w

section SelfDual

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The Kähler form is self-dual**: on an oriented Riemannian four-manifold with a compatible
almost complex structure `J`, the Kähler form satisfies `⋆ω = ω`. -/
theorem IsCompatibleOrientation.hodgeStar_kahlerTwoForm {J : SmoothAlmostComplexStructure I M}
    {o : Manifold.Orientation I M (Fin (2 + 2))} (hJo : J.IsCompatibleOrientation o) :
    SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) (J.kahlerTwoForm hJo.inner_apply_apply) =
      J.kahlerTwoForm hJo.inner_apply_apply := by
  refine Subtype.ext (funext fun x ↦ ?_)
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, kahlerTwoForm_apply,
    Orientation.formHodgeStar_alternatingFormEquiv,
    AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ _ he]

/-- **The Kähler form in an oriented isometric frame is self-dual.** On an oriented Riemannian
four-manifold with a compatible almost complex structure `J`, let `τ : T_x M ≃ U` be an isometry
carrying the orientation of `T_x M` to `oU`. A two-vector `Ω` of `U` representing the Kähler form at
`x`, `⟪Ω, τ u ∧ τ w⟫ = ω(u, w)`, satisfies `⋆Ω = Ω`. -/
theorem IsCompatibleOrientation.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm
    {J : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}
    (hJo : J.IsCompatibleOrientation o)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [Fact (finrank ℝ U = 4)] (oU : Orientation ℝ U (Fin 4)) {x : M}
    {τ : TangentSpace I x ≃ₗᵢ[ℝ] U}
    (hτo : Orientation.map (Fin (2 + 2)) τ.toLinearEquiv (o.orientationAt x) = oU) {Ω : ⋀[ℝ]^2 U}
    (hΩ : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫ =
      (J.kahlerTwoForm hJo.inner_apply_apply).val x ![u, w]) :
    oU.hodgeStar (Fact.out : finrank ℝ U = 4).symm Ω = Ω := by
  have hΩ' := forall_inner_ιMulti_two_comp_iff.2 hΩ
  refine RoughForm.hodgeStar_eq_of_inner_eq oU _ o hτo hΩ' ?_
  rwa [← SmoothForm.coe_hodgeStar, hJo.hodgeStar_kahlerTwoForm]

end SelfDual

end FourManifolds

end TauCeti.SmoothAlmostComplexStructure
