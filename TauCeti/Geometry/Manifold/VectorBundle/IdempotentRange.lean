/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.IdempotentRange
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.ContMDiff.IdempotentRange
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.InnerProductSpace.Subspace
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.LeftInverse
import TauCeti.LinearAlgebra.End.Idempotent

/-!
# Smooth range bundles of idempotent families

The existing range bundle of a smooth family of projections has smooth Kato transition maps.
The carrier, subspace topology and atlas are those of the native continuous range construction.
Ground-field differentiation is compatible with extension-linear projections, including real
bases and complex fibres. A common range model is supplied explicitly. The complementary range
bundles sum smoothly to the fixed trivial ambient bundle, with inverse the two projections.

The fibrewise inclusion and retraction are smooth, as is the inherited real fibre metric.

See Kato, *Perturbation Theory for Linear Operators*, Chapter I, §4.6.
-/

public section

open Bundle Set
open scoped Manifold ContDiff Ring InnerProductSpace Topology

namespace TauCeti

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] [CompleteSpace F]
  {n : ℕ∞ω} {p : B → F →L[𝕜'] F}

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F']
  [IsScalarTower 𝕜 𝕜' F']

/-- The native Kato range-atlas coordinate changes are smooth, over the ground field. -/
theorem contMDiffOn_coordChangeL_rangeTrivialization (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p)
    (hidem : ∀ x, IsIdempotentElem (p x)) (x₀ x₁ : B)
    (φ : F' ≃L[𝕜'] (p x₀).range) (φ₁ : F' ≃L[𝕜'] (p x₁).range) :
    ContMDiffOn I 𝓘(𝕜, F' →L[𝕜'] F') n
      (fun x ↦ ((rangeTrivialization hp.continuous hidem x₀ φ).coordChangeL 𝕜'
        (rangeTrivialization hp.continuous hidem x₁ φ₁) x : F' →L[𝕜'] F'))
      ((rangeTrivialization hp.continuous hidem x₀ φ).baseSet ∩
        (rangeTrivialization hp.continuous hidem x₁ φ₁).baseSet) := by
  let : NormedAlgebra 𝕜 (F →L[𝕜'] F) :=
    { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }
  let P : F →L[𝕜'] F' := (φ₁.symm : (p x₁).range →L[𝕜'] F') ∘L (p x₁).rangeRestrict
  let Q : F' →L[𝕜'] F := ((p x₀).range).subtypeL ∘L (φ : F' →L[𝕜'] (p x₀).range)
  let D : (F →L[𝕜'] F) →L[𝕜'] (F' →L[𝕜'] F') :=
    (ContinuousLinearMap.compL 𝕜' F' F F' P).comp
      ((ContinuousLinearMap.compL 𝕜' F' F F).flip Q)
  have hA : ContMDiffOn I 𝓘(𝕜, F →L[𝕜'] F) n
      (fun x ↦ (intertwiner (p x₁) (p x))⁻¹ʳ * p x * intertwiner (p x₀) (p x))
      ((rangeTrivialization hp.continuous hidem x₀ φ).baseSet ∩
        (rangeTrivialization hp.continuous hidem x₁ φ₁).baseSet) := by
    have hi := (contMDiffOn_inverse_intertwiner hp x₁).mono
      (t := (rangeTrivialization hp.continuous hidem x₀ φ).baseSet ∩
        (rangeTrivialization hp.continuous hidem x₁ φ₁).baseSet)
      (fun x hx ↦ (mem_baseSet_rangeTrivialization_iff hp.continuous hidem x₁ φ₁).mp hx.2)
    intro x hx
    exact contDiff_mul.comp_contMDiffWithinAt
      ((contDiff_mul.comp_contMDiffWithinAt
        ((hi x hx).prodMk_space (hp x).contMDiffWithinAt)).prodMk_space
        ((contMDiff_intertwiner hp x₀) x).contMDiffWithinAt)
  have hD : ContMDiffOn I 𝓘(𝕜, F' →L[𝕜'] F') n
      (fun x ↦ D ((intertwiner (p x₁) (p x))⁻¹ʳ * p x * intertwiner (p x₀) (p x)))
      ((rangeTrivialization hp.continuous hidem x₀ φ).baseSet ∩
        (rangeTrivialization hp.continuous hidem x₁ φ₁).baseSet) :=
    fun x hx ↦ (D.restrictScalars 𝕜).contDiff.comp_contMDiffWithinAt (hA x hx)
  refine hD.congr ?_
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearEquiv.coe_coe]
  rw [(rangeTrivialization hp.continuous hidem x₀ φ).coordChangeL_apply'
    (R := 𝕜') _ hx v, rangeTrivialization_symm_apply, rangeTrivialization_apply]
  rfl
/-- A smooth idempotent family gives a smooth bundle on the existing range atlas.
Scalar restriction retains the same total topology and all the extension-linear charts. -/
theorem rangeContMDiffVectorBundle
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiffVectorBundle n F' (fun x ↦ (p x).range) I := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  refine ⟨fun e e' he he' ↦ ?_⟩
  obtain ⟨x₀, φ, rfl⟩ :=
    (mem_trivializationAtlas_rangeFiberBundle_iff hp.continuous hidem hF' e).mp he.out
  obtain ⟨x₁, φ₁, rfl⟩ :=
    (mem_trivializationAtlas_rangeFiberBundle_iff hp.continuous hidem hF' e').mp he'.out
  have h := contMDiffOn_coordChangeL_rangeTrivialization hp hidem x₀ x₁ φ φ₁
  have hr : ContMDiffOn I 𝓘(𝕜, F' →L[𝕜] F') n
      (fun x ↦ ((rangeTrivialization hp.continuous hidem x₀ φ).coordChangeL 𝕜'
        (rangeTrivialization hp.continuous hidem x₁ φ₁) x : F' →L[𝕜'] F').restrictScalars 𝕜)
      ((rangeTrivialization hp.continuous hidem x₀ φ).baseSet ∩
        (rangeTrivialization hp.continuous hidem x₁ φ₁).baseSet) :=
    fun x hx ↦ (ContinuousLinearMap.restrictScalarsIsometry 𝕜' F' F' 𝕜 𝕜
      ).toContinuousLinearMap.contDiff.comp_contMDiffWithinAt (h x hx)
  exact hr.congr fun x _ ↦
    (Trivialization.restrictScalars_coordChangeL 𝕜 𝕜' _ _).symm

/-- The inclusion of the range bundle read in the trivialization at `x₀`: on the base set it sends
the coordinate `v` at `x` to `p x (U x (φ v))`, where `U x = intertwiner (p x₀) (p x)`. -/
private def inclusionChart (p : B → F →L[𝕜'] F) (x₀ : B) (φ : F' ≃L[𝕜'] (p x₀).range) (x : B) :
    F' →L[𝕜] F :=
  ((p x).restrictScalars 𝕜).comp (((intertwiner (p x₀) (p x)).restrictScalars 𝕜).comp
    (((p x₀).range.subtypeL ∘L (φ : F' →L[𝕜'] (p x₀).range)).restrictScalars 𝕜))

omit [CompleteSpace F] in
private theorem contMDiff_inclusionChart (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (x₀ : B)
    (φ : F' ≃L[𝕜'] (p x₀).range) :
    ContMDiff I 𝓘(𝕜, F' →L[𝕜] F) n (inclusionChart (𝕜 := 𝕜) p x₀ φ) := by
  have hr {q : B → F →L[𝕜'] F} (hq : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n q) :
      ContMDiff I 𝓘(𝕜, F →L[𝕜] F) n fun x ↦ (q x).restrictScalars 𝕜 :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' F F 𝕜 𝕜
      ).toContinuousLinearMap.contDiff.comp_contMDiff hq
  exact (hr hp).clm_comp ((hr (contMDiff_intertwiner hp x₀)).clm_comp contMDiff_const)

omit [ChartedSpace HB B] in
private theorem inclusionChart_apply (hp : Continuous p) (hidem : ∀ x, IsIdempotentElem (p x))
    (x₀ : B) (φ : F' ≃L[𝕜'] (p x₀).range) (x : B) (v : F') :
    inclusionChart (𝕜 := 𝕜) p x₀ φ x v =
      (((rangeTrivialization hp hidem x₀ φ).toOpenPartialHomeomorph.symm (x, v)).snd : F) := by
  rw [rangeTrivialization_symm_apply]
  rfl

/-- The canonical inclusion of the native range bundle into the trivial ambient bundle is smooth. -/
theorem contMDiff_range_inclusion
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiff (I.prod 𝓘(𝕜, F')) (I.prod 𝓘(𝕜, F)) n
      (fun v : TotalSpace F' (fun x ↦ (p x).range) ↦ (v.proj, (v.snd : F))) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  dsimp only
  intro v
  let φ : F' ≃L[𝕜'] (p v.proj).range := (hF' v.proj).some
  let e := rangeTrivialization hp.continuous hidem v.proj φ
  have : MemTrivializationAtlas e :=
    ⟨(mem_trivializationAtlas_rangeFiberBundle_iff hp.continuous hidem hF' e).mpr
      ⟨v.proj, φ, rfl⟩⟩
  have hv : v ∈ e.source :=
    e.mem_source.mpr (mem_baseSet_rangeTrivialization hp.continuous hidem _ _)
  have hb : ContMDiffAt (I.prod 𝓘(𝕜, F')) I n
      (fun w : TotalSpace F' (fun x ↦ (p x).range) ↦ w.proj) v :=
    (e.contMDiffAt_iff hv).mp contMDiffAt_id |>.1
  have hc : ContMDiffAt (I.prod 𝓘(𝕜, F')) 𝓘(𝕜, F') n
      (fun w : TotalSpace F' (fun x ↦ (p x).range) ↦ (e w).2) v :=
    (e.contMDiffAt_iff hv).mp contMDiffAt_id |>.2
  have hi := ((contMDiff_inclusionChart hp v.proj φ).contMDiffAt.comp v hb).clm_apply hc
  refine hb.prodMk (hi.congr_of_eventuallyEq ?_)
  filter_upwards [e.open_source.mem_nhds hv] with w hw
  have he := e.toOpenPartialHomeomorph.left_inv hw
  have hw' : e w = (w.proj, (e w).2) := Prod.ext (e.coe_fst' (e.mem_source.mp hw)) rfl
  refine Eq.trans ?_ (inclusionChart_apply hp.continuous hidem v.proj φ w.proj (e w).2).symm
  rw [← hw']
  exact congrArg (fun z : TotalSpace F' (fun x ↦ (p x).range) ↦ (z.snd : F)) he.symm

section RangeMaps

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A smooth ambient vector with values in the moving range defines a smooth range-bundle map. -/
theorem contMDiffAt_range_mk
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range))
    {b : M → B} {v : M → F} {x : M}
    (hb : ContMDiffAt J I n b x) (hv : ContMDiffAt J 𝓘(𝕜, F) n v x)
    (hr : ∀ y, v y ∈ (p (b y)).range) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiffAt J (I.prod 𝓘(𝕜, F')) n
      (fun y ↦ (⟨b y, ⟨v y, hr y⟩⟩ : TotalSpace F' (fun x ↦ (p x).range))) x := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  dsimp only
  let φ : F' ≃L[𝕜'] (p (b x)).range := (hF' (b x)).some
  let e := rangeTrivialization hp.continuous hidem (b x) φ
  have : MemTrivializationAtlas e :=
    ⟨(mem_trivializationAtlas_rangeFiberBundle_iff hp.continuous hidem hF' e).mpr
      ⟨b x, φ, rfl⟩⟩
  have he : (⟨b x, ⟨v x, hr x⟩⟩ : TotalSpace F' (fun x ↦ (p x).range)) ∈ e.source :=
    e.mem_source.mpr (mem_baseSet_rangeTrivialization hp.continuous hidem _ _)
  refine (e.contMDiffAt_iff (IM := J)
    (f := fun y ↦ (⟨b y, ⟨v y, hr y⟩⟩ : TotalSpace F' (fun x ↦ (p x).range)))
    he).mpr ⟨hb, ?_⟩
  let P : F →L[𝕜'] F' := (φ.symm : (p (b x)).range →L[𝕜'] F') ∘L (p (b x)).rangeRestrict
  have hi := (contMDiffOn_inverse_intertwiner hp (b x)).contMDiffAt
    ((isOpen_setOf_isUnit_intertwiner hp.continuous (b x)).mem_nhds
      (hidem (b x)).isUnit_intertwiner_self)
  have hir : ContMDiffAt J 𝓘(𝕜, F →L[𝕜] F) n
      (fun y ↦ ((intertwiner (p (b x)) (p (b y)))⁻¹ʳ).restrictScalars 𝕜) x :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' F F 𝕜 𝕜
      ).toContinuousLinearMap.contDiff.comp_contMDiffAt (hi.comp x hb)
  have hh := (P.restrictScalars 𝕜).contDiff.comp_contMDiffAt (hir.clm_apply hv)
  refine hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [e]
  rw [rangeTrivialization_apply]
  rfl

/-- Smoothness into the native range bundle is exactly ambient smoothness. -/
theorem contMDiffAt_range_iff
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range))
    {f : M → TotalSpace F' (fun x ↦ (p x).range)} {x : M} :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiffAt J (I.prod 𝓘(𝕜, F')) n f x ↔
      ContMDiffAt J (I.prod 𝓘(𝕜, F)) n (fun y ↦ ((f y).proj, ((f y).snd : F))) x := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  constructor
  · intro h
    exact (contMDiff_range_inclusion hp hidem hF' (f x)).comp x h
  · intro h
    exact contMDiffAt_range_mk hp hidem hF' h.fst h.snd (fun y ↦ (f y).snd.property)

/-- The given projection, valued in its native range bundle, is a smooth map of total spaces. -/
theorem contMDiff_range_projection
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) n
      (fun q : B × F ↦ (⟨q.1, (p q.1).rangeRestrict q.2⟩ :
        TotalSpace F' (fun x ↦ (p x).range))) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  intro q
  refine (contMDiffAt_range_iff hp hidem hF').mpr (contMDiffAt_fst.prodMk ?_)
  have hpr : ContMDiffAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, F →L[𝕜] F) n
      (fun y : B × F ↦ (p y.1).restrictScalars 𝕜) q :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' F F 𝕜 𝕜
      ).toContinuousLinearMap.contDiff.comp_contMDiffAt ((hp q.1).comp q contMDiffAt_fst)
  exact hpr.clm_apply contMDiffAt_snd

end RangeMaps

variable {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  [NormedSpace 𝕜' F''] [IsScalarTower 𝕜 𝕜' F'']
/-- Complementary native range bundles split the trivial ambient bundle smoothly.
The underlying equivalence is the existing complementary-range sum homeomorphism. -/
noncomputable def rangeProdRangeOneSubDiffeomorph
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range))
    (hF'' : ∀ x, Nonempty (F'' ≃L[𝕜'] (1 - p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeFiberBundle (continuous_const.sub hp.continuous) (fun x ↦ (hidem x).one_sub) hF''
    Diffeomorph (I.prod 𝓘(𝕜, F' × F'')) (I.prod 𝓘(𝕜, F))
      (TotalSpace (F' × F'') ((fun x ↦ (p x).range) ×ᵇ fun x ↦ (1 - p x).range))
      (B × F) n := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeFiberBundle (continuous_const.sub hp.continuous) (fun x ↦ (hidem x).one_sub) hF''
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle (continuous_const.sub hp.continuous) (fun x ↦ (hidem x).one_sub) hF''
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F'' (fun x ↦ (1 - p x).range)
  dsimp only
  have hp' : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n (fun x ↦ 1 - p x) :=
    (contDiff_fst.sub contDiff_snd).comp_contMDiff
      ((contMDiff_const (c := (1 : F →L[𝕜'] F))).prodMk_space hp)
  refine { toEquiv := (rangeProdRangeOneSubHomeomorph F' F'' hp.continuous hidem).toEquiv
           contMDiff_toFun := ?_
           contMDiff_invFun := ?_ }
  · intro v
    have hc := Bundle.contMDiffAt_totalSpace_prod_iff.mp (contMDiffAt_id
      (I := I.prod 𝓘(𝕜, F' × F'')) (n := n) (x := v))
    have h₁ := (contMDiff_range_inclusion hp hidem hF' ⟨v.proj, v.snd.1⟩).comp v hc.1
    have h₂ := (contMDiff_range_inclusion hp' (fun x ↦ (hidem x).one_sub)
      hF'' ⟨v.proj, v.snd.2⟩).comp v hc.2
    have h := h₁.fst.prodMk
      ((contDiff_fst.add contDiff_snd).comp_contMDiffAt (h₁.snd.prodMk_space h₂.snd))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
      rangeProdRangeOneSubHomeomorph_apply F' F'' hp.continuous hidem w)
  · intro q
    apply Bundle.contMDiffAt_totalSpace_prod_iff.mpr
    constructor
    · exact (contMDiff_range_projection hp hidem hF' q).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ congrArg
          (fun w : TotalSpace (F' × F'')
              ((fun x ↦ (p x).range) ×ᵇ fun x ↦ (1 - p x).range) ↦
            (⟨w.proj, w.snd.1⟩ : TotalSpace F' (fun x ↦ (p x).range)))
          (rangeProdRangeOneSubHomeomorph_symm_apply F' F'' hp.continuous hidem y))
    · exact (contMDiff_range_projection hp' (fun x ↦ (hidem x).one_sub) hF'' q
      ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ congrArg
          (fun w : TotalSpace (F' × F'')
              ((fun x ↦ (p x).range) ×ᵇ fun x ↦ (1 - p x).range) ↦
            (⟨w.proj, w.snd.2⟩ : TotalSpace F'' (fun x ↦ (1 - p x).range)))
          (rangeProdRangeOneSubHomeomorph_symm_apply F' F'' hp.continuous hidem y))

/- As for the underlying homeomorphism, these getters are not simp lemmas: simplification of
`1 - p x` inside the dependent total-space type changes the left-hand sides. -/

/-- The smooth complementary splitting has the native summation formula. -/
theorem rangeProdRangeOneSubDiffeomorph_apply
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range))
    (hF'' : ∀ x, Nonempty (F'' ≃L[𝕜'] (1 - p x).range))
    (v : TotalSpace (F' × F'') ((fun x ↦ (p x).range) ×ᵇ fun x ↦ (1 - p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeFiberBundle (continuous_const.sub hp.continuous)
      (fun x ↦ (hidem x).one_sub) hF''
    rangeProdRangeOneSubDiffeomorph hp hidem hF' hF'' v =
      (v.proj, (v.snd.1 : F) + v.snd.2) :=
  rangeProdRangeOneSubHomeomorph_apply F' F'' hp.continuous hidem v

/-- The inverse smooth splitting applies the two complementary projections. -/
theorem rangeProdRangeOneSubDiffeomorph_symm_apply
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range))
    (hF'' : ∀ x, Nonempty (F'' ≃L[𝕜'] (1 - p x).range)) (q : B × F) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeFiberBundle (continuous_const.sub hp.continuous)
      (fun x ↦ (hidem x).one_sub) hF''
    (rangeProdRangeOneSubDiffeomorph hp hidem hF' hF'').symm q =
      ⟨q.1, ((p q.1).rangeRestrict q.2, (1 - p q.1).rangeRestrict q.2)⟩ :=
  rangeProdRangeOneSubHomeomorph_symm_apply F' F'' hp.continuous hidem q

noncomputable section

/-- A section of the range bundle is smooth at a point exactly when it is smooth there as a
function to the ambient space. -/
theorem contMDiffAt_range_section_iff
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) {s : Π x, (p x).range} {x : B} :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiffAt I (I.prod 𝓘(𝕜, F')) n
      (fun y ↦ TotalSpace.mk' F' (E := fun x ↦ (p x).range) y (s y)) x ↔
      ContMDiffAt I 𝓘(𝕜, F) n (fun y ↦ (s y : F)) x := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  have h := contMDiffAt_range_iff (J := I) hp hidem hF'
    (f := fun y ↦ (⟨y, s y⟩ : TotalSpace F' fun x ↦ (p x).range)) (x := x)
  exact ⟨fun hs ↦ (h.1 hs).snd, fun hs ↦ h.2 (contMDiffAt_id.prodMk hs)⟩

variable (𝕜 p) in
/-- The inclusion of the range bundle of `p` in the trivial bundle, over the ground field. -/
@[expose] def rangeInclusion (x : B) : (p x).range →L[𝕜] Bundle.Trivial B F x :=
  (p x).range.subtypeL.restrictScalars 𝕜

variable (𝕜 p) in
/-- The projection of the trivial bundle onto the range bundle of `p`, over the ground field. -/
@[expose] def rangeRetraction (x : B) : Bundle.Trivial B F x →L[𝕜] (p x).range :=
  (p x).rangeRestrict.restrictScalars 𝕜

variable (𝕜) in
omit [TopologicalSpace B] [CompleteSpace F] in
/-- The inclusion of the range bundle, on vectors. -/
@[simp]
theorem rangeInclusion_apply (x : B) (a : (p x).range) : rangeInclusion 𝕜 p x a = (a : F) := (rfl)

variable (𝕜) in
omit [TopologicalSpace B] [CompleteSpace F] in
/-- The projection onto the range bundle is `p`. -/
@[simp]
theorem coe_rangeRetraction_apply (x : B) (w : F) : (rangeRetraction 𝕜 p x w : F) = p x w := (rfl)

variable (𝕜) in
omit [TopologicalSpace B] [CompleteSpace F] in
/-- Retracting to the range and then including in the ambient space gives the original map,
viewed over the ground field. -/
theorem rangeInclusion_comp_rangeRetraction (x : B) :
    (rangeInclusion 𝕜 p x).comp (rangeRetraction 𝕜 p x) = (p x).restrictScalars 𝕜 :=
  ContinuousLinearMap.ext fun w ↦
    (rangeInclusion_apply 𝕜 (p := p) x (rangeRetraction 𝕜 p x w)).trans
      (coe_rangeRetraction_apply 𝕜 (p := p) x w)

omit [ChartedSpace HB B] in
/-- Near `x`, the coordinate expression of the inclusion of the range bundle is one of the charts
`inclusionChart`. -/
private theorem exists_inCoordinates_rangeInclusion_eventuallyEq
    (hp : Continuous p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (x : B) :
    let _ := rangeFiberBundle hp hidem hF'
    let _ := rangeVectorBundle hp hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ∃ (z : B) (φ : F' ≃L[𝕜'] (p z).range),
      (fun y ↦ ContinuousLinearMap.inCoordinates F' (fun x ↦ (p x).range) F (Bundle.Trivial B F)
        x y x y (rangeInclusion 𝕜 p y)) =ᶠ[𝓝 x] inclusionChart (𝕜 := 𝕜) p z φ := by
  let _ := rangeFiberBundle hp hidem hF'
  let _ := rangeVectorBundle hp hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  let e := trivializationAt F' (fun y ↦ (p y).range) x
  have heAtlas : MemTrivializationAtlas e := inferInstance
  obtain ⟨z, φ, he⟩ :=
    (mem_trivializationAtlas_rangeFiberBundle_iff hp hidem hF' e).mp heAtlas.out
  change rangeTrivialization hp hidem z φ =
    trivializationAt F' (fun y ↦ (p y).range) x at he
  have hx : x ∈ (rangeTrivialization hp hidem z φ).baseSet := by
    rw [he]
    exact mem_baseSet_trivializationAt F' (fun y ↦ (p y).range) x
  refine ⟨z, φ, ?_⟩
  filter_upwards [(rangeTrivialization hp hidem z φ).open_baseSet.mem_nhds hx] with y hy
  ext v
  have hy' : y ∈ (trivializationAt F' (fun y ↦ (p y).range) x).baseSet := by
    rw [← he]
    exact hy
  rw [inclusionChart_apply hp hidem]
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, rangeInclusion_apply]
  rw [Trivialization.symmL_apply _ hy', ← he]
  exact congrArg (fun w : TotalSpace F' (fun y ↦ (p y).range) ↦ (w.snd : F))
    ((rangeTrivialization hp hidem z φ).mk_symm hy v)

/-- The inclusion of the range bundle in the trivial bundle is `C^n`. -/
theorem contMDiff_rangeInclusion
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiff I (I.prod 𝓘(𝕜, F' →L[𝕜] F)) n fun x ↦ TotalSpace.mk' (F' →L[𝕜] F)
      (E := fun x ↦ (p x).range →L[𝕜] Bundle.Trivial B F x) x (rangeInclusion 𝕜 p x) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  intro x
  rw [contMDiffAt_hom_bundle]
  obtain ⟨z, φ, h⟩ :=
    exists_inCoordinates_rangeInclusion_eventuallyEq (𝕜 := 𝕜) hp.continuous hidem hF' x
  exact ⟨contMDiffAt_id, (contMDiff_inclusionChart hp z φ x).congr_of_eventuallyEq h⟩

/-- The inclusion of the range bundle of a differentiable family of projections is
differentiable. The derivative of the family need not be continuous. -/
theorem mdifferentiable_rangeInclusion
    (hp : MDifferentiable I 𝓘(𝕜, F →L[𝕜'] F) p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    MDifferentiable I (I.prod 𝓘(𝕜, F' →L[𝕜] F)) fun x ↦ TotalSpace.mk' (F' →L[𝕜] F)
      (E := fun x ↦ (p x).range →L[𝕜] Bundle.Trivial B F x) x (rangeInclusion 𝕜 p x) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  intro x
  rw [mdifferentiableAt_hom_bundle]
  obtain ⟨z, φ, h⟩ :=
    exists_inCoordinates_rangeInclusion_eventuallyEq (𝕜 := 𝕜) hp.continuous hidem hF' x
  -- The chart is a smooth function of the projection.
  have hc := (contMDiff_inclusionChart (𝕜 := 𝕜) (I := 𝓘(𝕜, F →L[𝕜'] F)) (n := 1)
    (p := fun q : F →L[𝕜'] F ↦ q) contMDiff_id (p z) φ).mdifferentiable one_ne_zero
  exact ⟨mdifferentiableAt_id, ((hc (p x)).comp x (hp x)).congr_of_eventuallyEq h⟩

/-- A section of a `C^n` range bundle is differentiable exactly when its ambient representative
is differentiable, provided `n ≠ 0`. -/
theorem mdifferentiableAt_range_section_iff
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (hn : n ≠ 0)
    {s : Π x, (p x).range} {x : B} :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    MDifferentiableAt I (I.prod 𝓘(𝕜, F'))
      (fun y ↦ TotalSpace.mk' F' (E := fun x ↦ (p x).range) y (s y)) x ↔
      MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (s y : F)) x := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  dsimp only
  constructor
  · intro hs
    exact (((contMDiff_range_inclusion hp hidem hF').mdifferentiable hn
      ⟨x, s x⟩).comp x hs).snd
  · intro hs
    have h := ((contMDiff_range_projection hp hidem hF').mdifferentiable hn
      (x, (s x : F))).comp x (mdifferentiableAt_id.prodMk hs)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy : (p y).rangeRestrict (s y : F) = s y :=
      LinearMap.IsIdempotentElem.rangeRestrict_coe
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap (hidem y)) (s y)
    change (⟨y, s y⟩ : TotalSpace F' fun x ↦ (p x).range) = ⟨y, (p y).rangeRestrict (s y : F)⟩
    rw [hy]

/-- The projection of the trivial bundle onto the range bundle is `C^n`. -/
theorem contMDiff_rangeRetraction
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] F')) n fun x ↦ TotalSpace.mk' (F →L[𝕜] F')
      (E := fun x ↦ Bundle.Trivial B F x →L[𝕜] (p x).range) x (rangeRetraction 𝕜 p x) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  dsimp only
  intro x
  obtain ⟨φ⟩ := hF' x
  have : CompleteSpace (p x).range := (ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (hidem x)).completeSpace_coe
  have : CompleteSpace F' := (completeSpace_congr (e := φ.toEquiv) φ.isUniformEmbedding).2 this
  -- The inclusion composed with the retraction is `p`.
  refine ContMDiffAt.of_clm_bundle_comp (contMDiff_rangeInclusion hp hidem hF' x) ?_
    ⟨rangeRetraction 𝕜 p x, LinearMap.IsIdempotentElem.rangeRestrict_coe
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap (hidem x))⟩
  simp only [rangeInclusion_comp_rangeRetraction]
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  refine ((ContinuousLinearMap.restrictScalarsIsometry 𝕜' F F 𝕜 𝕜
    ).toContinuousLinearMap.contDiff.comp_contMDiffAt (hp x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
  ext v
  simp [ContinuousLinearMap.inCoordinates]

end

end TauCeti

namespace TauCeti

noncomputable section

section Metric

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace 𝕜' F]
  [IsScalarTower ℝ 𝕜' F] [CompleteSpace F] {n : ℕ∞ω} {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜' F']
  [IsScalarTower ℝ 𝕜' F']

variable (p) in
/-- The real inner product that the range of `p x` inherits from the ambient space. -/
abbrev rangeInnerProductSpace (x : B) : InnerProductSpace ℝ (p x).range :=
  inferInstanceAs (InnerProductSpace ℝ ((p x).range.restrictScalars ℝ))

omit [TopologicalSpace B] [CompleteSpace F] in
/-- The chosen range metric has the ambient real inner product. This characterization transports
the inner product across the scalar restriction and the module boundary. -/
theorem rangeInnerProductSpace_inner (p : B → F →L[𝕜'] F) (x : B) (a b : (p x).range) :
    let _ := rangeInnerProductSpace p x
    ⟪a, b⟫_ℝ = ⟪(a : F), (b : F)⟫_ℝ := by
  let _ := rangeInnerProductSpace p x
  dsimp only
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two a b,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two (a : F) (b : F)]
  simp only [← Submodule.norm_coe a, ← Submodule.norm_coe b, ← Submodule.norm_coe (a - b),
    Submodule.coe_sub]

/-- The metric that the range bundle inherits from the ambient space is smooth. -/
theorem isContMDiffRiemannianBundle_range
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    let _ := rangeInnerProductSpace p
    IsContMDiffRiemannianBundle I n F' (fun x ↦ (p x).range) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  let _ := rangeInnerProductSpace p
  dsimp only
  obtain ⟨g, hg, hinner⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle I n F (Bundle.Trivial B F)).exists_contMDiff
  refine ⟨⟨fun x ↦ (g x).bilinearComp (rangeInclusion ℝ p x) (rangeInclusion ℝ p x),
    hg.bilinearComp_bundle (contMDiff_rangeInclusion hp hidem hF'), fun x a b ↦ ?_⟩⟩
  rw [rangeInnerProductSpace_inner p x, ContinuousLinearMap.bilinearComp_apply,
    rangeInclusion_apply, rangeInclusion_apply]
  exact hinner x (a : F) (b : F)

end Metric

end

end TauCeti
