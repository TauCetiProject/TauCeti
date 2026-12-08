/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# The Hilbert–Schmidt metric on vector-valued one-forms

For a Riemannian manifold `M` and a Riemannian vector bundle `V` over it, the pointwise
Hilbert–Schmidt inner product `⟪A, B⟫ = ∑ᵢ ⟪A eᵢ, B eᵢ⟫` of two sections `A`, `B` of the bundle
`Hom(TM, V)` of `V`-valued one-forms, for any orthonormal basis `eᵢ` of the tangent space, is as
regular as `A` and `B`. In a chart it is read off with the inverse Gram matrix of the chart frame.

Hence the Hilbert–Schmidt inner product is a fibre metric on `Hom(TM, V) = T*M ⊗ V`, the metric
induced by those of `TM` and `V`: a `C^n` Riemannian metric when the metrics of `TM` and `V` are
`C^n`, and a continuous one when they are continuous. These are data, not instances, since the
fibres of `Hom(TM, V)` already carry the operator norm; the copy `TauCeti.WithFiberMetric` of the
bundle carries the metric. It is the metric for which the formal adjoint of a connection
`∇ : Γ(V) → Γ(T*M ⊗ V)` is the negative metric trace `∇*`.

## Main definitions

* `TauCeti.hilbertSchmidtRiemannianMetric`: the Hilbert–Schmidt inner product as a `C^n`
  Riemannian metric on `Hom(TM, V)`.
* `TauCeti.hilbertSchmidtMetric`: the Hilbert–Schmidt inner product as a continuous fibre metric
  on `Hom(TM, V)`, for continuous metrics on `TM` and `V`.

## Main results

* `ContMDiffAt.hilbertSchmidtInner_bundle`: the pairing of two `V`-valued one-forms that are `C^n`
  at a point is `C^n` at that point.
* `ContMDiff.hilbertSchmidtInner_bundle`: the pairing of two `C^n` `V`-valued one-forms is `C^n`.
* `Bundle.Trivialization.continuousOn_hilbertSchmidtInnerL_comp_symmL`: for a continuous
  `V`-valued one-form `A`, the covectors `⟪A x, ·⟫` read in a trivialization of `Hom(TM, V)`
  depend continuously on `x`.
* `TauCeti.hilbertSchmidtMetric_eq_toContinuousRiemannianMetric`: for `C^n` metrics the two
  metrics agree.
-/

public section

open Bundle FiberBundle Riemannian.Tensor
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω} [IsManifold I (n + 1) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I n F V]
  {A B : Π x : M, TangentSpace I x →L[ℝ] V x}

/-- The pointwise Hilbert–Schmidt inner product `⟪A, B⟫ = ∑ᵢ ⟪A eᵢ, B eᵢ⟫` of two sections `A`,
`B` of the bundle `Hom(TM, V)` of `V`-valued one-forms that are `C^n` at `x`, for any orthonormal
basis `eᵢ` of the tangent space, is `C^n` at `x`. -/
theorem ContMDiffAt.hilbertSchmidtInner_bundle {x : M}
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (A y)) x)
    (hB : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (B y)) x) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ (A y).hilbertSchmidtInner (B y)) x := by
  have hbase : (trivializationAt E (TangentSpace I) x).baseSet ∈ 𝓝 x :=
    (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds (by simp)
  have hframe (j) : CMDiffAt n (T% (chartLocalFrame (I := I) x j)) x :=
    contMDiffAt_chartLocalFrame (I := I) (n := n) x j
  -- On the chart source, the metric trace is read off with the inverse Gram matrix.
  have heq : (fun y ↦ ∑ i, ∑ j, chartInvGramMatrix (I := I) x y i j *
      ⟪A y (chartLocalFrame (I := I) x i y), B y (chartLocalFrame (I := I) x j y)⟫)
      =ᶠ[𝓝 x] fun y ↦ (A y).hilbertSchmidtInner (B y) := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    simp only [ContinuousLinearMap.hilbertSchmidtInner_def,
      metricTrace_eq_sum_chartInvGramMatrix x hy, LinearMap.compl₁₂_apply, innerₗ_apply_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq.symm
  refine contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦ ?_
  exact ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := n) x i j).contMDiffAt hbase).mul
    ((hA.clm_bundle_apply (hframe i)).inner_bundle (hB.clm_bundle_apply (hframe j)))

/-- The pointwise Hilbert–Schmidt inner product `⟪A, B⟫ = ∑ᵢ ⟪A eᵢ, B eᵢ⟫` of two `C^n` sections
`A`, `B` of the bundle `Hom(TM, V)` of `V`-valued one-forms, for any orthonormal basis `eᵢ` of the
tangent space, is a `C^n` function. -/
theorem ContMDiff.hilbertSchmidtInner_bundle
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (A x)))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (B x))) :
    ContMDiff I 𝓘(ℝ) n fun x ↦ (A x).hilbertSchmidtInner (B x) :=
  fun x ↦ (hA x).hilbertSchmidtInner_bundle (hB x)

/-- **Pairing with a continuous one-form in a trivialization.** For a `V`-valued one-form `A`
continuous on an open subset `s` of the base set of a trivialization `e` of the bundle
`Hom(TM, V)`, the Hilbert–Schmidt covectors `⟪A x, ·⟫` read in `e`,
`x ↦ ⟪A x, ·⟫ ∘L e.symmL ℝ x`, depend continuously on `x ∈ s`. Here the metrics on `TM` and `V`
need only be continuous. -/
theorem Bundle.Trivialization.continuousOn_hilbertSchmidtInnerL_comp_symmL
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 F V] [FiniteDimensional ℝ F]
    (e : Trivialization (E →L[ℝ] F)
      (π (E →L[ℝ] F) (fun x : M ↦ TangentSpace I x →L[ℝ] V x))) [e.IsLinear ℝ]
    {s : Set M} (hs : IsOpen s) (hse : s ⊆ e.baseSet)
    (hA : ContinuousOn
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (A y)) s) :
    ContinuousOn (fun x ↦ (A x).hilbertSchmidtInnerL ∘L e.symmL ℝ x) s := by
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  refine continuousOn_clm_apply.2 fun c ↦ ?_
  -- The one-form `y ↦ e.symm y c` is continuous on `s`.
  have hc : ContinuousOn (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (e.symm y c)) s :=
    (e.continuousOn_symm.mono (Set.prod_mono hse subset_rfl)).comp
      (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, Set.mem_univ c⟩
  have hA' := contMDiffOn_zero_iff (I := I) (I' := I.prod 𝓘(ℝ, E →L[ℝ] F)) |>.2 hA
  have hc' := contMDiffOn_zero_iff (I := I) (I' := I.prod 𝓘(ℝ, E →L[ℝ] F)) |>.2 hc
  refine (contMDiffOn_zero_iff (I := I) (I' := 𝓘(ℝ))).1 (fun x hx ↦ ?_)
  refine (((hA'.contMDiffAt (hs.mem_nhds hx)).hilbertSchmidtInner_bundle
    (hc'.contMDiffAt (hs.mem_nhds hx))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_baseSet.mem_nhds (hse hx)] with y hy
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.hilbertSchmidtInnerL_apply,
    e.symmL_apply hy]

/-! ### The Hilbert–Schmidt metric on `V`-valued one-forms -/

namespace TauCeti

variable [FiniteDimensional ℝ F]

variable (I M n F V) in
/-- The Hilbert–Schmidt pairing of `V`-valued one-forms, as a `C^n` bilinear section of the bundle
`Hom(TM, V)`. -/
private def hilbertSchmidtBilinearSection :
    Manifold.BilinearSection I (E →L[ℝ] F) (fun x : M ↦ TangentSpace I x →L[ℝ] V x) ℝ n :=
  ⟨fun _ ↦ ContinuousLinearMap.hilbertSchmidtInnerSL, by
    intro x
    let e := trivializationAt (E →L[ℝ] F) (fun y : M ↦ TangentSpace I y →L[ℝ] V y) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt
      (E →L[ℝ] F) (fun y : M ↦ TangentSpace I y →L[ℝ] V y) x
    -- The inverse chart applied to a fixed model one-form is a `C^n` section near `x`.
    have hsec (c : E →L[ℝ] F) : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y
          (e.symm y c)) x := by
      rw [contMDiffAt_section_iff]
      refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      exact congr(Prod.snd $(e.apply_mk_symm hy c))
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, contMDiffAt_clm_apply.2 fun u ↦
      contMDiffAt_clm_apply.2 fun w ↦ ?_⟩
    refine ((hsec u).hilbertSchmidtInner_bundle (hsec w)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hy hy (by simp)]
    simp [e]⟩

private theorem hilbertSchmidtBilinearSection_apply (x : M) (A B : TangentSpace I x →L[ℝ] V x) :
    hilbertSchmidtBilinearSection I M n F V x A B = A.hilbertSchmidtInner B := by
  rw [← ContinuousLinearMap.hilbertSchmidtInnerL_apply,
    ← ContinuousLinearMap.hilbertSchmidtInnerSL_apply]
  rfl

variable (I M n F V) in
/-- The **Hilbert–Schmidt metric** on the bundle `Hom(TM, V) = T*M ⊗ V` of `V`-valued one-forms:
the pointwise Hilbert–Schmidt inner product `⟪A, B⟫ = ∑ᵢ ⟪A eᵢ, B eᵢ⟫`
(`ContinuousLinearMap.hilbertSchmidtInner`), for any orthonormal basis `eᵢ` of the tangent space,
as a `C^n` Riemannian metric. It is the metric that `TM` and `V` induce on `T*M ⊗ V`. It is data,
not an instance, so the fibres keep their operator norm. -/
def hilbertSchmidtRiemannianMetric :
    ContMDiffRiemannianMetric I n (E →L[ℝ] F) (fun x : M ↦ TangentSpace I x →L[ℝ] V x) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection (hilbertSchmidtBilinearSection I M n F V)
    ((Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(Manifold.mem_symmetricBilinearSections _).2 fun _ A B ↦ by
          simpa only [hilbertSchmidtBilinearSection_apply] using
            ContinuousLinearMap.hilbertSchmidtInner_comm A B,
        fun _ A hA ↦ by
          simpa only [hilbertSchmidtBilinearSection_apply] using
            (ContinuousLinearMap.hilbertSchmidtInner_self_nonneg A).lt_of_ne'
              (mt (ContinuousLinearMap.hilbertSchmidtInner_self_eq_zero_iff A).mp hA)⟩)

/-- `TauCeti.hilbertSchmidtRiemannianMetric` is the Hilbert–Schmidt inner product. -/
@[simp]
theorem hilbertSchmidtRiemannianMetric_inner (x : M) (A B : TangentSpace I x →L[ℝ] V x) :
    (hilbertSchmidtRiemannianMetric I M n F V).inner x A B = A.hilbertSchmidtInner B := by
  rw [hilbertSchmidtRiemannianMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    hilbertSchmidtBilinearSection_apply]

section Continuous

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F V]

variable (I M F V) in
/-- The Hilbert–Schmidt inner product of `V`-valued one-forms on a manifold with a continuous
Riemannian metric and a continuous fibre metric on `V`, as a continuous fibre metric on the
bundle `Hom(TM, V) = T*M ⊗ V`. For `C^n` metrics it is the underlying continuous metric of
`TauCeti.hilbertSchmidtRiemannianMetric`
(`TauCeti.hilbertSchmidtMetric_eq_toContinuousRiemannianMetric`). -/
def hilbertSchmidtMetric :
    ContinuousRiemannianMetric (E →L[ℝ] F) (fun x : M ↦ TangentSpace I x →L[ℝ] V x) :=
  haveI : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  letI : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  letI : IsContMDiffRiemannianBundle I 0 F V := IsContinuousRiemannianBundle.toIsContMDiffZero
  (hilbertSchmidtRiemannianMetric I M 0 F V).toContinuousRiemannianMetric

/-- `TauCeti.hilbertSchmidtMetric` is the Hilbert–Schmidt inner product. -/
@[simp]
theorem hilbertSchmidtMetric_inner (x : M) (A B : TangentSpace I x →L[ℝ] V x) :
    (hilbertSchmidtMetric I M F V).inner x A B = A.hilbertSchmidtInner B := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have : IsContMDiffRiemannianBundle I 0 F V := IsContinuousRiemannianBundle.toIsContMDiffZero
  exact hilbertSchmidtRiemannianMetric_inner (n := 0) x A B

/-- For `C^n` metrics, the continuous fibre metric `TauCeti.hilbertSchmidtMetric` on `V`-valued
one-forms is the underlying continuous metric of the `C^n` Riemannian metric
`TauCeti.hilbertSchmidtRiemannianMetric`: both are the Hilbert–Schmidt inner product. -/
theorem hilbertSchmidtMetric_eq_toContinuousRiemannianMetric :
    hilbertSchmidtMetric I M F V =
      (hilbertSchmidtRiemannianMetric I M n F V).toContinuousRiemannianMetric := by
  ext x A B
  rw [hilbertSchmidtMetric_inner]
  exact (hilbertSchmidtRiemannianMetric_inner x A B).symm

end Continuous

end TauCeti
