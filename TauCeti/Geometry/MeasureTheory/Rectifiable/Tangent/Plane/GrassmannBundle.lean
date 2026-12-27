/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Manifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCover
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.GrassmannBundle.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.SubsetLipschitz
import TauCeti.MeasureTheory.Function.LusinN.Hausdorff
import TauCeti.MeasureTheory.Function.LusinN.MeasurableImage
import TauCeti.Topology.VectorBundle.GrassmannBundle.ImagePlane

/-!
# Measurable tangent plane fields of rectifiable subsets of a Riemannian manifold

A field of `k`-planes on a Riemannian manifold `M` is a choice `P x` of a point of the Grassmannian
of each tangent space, and it is measurable when `x ↦ (x, P x)` is a measurable map from `M` to the
Grassmann bundle `G_k(TM)`. This file shows that a countably `k`-rectifiable null-measurable subset
of `M` has a measurable tangent plane field
(`TauCeti.CountablyRectifiable.exists_measurable_isTangentPlaneField_grassmannBundle`). In a
Euclidean chart the field is the image of a measurable field of approximate tangent planes under the
differential of the inverse chart, and the fields of countably many charts are glued.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §11 (approximate tangent spaces), §15 and §38
  (rectifiable varifolds).
-/

public section

open Bundle Function Manifold MeasureTheory Measure Module Set TopologicalSpace
open scoped ENNReal Manifold TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The plane of a point of `G_k(TM)` given by an equation, read in the model space. -/
private theorem range_snd_of_eq [∀ x : M, CompleteSpace (TangentSpace I x)]
    {p : grassmannBundle E (TangentSpace I : M → Type _) k} {x : M}
    {P : TangentSpace I x →L[ℝ] TangentSpace I x} (h : p.val = ⟨x, P⟩) :
    (p.val.snd.range : Submodule ℝ E) = P.range := by
  obtain ⟨_, hp⟩ := p
  subst h
  rfl

/-- A `C¹` immersion `g` of an open subset `W` of a Euclidean space `V` into `M` induces a
continuous map from `W × G(V, k)` to `G_k(TM)`, which sends `(y, Q)` to `(g y, dg_y(Q))`. -/
private theorem exists_continuous_imagePlane_opens (W : Opens V) {g : W → M}
    (hg : ContMDiff 𝓘(ℝ, V) I 1 g) (hi : ∀ y, Injective (mfderiv 𝓘(ℝ, V) I g y)) :
    ∃ h : W × Euclidean.grassmannian ℝ V k → grassmannBundle E (TangentSpace I : M → Type _) k,
      Continuous h ∧ ∀ q, (h q).val.proj = g q.1 ∧
        ((h q).val.snd.range : Submodule ℝ E) =
          (q.2 : V →L[ℝ] V).range.map (mfderiv 𝓘(ℝ, V) I g q.1 : V →L[ℝ] E).toLinearMap := by
  have : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V)) (n := 1)
  have hJ (p : grassmannBundle V (TangentSpace 𝓘(ℝ, V) : W → Type _) k) :
      grassmannBundle.jacobian g (mfderiv 𝓘(ℝ, V) I g) p ≠ 0 :=
    (grassmannBundle.jacobian_pos (hi _)).ne'
  refine ⟨fun q ↦ grassmannBundle.imagePlane E g (mfderiv 𝓘(ℝ, V) I g)
    ⟨(grassmannBundle.opensHomeomorph W k).symm q, hJ _⟩, ?_, fun q ↦ ?_⟩
  · have hc : Continuous (grassmannBundle.imagePlane (F := V) (k := k) E g
        (mfderiv 𝓘(ℝ, V) I g)) :=
      grassmannBundle.continuous_imagePlane (A := mfderiv 𝓘(ℝ, V) I g) hg.continuous
        fun y ↦ (hg y).continuousAt_inCoordinates_mfderiv
    exact hc.comp ((grassmannBundle.opensHomeomorph W k).symm.continuous.subtype_mk _)
  · set p := (grassmannBundle.opensHomeomorph W k).symm q
    have hq : grassmannBundle.opensHomeomorph W k p = q := Homeomorph.apply_symm_apply _ q
    have hq₁ : p.val.proj = q.1 := by rw [← grassmannBundle.opensHomeomorph_apply_fst, hq]
    have hq₂ : (p.val.snd : V →L[ℝ] V) = (q.2 : V →L[ℝ] V) := by
      rw [← grassmannBundle.coe_opensHomeomorph_apply_snd, hq]
    have hp := grassmannBundle.coe_imagePlane_apply (F' := E) g (mfderiv 𝓘(ℝ, V) I g) ⟨p, hJ p⟩
    have h : (mfderiv 𝓘(ℝ, V) I g p.val.proj ∘L p.val.snd).range.starProjection.range =
        p.val.snd.range.map (mfderiv 𝓘(ℝ, V) I g p.val.proj).toLinearMap := by
      rw [Submodule.range_starProjection, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.range_comp]
    have key : ∀ y, p.val.proj = y → (p.val.snd : V →L[ℝ] V).range.map
        (mfderiv 𝓘(ℝ, V) I g p.val.proj : V →L[ℝ] E).toLinearMap =
          (p.val.snd : V →L[ℝ] V).range.map (mfderiv 𝓘(ℝ, V) I g y : V →L[ℝ] E).toLinearMap := by
      rintro _ rfl
      rfl
    refine ⟨(congrArg TotalSpace.proj hp).trans (congrArg g hq₁), ?_⟩
    exact (range_snd_of_eq hp).trans (h.trans ((key _ hq₁).trans
      (congrArg (fun Q : V →L[ℝ] V ↦
        Q.range.map (mfderiv 𝓘(ℝ, V) I g q.1 : V →L[ℝ] E).toLinearMap) hq₂)))

end Chart

omit [FiniteDimensional ℝ E] in
private theorem map_map_eq_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V →L[ℝ] E} {B : E →L[ℝ] V} (h : B ∘L A = ContinuousLinearMap.id ℝ V)
    (p : Submodule ℝ V) : (p.map A.toLinearMap).map B.toLinearMap = p := by
  rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, h]
  exact Submodule.map_id _

variable {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {k : ℕ} {S : Set M}

/-- Over the source of a `C¹` chart `e` with values in a Euclidean space there is a measurable field
of `k`-planes that is a tangent plane field of a given rectifiable set. -/
private theorem exists_measurable_section_chart {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {e : OpenPartialHomeomorph M V} (he : ContMDiffOn I 𝓘(ℝ, V) 1 e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, V) I 1 e.symm e.target) (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (P₀ : Euclidean.grassmannian ℝ V k) :
    ∃ s : e.source → grassmannBundle E (TangentSpace I : M → Type _) k,
      Measurable s ∧ (∀ x, (s x).val.proj = x) ∧
        ∀ (C : Set M) (hC : C ⊆ e.source) (T : ∀ x : M, Submodule ℝ (TangentSpace I x)),
          (∀ x (hx : x ∈ C), (T x : Submodule ℝ E) = (s ⟨x, hC hx⟩).val.snd.range) →
            Manifold.IsTangentPlaneField I k (S ∩ C) T := by
  have : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V)) (n := 1)
  have hd : e.MDifferentiable I 𝓘(ℝ, V) :=
    ⟨he.mdifferentiableOn one_ne_zero, he'.mdifferentiableOn one_ne_zero⟩
  have hl := he.locallyLipschitzOn_of_isOpen e.open_source
  have hsub : S ∩ e.source ⊆ e.source := inter_subset_right
  -- A measurable tangent plane field of the image of `S` in the chart.
  obtain ⟨P, hPm, hP⟩ := ((hS.mono inter_subset_left).image_of_locallyLipschitzOn
    (hl.mono hsub)).exists_measurable_isTangentPlaneField (e.nullMeasurableSet_image
      (hl.hasLusinN_euclideanHausdorffMeasure k)
      (hSm.inter e.open_source.measurableSet.nullMeasurableSet) hsub) P₀
  let W : Opens V := ⟨e.target, e.open_target⟩
  let g : W → M := fun y ↦ e.symm y
  have hg : ContMDiff 𝓘(ℝ, V) I 1 g := he'.comp_contMDiff contMDiff_subtypeVal fun y ↦ y.property
  have hdg (y : W) : (mfderiv 𝓘(ℝ, V) I g y : V →L[ℝ] E) = mfderiv 𝓘(ℝ, V) I e.symm y :=
    ContinuousLinearMap.ext fun v ↦ Manifold.mfderiv_comp_subtype_val_apply (f := e.symm) (x := y) v
  have hgi (y : W) : Injective (mfderiv 𝓘(ℝ, V) I g y : V →L[ℝ] E) := by
    rw [hdg]
    exact hd.symm.mfderiv_injective y.property
  obtain ⟨h, hh, hhq⟩ := exists_continuous_imagePlane_opens (k := k) W hg hgi
  refine ⟨fun x ↦ h (⟨e x, e.map_source x.property⟩, P (e x)), ?_, fun x ↦ ?_,
    fun C hC T hT ↦ ?_⟩
  · have hex : Continuous fun x : e.source ↦ e x := e.continuousOn.domRestrict
    exact hh.measurable.comp
      ((hex.subtype_mk _).measurable.prodMk (hPm.comp hex.measurable))
  · exact (hhq _).1.trans (e.left_inv x.property)
  · refine (Manifold.isTangentPlaneField_iff_chart
      (T' := fun y ↦ (P y : V →L[ℝ] V).range) he he'
      (hS.mono inter_subset_left) (inter_subset_right.trans hC) fun x hx ↦ ?_).2
      (hP.mono (image_mono (inter_subset_inter_right S hC)))
    have hxe := hC hx.2
    have key : ∀ x', x' = x → (mfderiv I 𝓘(ℝ, V) e x : E →L[ℝ] V) = mfderiv I 𝓘(ℝ, V) e x' := by
      rintro _ rfl
      rfl
    have hcomp : (mfderiv I 𝓘(ℝ, V) e x : E →L[ℝ] V) ∘L
        (mfderiv 𝓘(ℝ, V) I g ⟨e x, e.map_source hxe⟩ : V →L[ℝ] E) =
          ContinuousLinearMap.id ℝ V := by
      rw [hdg, key _ (e.left_inv hxe)]
      exact hd.comp_symm_deriv (e.map_source hxe)
    have hTx : (T x : Submodule ℝ E) = (P (e x) : V →L[ℝ] V).range.map
        (mfderiv 𝓘(ℝ, V) I g ⟨e x, e.map_source hxe⟩ : V →L[ℝ] E).toLinearMap :=
      (hT x hx.2).trans (hhq _).2
    have h : (T x : Submodule ℝ E).map (mfderiv I 𝓘(ℝ, V) e x : E →L[ℝ] V).toLinearMap =
        (P (e x) : V →L[ℝ] V).range := by
      rw [hTx]
      exact map_map_eq_self hcomp _
    exact h.symm

variable [I.Boundaryless] [SecondCountableTopology M]

variable (I) in
/-- **Measurable tangent plane fields.** A countably `k`-rectifiable null-measurable subset `S` of a
Riemannian manifold `M` without boundary, with `k ≤ dim M`, has a tangent plane field with values in
the Grassmannians of the tangent spaces that is a measurable section of the Grassmann bundle
`G_k(TM)`. -/
theorem CountablyRectifiable.exists_measurable_isTangentPlaneField_grassmannBundle
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) (hk : k ≤ finrank ℝ E) :
    ∃ P : ∀ x : M, Euclidean.grassmannian ℝ (TangentSpace I x) k,
      (Measurable fun x ↦ grassmannBundle.fiberIncl E (TangentSpace I : M → Type _) k x (P x)) ∧
        Manifold.IsTangentPlaneField I k S
          fun x ↦ (P x : TangentSpace I x →L[ℝ] TangentSpace I x).range := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · refine ⟨fun x ↦ isEmptyElim x, measurable_of_empty _, ?_⟩
    exact Manifold.isTangentPlaneField_iff.2 fun _ _ _ _ _ ↦
      Filter.Eventually.of_forall fun x ↦ isEmptyElim x
  obtain ⟨t, e, ht, he, he', hcov⟩ := Manifold.exists_countable_euclidean_charts I 1 M
  have htne : t.Nonempty := by
    obtain ⟨i, -⟩ := mem_iUnion.1 (hcov ▸ mem_univ x₀)
    exact ⟨i, i.property⟩
  obtain ⟨u, hu⟩ := ht.exists_eq_range htne
  let i (n : ℕ) : t := ⟨u n, hu ▸ mem_range_self n⟩
  -- A measurable partition of `M` into subsets of the domains of the charts.
  let C : ℕ → Set M := disjointed fun n ↦ (e (i n)).source
  have hCm (n) : MeasurableSet (C n) :=
    .disjointed (fun n ↦ (e (i n)).open_source.measurableSet) n
  have hCe (n) : C n ⊆ (e (i n)).source := disjointed_subset _ n
  have hCd : Pairwise (Disjoint on C) := disjoint_disjointed _
  have hCu : ⋃ n, C n = univ := by
    refine iUnion_disjointed.trans (eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨⟨j, hj⟩, hx⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
    obtain ⟨n, rfl⟩ := hu ▸ hj
    exact mem_iUnion.2 ⟨n, hx⟩
  obtain ⟨P₀⟩ : Nonempty (Euclidean.grassmannian ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) k) :=
    (finiteGrassmannian.nonempty_iff_le.2 hk).map
      (Euclidean.grassmannian.finiteGrassmannianHomeomorph k (LinearIsometryEquiv.refl ℝ _))
  choose s hsm hsp hsT using fun n ↦
    exists_measurable_section_chart (he (i n)) (he' (i n)) hS hSm P₀
  -- Glue the fields of the charts.
  have hag (m n : ℕ) (x : M) (hm : x ∈ C m) (hn : x ∈ C n) :
      s m ⟨x, hCe m hm⟩ = s n ⟨x, hCe n hn⟩ := by
    obtain rfl : m = n := by_contra fun h ↦ disjoint_left.1 (hCd h) hm hn
    rfl
  let σ : M → grassmannBundle E (TangentSpace I : M → Type _) k :=
    liftCover C (fun n x ↦ s n (inclusion (hCe n) x)) hag hCu
  have hσm : Measurable σ :=
    measurable_liftCover C hCm _ (fun n ↦ (hsm n).comp (measurable_inclusion _)) _ hCu
  have hσ (n : ℕ) (x : M) (hx : x ∈ C n) : σ x = s n ⟨x, hCe n hx⟩ := liftCover_of_mem hx
  have hσp (x : M) :
      ∃ P, grassmannBundle.fiberIncl E (TangentSpace I : M → Type _) k x P = σ x := by
    obtain ⟨n, hx⟩ := mem_iUnion.1 (hCu ▸ mem_univ x)
    rw [← mem_range, grassmannBundle.range_fiberIncl, mem_preimage, hσ n x hx,
      grassmannBundle.proj_apply, hsp]
    exact mem_singleton x
  choose P hP using hσp
  refine ⟨P, by simpa only [hP] using hσm, ?_⟩
  refine Manifold.isTangentPlaneField_of_iUnion_eq_univ hCm hCu fun n ↦
    hsT n (C n) (hCe n) _ fun x hx ↦ ?_
  rw [← hσ n x hx, ← hP x]
  exact (range_snd_of_eq (grassmannBundle.coe_fiberIncl_apply x (P x))).symm

variable (I) in
/-- A countably `k`-rectifiable null-measurable subset of a Riemannian manifold without boundary has
a tangent plane field, also when `k` exceeds the dimension of the manifold. -/
theorem Manifold.exists_isTangentPlaneField (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    ∃ T : ∀ x : M, Submodule ℝ (TangentSpace I x), Manifold.IsTangentPlaneField I k S T := by
  rcases le_or_gt k (finrank ℝ E) with hk | hk
  · obtain ⟨P, -, hP⟩ := hS.exists_measurable_isTangentPlaneField_grassmannBundle I hSm hk
    exact ⟨_, hP⟩
  -- If `k > dim M` there are no immersed pieces.
  refine ⟨fun _ ↦ ⊥, Manifold.isTangentPlaneField_iff.2 fun f U _ hf _ ↦
    .of_forall fun x u hu ↦ ?_⟩
  let D : EuclideanSpace ℝ (Fin k) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u
  have h := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap) (hf u hu).2
  exact absurd (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k) ▸ h) hk.not_ge

end TauCeti
