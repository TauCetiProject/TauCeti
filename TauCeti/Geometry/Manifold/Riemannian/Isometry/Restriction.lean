/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Curvature of a metric restricted to an open submanifold

Let `g` be a smooth Riemannian metric on `M` and `U ⊆ M` an open set. The inclusion
`U → M` is a local Riemannian isometry from the restricted metric `g|_U`
(`Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace`) to `g`, so every curvature quantity
of `g|_U` at `x ∈ U` is that of `g` at `x`. In particular `Scal(g|_U) = Scal(g)` on `U`.

Consequently scalar curvature and the full curvature norm are local in the metric. Two metrics
that agree near a point have the same scalar curvature and curvature norm there. Constructions
that alter a metric away from an open set can use these comparisons to keep their curvature
estimates on that set.

Likewise, the restriction of a metric on `M × ℝ` to the manifold with boundary `M × [a, b]`
(`Bundle.ContMDiffRiemannianMetric.restrictIcc`) is a pullback along a map with invertible
differential, so its scalar curvature at `(x, t)` is that of the metric at `(x, t)`.

## Main results

* `TauCeti.RiemannianIsometry.inner_mfderiv_liftOpens`: reading a smooth Riemannian isometry
  between open submanifolds as an ambient partial diffeomorphism preserves tangent-space inner
  products on the domain open set.
* `TauCeti.exists_riemannianIsometry_ball_of_inner_mfderiv_eq`: a smooth map into an inner-product
  space `F` whose differential is a linear isometry near an interior point restricts to a smooth
  `RiemannianIsometry` from an open submanifold onto an open ball around `0 : F`.
* `Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_restrictOpenTangentSpace`: the
  inclusion of an open submanifold is a local Riemannian isometry from the restricted metric.
* `Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_restrict_of_inner_mfderiv_eq`
  and `Bundle.ContMDiffRiemannianMetric.riemannCurvatureNorm_eq_of_inner_mfderiv_eq`: an
  agreeing metric gives a local isometry on the open set and transfers the full curvature norm.
* `Bundle.ContMDiffRiemannianMetric.ricciTensor_restrictOpenTangentSpace`: the Ricci tensor of the
  restricted metric is the Ricci tensor of the metric.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_restrictOpenTangentSpace`: the scalar
  curvature of the restricted metric is the scalar curvature of the metric.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_of_eventually_inner_eq`: metrics that agree
  near a point have the same scalar curvature at `x`.
* `Bundle.ContMDiffRiemannianMetric.eqOn_scalarCurvature`: metrics that agree on an open set have
  the same scalar curvature on it.
* `Bundle.ContMDiffRiemannianMetric.riemannCurvatureNorm_restrictOpenTangentSpace` and
  `Bundle.ContMDiffRiemannianMetric.eqOn_riemannCurvatureNorm`: open restriction preserves the
  full curvature norm and gives equality of the norms wherever two metrics agree on an open set.
* `curvatureTensor_leviCivitaConnection_restrictOpenTangentSpace_eq_zero_iff` (in
  `Bundle.ContMDiffRiemannianMetric`): vanishing of the curvature tensor is preserved and reflected
  on an open submanifold.
* `curvatureTensor_leviCivitaConnection_eq_of_eventually_inner_eq` (in
  `Bundle.ContMDiffRiemannianMetric`): metrics that agree near a point have the same Levi-Civita
  curvature tensor there.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_restrictIcc`: restriction to `M × [a, b]`
  preserves scalar curvature.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (local isometries) and Proposition 7.6 (naturality of the curvature tensor).
-/

public section

open Bundle Manifold Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

open scoped TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A continuous map between open submanifolds is a local Riemannian isometry if it
commutes with their local Riemannian isometries to a common manifold. -/
theorem IsLocalRiemannianIsometry.of_comp_eqOn
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H₁ : Type*} [TopologicalSpace H₁] {I' : ModelWithCorners ℝ E' H₁}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H₁ M'] [BoundarylessManifold I' M']
    [IsManifold I' ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {U : Opens M} {V : Opens M'} {d : M → M'} {proj : M → N} {proj' : M' → N}
    (hπU : IsLocalRiemannianIsometry I J (proj ∘ (Subtype.val : U → M)))
    (hπV : IsLocalRiemannianIsometry I' J (proj' ∘ (Subtype.val : V → M')))
    (hd : ContinuousOn d U) (hdV : MapsTo d U V) (heq : EqOn (proj' ∘ d) proj U) :
    IsLocalRiemannianIsometry I I' (d ∘ (Subtype.val : U → M)) := by
  let dUV : U → V := hdV.restrict d U V
  have hc : Continuous dUV := hd.mapsToRestrict hdV
  have hcomp : (proj' ∘ (Subtype.val : V → M')) ∘ dUV = (proj ∘ (Subtype.val : U → M)) :=
    funext fun z ↦ heq z.property
  have hh : IsLocalRiemannianIsometry I J ((proj' ∘ (Subtype.val : V → M')) ∘ dUV) :=
    hcomp.symm ▸ hπU
  exact (IsLocalRiemannianIsometry.subtype_val (I := I') V).comp
    (hh.of_comp_left_of_continuous hπV hc)

/-- Reading a smooth Riemannian isometry `Ψ : U → V` between open submanifolds as an ambient
partial diffeomorphism (`PartialDiffeomorph.liftOpens`) preserves tangent-space inner products at
every point of `U`. -/
theorem RiemannianIsometry.inner_mfderiv_liftOpens
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {U : Opens M} {V : Opens N} (Ψ : RiemannianIsometry I J U V)
    {y : M} (hy : y ∈ U) (u v : TangentSpace I y) :
    inner ℝ (mfderiv I J (Ψ.toDiffeomorph.toPartialDiffeomorph.liftOpens ⟨⟨y, hy⟩⟩) y u)
      (mfderiv I J (Ψ.toDiffeomorph.toPartialDiffeomorph.liftOpens ⟨⟨y, hy⟩⟩) y v) =
        inner ℝ u v := by
  let x : U := ⟨y, hy⟩
  let Φ := Ψ.toDiffeomorph.toPartialDiffeomorph
  have hΦ : ⇑Φ = ⇑Ψ := Diffeomorph.coe_toPartialDiffeomorph _
  have he : Φ.liftOpens ⟨x⟩ y = (Ψ x : N) :=
    (Φ.liftOpens_apply_coe x).trans (congrArg Subtype.val (congrFun hΦ x))
  -- Since `↑x` reduces to `y` and both tangent spaces are definitionally `E`, we can use
  -- the same vectors at `x` and `y`. The inclusion isometry below identifies the inner products.
  have hd (w : TangentSpace I x) :
      mfderiv I J (Φ.liftOpens ⟨x⟩) y w =
        mfderiv J J (Subtype.val : V → N) (Ψ x) (mfderiv I J Ψ x w) := by
    rw [Manifold.mfderiv_subtype_val_apply]
    have h := Φ.mfderiv_liftOpens_apply_coe x w
    rw [hΦ] at h
    exact h
  rw [inner_tangentSpace_congr (I := J) he (hd u) (hd v),
    (IsLocalRiemannianIsometry.subtype_val (I := J) V).inner_mfderiv]
  refine (Ψ.inner_mfderiv x u v).trans ?_
  have h := (IsLocalRiemannianIsometry.subtype_val (I := I) U).inner_mfderiv x u v
  rw [Manifold.mfderiv_subtype_val_apply (I := I) x u,
    Manifold.mfderiv_subtype_val_apply (I := I) x v] at h
  exact h.symm

/-- If a smooth map `Φ : M → F` sends an interior point `x₀` to `0`, has differential `L` at `x₀`
for a linear isometric equivalence `L : TangentSpace I x₀ ≃ₗᵢ[ℝ] F`, and preserves inner products on
tangent spaces across an open neighbourhood `W₂ ⊆ U` of `x₀`, then `Φ` restricts to a smooth
`RiemannianIsometry` from an open neighbourhood `W ⊆ U` of `x₀` onto an open ball around `0 : F`. -/
theorem exists_riemannianIsometry_ball_of_inner_mfderiv_eq
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) {U W₂ : Set M} (hW₂open : IsOpen W₂)
    (hx₀W₂ : x₀ ∈ W₂) (hW₂U : W₂ ⊆ U) (L : TangentSpace I x₀ ≃ₗᵢ[ℝ] F)
    {Φ : M → F} (hΦ_smooth : CMDiff ∞ Φ) (hΦ_x₀ : Φ x₀ = 0)
    (hΦ_mv_x₀ : ∀ v : TangentSpace I x₀, mvfderiv I Φ x₀ v = L v)
    (hΦ_inner : ∀ {y : M}, y ∈ W₂ → ∀ v w : TangentSpace I y,
      inner ℝ (mfderiv I 𝓘(ℝ, F) Φ y v) (mfderiv I 𝓘(ℝ, F) Φ y w) = inner ℝ v w) :
    ∃ (W : Opens M) (hx₀W : x₀ ∈ W) (r : ℝ) (_ : 0 < r)
      (Ψ : RiemannianIsometry I 𝓘(ℝ, F) W (⟨Metric.ball (0 : F) r, Metric.isOpen_ball⟩ : Opens F)),
      (W : Set M) ⊆ U ∧ (Ψ ⟨x₀, hx₀W⟩ : F) = 0 ∧
      ∀ v : TangentSpace I (⟨x₀, hx₀W⟩ : W),
        mvfderiv I ((Subtype.val : (⟨Metric.ball (0 : F) r, Metric.isOpen_ball⟩ : Opens F) → F) ∘ Ψ)
            ⟨x₀, hx₀W⟩ v =
          L (Manifold.tangentSpaceOpenEquiv (I := I) ⟨x₀, hx₀W⟩ v) := by
  have : FiniteDimensional ℝ F := L.toLinearEquiv.finiteDimensional
  let e₀ : TangentSpace I x₀ ≃L[ℝ] TangentSpace 𝓘(ℝ, F) (Φ x₀) :=
    L.toLinearEquiv.toContinuousLinearEquiv.trans (NormedSpace.fromTangentSpace (Φ x₀)).symm
  have he₀ : (e₀ : TangentSpace I x₀ →L[ℝ] TangentSpace 𝓘(ℝ, F) (Φ x₀)) =
      mfderiv I 𝓘(ℝ, F) Φ x₀ := by
    ext v
    apply (NormedSpace.fromTangentSpace (Φ x₀)).injective
    simpa [e₀, mvfderiv] using (hΦ_mv_x₀ v).symm
  have hloc : IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ Φ x₀ :=
    isLocalDiffeomorphAt_of_mfderiv_eq hΦ_smooth.contMDiffOn isOpen_univ (mem_univ x₀) hx₀
      (by simp) he₀
  let ψ := hloc.localInverse
  let S : Set F := ψ.source ∩ ψ ⁻¹' W₂
  have hS_open : IsOpen S :=
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage ψ.open_source hW₂open
  have h0S : (0 : F) ∈ S := by
    refine ⟨hΦ_x₀ ▸ hloc.localInverse_mem_source, ?_⟩
    simpa only [mem_preimage, ψ, ← hΦ_x₀,
      hloc.localInverse_left_inv hloc.localInverse_mem_target] using hx₀W₂
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hS_open 0 h0S
  let W_set : Set M := (ψ.target ∩ W₂) ∩ Φ ⁻¹' Metric.ball (0 : F) r
  have hW_open : IsOpen W_set :=
    (ψ.open_target.inter hW₂open).inter (Metric.isOpen_ball.preimage hΦ_smooth.continuous)
  have hx₀W : x₀ ∈ W_set := ⟨⟨hloc.localInverse_mem_target, hx₀W₂⟩, by simp [hΦ_x₀, hr]⟩
  let W : Opens M := ⟨W_set, hW_open⟩
  let B : Opens F := ⟨Metric.ball (0 : F) r, Metric.isOpen_ball⟩
  have hψ_maps {z : F} (hz : z ∈ Metric.ball (0 : F) r) : ψ z ∈ W_set := by
    obtain ⟨hz_src, hψW₂⟩ := hr_sub hz
    refine ⟨⟨ψ.map_source hz_src, hψW₂⟩, ?_⟩
    simpa only [mem_preimage, ψ, hloc.localInverse_right_inv hz_src] using hz
  let d : Diffeomorph I 𝓘(ℝ, F) W B ∞ :=
    { toFun := fun y ↦ ⟨Φ y.val, y.property.2⟩
      invFun := fun z ↦ ⟨ψ z.val, hψ_maps z.property⟩
      left_inv := fun y ↦ Subtype.ext (hloc.localInverse_left_inv y.property.1.1)
      right_inv := fun z ↦ Subtype.ext (hloc.localInverse_right_inv (hr_sub z.property).1)
      contMDiff_toFun :=
        (ContMDiff.subtypeVal_comp_iff B _).mp (hΦ_smooth.comp contMDiff_subtypeVal)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff W _).mp <|
        contMDiffOn_univ.1 <|
          hloc.contMDiffOn_localInverse.comp contMDiff_subtypeVal.contMDiffOn
            fun z _ ↦ (hr_sub z.property).1 }
  have hcomp_coe : ((Subtype.val : B → F) ∘ d) = (Φ ∘ (Subtype.val : W → M)) := rfl
  let Ψ : RiemannianIsometry I 𝓘(ℝ, F) W B :=
    { toDiffeomorph := d
      inner_mfderiv' := fun y v w ↦ by
        have hιB := IsLocalRiemannianIsometry.subtype_val (I := 𝓘(ℝ, F)) B
        have hιW := IsLocalRiemannianIsometry.subtype_val (I := I) W
        have hdf (u : TangentSpace I y) :
            mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : B → F) (d y) (mfderiv I 𝓘(ℝ, F) d y u) =
              mfderiv I 𝓘(ℝ, F) Φ y.val (mfderiv I I (Subtype.val : W → M) y u) := by
          rw [← mfderiv_comp_apply y (hιB.mdifferentiableAt (d y))
              (d.contMDiff.mdifferentiableAt (by simp)),
            hcomp_coe,
            mfderiv_comp_apply y (hΦ_smooth.mdifferentiableAt (by simp)) (hιW.mdifferentiableAt y)]
        rw [← hιB.inner_mfderiv (d y), hdf v, hdf w, hΦ_inner y.property.1.2, hιW.inner_mfderiv y] }
  refine ⟨W, hx₀W, r, hr, Ψ, fun y hy ↦ hW₂U hy.1.2, hΦ_x₀, fun v ↦ ?_⟩
  have hmv := mvfderiv_comp_apply (⟨x₀, hx₀W⟩ : W) (hΦ_smooth.mdifferentiableAt (by simp))
    ((IsLocalRiemannianIsometry.subtype_val (I := I) W).mdifferentiableAt ⟨x₀, hx₀W⟩) v
  rw [Manifold.mfderiv_subtype_val, hΦ_mv_x₀] at hmv
  exact hmv

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inclusion of an open submanifold `U ⊆ M` is a local Riemannian isometry from the
restriction of a metric `g` to `U` to the metric `g` itself. -/
theorem isLocalRiemannianIsometry_restrictOpenTangentSpace [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    letI : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
      ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (Subtype.val : U → M) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact g.riemannianBundle_restrictOpenTangentSpace_eq U ▸
    TauCeti.IsLocalRiemannianIsometry.subtype_val U

section Map

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {f : M → N}

/-- If a smooth map on an open set pulls back the target inner product to `g`, it restricts
to a local isometry from the open submanifold when the model spaces have the same rank. -/
theorem isLocalRiemannianIsometry_restrict_of_inner_mfderiv_eq [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (U : Opens M)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hf : ContMDiffOn I J ∞ f U)
    (hg : ∀ x ∈ U, ∀ v w, g.inner x v w =
      @Inner.inner ℝ _ _ (mfderiv I J f x v) (mfderiv I J f x w)) :
    letI : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
      ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
    IsLocalRiemannianIsometry I J (f ∘ (Subtype.val : U → M)) := by
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
    ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
  have hinv (x : U) : (mfderiv I J f (x : M)).IsInvertible :=
    isInvertible_mfderiv_of_inner_pos hdim fun v hv ↦ (hg x x.property v v) ▸ g.pos x v hv
  refine ⟨hf.comp_contMDiff contMDiff_subtypeVal Subtype.property,
    fun x ↦ isInvertible_mfderiv_comp (hinv x)
      (TauCeti.Manifold.isInvertible_mfderiv_subtype_val x),
    ?_⟩
  intro x v w
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
    inner_riemannianBundle (g.restrictOpenTangentSpace U), restrictOpenTangentSpace_inner]
  simpa only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] using (hg x x.property v w).symm

end Map

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- The Ricci tensor of the restriction of a metric to an open submanifold is the restriction of
the Ricci tensor. -/
@[simp]
theorem ricciTensor_restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (U : Opens M)
    (x : U) :
    (g.restrictOpenTangentSpace U).ricciTensor x = g.ricciTensor (x : M) := by
  ext v w
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
    ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp only [ricciTensor_def]
  have h := (g.isLocalRiemannianIsometry_restrictOpenTangentSpace U).ricciTensor_mfderiv
    x v w
  rw [TauCeti.Manifold.mfderiv_subtype_val_apply x v,
    TauCeti.Manifold.mfderiv_subtype_val_apply x w] at h
  exact h.symm

/-- **Scalar curvature is local.** The scalar curvature of the restriction of a metric `g` to an
open submanifold `U` is the scalar curvature of `g` at each point of `U`. -/
@[simp]
theorem scalarCurvature_restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (U : Opens M) (x : U) :
    (g.restrictOpenTangentSpace U).scalarCurvature x = g.scalarCurvature x := by
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
    ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [scalarCurvature_def, scalarCurvature_def,
    (g.isLocalRiemannianIsometry_restrictOpenTangentSpace U).scalarCurvature_map x]

/-- **Locality of scalar curvature.** Two metrics that agree on a neighbourhood of `x` have the
same scalar curvature at `x`. -/
theorem scalarCurvature_eq_of_eventually_inner_eq
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {x : M}
    (h : ∀ᶠ y in 𝓝 x, g₁.inner y = g₂.inner y) :
    g₁.scalarCurvature x = g₂.scalarCurvature x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
  have hres := restrictOpenTangentSpace_eq_of_inner_eq ⟨U, hUo⟩ hU
  rw [← scalarCurvature_restrictOpenTangentSpace g₁ ⟨U, hUo⟩ ⟨x, hxU⟩, hres,
    scalarCurvature_restrictOpenTangentSpace]

/-- Two metrics that agree on an open set have the same scalar curvature on it. -/
theorem eqOn_scalarCurvature
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {U : Set M}
    (hU : IsOpen U) (h : ∀ x ∈ U, g₁.inner x = g₂.inner x) :
    Set.EqOn g₁.scalarCurvature g₂.scalarCurvature U := fun _ hx ↦
  scalarCurvature_eq_of_eventually_inner_eq (eventually_of_mem (hU.mem_nhds hx) h)

/-- The full curvature norm of an open restriction is the ambient norm at the same point. -/
@[simp]
theorem riemannCurvatureNorm_restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (U : Opens M) (x : U) :
    (g.restrictOpenTangentSpace U).riemannCurvatureNorm x = g.riemannCurvatureNorm (x : M) := by
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
    ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [riemannCurvatureNorm_def, riemannCurvatureNorm_def,
    (g.isLocalRiemannianIsometry_restrictOpenTangentSpace U).riemannCurvatureNorm_map x]

/-- Where a smooth map between equal-dimensional manifolds pulls back the target metric to `g`,
the full curvature norm of `g` agrees with the target norm at the image point. -/
theorem riemannCurvatureNorm_eq_of_inner_mfderiv_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] {f : M → N}
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (U : Opens M)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hf : ContMDiffOn I J ∞ f U)
    (hg : ∀ x ∈ U, ∀ v w, g.inner x v w =
      @Inner.inner ℝ _ _ (mfderiv I J f x v) (mfderiv I J f x w)) (x : U) :
    g.riemannCurvatureNorm (x : M) =
      (CovariantDerivative.leviCivitaConnection J N).riemannCurvatureNorm (f x) := by
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace I y) :=
    ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
  rw [← g.riemannCurvatureNorm_restrictOpenTangentSpace U x, riemannCurvatureNorm_def]
  exact (g.isLocalRiemannianIsometry_restrict_of_inner_mfderiv_eq U hdim hf hg
    |>.riemannCurvatureNorm_map x).symm

/-- Metrics that agree near a point have the same full curvature norm at that point. -/
theorem riemannCurvatureNorm_eq_of_eventually_inner_eq
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {x : M}
    (h : ∀ᶠ y in 𝓝 x, g₁.inner y = g₂.inner y) :
    g₁.riemannCurvatureNorm x = g₂.riemannCurvatureNorm x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
  have hres := restrictOpenTangentSpace_eq_of_inner_eq ⟨U, hUo⟩ hU
  rw [← riemannCurvatureNorm_restrictOpenTangentSpace g₁ ⟨U, hUo⟩ ⟨x, hxU⟩, hres,
    riemannCurvatureNorm_restrictOpenTangentSpace]

/-- Metrics that agree on an open set have the same full curvature norm on it. -/
theorem eqOn_riemannCurvatureNorm
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {U : Set M}
    (hU : IsOpen U) (h : ∀ x ∈ U, g₁.inner x = g₂.inner x) :
    Set.EqOn g₁.riemannCurvatureNorm g₂.riemannCurvatureNorm U := fun _ hx ↦
  riemannCurvatureNorm_eq_of_eventually_inner_eq (eventually_of_mem (hU.mem_nhds hx) h)

/-- **Flatness of the restriction to an open submanifold.** The restriction of a smooth metric `g`
to an open submanifold `U` has vanishing curvature tensor at `x : U` if and only if `g` has
vanishing curvature tensor at `(x : M)`. -/
@[simp]
theorem curvatureTensor_leviCivitaConnection_restrictOpenTangentSpace_eq_zero_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (U : Opens M) (x : U) :
    (letI : RiemannianBundle (fun y : U ↦ TangentSpace I y) :=
        ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I U).curvatureTensor x) = 0 ↔
    (letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor (x : M)) = 0 := by
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace I y) :=
    ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact ((g.isLocalRiemannianIsometry_restrictOpenTangentSpace U).curvatureTensor_eq_zero_iff
    x).symm

/-- **Locality of the Riemann curvature tensor.** Two smooth metrics that agree on a neighbourhood
of `x` have the same Levi-Civita curvature tensor at `x`. -/
theorem curvatureTensor_leviCivitaConnection_eq_of_eventually_inner_eq
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {x : M}
    (h : ∀ᶠ y in 𝓝 x, g₁.inner y = g₂.inner y) :
    (letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x) =
    (letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x) := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
  let W : Opens M := ⟨U, hUo⟩
  let xW : W := ⟨x, hxU⟩
  have hres : g₁.restrictOpenTangentSpace W = g₂.restrictOpenTangentSpace W :=
    restrictOpenTangentSpace_eq_of_inner_eq W hU
  have hcurv : ∀ (g : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y))
      (u' v' w' : TangentSpace I xW),
      (letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (mfderiv I I (Subtype.val : W → M) xW u')
          (mfderiv I I (Subtype.val : W → M) xW v')
          (mfderiv I I (Subtype.val : W → M) xW w')) =
      mfderiv I I (Subtype.val : W → M) xW
        (letI : RiemannianBundle (fun y : W ↦ TangentSpace I y) :=
            ⟨(g.restrictOpenTangentSpace W).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I W).curvatureTensor xW u' v' w') := by
    intro g u' v' w'
    let _ : RiemannianBundle (fun y : W ↦ TangentSpace I y) :=
      ⟨(g.restrictOpenTangentSpace W).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    exact ((g.isLocalRiemannianIsometry_restrictOpenTangentSpace W).mfderiv_curvatureTensor
      xW u' v' w').symm
  ext u v w
  let _ : RiemannianBundle (fun y : W ↦ TangentSpace I y) :=
    ⟨(g₁.restrictOpenTangentSpace W).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
  obtain ⟨u', rfl⟩ := (g₁.isLocalRiemannianIsometry_restrictOpenTangentSpace W).mfderiv_surjective
    xW u
  obtain ⟨v', rfl⟩ := (g₁.isLocalRiemannianIsometry_restrictOpenTangentSpace W).mfderiv_surjective
    xW v
  obtain ⟨w', rfl⟩ := (g₁.isLocalRiemannianIsometry_restrictOpenTangentSpace W).mfderiv_surjective
    xW w
  rw [hcurv g₁, hcurv g₂, hres]

/-- The scalar curvature of the restriction of a metric `G` on `M × ℝ` to `M × [a, b]` at
`(x, t)` is that of `G` at `(x, t)`. -/
@[simp]
theorem scalarCurvature_restrictIcc {a b : ℝ} [Fact (a < b)]
    (G : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
      (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) p)) (p : M × Set.Icc a b) :
    (G.restrictIcc a b).scalarCurvature p = G.scalarCurvature (p.1, p.2) := by
  rw [restrictIcc_eq_pullback]
  exact scalarCurvature_pullback_of_isInvertible G _
    TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_subtypeVal_Icc p

end Bundle.ContMDiffRiemannianMetric
