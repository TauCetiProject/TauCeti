/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Analysis.Calculus.Bilinear
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# Pullback Riemannian metrics

Let `b` be a family of bilinear forms on the tangent spaces of a manifold `N`, for instance a
Riemannian metric, that is a `C^n` section near `f x₀`, where `f : M → N` is a map that is
`C^(n+1)` at a point `x₀`. Pulling `b` back along the differential of `f` gives at each point `x`
the bilinear form `(v, w) ↦ b_{f x}(df_x v, df_x w)` on `T_x M`. This file proves that the family
of these forms is `C^n` at `x₀`, as a section of the bundle of bilinear forms on the tangent bundle
of `M`.

The smoothness statements do not assume injectivity of the differential. When `b` is positive
definite (for instance a Riemannian metric), the pulled-back forms are positive definite exactly
where `df` is injective. In equal dimensions, this gives invertibility of the differential.
These are inputs for constructing Riemannian metrics by pullback along local diffeomorphisms.

## Main results

* `Bundle.trivializationAt_bilinearForm_apply`: a bilinear form on `T_x M`, read in the bundle
  chart at `x₀`, is pulled back along the tangent coordinate change from `x₀` to `x`.
* `Bundle.contMDiff_const_bilinearForm`: a constant bilinear form on a model space is a `C^n`
  section of the bundle of bilinear forms on its tangent spaces.
* `Bundle.contMDiffAt_trivializationAt_bilinearForm_pullback`: the pullback of a `C^n` family of
  bilinear forms along linear maps that are `C^n` in tangent coordinates, both depending on a
  parameter, is `C^n` when read in a bundle chart. This gives the joint regularity of pullbacks
  along families of maps.
* `Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates`: the pullback of a `C^n`
  family of bilinear forms along a family of linear maps that is `C^n` in tangent coordinates is a
  `C^n` section.
* `Bundle.contMDiffAt_bilinearForm_pullback`: the pullback of a family of bilinear forms that is
  `C^n` at `f x₀`, along a map `f` that is `C^(n+1)` at `x₀`, is a `C^n` section at `x₀`.
* `TauCeti.isInvertible_mfderiv_of_inner_pos`: positive definiteness of the pulled back inner
  product implies invertibility when the target model is finite dimensional and the model ranks
  agree.
* `Bundle.RiemannianMetric.pullback`, `Bundle.RiemannianMetric.pullback_id`,
  `Bundle.RiemannianMetric.pullback_comp_inner_mfderiv`,
  `Bundle.RiemannianMetric.pullback_comp_inner`, and
  `Bundle.RiemannianMetric.pullback_comp`: the bare Riemannian metric pulled back along a map
  with injective manifold derivative and its identity/composition laws.
* `Bundle.ContMDiffRiemannianMetric.contMDiffAt_pullback`: the special case of a `C^n` Riemannian
  metric.
* `ContMDiff.isContMDiffRiemannianBundle_of_inner_mfderiv`: a map preserving tangent inner
  products transfers metric regularity from its target to its source.
* `Bundle.ContMDiffRiemannianMetric.contMDiff_smul_pullback_of_tsupport`: a weighted pullback
  is a `C^n` section when the weight is `C^n` and the map is `C^(n+1)` on an open set
  containing the topological support of the weight.
* `Bundle.ContMDiffRiemannianMetric.pullback` and
  `Bundle.ContMDiffRiemannianMetric.orthonormal_pullback_iff`: the `C^n` Riemannian metric obtained
  from an immersion by pulling back the target metric (built on `Bundle.RiemannianMetric.pullback`),
  and its orthonormality criterion.
* `Bundle.ContMDiffRiemannianMetric.pullback_id`,
  `Bundle.ContMDiffRiemannianMetric.pullback_comp_inner`, and
  `Bundle.ContMDiffRiemannianMetric.pullback_comp`: the functoriality laws for smooth pullback
  metrics, derived from the bare laws.
* `Bundle.ContMDiffRiemannianMetric.contMDiffAt_uncurry_bilinearForm_pullback` and
  `Bundle.ContMDiffRiemannianMetric.contMDiffAt_uncurry_pullback`: the bilinear forms induced by
  a family of maps jointly `C^(n+1)` at a point are jointly `C^n` there, and so are the metrics
  induced by a jointly `C^(n+1)` family of immersions.
* `Bundle.ContMDiffRiemannianMetric.contMDiffAt_uncurry_pullback_metric`: the metrics induced by
  a fixed `C^(n+1)` immersion inherit joint `C^n` regularity from an ambient metric
  parametrised by a manifold.
* `Bundle.ContMDiffRiemannianMetric.pullback_rescale`: pulling back commutes with conformal
  rescaling, `f^* (h g) = (h ∘ f) f^* g`.
* `Bundle.ContMDiffRiemannianMetric.conformalClass_pullback`: along a map with a `C^n` left
  inverse, such as a diffeomorphism, the conformal class of `f^* g` is the pullback of the
  conformal class of `g`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (pullback metrics).
-/

public section

open Bundle Manifold Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map with positive definite pulled back inner product has invertible differential at a
point if its target model is finite dimensional and its source model has the same rank. -/
theorem isInvertible_mfderiv_of_inner_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {f : M → N} {x : M} (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hpos : ∀ v : TangentSpace I x, v ≠ 0 →
      0 < inner ℝ (mfderiv I J f x v) (mfderiv I J f x v)) :
    (mfderiv I J f x).IsInvertible := by
  refine (isInvertible_mfderiv_iff_injective hdim).2 ((injective_iff_map_eq_zero _).2 ?_)
  intro v hv
  by_contra hne
  simpa only [hv, inner_zero_left, lt_irrefl] using hpos v hne

end TauCeti

namespace Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}

/-! ### Bilinear forms on tangent spaces in bundle coordinates -/

/-- A bilinear form on `T_x M`, read in the trivialization of the bundle of bilinear forms at
`x₀`, is pulled back along the tangent coordinate change from the chart at `x₀` to the chart at
`x`. -/
theorem trivializationAt_bilinearForm_apply {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀ ⟨x, B⟩).2 v w =
      B (tangentCoordChange I x₀ x x v) (tangentCoordChange I x₀ x x w) := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet := by
    simpa using hx
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx' hx' (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hx', ← Trivialization.symmL_apply (R := ℝ) _ hx',
    TangentBundle.symmL_trivializationAt_eq_core hx]
  -- `tangentCoordChange` is an abbreviation for this coordinate change of the tangent bundle.
  rfl

/-- Read in the trivialization at `x` itself, a bilinear form on `T_x M` is unchanged. -/
@[simp]
theorem trivializationAt_self_bilinearForm_apply (x : M)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x ⟨x, B⟩).2 v w =
      B v w := by
  rw [trivializationAt_bilinearForm_apply (mem_chart_source H x),
    tangentCoordChange_self (mem_extChartAt_source x),
    tangentCoordChange_self (mem_extChartAt_source x)]

/-- A bilinear form on `T_x M`, read in the trivialization at `x₀`, as a continuous linear
function of the form. -/
theorem trivializationAt_bilinearForm_eq_pullbackBilinL {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀ ⟨x, B⟩).2 =
      ContinuousLinearMap.pullbackBilinL (V := E) (W := E) (G := ℝ)
        (tangentCoordChange I x₀ x x) B := by
  ext v w
  rw [trivializationAt_bilinearForm_apply hx]
  exact (ContinuousLinearMap.pullbackBilinL_apply (V := E) (W := E) _ _ v w).symm

/-- **A constant bilinear form on a model space is a smooth field.** A fixed bilinear form `c` on
`E`, taken at every point as a bilinear form on the tangent space of `E`, is a `C^n` section of the
bundle of bilinear forms on the tangent spaces of `E`. -/
theorem contMDiff_const_bilinearForm (c : E →L[ℝ] E →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun z : E ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : E ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) z c) :=
  TauCeti.Manifold.contMDiff_section_model_space_iff.2 contMDiff_const

/-! ### Pullbacks of bilinear forms -/

/- The proof of `Bundle.contMDiffAt_trivializationAt_bilinearForm_pullback`, which reads the
pulled-back forms in tangent coordinates, follows the proof pattern of
`TauCeti.inducedRiemannianMetric` in https://github.com/TauCetiProject/TauCeti/pull/11460, which
treats the case of a flat target. -/

/-- Pulling back parameter-dependent tangent bilinear forms preserves their smoothness
within the parameter set, read in the source tangent trivialization. -/
theorem contMDiffWithinAt_trivializationAt_bilinearForm_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {g : P → M} {f : P → N}
    {b : ∀ p : P, TangentSpace J (f p) →L[ℝ] TangentSpace J (f p) →L[ℝ] ℝ}
    {L : ∀ p : P, TangentSpace I (g p) →L[ℝ] TangentSpace J (f p)} {p₀ : P} {s : Set P}
    (hp₀ : p₀ ∈ s) (hg : ContinuousWithinAt g s p₀)
    (hb : ContMDiffWithinAt IP (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p) (b p)) s p₀)
    (hL : ContMDiffWithinAt IP 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J g f L p₀) s p₀) :
    ContMDiffWithinAt IP 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun p ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
        ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2) s p₀ := by
  obtain ⟨hfn, hb'⟩ := contMDiffWithinAt_totalSpace_iff.1 hb
  let A := inTangentCoordinates I J g f L p₀
  let B (p : P) := (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
    (fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p₀) ⟨f p, b p⟩).2
  let D (p : P) := (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
    ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2
  have hsmooth := ContinuousLinearMap.contDiff_precomp_comp.contMDiff.contMDiffAt
    |>.comp_contMDiffWithinAt p₀ (hb'.prodMk_space hL)
  have heq : D =ᶠ[𝓝[s] p₀]
      (fun p ↦ (ContinuousLinearMap.precomp ℝ (A p)).comp ((B p).comp (A p))) := by
    filter_upwards [hg
      ((trivializationAt E (TangentSpace I : M → Type _) (g p₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (g p₀))),
      hfn.continuousWithinAt
        ((trivializationAt F (TangentSpace J : N → Type _) (f p₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F (TangentSpace J : N → Type _) (f p₀)))] with y hy hfy
    dsimp only [D, A, B]
    have hyhom : g y ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) (g p₀)).baseSet := by
      simpa using hy
    have hfyhom : f y ∈ (trivializationAt (F →L[ℝ] ℝ)
        (fun z : N ↦ TangentSpace J z →L[ℝ] ℝ) (f p₀)).baseSet := by
      simpa using hfy
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, inTangentCoordinates,
      Function.comp_apply, ContinuousLinearMap.coe_comp,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hyhom, hfyhom,
      ite_true, Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Set.mem_univ,
      Trivial.trivialization_apply, Set.mem_preimage.1 hfy, ContinuousLinearMap.precomp_apply]
    simp only [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hfy,
      Trivialization.symmL_continuousLinearMapAt _ hfy]
  exact hsmooth.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hp₀)

/-- Pull back a family `b p` of bilinear forms on the tangent spaces `T_{f p} N`, depending on a
parameter `p` and `C^n` along `f` at `p₀`, along a family of linear maps
`L p : T_{g p} M → T_{f p} N` that is `C^n` at `p₀` in tangent coordinates. Read in the
trivialization of the bundle of bilinear forms on `T M` at `g p₀`, the resulting family of
bilinear forms `(v, w) ↦ b p (L p v, L p w)` on `T_{g p} M` is `C^n` at `p₀`.

For `g = id` this says that the pulled-back forms are a `C^n` section
(`Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates`). Other choices of `g`, such
as a projection `M × P → M`, give the joint regularity of pullbacks along families of maps. -/
theorem contMDiffAt_trivializationAt_bilinearForm_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {g : P → M} {f : P → N}
    {b : ∀ p : P, TangentSpace J (f p) →L[ℝ] TangentSpace J (f p) →L[ℝ] ℝ}
    {L : ∀ p : P, TangentSpace I (g p) →L[ℝ] TangentSpace J (f p)} {p₀ : P}
    (hg : ContinuousAt g p₀)
    (hb : ContMDiffAt IP (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p) (b p)) p₀)
    (hL : ContMDiffAt IP 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J g f L p₀) p₀) :
    ContMDiffAt IP 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun p ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
        ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2) p₀ :=
  contMDiffWithinAt_univ.mp <|
    contMDiffWithinAt_trivializationAt_bilinearForm_pullback (Set.mem_univ p₀)
      hg.continuousWithinAt hb.contMDiffWithinAt hL.contMDiffWithinAt

/-- Pull back a family `b x` of bilinear forms on the tangent spaces `T_{f x} N`, a `C^n` section
along `f` at `x₀`, along a family of linear maps `L x : T_x M → T_{f x} N` that is `C^n` at `x₀` in
tangent coordinates. The result, the family of bilinear forms `(v, w) ↦ b x (L x v, L x w)`, is a
`C^n` section at `x₀`. -/
theorem contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates {f : M → N}
    {b : ∀ x : M, TangentSpace J (f x) →L[ℝ] TangentSpace J (f x) →L[ℝ] ℝ}
    {L : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x)} {x₀ : M}
    (hb : ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f x) (b x)) x₀)
    (hL : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J id f L x₀) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (L x)).comp ((b x).comp (L x)))) x₀ :=
  (contMDiffAt_section_iff x₀).2 <|
    contMDiffAt_trivializationAt_bilinearForm_pullback (g := id) continuousAt_id hb hL

/-- The pullback of a family `b` of bilinear forms on the tangent spaces of `N` that is a `C^n`
section at `f x₀`, along a map `f` that is `C^(n+1)` at `x₀`, is a `C^n` section at `x₀`: the family
of bilinear forms `(v, w) ↦ b_{f x}(df_x v, df_x w)`. -/
theorem contMDiffAt_bilinearForm_pullback
    {b : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} {f : M → N} {x₀ : M}
    (hb : ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) y (b y)) (f x₀))
    (hf : ContMDiffAt I J (n + 1) f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
          ((b (f x)).comp (mfderiv I J f x)))) x₀ :=
  contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
    (hb.comp x₀ (hf.of_le le_self_add)) (hf.mfderiv_const le_rfl)

namespace RiemannianMetric

variable [FiniteDimensional ℝ E]

omit [IsManifold I 1 M] [IsManifold J 1 N] in
/-- Pull back a bare Riemannian metric along a map whose manifold derivative is injective at every
point. At `x`, the inner product is the target metric at `f x` evaluated on the two images under the
manifold derivative of `f`. -/
noncomputable def pullback (g : RiemannianMetric (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    RiemannianMetric (fun x : M ↦ TangentSpace I x) where
  inner x :=
    (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
      ((g.inner (f x)).comp (mfderiv I J f x))
  symm x v w := by
    simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] using
      g.symm (f x) (mfderiv I J f x v) (mfderiv I J f x w)
  pos x _ hv := g.pos (f x) _ ((map_ne_zero_iff (mfderiv I J f x) (hinj x)).2 hv)
  continuousAt x :=
    (g.continuousAt (f x)).comp_of_eq (mfderiv I J f x).continuous.continuousAt (map_zero _)
  isVonNBounded x := by
    -- TangentSpace deliberately has only its bundle topology; use the model norms while proving
    -- boundedness of the positive unit ball.
    let _ : NormedAddCommGroup (TangentSpace I x) := inferInstanceAs (NormedAddCommGroup E)
    let _ : NormedSpace ℝ (TangentSpace I x) := inferInstanceAs (NormedSpace ℝ E)
    let _ : NormedAddCommGroup (TangentSpace J (f x)) := inferInstanceAs (NormedAddCommGroup F)
    let _ : NormedSpace ℝ (TangentSpace J (f x)) := inferInstanceAs (NormedSpace ℝ F)
    let A : TangentSpace I x →L[ℝ] TangentSpace J (f x) := mfderiv I J f x
    obtain ⟨_, -, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (hinj x))
    -- The defining inequality is definitionally membership in the preimage above.
    exact NormedSpace.isVonNBounded_of_isBounded ℝ ((hK.isBounded_preimage
      ((NormedSpace.isVonNBounded_iff ℝ).mp (g.isVonNBounded (f x)))).subset fun _ hv ↦ hv)

omit [IsManifold I 1 M] [IsManifold J 1 N] in
/-- The pullback metric is obtained by applying the target metric to the two differentials. -/
@[simp]
theorem pullback_inner (g : RiemannianMetric (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (x : M) (v w : TangentSpace I x) :
    (g.pullback f hinj).inner x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by rfl

omit [IsManifold I 1 M] in
/-- Pulling a bare Riemannian metric back along the identity leaves it unchanged. -/
@[simp]
theorem pullback_id (g : RiemannianMetric (fun y : M ↦ TangentSpace I y))
    (hinj : ∀ x, Function.Injective (mfderiv I I id x)) :
    g.pullback id hinj = g := by
  ext x v w
  simp [mfderiv_id]

section Comp

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

omit [IsManifold I 1 M] [IsManifold J 1 N] in
/-- **Chain rule for the bare pullback metric.** At a point where `f` and `h` are differentiable,
the bare pullback metric `(h ∘ f)^* g` at `x` applies `g` at `h (f x)` to the images of the two
tangent vectors under `dh_{f x} ∘ df_x`. The intermediate manifold need not be
finite-dimensional. -/
theorem pullback_comp_inner_mfderiv
    (g : RiemannianMetric (fun z : P ↦ TangentSpace K z)) {h : N → P} {f : M → N} {x : M}
    (hh : MDifferentiableAt J K h (f x)) (hf : MDifferentiableAt I J f x)
    (hinj : ∀ z, Function.Injective (mfderiv I K (h ∘ f) z))
    (v w : TangentSpace I x) :
    (g.pullback (h ∘ f) hinj).inner x v w =
      g.inner (h (f x)) (mfderiv J K h (f x) (mfderiv I J f x v))
        (mfderiv J K h (f x) (mfderiv I J f x w)) := by
  rw [pullback_inner, mfderiv_comp x hh hf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply]

omit [IsManifold I 1 M] [IsManifold J 1 N] in
/-- For a composite map `h ∘ f`, the bare pullback metric `(h ∘ f)^* g` at `x` evaluates as
`h^* g` applied to the differential of `f` at `x`. -/
theorem pullback_comp_inner [FiniteDimensional ℝ F]
    (g : RiemannianMetric (fun z : P ↦ TangentSpace K z)) {h : N → P} {f : M → N} {x : M}
    (hh : MDifferentiableAt J K h (f x)) (hf : MDifferentiableAt I J f x)
    (hinjh : ∀ y, Function.Injective (mfderiv J K h y))
    (hinj : ∀ z, Function.Injective (mfderiv I K (h ∘ f) z))
    (v w : TangentSpace I x) :
    (g.pullback (h ∘ f) hinj).inner x v w =
      (g.pullback h hinjh).inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [pullback_comp_inner_mfderiv g hh hf, pullback_inner]

omit [IsManifold I 1 M] [IsManifold J 1 N] in
/-- Pulling a bare metric back along a composite is the same as pulling it back successively. -/
theorem pullback_comp [FiniteDimensional ℝ F]
    (g : RiemannianMetric (fun z : P ↦ TangentSpace K z)) (h : N → P) (f : M → N)
    (hh : MDifferentiable J K h) (hf : MDifferentiable I J f)
    (hinjh : ∀ y, Function.Injective (mfderiv J K h y))
    (hinjf : ∀ x, Function.Injective (mfderiv I J f x)) :
    g.pullback (h ∘ f)
        (fun x ↦ by
          rw [mfderiv_comp x (hh (f x)) (hf x)]
          exact (hinjh (f x)).comp (hinjf x)) =
      (g.pullback h hinjh).pullback f hinjf := by
  ext x v w
  simp [mfderiv_comp x (hh (f x)) (hf x)]

end Comp

end RiemannianMetric

namespace ContMDiffRiemannianMetric

/-- The pullback of a `C^n` Riemannian metric `g` along a map `f` that is `C^(n+1)` at `x₀`, the
family of bilinear forms `(v, w) ↦ g_{f x}(df_x v, df_x w)`, is a `C^n` section at `x₀`. -/
theorem contMDiffAt_pullback
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {f : M → N} {x₀ : M}
    (hf : ContMDiffAt I J (n + 1) f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
          ((g.inner (f x)).comp (mfderiv I J f x)))) x₀ :=
  contMDiffAt_bilinearForm_pullback (g.contMDiff (f x₀)) hf

open Function Set in
/-- Weighting the pullback of a `C^n` metric by a `C^n` scalar function gives a global
`C^n` section if the map is `C^(n+1)` on an open set containing the weight's topological
support. -/
theorem contMDiff_smul_pullback_of_tsupport
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    {f : M → N} {a : M → ℝ} {U : Set M} (ha : ContMDiff I 𝓘(ℝ) n a)
    (hU : IsOpen U) (haU : tsupport a ⊆ U) (hf : ContMDiffOn I J (n + 1) f U) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (a x • ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
          ((g.inner (f x)).comp (mfderiv I J f x))))) := by
  refine ha.contMDiffOn.smul_section_of_tsupport (F := E →L[ℝ] E →L[ℝ] ℝ)
    (s := fun x ↦ (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
      ((g.inner (f x)).comp (mfderiv I J f x))) hU haU fun x hx ↦ ?_
  exact (g.contMDiffAt_pullback (hf.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- **Joint regularity of pulled-back bilinear forms.** For a `C^n` Riemannian metric `g` and a
family of maps `Φ_t`, parametrised by a manifold and jointly `C^(n+1)` at `(t₀, x₀)`, the bilinear
forms `(v, w) ↦ g_{Φ_t x}(dΦ_t v, dΦ_t w)` are `C^n` jointly in `(t, x)` at `(t₀, x₀)`. -/
theorem contMDiffAt_uncurry_bilinearForm_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {Φ : P → M → N}
    {p₀ : P × M} (hΦ : ContMDiffAt (IP.prod I) J (n + 1) (Function.uncurry Φ) p₀) :
    ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun p : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((ContinuousLinearMap.precomp ℝ (mfderiv I J (Φ p.1) p.2)).comp
          ((g.inner (Φ p.1 p.2)).comp (mfderiv I J (Φ p.1) p.2)))) p₀ := by
  have hb := (g.contMDiff (Φ p₀.1 p₀.2)).comp p₀ (hΦ.of_le le_self_add)
  have hL := hΦ.mfderiv_right le_rfl
  exact contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd,
    contMDiffAt_trivializationAt_bilinearForm_pullback (g := Prod.snd)
      (f := fun p ↦ Φ p.1 p.2) (b := fun p ↦ g.inner (Φ p.1 p.2))
      (L := fun p ↦ mfderiv I J (Φ p.1) p.2) continuousAt_snd hb hL⟩

variable [FiniteDimensional ℝ E]

/-- Pull back a smooth Riemannian metric along a smooth immersion. At `x`, the inner product is
the target metric at `f x` evaluated on the two images under the manifold derivative of `f`.
Injectivity of the derivative makes this form positive definite. -/
noncomputable def pullback
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  let p := g.toRiemannianMetric.pullback f hinj
  ⟨p.inner, p.symm, p.pos, p.isVonNBounded, fun x ↦ g.contMDiffAt_pullback (hf x)⟩

/-- Pulling back a `C^n` metric commutes with forgetting regularity via `toRiemannianMetric`. -/
@[simp]
theorem toRiemannianMetric_pullback
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    (g.pullback f hf hinj).toRiemannianMetric = g.toRiemannianMetric.pullback f hinj := by rfl

/-- The pullback metric is obtained by applying the target metric to the two differentials. -/
@[simp]
theorem pullback_inner
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (x : M)
    (v w : TangentSpace I x) :
    (g.pullback f hf hinj).inner x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
  (rfl)

/-- The pullback metric at `x`, as a continuous bilinear form, is the pullback of the target form at
`f x` along the differential of `f`. -/
theorem pullback_inner_eq
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (x : M) :
    (g.pullback f hf hinj).inner x =
      (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
        ((g.inner (f x)).comp (mfderiv I J f x)) :=
  (rfl)

/-- A family of tangent vectors at `x` is orthonormal for the pullback metric
`g.pullback f hf hinj` if and only if its image under `mfderiv I J f x` is orthonormal for `g` at
`f x`. -/
theorem orthonormal_pullback_iff {ι : Type*} [DecidableEq ι]
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (x : M)
    (v : ι → TangentSpace I x) :
    (letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
       ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
     Orthonormal ℝ v) ↔
      ∀ i j, g.inner (f x) (mfderiv I J f x (v i)) (mfderiv I J f x (v j)) =
        if i = j then 1 else 0 := by
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  simp only [orthonormal_iff_ite, inner_riemannianBundle, pullback_inner]

/-- Pulling back the installed target metric computes its inner product on differentials. -/
theorem pullback_ofIsContMDiffRiemannianBundle_inner
    [RiemannianBundle (TangentSpace J : N → Type _)]
    [IsContMDiffRiemannianBundle J n F (TangentSpace J : N → Type _)]
    (f : M → N) (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (x : M)
    (v w : TangentSpace I x) :
    ((ofIsContMDiffRiemannianBundle (IB := J) (n := n) (F := F)
      (V := (TangentSpace J : N → Type _))).pullback f hf hinj).inner x v w =
      Inner.inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [pullback_inner, ofIsContMDiffRiemannianBundle_inner]
  -- The fiber inner product is defined by the installed Riemannian bundle's metric.
  rfl

/-- Pulling back along equal maps gives equal metrics, whatever the regularity and injectivity
proofs supplied. -/
theorem pullback_congr
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {f₁ f₂ : M → N}
    (h : f₁ = f₂) (hf₁ : ContMDiff I J (n + 1) f₁)
    (hinj₁ : ∀ x, Function.Injective (mfderiv I J f₁ x)) (hf₂ : ContMDiff I J (n + 1) f₂)
    (hinj₂ : ∀ x, Function.Injective (mfderiv I J f₂ x)) :
    g.pullback f₁ hf₁ hinj₁ = g.pullback f₂ hf₂ hinj₂ := by
  subst h
  rfl

/-- Pulling back along maps that agree near `x` gives the same inner product at `x`, whatever the
regularity and injectivity proofs supplied. This is the local form of `pullback_congr`. -/
theorem pullback_inner_congr_of_eventuallyEq
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {f₁ f₂ : M → N}
    {x : M} (h : f₁ =ᶠ[𝓝 x] f₂) (hf₁ : ContMDiff I J (n + 1) f₁)
    (hinj₁ : ∀ x, Function.Injective (mfderiv I J f₁ x)) (hf₂ : ContMDiff I J (n + 1) f₂)
    (hinj₂ : ∀ x, Function.Injective (mfderiv I J f₂ x)) :
    (g.pullback f₁ hf₁ hinj₁).inner x = (g.pullback f₂ hf₂ hinj₂).inner x := by
  ext v w
  rw [pullback_inner, pullback_inner, h.mfderiv_eq, h.eq_of_nhds]
  -- `EventuallyEq.mfderiv_eq` inserts `tangentSpaceCast`, which is the identity by definition.
  rfl

/-- The induced metrics of a family of immersions agree with `F_{t₀}^* g` outside `K` for `t` near
`t₀` when `F_t = F_{t₀}` outside a closed set `K` for `t` near `t₀`. -/
theorem eventually_forall_notMem_pullback_inner_eq
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {Φ : ℝ → M → N}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (Function.uncurry Φ))
    (hinj : ∀ t x, Function.Injective (mfderiv I J (Φ t) x)) {t₀ : ℝ} {K : Set M}
    (hK : IsClosed K) (hΦK : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, Φ t x = Φ t₀ x) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, (g.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t)).inner x =
      (g.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hinj t₀)).inner x := by
  filter_upwards [hΦK] with t ht x hx
  refine g.pullback_inner_congr_of_eventuallyEq ?_ _ _ _ _
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
  exact ht y hy

/-- Pulling a Riemannian metric back along the identity leaves it unchanged. -/
@[simp]
theorem pullback_id
    (g : ContMDiffRiemannianMetric I n E (fun y : M ↦ TangentSpace I y))
    (hf : ContMDiff I I (n + 1) id)
    (hinj : ∀ x, Function.Injective (mfderiv I I id x)) :
    g.pullback id hf hinj = g :=
  ext fun x v w ↦ congrArg (fun m ↦ m.inner x v w) (g.toRiemannianMetric.pullback_id hinj)

/-- **Joint regularity of induced metrics.** The metrics `F_t^* g` induced by a jointly
`C^(n+1)` family of immersions `F_t`, parametrised by a manifold, from a `C^n` metric `g` have
inner products that are `C^n` jointly in `(t, x)`. -/
theorem contMDiffAt_uncurry_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {Φ : P → M → N}
    (hΦ : ContMDiff (IP.prod I) J (n + 1) (Function.uncurry Φ))
    (hinj : ∀ t x, Function.Injective (mfderiv I J (Φ t) x)) (p₀ : P × M) :
    ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun p : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g.pullback (Φ p.1) (hΦ.curry_right (x := p.1)) (hinj p.1)).inner p.2)) p₀ :=
  -- The inner product of `pullback` is by definition the bilinear form of
  -- `contMDiffAt_uncurry_bilinearForm_pullback`. Global smoothness and injectivity are needed
  -- only to construct the metrics `F_t^* g`.
  g.contMDiffAt_uncurry_bilinearForm_pullback hΦ.contMDiffAt

/-- The inner products induced by a fixed `C^(n+1)` immersion inherit the joint `C^n`
regularity of a manifold-parametrised ambient metric along the image of the immersion. -/
theorem contMDiffAt_uncurry_pullback_metric
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {g : P → ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _)}
    {f : M → N} (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ y, Function.Injective (mfderiv I J f y)) {p₀ : P} (x : M)
    (hg : ContMDiffAt (IP.prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p : P × N ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (p₀, f x)) :
    ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun p : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        p.2 (((g p.1).pullback f hf hinj).inner p.2)) (p₀, x) := by
  have hs : ContMDiffAt (IP.prod I) I n (Prod.snd : P × M → M) (p₀, x) := contMDiffAt_snd
  have hpair : ContMDiffAt (IP.prod I) (IP.prod J) n
      (fun p : P × M ↦ (p.1, f p.2)) (p₀, x) :=
    contMDiffAt_fst.prodMk (((hf x).of_le le_self_add).comp (p₀, x) hs)
  have hL : ContMDiffAt (IP.prod I) 𝓘(ℝ, E →L[ℝ] F) n
      (inTangentCoordinates I J (Prod.snd : P × M → M) (f ∘ Prod.snd)
        (fun p ↦ mfderiv I J f p.2) (p₀, x)) (p₀, x) := by
    have heq :
        inTangentCoordinates I J (Prod.snd : P × M → M) (f ∘ Prod.snd)
          (fun p ↦ mfderiv I J f p.2) (p₀, x) =
          inTangentCoordinates I J id f (mfderiv I J f) x ∘ Prod.snd := by
      funext p
      simp only [inTangentCoordinates, Function.comp_apply, id_eq]
    rw [heq]
    exact ((hf x).mfderiv_const (m := n) le_rfl).comp (p₀, x) hs
  let L (p : P × M) := mfderiv I J f p.2
  let B (p : P × M) := (g p.1).inner (f p.2)
  let form (p : P × M) :=
    ((ContinuousLinearMap.precomp ℝ (L p)).comp ((B p).comp (L p)))
  have hb := hg.comp (p₀, x) hpair
  have ht := contMDiffAt_trivializationAt_bilinearForm_pullback
    (IP := IP.prod I) (I := I) (J := J) (g := Prod.snd) (f := f ∘ Prod.snd)
    (b := B) (L := L) (p₀ := (p₀, x)) hs.continuousAt hb hL
  have hform : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun p : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p.2
        (form p)) (p₀, x) :=
    contMDiffAt_totalSpace_iff.2 ⟨hs, ht⟩
  have hinner (p : P × M) : ((g p.1).pullback f hf hinj).inner p.2 = form p := by
    ext v w
    simp only [pullback_inner, form, L, B, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply]
  simpa only [hinner] using hform

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]

/-- For a composite map `h ∘ f`, the pullback metric `(h ∘ f)^* g` at `x` evaluates as `h^* g`
applied to the differential of `f` at `x`. -/
theorem pullback_comp_inner
    [FiniteDimensional ℝ F]
    (g : ContMDiffRiemannianMetric K n G (fun z : P ↦ TangentSpace K z))
    {h : N → P} {f : M → N} {x : M}
    (hh : ContMDiff J K (n + 1) h) (hf : MDifferentiableAt I J f x)
    (hhf : ContMDiff I K (n + 1) (h ∘ f))
    (hinjh : ∀ y, Function.Injective (mfderiv J K h y))
    (hinj : ∀ z, Function.Injective (mfderiv I K (h ∘ f) z))
    (v w : TangentSpace I x) :
    (g.pullback (h ∘ f) hhf hinj).inner x v w =
      (g.pullback h hh hinjh).inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
  g.toRiemannianMetric.pullback_comp_inner (hh.mdifferentiableAt (by simp)) hf hinjh hinj v w

/-- Pulling a metric back along a composite is the same as pulling it back successively. -/
theorem pullback_comp
    [FiniteDimensional ℝ F]
    (g : ContMDiffRiemannianMetric K n G (fun z : P ↦ TangentSpace K z))
    (h : N → P) (f : M → N)
    (hh : ContMDiff J K (n + 1) h) (hf : ContMDiff I J (n + 1) f)
    (hinjh : ∀ y, Function.Injective (mfderiv J K h y))
    (hinjf : ∀ x, Function.Injective (mfderiv I J f x)) :
    g.pullback (h ∘ f) (hh.comp hf)
        (fun x ↦ by
          rw [mfderiv_comp x (hh.mdifferentiableAt (by simp))
            (hf.mdifferentiableAt (by simp))]
          exact (hinjh (f x)).comp (hinjf x)) =
      (g.pullback h hh hinjh).pullback f hf hinjf :=
  ext fun x v w ↦ congrArg (fun m ↦ m.inner x v w)
    (g.toRiemannianMetric.pullback_comp h f (hh.mdifferentiable (by simp))
      (hf.mdifferentiable (by simp)) hinjh hinjf)

variable {g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)} {f : M → N}
  {hf : ContMDiff I J (n + 1) f} {hinj : ∀ x, Function.Injective (mfderiv I J f x)}

/-- Pulling back commutes with conformal rescaling: the pullback of `h g` is `(h ∘ f)` times the
pullback of `g`. -/
@[simp]
theorem pullback_rescale (h : N → ℝ) (hh : ContMDiff J 𝓘(ℝ) n h) (hh_pos : ∀ y, 0 < h y) :
    (g.rescale h hh hh_pos).pullback f hf hinj =
      (g.pullback f hf hinj).rescale (h ∘ f) (hh.comp (hf.of_le le_self_add))
        (fun x ↦ hh_pos (f x)) := by
  ext x v w
  simp

/-- The pullback of a metric conformal to `g` is conformal to the pullback of `g`. -/
theorem pullback_mem_conformalClass_pullback
    {g' : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)}
    (h : g' ∈ g.conformalClass) :
    g'.pullback f hf hinj ∈ (g.pullback f hf hinj).conformalClass := by
  obtain ⟨h, hh, hh_pos, rfl⟩ := mem_conformalClass_iff.1 h
  rw [pullback_rescale]
  exact rescale_mem_conformalClass _

/-- Along a map `f` with a `C^n` left inverse, for instance a `C^(n+1)` diffeomorphism, the
conformal class of the pullback of `g` is the pullback of the conformal class of `g`. -/
theorem conformalClass_pullback {f' : N → M} (hf' : ContMDiff J I n f')
    (hff' : Function.LeftInverse f' f) :
    (g.pullback f hf hinj).conformalClass = (·.pullback f hf hinj) '' g.conformalClass := by
  refine Set.Subset.antisymm ?_ ?_
  · intro _ hg
    obtain ⟨h, hh, hh_pos, rfl⟩ := mem_conformalClass_iff.1 hg
    refine ⟨g.rescale (h ∘ f') (hh.comp hf') (fun y ↦ hh_pos (f' y)),
      rescale_mem_conformalClass g, ?_⟩
    ext x v w
    simp [hff' x]
  · rintro _ ⟨g', hg', rfl⟩
    exact pullback_mem_conformalClass_pullback hg'


end ContMDiffRiemannianMetric

open scoped InnerProductSpace

/-- The metric of `M` is `C^n` when a `C^(n+1)` map from `M` into a manifold with a `C^n`
Riemannian metric preserves the inner products of the tangent spaces: it is the pullback of the
metric of the target. -/
theorem _root_.ContMDiff.isContMDiffRiemannianBundle_of_inner_mfderiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : ContMDiff I J (n + 1) f)
    (hiso : ∀ (x : M) (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
  -- The regularity witness is `Bundle.ContMDiffRiemannianMetric.contMDiffAt_pullback`.
  ⟨_, fun x ↦ (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := J) (n := n)
    (F := F) (V := fun y : N ↦ TangentSpace J y)).contMDiffAt_pullback (hf x),
    fun x v w ↦ by
      simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] using
        (hiso x v w).symm.trans
          (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner_eq_inner
            (IB := J) (n := n) (F := F) (V := fun y : N ↦ TangentSpace J y) (f x)
            (mfderiv I J f x v) (mfderiv I J f x w)).symm⟩

end Bundle
