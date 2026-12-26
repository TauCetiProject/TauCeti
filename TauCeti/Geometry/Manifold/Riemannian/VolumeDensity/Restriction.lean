/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# Relative volume density under pullback and restriction

Transporting two metrics through a tangent-space linear equivalence preserves their relative
volume density. In particular, pulling back by a map whose differential is bijective preserves
the density, as does restricting both metrics to an open submanifold or a closed time interval.
For the restricted metric on an open submanifold, the Riemannian volume of a measurable set
equals the ambient volume of its image. For the scoped instance metric on an open submanifold `U`,
the inclusion carries the Riemannian volume of `U` to the ambient volume restricted to `U`
(`TauCeti.riemannianVolume_map_subtypeVal`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n n' : ℕ∞ω}

section Transport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- Pulling back both metrics preserves their relative volume density wherever the differential
is surjective as well as injective. -/
theorem relativeVolumeDensity_pullback
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (g' : ContMDiffRiemannianMetric J n' F (fun y : N ↦ TangentSpace J y))
    (f : M → N) (hf : ContMDiff I J (n + 1) f) (hf' : ContMDiff I J (n' + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) (hsurj : Function.Surjective (mfderiv I J f x)) :
    relativeVolumeDensity (g.pullback f hf hinj) (g'.pullback f hf' hinj) x =
      relativeVolumeDensity g g' (f x) := by
  let e := LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap ⟨hinj x, hsurj⟩
  exact relativeVolumeDensity_eq_of_linearEquiv _ _ g g' e
    (g.pullback_inner f hf hinj x) (g'.pullback_inner f hf' hinj x)

/-- In equal dimensions, pulling back both metrics along an immersion preserves their relative
volume density. -/
theorem relativeVolumeDensity_pullback_of_finrank_eq
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (g' : ContMDiffRiemannianMetric J n' F (fun y : N ↦ TangentSpace J y))
    (f : M → N) (hf : ContMDiff I J (n + 1) f) (hf' : ContMDiff I J (n' + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (x : M) :
    relativeVolumeDensity (g.pullback f hf hinj) (g'.pullback f hf' hinj) x =
      relativeVolumeDensity g g' (f x) := by
  -- Tangent spaces have the model's linear structure; stating the dimension argument on the
  -- models avoids asking instance synthesis to unfold the tangent-space type synonym.
  have hsurj : Function.Surjective (mfderiv I J f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := E) (V₂ := F) (f := (mfderiv I J f x).toLinearMap) hdim).1 (hinj x)
  exact relativeVolumeDensity_pullback g g' f hf hf' hinj x hsurj

end Transport

/-- Restricting both metrics to an open submanifold preserves their relative volume density. -/
@[simp]
theorem relativeVolumeDensity_restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x))
    (U : TopologicalSpace.Opens M) (x : U) :
    relativeVolumeDensity (g.restrictOpenTangentSpace U) (g'.restrictOpenTangentSpace U) x =
      relativeVolumeDensity g g' x.val := by
  rw [restrictOpenTangentSpace_eq_pullback, restrictOpenTangentSpace_eq_pullback]
  apply relativeVolumeDensity_pullback
  rw [TauCeti.Manifold.mfderiv_subtype_val]
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).surjective

/-- Restricting both metrics to a closed time interval preserves their relative volume density,
including at the endpoints. -/
@[simp]
theorem relativeVolumeDensity_restrictIcc {a b : ℝ} [Fact (a < b)]
    (g : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) n (E × ℝ)
      (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) p))
    (g' : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) n' (E × ℝ)
      (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) p)) (p : M × Set.Icc a b) :
    relativeVolumeDensity (g.restrictIcc a b) (g'.restrictIcc a b) p =
      relativeVolumeDensity g g' (p.1, p.2) := by
  rw [restrictIcc_eq_pullback, restrictIcc_eq_pullback]
  exact relativeVolumeDensity_pullback g g' _ _ _ _ p
    (TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_subtypeVal_Icc p).surjective

section Measure

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Riemannian volume on an open submanifold with its restricted metric is ambient
Riemannian volume pulled back along the inclusion. -/
theorem riemannianVolume_restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    letI gU := g.restrictOpenTangentSpace U
    letI : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    riemannianVolume I U = (riemannianVolume I M).comap (Subtype.val : U → M) := by
  let gU := g.restrictOpenTangentSpace U
  let : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hi := MeasurableEmbedding.subtypeVal U.isOpen.measurableSet
  refine Measure.ext fun s hs ↦ ?_
  have h_image := riemannianVolume_image_of_inner_mfderiv hs hi.injective.injOn
    (fun x _ v w ↦ by
      rw [inner_riemannianBundle g, inner_riemannianBundle gU]
      simp only [gU, restrictOpenTangentSpace_inner, Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe])
    rfl
  exact h_image.symm.trans (hi.comap_apply _ s).symm

end Measure

end Bundle.ContMDiffRiemannianMetric

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

open scoped TauCeti in
/-- The inclusion of an open submanifold `U` with the inherited metric carries its Riemannian volume
to the ambient Riemannian volume restricted to `U`. -/
theorem riemannianVolume_map_subtypeVal (U : Opens M) :
    (riemannianVolume I U).map (Subtype.val : U → M) =
      (riemannianVolume I M).restrict (U : Set M) := by
  rw [(IsLocalRiemannianIsometry.subtype_val (I := I) U).riemannianVolume_map_eq_restrict_range
    Subtype.val_injective, Subtype.range_val]

/-- A measurable set in an open submanifold with the restricted metric has the same
Riemannian volume as its image in the ambient manifold. -/
theorem riemannianVolume_preimage_restrictOpenTangentSpace
    (V : Opens M) {s : Set V} (hs : MeasurableSet s) :
    letI : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := 0) (F := E) (V := fun x : M ↦ TangentSpace I x)
    riemannianVolume I (WithMetric (g.restrictOpenTangentSpace V))
      (WithMetric.ofWithMetric ⁻¹' s) = riemannianVolume I M (Subtype.val '' s) := by
  let : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := 0) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hg : g.toRiemannianMetric = RiemannianBundle.g :=
    ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle
  have hμ := riemannianVolume_eq_of_riemannianBundle_eq (I := I) (M := M) ⟨g.toRiemannianMetric⟩
    (congrArg RiemannianBundle.mk hg)
    (instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric)
  let gV := g.restrictOpenTangentSpace V
  have hmeasure := (WithMetric.measurePreserving_ofWithMetric gV).measure_preimage
    hs.nullMeasurableSet
  have hcomap := (g.riemannianVolume_restrictOpenTangentSpace V).trans
    (congrArg (Measure.comap (Subtype.val : V → M)) hμ)
  exact hmeasure.trans ((congrArg (fun ν : Measure V ↦ ν s) hcomap).trans
    ((MeasurableEmbedding.subtypeVal V.isOpen.measurableSet).comap_apply (riemannianVolume I M) s))

end TauCeti
