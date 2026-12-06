/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Tangent trivializations of product manifolds

In the canonical tangent trivialization over a product chart, both the change of coordinates
and the trivialization itself act componentwise.

## Main results

* `TauCeti.Manifold.tangentCoordChange_prod`: the tangent coordinate change of a product is the
  product of the tangent coordinate changes of the factors.
* `TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt`: the inverse tangent-bundle
  trivialization of a product is the product of those of the factors, and
  `TauCeti.Manifold.symmL_trivializationAt_prod_model_space` shows that on `M × F` with `F` a
  normed space it depends on neither `F`-coordinate. Consequently the inverse of an extended
  product chart differentiates componentwise
  (`TauCeti.Manifold.mfderivWithin_extChartAt_prod_symm_apply`).
* `TauCeti.Manifold.continuousLinearMapAt_trivializationAt_prod`: the forward tangent
  trivialization also acts factor by factor.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold Set
open scoped Manifold

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]

/-- A point in the product chart lies in the base sets of both factor tangent
trivializations. -/
theorem mem_baseSet_trivializationAt_factors [IsManifold I 1 M] [IsManifold J 1 N]
    {p q : M × N} (hq : q ∈ (chartAt (ModelProd H G) p).source) :
    q.1 ∈ (trivializationAt E (TangentSpace I) p.1).baseSet ∧
      q.2 ∈ (trivializationAt F (TangentSpace J) p.2).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet, prodChartedSpace_chartAt,
    OpenPartialHomeomorph.prod_source, mem_prod] using hq

/-- On the common domain of two product charts, the tangent coordinate change of a product
manifold is the product of the tangent coordinate changes of the factors. -/
theorem tangentCoordChange_prod [IsManifold I 1 M] [IsManifold J 1 N] {p q z : M × N}
    (hz : z ∈ (extChartAt (I.prod J) p).source ∩ (extChartAt (I.prod J) q).source) :
    tangentCoordChange (I.prod J) p q z =
      (tangentCoordChange I p.1 q.1 z.1).prodMap (tangentCoordChange J p.2 q.2 z.2) := by
  simp only [extChartAt_prod, PartialEquiv.prod_source, Set.mem_inter_iff,
    Set.mem_prod] at hz
  have h₁ := hasFDerivWithinAt_tangentCoordChange (I := I) (x := p.1) (y := q.1) (z := z.1)
    ⟨hz.1.1, hz.2.1⟩
  have h₂ := hasFDerivWithinAt_tangentCoordChange (I := J) (x := p.2) (y := q.2) (z := z.2)
    ⟨hz.1.2, hz.2.2⟩
  have h := HasFDerivWithinAt.prodMap (s := range I ×ˢ range J)
    (p := (extChartAt I p.1 z.1, extChartAt J p.2 z.2))
    (h₁.mono (fst_image_prod_subset _ _)) (h₂.mono (snd_image_prod_subset _ _))
  rw [tangentCoordChange_def, extChartAt_prod, extChartAt_prod, ModelWithCorners.range_prod]
  exact h.fderivWithin ((I.uniqueDiffOn.prod J.uniqueDiffOn) _
    ⟨mem_range_self _, mem_range_self _⟩)

/-- Over the domain of the chart at `p`, the inverse of the canonical tangent-bundle
trivialization of a product manifold at `p` is the product of the inverse trivializations of the
factors. -/
theorem tangentSpaceProdEquiv_symmL_trivializationAt [IsManifold I 1 M] [IsManifold J 1 N]
    {p q : M × N} (hq : q ∈ (chartAt (ModelProd H G) p).source) (v : E × F) :
    tangentSpaceProdEquiv q
        ((trivializationAt (E × F) (TangentSpace (I.prod J)) p).symmL 𝕜 q v) =
      ((trivializationAt E (TangentSpace I) p.1).symmL 𝕜 q.1 v.1,
        (trivializationAt F (TangentSpace J) p.2).symmL 𝕜 q.2 v.2) := by
  have hq' : q.1 ∈ (chartAt H p.1).source ∧ q.2 ∈ (chartAt G p.2).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using hq
  rw [TangentBundle.symmL_trivializationAt_eq_core hq,
    TangentBundle.symmL_trivializationAt_eq_core hq'.1,
    TangentBundle.symmL_trivializationAt_eq_core hq'.2, tangentSpaceProdEquiv_apply]
  have h := tangentCoordChange_prod (I := I) (J := J) (p := p) (q := q) (z := q)
    ⟨by simpa [extChartAt_source] using hq, by simp⟩
  exact congrArg (fun L : E × F →L[𝕜] E × F ↦ L v) h

/-- On the product chart at `p`, the coordinates of a tangent vector are the factor coordinates. -/
theorem continuousLinearMapAt_trivializationAt_prod [IsManifold I 1 M] [IsManifold J 1 N]
    {p q : M × N}
    (hq : q ∈ (chartAt (ModelProd H G) p).source) (v : TangentSpace (I.prod J) q) :
    (trivializationAt (E × F) (TangentSpace (I.prod J)) p).continuousLinearMapAt 𝕜 q v =
      ((trivializationAt E (TangentSpace I) p.1).continuousLinearMapAt 𝕜 q.1
          (tangentSpaceProdEquiv q v).1,
        (trivializationAt F (TangentSpace J) p.2).continuousLinearMapAt 𝕜 q.2
          (tangentSpaceProdEquiv q v).2) := by
  obtain ⟨hq₁, hq₂⟩ := mem_baseSet_trivializationAt_factors (I := I) (J := J) hq
  have hb : q ∈ (trivializationAt (E × F) (TangentSpace (I.prod J)) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have h := tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := J) hq
    ((trivializationAt (E × F) (TangentSpace (I.prod J)) p).continuousLinearMapAt 𝕜 q v)
  rw [Trivialization.symmL_continuousLinearMapAt _ hb] at h
  refine Prod.ext ?_ ?_
  · rw [congrArg Prod.fst h, Trivialization.continuousLinearMapAt_symmL _ hq₁]
  · rw [congrArg Prod.snd h, Trivialization.continuousLinearMapAt_symmL _ hq₂]

/-- **The inverse of a product chart differentiates componentwise.** At a point `x` of the target
of the extended chart of `M × N` at `a`, the derivative of its inverse, within the model range,
applies the derivatives of the inverses of the charts of the factors to the components of a
vector. -/
theorem mfderivWithin_extChartAt_prod_symm_apply [IsManifold I 1 M] [IsManifold J 1 N]
    {a : M × N} {x : E × F} (hx : x ∈ (extChartAt (I.prod J) a).target) (u : E × F) :
    mfderivWithin 𝓘(𝕜, E × F) (I.prod J) (extChartAt (I.prod J) a).symm (range (I.prod J)) x u =
      (mfderivWithin 𝓘(𝕜, E) I (extChartAt I a.1).symm (range I) x.1 u.1,
        mfderivWithin 𝓘(𝕜, F) J (extChartAt J a.2).symm (range J) x.2 u.2) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (extChartAt (I.prod J) a).source, extChartAt (I.prod J) a z = x :=
    ⟨_, (extChartAt (I.prod J) a).map_target hx, (extChartAt (I.prod J) a).right_inv hx⟩
  have hz' : z ∈ (chartAt (ModelProd H G) a).source := by
    rwa [← extChartAt_source (I := I.prod J)]
  have hz₁ : z.1 ∈ (chartAt H a.1).source ∧ z.2 ∈ (chartAt G a.2).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using hz'
  rw [← TangentBundle.symmL_trivializationAt hz', extChartAt_prod_apply,
    ← TangentBundle.symmL_trivializationAt hz₁.1, ← TangentBundle.symmL_trivializationAt hz₁.2]
  exact (tangentSpaceProdEquiv_apply (I := I) (J := J) z _).symm.trans
    (tangentSpaceProdEquiv_symmL_trivializationAt hz' u)

/-- On a product `M × F` with a normed space `F`, the inverse of the canonical tangent-bundle
trivialization at `p`, over a point `q`, depends neither on the `F`-coordinate of `p` nor on that
of `q`. Both sides vanish when `q` lies outside the domain of the chart at `p`. -/
theorem symmL_trivializationAt_prod_model_space [IsManifold I 1 M] {p q : M × F}
    (s s' : F) (v : E × F) :
    (trivializationAt (E × F) (TangentSpace (I.prod 𝓘(𝕜, F))) p).symmL 𝕜 q v =
      (trivializationAt (E × F) (TangentSpace (I.prod 𝓘(𝕜, F))) (p.1, s)).symmL 𝕜 (q.1, s') v := by
  by_cases hq : q.1 ∈ (chartAt H p.1).source
  swap
  · rw [Trivialization.symmL_apply_of_notMem _ (by simpa using hq),
      Trivialization.symmL_apply_of_notMem _ (by simpa using hq)]
    rfl
  have hq₁ : q ∈ (chartAt (ModelProd H F) p).source := by simpa using hq
  have hq₂ : (q.1, s') ∈ (chartAt (ModelProd H F) (p.1, s)).source := by simpa using hq
  have h₁ := tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(𝕜, F)) hq₁ v
  have h₂ := tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(𝕜, F)) hq₂ v
  rw [tangentSpaceProdEquiv_apply] at h₁ h₂
  simp only [TangentBundle.symmL_model_space] at h₁ h₂
  exact h₁.trans h₂.symm

end TauCeti.Manifold
