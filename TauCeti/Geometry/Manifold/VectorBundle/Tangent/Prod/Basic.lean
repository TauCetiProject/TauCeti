/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Trivialization

/-!
# Tangent trivializations of product manifolds

In the canonical tangent trivialization over a product chart, both the change of coordinates
and the trivialization itself act componentwise.

## Main results

* `TauCeti.Manifold.tangentCoordChange_prod`: the tangent coordinate change of a product is the
  product of the tangent coordinate changes of the factors.
* `TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt`: the inverse tangent-bundle
  trivialization of a product is the product of those of the factors, and
  `TauCeti.Manifold.symmL_trivializationAt_prod_model_space` shows that on `M × G` with `G` a
  model space with corners it depends on neither `G`-coordinate. Consequently the inverse of an
  extended product chart differentiates componentwise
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

/-- On a product `M × G` with a model space with corners `G`, the inverse tangent trivialization
depends only on the first coordinates of the chart centre and evaluation point. Both sides vanish
when the evaluation point lies outside the chart source. -/
theorem symmL_trivializationAt_prod_model_space [IsManifold I 1 M] {p q : M × G}
    (s s' : G) (v : E × F) :
    (trivializationAt (E × F) (TangentSpace (I.prod J)) p).symmL 𝕜 q v =
      (trivializationAt (E × F) (TangentSpace (I.prod J)) (p.1, s)).symmL 𝕜 (q.1, s') v := by
  classical
  have hsource (a b : M × G) :
      b ∈ (chartAt (ModelProd H G) a).source ↔ b.1 ∈ (chartAt H a.1).source := by
    simp only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, Set.mem_prod,
      chartAt_self_eq, OpenPartialHomeomorph.refl_source, Set.mem_univ, and_true]
  have hcoord (a b : M × G) (hb : b.1 ∈ (chartAt H a.1).source) :
      tangentCoordChange (I.prod J) a b b =
        (tangentCoordChange I a.1 b.1 b.1).prodMap (ContinuousLinearMap.id 𝕜 F) := by
    have ha : b ∈ (extChartAt (I.prod J) a).source := by
      rw [extChartAt_source]
      exact (hsource a b).2 hb
    have hmodel : tangentCoordChange J a.2 b.2 b.2 = ContinuousLinearMap.id 𝕜 F :=
      tangentBundleCore_coordChange_model_space (I := J) a.2 b.2 b.2
    rw [tangentCoordChange_prod ⟨ha, mem_extChartAt_source b⟩, hmodel]
  simp only [symmL_trivializationAt_eq_ite, hsource]
  split_ifs with hq
  · exact congrArg (fun L : E × F →L[𝕜] E × F ↦ L v)
      ((hcoord p q hq).trans (hcoord (p.1, s) (q.1, s') hq).symm)
  · rfl

end TauCeti.Manifold
