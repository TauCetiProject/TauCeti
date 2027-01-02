/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Irreducible.Covering.Charts
public import TauCeti.Topology.Covering.Clopen
public import TauCeti.Topology.Covering.IsFiniteCover

/-!
# Irreducibility descends through arbitrary surjective coverings

A closed locally flat sphere lifts to a locally finite family upstairs.
An innermost compact filling restricts to a covering onto its image, including
at boundary points. Its boundary fibre is a singleton; connectedness of the
image forces one sheet everywhere. Composing the filling with the covering
is a closed embedding with the exact diskBoundaryInclusion equation.

The covering can be infinite-sheeted, nonregular, and noncompact. The theorem
uses neither a deck group nor compactness of the covering space. R3-like and
S3-like supplied coverings and finite covers reuse this same theorem.

Hatcher, Notes on Basic 3-Manifold Topology, Chapter 1 Section 1.1,
Proposition 1.6, printed pages 8–9, gives the smooth argument. The auxiliary
modules prove the locally flat extensions directly with native Schoenflies.
This is covering descent of irreducibility, not descent of primeness.
-/

public section

universe u

section

open Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- One subsingleton fibre makes a covering injective over a preconnected base. -/
theorem IsCoveringMap.injective_of_subsingleton_fiber [PreconnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) (x₀ : X) [Subsingleton (p ⁻¹' {x₀})] :
    Function.Injective p := by
  intro a b hab
  let e := (hp.nonempty_fiber_equiv (p a) x₀).some
  let a' : p ⁻¹' {p a} := ⟨a, rfl⟩
  let b' : p ⁻¹' {p a} := ⟨b, hab.symm⟩
  exact congrArg Subtype.val (e.injective (Subsingleton.elim (e a') (e b')))

end

section

open Set Topology Metric

variable {N M : Type u} [TopologicalSpace N] [TopologicalSpace M]

private theorem isLocalHomeomorph_restrict_innermost
    {p : N → M} (hp : IsCoveringMap p) {B : Set N} (hB : IsClosed B)
    [Nonempty B] [Nonempty (p '' B)]
    {f : C((TopCat.sphere 2 : TopCat.{u}), M)}
    (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f)
    {s : C((TopCat.sphere 2 : TopCat.{u}), N)} (hps : p ∘ s = f)
    (hfront : frontier B = range s) (honly : p ⁻¹' range f ∩ B = range s) :
    IsLocalHomeomorph (fun x : B => (⟨p x, x, x.property, rfl⟩ : p '' B)) := by
  have himage : p '' frontier B = range f := by rw [hfront, ← range_comp, hps]
  have hinner : ∀ x ∈ B, p x ∈ p '' frontier B → x ∈ frontier B := by
    intro x hx hpx
    rw [hfront]
    rw [himage] at hpx
    exact honly ▸ And.intro hpx hx
  apply isLocalHomeomorph_subtype_of_compatible_charts
    (p := p) (s := B) (t := p '' B) (fun x hx => ⟨x, hx, rfl⟩)
  intro x
  by_cases hx : x.val ∈ interior B
  · exact hp.isLocalHomeomorph.exists_compatible_chart_of_mem_interior hx
  · exact hp.exists_compatible_chart_of_mem_frontier hB hflat hps
      hfront hinner ⟨hB.closure_eq.symm ▸ x.property, hx⟩

private theorem injective_restrict_innermost [T2Space N] [T2Space M]
    {p : N → M} {B : Set N} [CompactSpace B] [PreconnectedSpace (p '' B)]
    {f : C((TopCat.sphere 2 : TopCat.{u}), M)} (hf : Function.Injective f)
    {s : C((TopCat.sphere 2 : TopCat.{u}), N)} (hps : p ∘ s = f)
    (honly : p ⁻¹' range f ∩ B = range s)
    (hq : IsLocalHomeomorph (fun x : B => (⟨p x, x, x.property, rfl⟩ : p '' B))) :
    Function.Injective (fun x : B => (⟨p x, x, x.property, rfl⟩ : p '' B)) := by
  let q : B → p '' B := fun x => ⟨p x, x, x.property, rfl⟩
  let a : (TopCat.sphere 2 : TopCat.{u}) := Classical.arbitrary _
  have hsa : s a ∈ B := (honly.symm ▸ mem_range_self a).2
  let y₀ : p '' B := ⟨p (s a), s a, hsa, rfl⟩
  have hpinj : InjOn p (range s) := by
    rintro x ⟨v, rfl⟩ y ⟨w, rfl⟩ hxy
    have heq : v = w := hf (by
      have hv : p (s v) = f v := congrFun hps v
      have hw : p (s w) = f w := congrFun hps w
      exact hv.symm.trans (hxy.trans hw))
    exact congrArg s heq
  have : Subsingleton (q ⁻¹' {y₀}) := ⟨by
    intro v w
    have hv : p v.val.val = p (s a) := congrArg Subtype.val v.property
    have hw : p w.val.val = p (s a) := congrArg Subtype.val w.property
    have hpa : p (s a) ∈ range f := ⟨a, (congrFun hps a).symm⟩
    have hvf : v.val.val ∈ p ⁻¹' range f := by
      change p v.val.val ∈ range f
      rw [hv]
      exact hpa
    have hwf : w.val.val ∈ p ⁻¹' range f := by
      change p w.val.val ∈ range f
      rw [hw]
      exact hpa
    exact Subtype.ext (Subtype.ext (hpinj (honly ▸ ⟨hvf, v.val.property⟩)
      (honly ▸ ⟨hwf, w.val.property⟩) (hv.trans hw.symm)))⟩
  have hcover : IsCoveringMap q := isLocalHomeomorph_iff_isCoveringMap.mp hq
  exact hcover.injective_of_subsingleton_fiber y₀

/-- A filling meeting exactly its boundary lift descends to an actual closed embedded disk. -/
theorem IsCoveringMap.isClosedEmbedding_descended_disk [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {p : N → M} (hp : IsCoveringMap p)
    {f : C((TopCat.sphere 2 : TopCat.{u}), M)}
    (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f)
    {s : C((TopCat.sphere 2 : TopCat.{u}), N)} (hps : p ∘ s = f)
    {b : C((TopCat.disk 3 : TopCat.{u}), N)} (hb : IsClosedEmbedding b)
    (hbdry : b.comp (TopCat.diskBoundaryInclusion 3).hom = s)
    (honly : p ⁻¹' range f ∩ range b = range s) : IsClosedEmbedding (p ∘ b) := by
  let : T2Space N := hp.t2Space
  have : CompactSpace (TopCat.disk 3 : TopCat.{u}) :=
    (Homeomorph.ulift : (TopCat.disk 3 : TopCat.{u}) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).symm.compactSpace
  have : PreconnectedSpace (TopCat.disk 3 : TopCat.{u}) := by
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
    exact (Homeomorph.ulift : (TopCat.disk 3 : TopCat.{u}) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).symm.surjective.denseRange.preconnectedSpace
        Homeomorph.ulift.symm.continuous
  let B := range b
  have hfront : frontier B = range s := by
    rw [hb.frontier_range_topCatDisk]
    exact congrArg range (funext (ContinuousMap.congr_fun hbdry))
  have hcompact : IsCompact B := isCompact_range b.continuous
  have : CompactSpace B := isCompact_iff_compactSpace.mp hcompact
  have : PreconnectedSpace (p '' B) :=
    Subtype.preconnectedSpace
      ((isPreconnected_range b.continuous).image p hp.continuous.continuousOn)
  have : Nonempty B := ⟨hb.isEmbedding.toHomeomorph (Classical.arbitrary _)⟩
  have : Nonempty (p '' B) := ⟨⟨p (Classical.arbitrary B), _,
    (Classical.arbitrary B).property, rfl⟩⟩
  let q : B → p '' B := fun x => ⟨p x, x, x.property, rfl⟩
  have hq : IsLocalHomeomorph q :=
    isLocalHomeomorph_restrict_innermost hp hb.isClosed_range hflat hps hfront honly
  have hqi := injective_restrict_innermost hflat.injective hps honly hq
  apply (hp.continuous.comp b.continuous).isClosedEmbedding
  intro v w hvw
  apply hb.injective
  have heq : q (hb.isEmbedding.toHomeomorph v) = q (hb.isEmbedding.toHomeomorph w) :=
    Subtype.ext hvw
  exact congrArg Subtype.val (hqi heq)

/-- Surjective covering maps descend the native sphere-bounds-a-ball condition. -/
theorem IsCoveringMap.isSphereBoundsBall [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hN : TauCeti.IsSphereBoundsBall N) : TauCeti.IsSphereBoundsBall M := by
  let : T2Space N := hp.t2Space
  rw [TauCeti.isSphereBoundsBall_iff]
  intro f hf hflat
  obtain ⟨s, b, hps, _, _, hb, hbdry, honly⟩ :=
    TauCeti.exists_innermost_lifted_disk hp hs hN f hf hflat
  refine ⟨⟨p ∘ b, hp.continuous.comp b.continuous⟩,
    hp.isClosedEmbedding_descended_disk hflat hps hb hbdry honly, ?_⟩
  ext a
  have hba : b ((TopCat.diskBoundaryInclusion 3).hom a) = s a :=
    ContinuousMap.congr_fun hbdry a
  have hsa : p (s a) = f a := congrFun hps a
  exact (congrArg p hba).trans hsa

end

section

open Set Topology Metric
open scoped Manifold

variable {N M : Type u} [TopologicalSpace N] [TopologicalSpace M] [T2Space M]

/-- Any supplied surjective cover homeomorphic to Euclidean three-space gives irreducibility. -/
theorem IsCoveringMap.isSphereBoundsBall_of_homeomorph_euclideanSpace
    {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (e : N ≃ₜ EuclideanSpace ℝ (Fin 3)) : TauCeti.IsSphereBoundsBall M := by
  let : T2Space N := e.symm.t2Space
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N := e.symm.chartedSpace
  exact hp.isSphereBoundsBall hs
    (e.symm.isSphereBoundsBall (TauCeti.isSphereBoundsBall_normedSpace _))

/-- Any supplied surjective cover homeomorphic to the standard three-sphere gives irreducibility. -/
theorem IsCoveringMap.isSphereBoundsBall_of_homeomorph_topCatSphere
    {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (e : N ≃ₜ (TopCat.sphere 3 : TopCat.{u})) : TauCeti.IsSphereBoundsBall M := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (TopCat.sphere 3 : TopCat.{u}) :=
    Homeomorph.ulift.symm.chartedSpace
  let : T2Space N := e.symm.t2Space
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N := e.symm.chartedSpace
  exact hp.isSphereBoundsBall hs
    (e.symm.isSphereBoundsBall (TauCeti.isSphereBoundsBall_topCatSphere 3))

/-- A finite cover specializes the same arbitrary-cover descent theorem. -/
theorem TauCeti.IsFiniteCover.isSphereBoundsBall
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {p : N → M} (hp : TauCeti.IsFiniteCover p) (hN : TauCeti.IsSphereBoundsBall N) :
    TauCeti.IsSphereBoundsBall M := hp.isCoveringMap.isSphereBoundsBall hp.surjective hN

/-- Descent through two supplied coverings keeps the native filling predicate at both stages. -/
theorem IsCoveringMap.isSphereBoundsBall_comp
    {L : Type u} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    {p : N → L} {q : L → M} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hps : Function.Surjective p) (hqs : Function.Surjective q)
    (hN : TauCeti.IsSphereBoundsBall N) : TauCeti.IsSphereBoundsBall M := by
  let : T2Space L := hq.t2Space
  exact hq.isSphereBoundsBall hqs (hp.isSphereBoundsBall hps hN)

/-- A homeomorphism of the base transports a supplied covering and its disk filling equation. -/
theorem IsCoveringMap.exists_disk_extension_homeomorph_comp
    {L : Type u} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hN : TauCeti.IsSphereBoundsBall N) (e : M ≃ₜ L)
    (f : C((TopCat.sphere 2 : TopCat.{u}), M))
    (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f) :
    ∃ g : C((TopCat.disk 3 : TopCat.{u}), L), IsClosedEmbedding g ∧
      g.comp (TopCat.diskBoundaryInclusion 3).hom = e.toContinuousMap.comp f := by
  obtain ⟨b, hb, hbdry⟩ :=
    (TauCeti.isSphereBoundsBall_iff M).mp (hp.isSphereBoundsBall hs hN) f
      (f.continuous.isClosedEmbedding hflat.injective) hflat
  refine ⟨e.toContinuousMap.comp b, e.isClosedEmbedding.comp hb, ?_⟩
  ext a
  exact congrArg e (ContinuousMap.congr_fun hbdry a)

end
