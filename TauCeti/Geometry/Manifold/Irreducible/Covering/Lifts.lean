/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.Sections
public import TauCeti.Geometry.Manifold.LocallyFlat.Covering
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Category.TopCat.Sphere

/-!
# Locally finite lifts of embedded spheres

The native simply connected lifting API gives all closed locally flat sphere lifts.
Their images are pairwise disjoint and locally finite, so only finitely many meet
a chosen compact set. No regularity or finite-fibre hypothesis is used.
-/

public section

universe u

section

open Set Topology

variable {A E X : Type u} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F'] [Zero F']

/-- Lifted copies of a closed simply connected embedded space form a locally finite family. -/
theorem exists_locallyFinite_locallyFlat_lifts
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) (f : C(A, X)) (hf : IsClosedEmbedding f)
    (hflat : TauCeti.IsLocallyFlat F F' f) (a₀ : A) (K : Set E) (hK : IsCompact K) :
    ∃ (ι : Type u) (g : ι → C(A, E)),
      Function.Injective g ∧ (∀ i, p ∘ g i = f) ∧
      (∀ i, IsClosedEmbedding (g i) ∧ TauCeti.IsLocallyFlat F F' (g i)) ∧
      (∀ y : E, p y ∈ range f → ∃ i, y ∈ range (g i)) ∧
      LocallyFinite (fun i => range (g i)) ∧ {i | (range (g i) ∩ K).Nonempty}.Finite := by
  classical
  let e := hf.isEmbedding.toHomeomorph
  let q : (p ⁻¹' range f) → A := e.symm ∘ (range f).restrictPreimage p
  have hq : IsCoveringMap q := (hp.restrictPreimage (range f)).homeomorph_comp e.symm
  obtain ⟨s, hsa, hsp, hsi, hsc, hsl⟩ := hq.exists_locallyFinite_sections a₀
  let g : (q ⁻¹' {a₀}) → C(A, E) := fun i =>
    ⟨Subtype.val ∘ s i, continuous_subtypeVal.comp (s i).continuous⟩
  have hginj : Function.Injective g := by
    intro i j hij
    apply hsi
    ext a
    exact ContinuousMap.congr_fun hij a
  have hgp : ∀ i, p ∘ g i = f := by
    intro i
    funext a
    have h := congrFun (hsp i) a
    change e.symm ((range f).restrictPreimage p (s i a)) = a at h
    have h' := congrArg Subtype.val (congrArg e h)
    simpa [g, e] using h'
  have hclosed : IsClosed (p ⁻¹' range f) := hf.isClosed_range.preimage hp.continuous
  have hgemb : ∀ i, IsClosedEmbedding (g i) := fun i =>
    hclosed.isClosedEmbedding_subtypeVal.comp (hq.isClosedEmbedding_section (s i) (hsp i))
  have hgc : ∀ y : E, p y ∈ range f → ∃ i, y ∈ range (g i) := by
    intro y hy
    obtain ⟨i, a, ha⟩ := hsc ⟨y, hy⟩
    exact ⟨i, a, congrArg Subtype.val ha⟩
  have hgl := hsl.image_isClosedEmbedding hclosed.isClosedEmbedding_subtypeVal
  have hgl' : LocallyFinite (fun i => range (g i)) := by
    simpa only [g, ContinuousMap.coe_mk, range_comp] using hgl
  have hgflat : ∀ i, TauCeti.IsLocallyFlat F F' (g i) := by
    intro i
    apply TauCeti.IsLocallyFlat.of_isLocalHomeomorph_comp hp.isLocalHomeomorph (hgemb i).continuous
    rwa [hgp i]
  exact ⟨q ⁻¹' {a₀}, g, hginj, hgp, fun i => ⟨hgemb i, hgflat i⟩, hgc, hgl',
    hgl'.finite_nonempty_inter_compact hK⟩

end

section

open Set Topology

private theorem sphereSimplyConnected : SimplyConnectedSpace (TopCat.sphere 2 : TopCat.{u}) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact (Homeomorph.ulift : (TopCat.sphere 2 : TopCat.{u}) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).toHomotopyEquiv.simplyConnectedSpace

private theorem sphereLocallyPathConnected :
    LocallyPathConnectedSpace (TopCat.sphere 2 : TopCat.{u}) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact (Homeomorph.ulift : (TopCat.sphere 2 : TopCat.{u}) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).symm.locallyPathConnectedSpace

private theorem sphereNonempty : Nonempty (TopCat.sphere 2 : TopCat.{u}) := by
  change Nonempty (ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  infer_instance

/-- All lifts of an embedded locally flat two-sphere form a locally finite family. -/
theorem exists_locallyFinite_sphere_lifts {E X : Type u} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (f : C((TopCat.sphere 2 : TopCat.{u}), X))
    (hf : IsClosedEmbedding f) (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f)
    (K : Set E) (hK : IsCompact K) :
    ∃ (ι : Type u) (g : ι → C((TopCat.sphere 2 : TopCat.{u}), E)),
      Nonempty ι ∧ Function.Injective g ∧
      (Pairwise fun i j => Disjoint (range (g i)) (range (g j))) ∧
      (∀ i, p ∘ g i = f) ∧
      (∀ i, IsClosedEmbedding (g i) ∧
        TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ (g i)) ∧
      (∀ y : E, p y ∈ range f → ∃ i, y ∈ range (g i)) ∧
      LocallyFinite (fun i => range (g i)) ∧ {i | (range (g i) ∩ K).Nonempty}.Finite := by
  classical
  have : SimplyConnectedSpace (TopCat.sphere 2 : TopCat.{u}) := sphereSimplyConnected
  have : LocallyPathConnectedSpace (TopCat.sphere 2 : TopCat.{u}) := sphereLocallyPathConnected
  have : Nonempty (TopCat.sphere 2 : TopCat.{u}) := sphereNonempty
  let a : TopCat.sphere 2 := Classical.arbitrary _
  obtain ⟨ι, g, hginj, hgp, hgflat, hgc, hgl, hgf⟩ :=
    exists_locallyFinite_locallyFlat_lifts hp f hf hflat a K hK
  obtain ⟨y, hy⟩ := hs (f a)
  obtain ⟨i, hi⟩ := hgc y (hy ▸ mem_range_self a)
  have hdis : Pairwise fun i j => Disjoint (range (g i)) (range (g j)) := by
    intro i j hij
    apply disjoint_iff_inter_eq_empty.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro hm
    exact hij (hginj (lifts_eq_of_range_inter hp hf.injective (hgp i) (hgp j) hm))
  exact ⟨ι, g, ⟨i⟩, hginj, hdis, hgp, hgflat, hgc, hgl, hgf⟩

end
