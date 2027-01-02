/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Irreducible.Covering.EmbeddedDisk
public import TauCeti.Geometry.Manifold.Irreducible.Covering.Lifts
public import TauCeti.Topology.Schoenflies.SphereBoundsBall
public import Mathlib.Data.Set.Card
public import TauCeti.Topology.Frontier

/-!
# Contained fillings and an innermost lifted disk

Native Schoenflies supplies fillings strictly inside an existing embedded disk.
Minimizing the finite number of lifted spheres meeting a compact filling gives
a disk whose only intersection with the full lifted sphere is its own boundary.
Every filling retains the exact original boundary parametrization.
-/

public section

universe u

section

open Set Topology Metric

namespace TauCeti

/-- A locally flat sphere contained in an open Euclidean three-ball has a filling in that ball. -/
theorem IsLocallyFlat.exists_isClosedEmbedding_disk_in_ball
    {f : C((TopCat.sphere 2 : TopCat.{u}), EuclideanSpace ℝ (Fin 3))}
    (hf : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f)
    {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hfrange : range f ⊆ ball c r) :
    ∃ g : C((TopCat.disk 3 : TopCat.{u}), EuclideanSpace ℝ (Fin 3)),
      IsClosedEmbedding g ∧ g.comp (TopCat.diskBoundaryInclusion 3).hom = f ∧
        range g ⊆ ball c r := by
  have : CompactSpace (TopCat.sphere 2 : TopCat.{u}) :=
    (Homeomorph.ulift : (TopCat.sphere 2 : TopCat.{u}) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).symm.compactSpace
  obtain ⟨g, hg, hboundary, hrange⟩ := hf.exists_isClosedEmbedding_disk_filledHull
  refine ⟨g, hg, hboundary, ?_⟩
  rw [hrange]
  exact (isCompact_range f.continuous).filledHull_subset_ball hfrange

end TauCeti

end

section

open Set Topology Metric

namespace TauCeti

/-- A locally flat sphere in an open embedded Euclidean three-ball has a filling contained
in that same open ball, with its original boundary parametrization. -/
theorem IsLocallyFlat.exists_isClosedEmbedding_disk_in_openBall_image
    {N : Type u} [TopologicalSpace N] [T2Space N]
    {e : C(ball (0 : EuclideanSpace ℝ (Fin 3)) 1, N)} (he : IsOpenEmbedding e)
    {f : C((TopCat.sphere 2 : TopCat.{u}), N)}
    (hf : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f)
    (hfrange : range f ⊆ range e) :
    ∃ g : C((TopCat.disk 3 : TopCat.{u}), N), IsClosedEmbedding g ∧
      g.comp (TopCat.diskBoundaryInclusion 3).hom = f ∧ range g ⊆ range e := by
  let φ := he.isEmbedding.toHomeomorph
  let fr : C((TopCat.sphere 2 : TopCat.{u}), range e) :=
    ⟨fun x => ⟨f x, hfrange (mem_range_self x)⟩, f.continuous.subtype_mk _⟩
  let f' := φ.symm.toContinuousMap.comp fr
  have hef : e ∘ f' = f := by
    funext x
    exact congrArg Subtype.val (φ.apply_symm_apply (fr x))
  have hf' : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f' := by
    apply IsLocallyFlat.of_isOpenEmbedding_comp he
    rwa [hef]
  let f₀ : C((TopCat.sphere 2 : TopCat.{u}), EuclideanSpace ℝ (Fin 3)) :=
    ⟨Subtype.val ∘ f', continuous_subtypeVal.comp f'.continuous⟩
  have hf₀ := hf'.isOpenEmbedding_comp (isOpen_ball.isOpenEmbedding_subtypeVal)
  obtain ⟨g₀, hg₀, hb₀, hr₀⟩ := hf₀.exists_isClosedEmbedding_disk_in_ball
    (show range f₀ ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 from by
      rintro y ⟨x, rfl⟩; exact (f' x).property)
  let g' : C((TopCat.disk 3 : TopCat.{u}), ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun x => ⟨g₀ x, hr₀ (mem_range_self x)⟩, g₀.continuous.subtype_mk _⟩
  have : CompactSpace (TopCat.disk 3 : TopCat.{u}) :=
    (Homeomorph.ulift : (TopCat.disk 3 : TopCat.{u}) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).symm.compactSpace
  refine ⟨e.comp g', (e.comp g').continuous.isClosedEmbedding ?_, ?_, ?_⟩
  · intro a b hab
    exact hg₀.injective (congrArg Subtype.val (he.injective hab))
  · ext s
    have hgs : g' ((TopCat.diskBoundaryInclusion 3).hom s) = f' s :=
      Subtype.ext (ContinuousMap.congr_fun hb₀ s)
    exact (congrArg e hgs).trans (congrFun hef s)
  · rintro y ⟨x, rfl⟩
    exact mem_range_self (g' x)

end TauCeti

end

section

open Set Topology Metric

/-- A locally flat sphere inside an embedded three-disk has a filling strictly in its interior. -/
theorem TauCeti.IsLocallyFlat.exists_isClosedEmbedding_disk_in_disk_interior
    {N : Type u} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {b : C((TopCat.disk 3 : TopCat.{u}), N)} (hb : IsClosedEmbedding b)
    {f : C((TopCat.sphere 2 : TopCat.{u}), N)}
    (hf : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f)
    (hfrange : range f ⊆ interior (range b)) :
    ∃ g : C((TopCat.disk 3 : TopCat.{u}), N), IsClosedEmbedding g ∧
      g.comp (TopCat.diskBoundaryInclusion 3).hom = f ∧
        range g ⊆ interior (range b) := by
  let inclusion : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun x => ⟨x.val, ball_subset_closedBall x.property⟩
  let diskHomeomorph : (TopCat.disk 3 : TopCat.{u}) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := Homeomorph.ulift
  have hinc : Continuous inclusion := continuous_subtypeVal.subtype_mk _
  let e : C(ball (0 : EuclideanSpace ℝ (Fin 3)) 1, N) :=
    ⟨b ∘ diskHomeomorph.symm ∘ inclusion,
      b.continuous.comp (diskHomeomorph.symm.continuous.comp hinc)⟩
  have he : IsOpenEmbedding e := hb.isEmbedding.isOpenEmbedding_topCatDisk_openBall
  have hrange : range e = interior (range b) := hb.isEmbedding.range_topCatDisk_openBall
  obtain ⟨g, hg, hbdry, hgrange⟩ :=
    hf.exists_isClosedEmbedding_disk_in_openBall_image he (hrange.symm ▸ hfrange)
  exact ⟨g, hg, hbdry, hrange ▸ hgrange⟩

end

section

open Set

variable {I X : Type*}

/-- A contained filling excluding one old boundary strictly decreases the finite meeting count. -/
theorem ncard_meeting_lt_of_subset {S : I → Set X} {B B' : Set X} {i : I}
    (hfinite : {j | (S j ∩ B).Nonempty}.Finite) (hsub : B' ⊆ B)
    (hi : (S i ∩ B).Nonempty) (hdis : Disjoint (S i) B') :
    {j | (S j ∩ B').Nonempty}.ncard < {j | (S j ∩ B).Nonempty}.ncard := by
  apply ncard_lt_ncard ⟨?_, ?_⟩ hfinite
  · rintro j ⟨x, hx, hxB⟩
    exact ⟨x, hx, hsub hxB⟩
  · intro h
    obtain ⟨x, hx, hxB'⟩ := h hi
    exact disjoint_left.mp hdis hx hxB'

/-- Finite compact meeting counts give an innermost filling, once contained fillings are
constructed geometrically for distinct boundaries meeting the old filling. -/
theorem exists_innermost_of_contained_fillings (S : I → Set X) (F : I → Set X → Prop)
    (hne : ∃ i B, F i B)
    (hboundary : ∀ i B, F i B → (S i ∩ B).Nonempty)
    (hfinite : ∀ i B, F i B → {j | (S j ∩ B).Nonempty}.Finite)
    (hcontained : ∀ i B, F i B → ∀ j, j ≠ i → (S j ∩ B).Nonempty →
      ∃ B', F j B' ∧ B' ⊆ B ∧ Disjoint (S i) B') :
    ∃ i B, F i B ∧ ∀ j, (S j ∩ B).Nonempty → j = i := by
  classical
  let P : ℕ → Prop := fun n => ∃ i B, F i B ∧ {j | (S j ∩ B).Nonempty}.ncard = n
  have hex : ∃ n, P n := by
    obtain ⟨i, B, hB⟩ := hne
    exact ⟨_, i, B, hB, rfl⟩
  obtain ⟨i, B, hB, hcount⟩ := Nat.find_spec hex
  refine ⟨i, B, hB, fun j hj => ?_⟩
  by_contra hji
  obtain ⟨B', hB', hsub, hdis⟩ := hcontained i B hB j hji hj
  have hlt := ncard_meeting_lt_of_subset (hfinite i B hB) hsub (hboundary i B hB) hdis
  have hmin := Nat.find_min' hex (show P {k | (S k ∩ B').Nonempty}.ncard from
    ⟨j, B', hB', rfl⟩)
  rw [hcount] at hlt
  exact (Nat.not_lt_of_ge hmin) hlt

end

section

open Set Topology Metric

namespace TauCeti

variable {N : Type u} [TopologicalSpace N]

/-- Witness data for a compact standard disk with an exactly parametrized boundary. -/
private def DiskFilling (s : C((TopCat.sphere 2 : TopCat.{u}), N)) (B : Set N) : Prop :=
  ∃ b : C((TopCat.disk 3 : TopCat.{u}), N), IsClosedEmbedding b ∧
    b.comp (TopCat.diskBoundaryInclusion 3).hom = s ∧ range b = B

private theorem DiskFilling.isCompact {s : C((TopCat.sphere 2 : TopCat.{u}), N)}
    {B : Set N} (h : DiskFilling s B) : IsCompact B := by
  have : CompactSpace (TopCat.disk 3 : TopCat.{u}) :=
    (Homeomorph.ulift : (TopCat.disk 3 : TopCat.{u}) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).symm.compactSpace
  obtain ⟨b, _, _, rfl⟩ := h
  exact isCompact_range b.continuous

private theorem DiskFilling.frontier_eq
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {s : C((TopCat.sphere 2 : TopCat.{u}), N)}
    {B : Set N} (h : DiskFilling s B) : frontier B = range s := by
  obtain ⟨b, hb, hbdry, rfl⟩ := h
  rw [hb.frontier_range_topCatDisk]
  exact congrArg range (funext (ContinuousMap.congr_fun hbdry))

private theorem DiskFilling.boundary_subset {s : C((TopCat.sphere 2 : TopCat.{u}), N)}
    {B : Set N} (h : DiskFilling s B) : range s ⊆ B := by
  obtain ⟨b, _, hbdry, rfl⟩ := h
  rintro y ⟨a, rfl⟩
  exact ⟨(TopCat.diskBoundaryInclusion 3).hom a, ContinuousMap.congr_fun hbdry a⟩

/-- A distinct disjoint lifted sphere meeting a filled ball has a strictly contained filling. -/
private theorem DiskFilling.contained [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {s t : C((TopCat.sphere 2 : TopCat.{u}), N)}
    {B : Set N} (h : DiskFilling s B) (ht : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ t)
    (hdis : Disjoint (range t) (range s)) (hmeet : (range t ∩ B).Nonempty) :
    ∃ B', DiskFilling t B' ∧ B' ⊆ B ∧ Disjoint (range s) B' := by
  have : PathConnectedSpace (TopCat.sphere 2 : TopCat.{u}) :=
    TauCeti.TopCat.pathConnectedSpace_sphere 1
  have havoid : Disjoint (range t) (frontier B) := h.frontier_eq.symm ▸ hdis
  have hsubB := (isPreconnected_range t.continuous).subset_of_disjoint_frontier havoid hmeet
  have hsub : range t ⊆ interior B := fun x hx =>
    (mem_interior_iff_notMem_frontier (hsubB hx)).mpr
      (fun hxf => disjoint_left.mp havoid hx hxf)
  have hfront := h.frontier_eq
  obtain ⟨b, hb, hbdry, hrange⟩ := h
  obtain ⟨b', hb', hbdry', hsub'⟩ :=
    ht.exists_isClosedEmbedding_disk_in_disk_interior hb (hrange.symm ▸ hsub)
  have hsub'' : range b' ⊆ interior B := hrange ▸ hsub'
  refine ⟨range b', ⟨b', hb', hbdry', rfl⟩, hsub''.trans interior_subset, ?_⟩
  apply disjoint_left.mpr
  intro x hx hxB
  have hxfront : x ∈ frontier B := hfront.symm ▸ hx
  exact hxfront.2 (hsub'' hxB)

/-- A locally finite family of pairwise disjoint lift spheres admits an innermost filling. -/
private theorem exists_innermost_filling [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {I : Type u} [Nonempty I]
    (s : I → C((TopCat.sphere 2 : TopCat.{u}), N))
    (hflat : ∀ i, IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ (s i))
    (hdis : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hfinite : LocallyFinite (fun i => range (s i)))
    (hfill : ∀ i, ∃ B, DiskFilling (s i) B) :
    ∃ i B, DiskFilling (s i) B ∧ ∀ j, (range (s j) ∩ B).Nonempty → j = i := by
  have : PathConnectedSpace (TopCat.sphere 2 : TopCat.{u}) :=
    TauCeti.TopCat.pathConnectedSpace_sphere 1
  apply exists_innermost_of_contained_fillings (fun i => range (s i))
    (fun i B => DiskFilling (s i) B)
  · obtain ⟨B, hB⟩ := hfill (Classical.arbitrary I)
    exact ⟨_, B, hB⟩
  · intro i B hB
    obtain ⟨a⟩ := (inferInstance : Nonempty (TopCat.sphere 2 : TopCat.{u}))
    exact ⟨s i a, mem_range_self a, hB.boundary_subset (mem_range_self a)⟩
  · intro i B hB
    exact hfinite.finite_nonempty_inter_compact hB.isCompact
  · intro i B hB j hji hj
    exact hB.contained (hflat j) (hdis hji) hj

/-- Choose an upstairs filling containing exactly one lifted component of the original sphere. -/
theorem exists_innermost_lifted_disk [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {M : Type u} [TopologicalSpace M]
    {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hN : IsSphereBoundsBall N) (f : C((TopCat.sphere 2 : TopCat.{u}), M))
    (hf : IsClosedEmbedding f) (hflat : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f) :
    ∃ (s : C((TopCat.sphere 2 : TopCat.{u}), N)) (b : C((TopCat.disk 3 : TopCat.{u}), N)),
      p ∘ s = f ∧ IsClosedEmbedding s ∧ IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ s ∧
      IsClosedEmbedding b ∧ b.comp (TopCat.diskBoundaryInclusion 3).hom = s ∧
      p ⁻¹' range f ∩ range b = range s := by
  obtain ⟨I, s, hne, _, hdis, hsp, hsflat, hsc, hsfinite, _⟩ :=
    exists_locallyFinite_sphere_lifts hp hs f hf hflat ∅ isCompact_empty
  have : Nonempty I := hne
  have hfill : ∀ i, ∃ B, DiskFilling (s i) B := by
    intro i
    obtain ⟨b, hb, hbdry⟩ :=
      (TauCeti.isSphereBoundsBall_iff N).mp hN (s i) (hsflat i).1 (hsflat i).2
    exact ⟨range b, b, hb, hbdry, rfl⟩
  obtain ⟨i, B, hB, hminimal⟩ :=
    exists_innermost_filling s (fun i => (hsflat i).2) hdis hsfinite hfill
  obtain ⟨b, hb, hbdry, hrange⟩ := hB
  refine ⟨s i, b, hsp i, (hsflat i).1, (hsflat i).2, hb, hbdry, ?_⟩
  ext x
  constructor
  · rintro ⟨hxp, hxb⟩
    obtain ⟨j, hxj⟩ := hsc x hxp
    have hji : j = i := hminimal j ⟨x, hxj, hrange ▸ hxb⟩
    simpa only [hji] using hxj
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · change p ((s i) a) ∈ range f
      have heq : p ((s i) a) = f a := congrFun (hsp i) a
      rw [heq]
      exact mem_range_self a
    · exact ⟨(TopCat.diskBoundaryInclusion 3).hom a, ContinuousMap.congr_fun hbdry a⟩

end TauCeti

end
