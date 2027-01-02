/-
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors, The Tau Ceti contributors
-/
module

public import TauCeti.Topology.JordanCurve.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.CoordinateBall
import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.Path.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Compact connected components of one-manifolds

Cover a compact connected component by the interiors of finitely many chart arcs. If there is no
Jordan curve, extend an arc at its tip through one of the covering charts. The two halves of a
chart arc through the tip cannot both meet the original arc away from the tip, since that would
give two paths with the same endpoints and different ranges. Each extension adds a fresh chart
endpoint, which can only happen finitely many times. Invariance of domain then makes the Jordan
curve open, so it fills its connected component.

* `TauCeti.isJordanCurve_connectedComponent_of_chartedSpace`: each compact connected component of
  a Hausdorff one-manifold without boundary is a Jordan curve.
* `TauCeti.exists_isOpenEmbedding_circle_range_eq_connectedComponent`: each such component is
  the range of an open embedding of `Circle`.

The finite-chart arc growth argument is adapted from the PaperLib contributors' Apache 2.0
[compact connected curve classification](https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/OneManifold.lean#L363-L573).
-/

public section

open Function Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

private theorem exists_chartArc [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] (x : X) :
    ∃ (a b : X) (γ : Path a b), Injective γ ∧ IsOpen (γ '' Ioo 0 1) ∧ x ∈ γ '' Ioo 0 1 := by
  obtain ⟨κ, hκ, hκ0⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq
    (E := EuclideanSpace ℝ (Fin 1)) (mem_univ x)
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := .ofFinrankEq (by simp)
  let f : ℝ → X := fun t ↦ κ (L (t - 1 / 2))
  have hf : IsOpenEmbedding f := isOpen_univ.isOpenEmbedding_subtypeVal.comp
    (hκ.comp (L.toHomeomorph.isOpenEmbedding.comp
      (Homeomorph.addRight (-(1 / 2) : ℝ)).isOpenEmbedding))
  let γ : Path (f 0) (f 1) := Path.ofLine hf.continuous.continuousOn rfl rfl
  have hγ : (γ : unitInterval → X) = f ∘ Subtype.val := by
    funext t
    simp only [γ, Path.ofLine_apply, Function.comp_apply]
  have himage : γ '' Ioo 0 1 = f '' Ioo 0 1 := by
    rw [hγ, image_comp, image_subtypeVal_Ioo (0 : unitInterval) 1,
      Icc.coe_zero, Icc.coe_one]
  have hmid : f (1 / 2) = x := by simpa [f] using hκ0
  exact ⟨_, _, γ, hγ.symm ▸ hf.injective.comp Subtype.val_injective,
    himage.symm ▸ hf.isOpenMap _ isOpen_Ioo,
    himage.symm ▸ ⟨1 / 2, by norm_num, hmid⟩⟩

variable [T2Space X]

/-- In the absence of a Jordan curve, an arc ending inside a chart arc can be extended to one
of the chart endpoints and gains that endpoint. -/
private theorem extend_arc {a b c d : X} (γ : Path a b) (β : Path c d)
    (hγ : Injective γ) (hβ : Injective β) {t : unitInterval} (ht : t ∈ Ioo 0 1) (htb : β t = b)
    (hJ : ∀ C : Set X, ¬ IsJordanCurve C) :
    ∃ y ∈ ({c, d} : Set X), ∃ δ : Path a y,
      Injective δ ∧ range γ ⊆ range δ ∧ y ∉ range γ := by
  have hside : range γ ∩ β '' Icc 0 t ⊆ {b} ∨ range γ ∩ β '' Icc t 1 ⊆ {b} := by
    by_contra! h
    obtain ⟨_, ⟨⟨r, hr⟩, s, hs, rfl⟩, hsb⟩ := not_subset.mp h.1
    obtain ⟨_, ⟨⟨r', hr'⟩, u, hu, rfl⟩, hub⟩ := not_subset.mp h.2
    have hsu : s < u := (lt_of_le_of_ne hs.2 fun h ↦ hsb (mem_singleton_iff.2 (h ▸ htb))).trans
      (lt_of_le_of_ne hu.1 fun h ↦ hub (mem_singleton_iff.2 (h ▸ htb)))
    have hrr' : r ≠ r' := fun h ↦ hsu.ne (hβ (hr.symm.trans (h ▸ hr')))
    let σ := (β.subpath s u).cast hr hr'
    have hσ : (σ : unitInterval → X) = β.subpath s u := Path.cast_coe _ _ _
    have heq := range_eq_of_forall_not_isJordanCurve (γ := γ.subpath r r') (δ := σ)
      (fun C _ ↦ hJ C) (Path.injective_subpath hγ hrr') (hσ.symm ▸ Path.injective_subpath hβ hsu.ne)
    have hb : b ∈ range (γ.subpath r r') := by
      rw [heq, hσ, β.range_subpath_of_le _ _ hsu.le]
      exact ⟨t, ⟨hs.2, hu.1⟩, htb⟩
    obtain ⟨v, hv, hvb⟩ := γ.range_subpath r r' ▸ hb
    have hv1 := hγ (hvb.trans γ.target.symm)
    have hr1 : r < 1 := lt_of_le_of_ne (unitInterval.le_one r) fun h ↦
      hsb (mem_singleton_iff.2 (hr.symm.trans (h ▸ γ.target)))
    have hr1' : r' < 1 := lt_of_le_of_ne (unitInterval.le_one r') fun h ↦
      hub (mem_singleton_iff.2 (hr'.symm.trans (h ▸ γ.target)))
    exact (not_lt_of_ge (hv1 ▸ hv.2)) (max_lt hr1 hr1')
  have extend (s : unitInterval) (hs : t ≠ s) (hsub : range γ ∩ β '' uIcc t s ⊆ {b}) :
      ∃ δ : Path a (β s), Injective δ ∧ range γ ⊆ range δ ∧ β s ∉ range γ := by
    let σ := (β.subpath t s).cast htb.symm rfl
    have hσ : (σ : unitInterval → X) = β.subpath t s := Path.cast_coe _ _ _
    have hmeet : range γ ∩ range σ = {b} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨γ.target_mem_range, σ.source_mem_range⟩)
      simpa only [hσ, Path.range_subpath] using hsub
    refine ⟨γ.trans σ, Path.injective_trans hγ (hσ.symm ▸ Path.injective_subpath hβ hs) hmeet,
      by rw [Path.trans_range]; exact subset_union_left, fun h ↦ hs ?_⟩
    exact hβ (htb.trans (mem_singleton_iff.1 (hmeet ▸ ⟨h, σ.target_mem_range⟩)).symm)
  rcases hside with h | h
  · have h' := extend 0 ht.1.ne' (by rwa [uIcc_of_ge ht.1.le])
    rw [β.source] at h'
    exact ⟨c, by simp, h'⟩
  · have h' := extend 1 ht.2.ne (by rwa [uIcc_of_le ht.2.le])
    rw [β.target] at h'
    exact ⟨d, by simp, h'⟩

private theorem exists_isJordanCurve [CompactSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] : ∃ C : Set X, IsJordanCurve C := by
  classical
  by_contra! hJ
  choose a b β hi ho hx using (exists_chartArc (X := X))
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun i ↦ β i '' Ioo 0 1)
    (fun x _ ↦ (ho x).mem_nhds (hx x))
  let N : Set X := ⋃ i ∈ (s : Set X), {a i, b i}
  have hN : N.Finite := s.finite_toSet.biUnion fun _ _ ↦ by simp
  have impossible : ∀ n : ℕ, ∀ {x y : X} (γ : Path x y), Injective γ →
      (N \ range γ).ncard = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y γ hγ hn
      obtain ⟨i, hy⟩ := mem_iUnion.1 (hs (mem_univ y))
      obtain ⟨his, t, ht, hty⟩ := mem_iUnion.1 hy
      obtain ⟨z, hz, δ, hδ, hsub, hzγ⟩ := extend_arc γ (β i) hγ (hi i) ht hty hJ
      have hzN : z ∈ N := mem_biUnion his hz
      have hlt : N \ range δ ⊂ N \ range γ := by
        refine ⟨sdiff_subset_sdiff_right hsub, fun h ↦ (h ⟨hzN, hzγ⟩).2 δ.target_mem_range⟩
      exact ih _ (hn ▸ ncard_lt_ncard hlt (hN.subset sdiff_subset)) δ hδ rfl
  obtain ⟨x⟩ := ‹Nonempty X›
  exact impossible _ (β x) (hi x) rfl

/-- Every compact connected component of a Hausdorff one-manifold without boundary is a Jordan
curve. -/
theorem isJordanCurve_connectedComponent_of_chartedSpace
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] (x : X) (hx : IsCompact (connectedComponent x)) :
    IsJordanCurve (connectedComponent x) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) X
  let C : TopologicalSpace.Opens X := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hx
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨J, hJ⟩ := exists_isJordanCurve (X := C)
  obtain ⟨e⟩ := isJordanCurve_iff.mp hJ
  have hsurj : Surjective (jordanParam e) :=
    (continuous_jordanParam e).surjective_of_injective
      (E := EuclideanSpace ℝ (Fin 1)) (F := EuclideanSpace ℝ (Fin 1)) (jordanParam_injective e) rfl
  rw [← range_jordanParam e, hsurj.range_eq] at hJ
  have himage : (Subtype.val : C → X) '' univ = connectedComponent x :=
    (Subtype.coe_image_univ (C : Set X)).trans TopologicalSpace.Opens.coe_mk
  exact himage ▸ hJ.image continuous_subtypeVal.continuousOn Subtype.val_injective.injOn

/-- Each compact connected component of a Hausdorff one-manifold without boundary is the range
of an open embedding of `Circle`. -/
theorem exists_isOpenEmbedding_circle_range_eq_connectedComponent
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] (x : X) (hx : IsCompact (connectedComponent x)) :
    ∃ g : Circle → X, IsOpenEmbedding g ∧ range g = connectedComponent x := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) X
  obtain ⟨e⟩ := isJordanCurve_iff.mp (isJordanCurve_connectedComponent_of_chartedSpace x hx)
  have hrange : range (jordanParam e) = connectedComponent x := range_jordanParam e
  have hopen : IsOpen (range (jordanParam e)) := hrange.symm ▸ isOpen_connectedComponent
  exact ⟨jordanParam e, ⟨⟨isInducing_jordanParam e, jordanParam_injective e⟩, hopen⟩, hrange⟩

end TauCeti
