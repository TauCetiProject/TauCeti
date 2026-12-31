/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Product

/-!
# Wall transport after deleting identity labels

Restricting a finite wall family along an injection preserves polygonal transport when
omitted walls have identity labels. Each simultaneous crossing product loses only identity
factors. In particular a path may be tested in a larger family before the labels are mapped
to a group in which some of them become trivial.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Restriction.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
-/

public section

open Set

namespace TauCeti.WallComplement

variable {V ι κ G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Finite ι] [Finite κ] [Group G] {W : ι → Set V}
  (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
  (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j))
  (f : κ → ι) (hf : Function.Injective f) (hlabel : ∀ i, i ∉ range f → label i = 1)
  {x y : WallComplement W}

include hf hlabel in
/-- Deleting identity-labelled walls preserves the product of a simultaneous crossing. -/
theorem crossingEventProduct_restrict (e : x ⟶ y) (t : ℝ) :
    crossingEventProduct (ν ∘ f) (label ∘ f) (fun i j h => hcomm (f i) (f j) h)
      ((restrictPrefunctor W f).map e) t = crossingEventProduct ν label hcomm e t := by
  classical
  let emb := (⟨f, hf⟩ : κ ↪ ι).prodMap (Function.Embedding.refl ℤ)
  let S := signedCrossingEvent (ν ∘ f)
    ((restrictPrefunctor W f).obj x) ((restrictPrefunctor W f).obj y) t
  let T := signedCrossingEvent ν x y t
  have hmem (j : κ) (r : ℤ) : (j, r) ∈ S ↔ (f j, r) ∈ T := by
    simp only [S, T, mem_signedCrossingEvent, Function.comp_apply]
    exact and_congr (mem_crossings_restrictPrefunctor f x y j t) Iff.rfl
  have hs : S.map emb ⊆ T := by
    intro a ha
    obtain ⟨⟨j, r⟩, hj, rfl⟩ := Finset.mem_map.mp ha
    exact (hmem j r).mp hj
  have hz : ∀ a ∈ T, a ∉ S.map emb → label a.1 ^ a.2 = 1 := by
    rintro ⟨i, r⟩ hi hnot
    have hir : i ∉ range f := by
      rintro ⟨j, rfl⟩
      exact hnot (Finset.mem_map.mpr ⟨(j, r), (hmem j r).mpr hi, rfl⟩)
    simp [hlabel i hir]
  have hc := signedCrossingEvent_pairwise ν label hcomm e t
  rw [crossingEventProduct_eq_noncommProd _ _ _ _ _
    (fun a ha b hb hab => hc (hs (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      (hs (Finset.mem_map.mpr ⟨b, hb, rfl⟩)) (emb.injective.ne hab))]
  exact (Finset.noncommProd_map S emb (fun a => label a.1 ^ a.2)
    (hc.mono (Finset.coe_subset.mpr hs))).symm.trans
      ((Finset.noncommProd_subset hs _ hc hz).trans
        (crossingEventProduct_eq_noncommProd ν label hcomm e t hc).symm)

include hf hlabel in
/-- Deleting identity-labelled walls preserves segment transport even when entire events vanish. -/
theorem segmentPathProduct_restrict (e : x ⟶ y) :
    segmentPathProduct (ν ∘ f) (label ∘ f) (fun i j h => hcomm (f i) (f j) h)
      ((restrictPrefunctor W f).map e) = segmentPathProduct ν label hcomm e := by
  let e' := (restrictPrefunctor W f).map e
  have hcover t (ht : t ∈ orderedCrossingTimes e') : t ∈ orderedCrossingTimes e := by
    obtain ⟨j, hj⟩ := (mem_orderedCrossingTimes e' t).mp ht
    exact (mem_orderedCrossingTimes e t).mpr
      ⟨f j, (mem_crossings_restrictPrefunctor f x y j t).mp hj⟩
  rw [segmentPathProduct_eq_prod_of_crossingTimes _ _ _ e' _
    (pairwise_orderedCrossingTimes e) hcover, segmentPathProduct_def]
  exact congrArg List.prod (List.map_congr_left fun t _ =>
    crossingEventProduct_restrict ν label hcomm f hf hlabel e t)

omit [Finite ι] [Finite κ] in
/-- A path admissible for a wall family is admissible for any family obtained by selecting walls
of it, with the same vertices in the ambient space. -/
theorem exists_path_vertices_map_val_eq_of_comp_eq {W' : κ → Set V} (f : κ → ι) (hW : W ∘ f = W')
    {x y : WallComplement W} (p : AdmissiblePLPath x y) :
    ∃ (x' y' : WallComplement W') (p' : AdmissiblePLPath x' y'),
      x'.val = x.val ∧ y'.val = y.val ∧
      p'.vertices.map WallComplement.val = p.vertices.map WallComplement.val := by
  subst hW
  exact ⟨_, _, (restrictPrefunctor W f).mapPath p, rfl, rfl, vertices_restrictPrefunctor W f p⟩

end TauCeti.WallComplement

namespace Quiver.Path

open TauCeti TauCeti.WallComplement

variable {V ι κ G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Finite ι] [Finite κ] [Group G] {W : ι → Set V}

/-- Restricting along an injection that retains every nonidentity label preserves path transport. -/
theorem wallPathProduct_restrict (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
    (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j))
    (f : κ → ι) (hf : Function.Injective f) (hlabel : ∀ i, i ∉ range f → label i = 1)
    {x y : WallComplement W} (p : TauCeti.AdmissiblePLPath x y) :
    ((restrictPrefunctor W f).mapPath p).wallPathProduct (ν ∘ f) (label ∘ f)
      (fun i j h => hcomm (f i) (f j) h) = p.wallPathProduct ν label hcomm := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [Prefunctor.mapPath_cons, wallPathProduct_cons, ih]
    exact congrArg (· * _) (segmentPathProduct_restrict ν label hcomm f hf hlabel e)

/-- Reindexed normals and labels compute the original transport when every omitted label
is the identity. -/
theorem wallPathProduct_restrict_congr {f : κ → ι} (hf : Function.Injective f)
    {ν : ι → V →ₗ[ℝ] ℝ} {label : ι → G}
    {hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j)}
    {ν' : κ → V →ₗ[ℝ] ℝ} {label' : κ → G}
    {hcomm' : ∀ i j, affineSpan ℝ (W (f i)) = affineSpan ℝ (W (f j)) →
      Commute (label' i) (label' j)}
    (hν : ν' = ν ∘ f) (hl : label' = label ∘ f) (hlabel : ∀ i, i ∉ range f → label i = 1)
    {x y : WallComplement W} (p : TauCeti.AdmissiblePLPath x y) :
    ((restrictPrefunctor W f).mapPath p).wallPathProduct ν' label' hcomm' =
      p.wallPathProduct ν label hcomm :=
  (wallPathProduct_congr _ hν hl).trans (p.wallPathProduct_restrict ν label hcomm f hf hlabel)

end Quiver.Path
