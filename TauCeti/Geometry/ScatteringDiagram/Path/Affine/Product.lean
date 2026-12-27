/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude Code
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Affine.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency

/-!
# Affine transport of signed crossing events, path products and consistency

When normals agree after precomposition with the linear part, an affine map preserves
signed crossings. Transporting the labels by a group homomorphism therefore transports
each path product. This supplies the finite-order comparisons for directed diagrams.

Adapted from Mei at commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
See `DirectedDiagram/AffineTransport.lean` for the source paths.
-/

public noncomputable section
open CategoryTheory Set TauCeti.WallComplement
namespace TauCeti

section PathHelpers
variable {V V' ι G K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Compatible normals give the same ordered signed crossing events. -/
theorem _root_.Quiver.Path.signedCrossingEvents_affineMap [Finite ι] {W : ι → Set V}
    (e : V ≃ᴬ[ℝ] V') (ν : ι → V →ₗ[ℝ] ℝ) (ν' : ι → V' →ₗ[ℝ] ℝ)
    (hν : ∀ i, (ν' i).comp e.toAffineEquiv.linear.toLinearMap = ν i)
    {x y : WallComplement W} (p : AdmissiblePLPath x y) :
    (p.affineMap e).signedCrossingEvents ν' =
      p.signedCrossingEvents ν := by
  rw [Quiver.Path.affineMap_def]
  induction p with
  | nil => simp
  | @cons u v p a ih =>
    rw [Prefunctor.mapPath_cons, Quiver.Path.signedCrossingEvents_cons,
      Quiver.Path.signedCrossingEvents_cons, ih, segmentCrossingEvents_def,
      segmentCrossingEvents_def]
    have hord : orderedCrossingTimes (e.wallComplementPrefunctor.map a) =
        orderedCrossingTimes a :=
      (pairwise_orderedCrossingTimes _).eq_of_mem_iff (pairwise_orderedCrossingTimes a)
        fun _ => by
          simp only [mem_orderedCrossingTimes, crossings_map]
    rw [hord]
    congr 1
    exact List.map_congr_left fun t _ => by
      ext ⟨i, s⟩
      have hv : ν' i (e v.val - e u.val) = ν i (v.val - u.val) := by
        have hsub := e.toAffineEquiv.toAffineMap.linear_apply_vsub v.val u.val
        simp only [AffineEquiv.linear_toAffineMap, AffineEquiv.coe_toAffineMap,
          LinearEquiv.coe_toLinearMap, vsub_eq_sub] at hsub
        rw [← ContinuousAffineEquiv.coe_coe, ← hsub]; exact LinearMap.congr_fun (hν i) _
      simp only [mem_signedCrossingEvent, crossings_map, hv]

/-- The label homomorphism sends the original product to the product along the image
path when normals and labels correspond wall by wall. -/
theorem _root_.Quiver.Path.wallPathProduct_affineMap [Finite ι] [Group G] [Group K] {W : ι → Set V}
    (e : V ≃ᴬ[ℝ] V') (ν : ι → V →ₗ[ℝ] ℝ) (ν' : ι → V' →ₗ[ℝ] ℝ)
    (hν : ∀ i, (ν' i).comp e.toAffineEquiv.linear.toLinearMap = ν i)
    (label : ι → G) (label' : ι → K)
    (hc : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j))
    (hc' : ∀ i j, affineSpan ℝ (e '' W i) = affineSpan ℝ (e '' W j) →
      Commute (label' i) (label' j))
    (f : G →* K) (hl : ∀ i, label' i = f (label i)) {x y : WallComplement W}
    (p : AdmissiblePLPath x y) :
    (p.affineMap e).wallPathProduct ν' label' hc' =
      f (p.wallPathProduct ν label hc) := by
  rw [Quiver.Path.map_wallPathProduct, Quiver.Path.wallPathProduct_eq_prod_signedCrossingEvents,
    Quiver.Path.wallPathProduct_eq_prod_signedCrossingEvents,
    Quiver.Path.signedCrossingEvents_affineMap e ν ν' hν p]
  simp only [hl]

/-- Compatible normals and unchanged labels carry consistency to the image family. -/
theorem WallComplement.IsConsistent.affineMap [Finite ι] [Group G] {W : ι → Set V}
    {ν : ι → V →ₗ[ℝ] ℝ} {ν' : ι → V' →ₗ[ℝ] ℝ} {label label' : ι → G}
    {hc : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j)}
    (h : WallComplement.IsConsistent ν label hc) (e : V ≃ᴬ[ℝ] V')
    (hν : ∀ i, (ν' i).comp e.toAffineEquiv.linear.toLinearMap = ν i)
    (hc' : ∀ i j, affineSpan ℝ (e '' W i) = affineSpan ℝ (e '' W j) →
      Commute (label' i) (label' j))
    (hl : ∀ i, label' i = label i) :
    WallComplement.IsConsistent ν' label' hc' := by
  have hW : W = fun i => e.symm '' (e '' W i) := funext fun i => (e.toEquiv.symm_image_image _).symm
  have hν' (i : ι) : (ν i).comp e.symm.toAffineEquiv.linear.toLinearMap = ν' i := by
    rw [← hν i]; ext v; simp
  have hc'' : ∀ i j, affineSpan ℝ (e.symm '' (e '' W i)) = affineSpan ℝ (e.symm '' (e '' W j)) →
      Commute (label i) (label j) := fun i j hij =>
    hc i j (by rw [congrFun hW i, congrFun hW j]; exact hij)
  have h' : WallComplement.IsConsistent (W := fun i => e.symm '' (e '' W i)) ν label hc'' :=
    isConsistent_congr hW h
  refine (WallComplement.isConsistent_iff _ _ _).mpr fun x y p q => ?_
  have hmap (r : AdmissiblePLPath x y) :
      r.wallPathProduct ν' label' hc' =
        (e.symm.wallComplementPrefunctor.mapPath r).wallPathProduct ν label hc'' := by
    rw [← Quiver.Path.affineMap_def]
    exact (Quiver.Path.wallPathProduct_affineMap e.symm ν' ν hν' label' label hc' hc''
      (MonoidHom.id G)
      (fun i => (hl i).symm) r).symm
  rw [hmap p, hmap q]; exact h'.wallPathProduct_eq _ _

end PathHelpers

end TauCeti
