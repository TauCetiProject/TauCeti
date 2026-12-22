/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Map
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
public import TauCeti.Geometry.ScatteringDiagram.Path.Affine.Basic

/-!
# Integral affine transport of crossing words

An integral affine equivalence transports admissible paths between the wall complements
of a polyhedral complex and its image. The induced bijection of walls relabels the crossing word.

The wall-image bijection and its use in path transport are adapted from
`Mei/Geometry/Convex/PolyhedralComplex/AffineTransport.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public noncomputable section

open Set

namespace TauCeti.FinitePolyhedralComplex

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i : N →+ V} {i' : N' →+ V'}
  {h : Toric.IsIntegralLattice i} {h' : Toric.IsIntegralLattice i'}
  (C : FinitePolyhedralComplex h) (e : Toric.IntegralAffineEquiv h h')

/-- Transport allowed vertices and admissible segments to the image complex. -/
def imagePrefunctor : WallComplement (fun P : C.walls => (P : Set V)) ⥤q
    WallComplement (fun Q : (C.image e).walls => (Q : Set V')) :=
  ContinuousAffineEquiv.wallComplementMapPrefunctor e.toContinuousAffineEquiv
    (C.wallImageEquiv e) (fun _ => by simp)
/-- Pull allowed vertices and admissible segments back from the image complex. -/
def imageSymmPrefunctor : WallComplement (fun Q : (C.image e).walls => (Q : Set V')) ⥤q
    WallComplement (fun P : C.walls => (P : Set V)) :=
  ContinuousAffineEquiv.wallComplementMapPrefunctor e.symm.toContinuousAffineEquiv
    (C.wallImageEquiv e).symm (fun _ => by simp)
@[simp] theorem imagePrefunctor_obj_val (x : WallComplement (fun P : C.walls => (P : Set V))) :
    ((C.imagePrefunctor e).obj x).val = e x.val := by simp [imagePrefunctor]
@[simp] theorem imageSymmPrefunctor_obj_val
    (x : WallComplement (fun Q : (C.image e).walls => (Q : Set V'))) :
    ((C.imageSymmPrefunctor e).obj x).val = e.symm x.val := by simp [imageSymmPrefunctor]
/-- Path transport maps the vertex list by the ambient equivalence. -/
theorem vertices_mapPath_imagePrefunctor {x y : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) : ((C.imagePrefunctor e).mapPath p).vertices.map WallComplement.val =
      (p.vertices.map WallComplement.val).map e := by
  simp only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def, imagePrefunctor_obj_val]
/-- Reverse transport maps the vertex list by the inverse equivalence. -/
theorem vertices_mapPath_imageSymmPrefunctor
    {x y : WallComplement (fun Q : (C.image e).walls => (Q : Set V'))}
    (p : AdmissiblePLPath x y) :
    ((C.imageSymmPrefunctor e).mapPath p).vertices.map WallComplement.val =
      (p.vertices.map WallComplement.val).map e.symm := by
  simp only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def,
    imageSymmPrefunctor_obj_val]

/-- Transporting a polygonal path transforms its crossing word by the induced free-group map. -/
theorem crossingWord_mapPath_imagePrefunctor {x y : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (ν : C.walls → V →ₗ[ℝ] ℝ) (ν' : (C.image e).walls → V' →ₗ[ℝ] ℝ)
    (hν : ∀ P, (ν' (C.wallImageEquiv e P)).comp e.toAffineEquiv.linear.toLinearMap = ν P) :
    ((C.imagePrefunctor e).mapPath p).crossingWord ν' =
      FreeGroup.map (C.wallImageEquiv e) (p.crossingWord ν) := by
  have hseg {u v : WallComplement (fun P : C.walls => (P : Set V))} (a : u ⟶ v) :
      (C.image e).segmentCrossingWord ν' ((C.imagePrefunctor e).map a) =
        FreeGroup.map (C.wallImageEquiv e) (C.segmentCrossingWord ν a) := by
    have hord : (C.image e).orderedCrossings ((C.imagePrefunctor e).map a) =
        (C.orderedCrossings a).map fun b => (C.wallImageEquiv e b.1, b.2) := by
      refine ((C.image e).orderedCrossings_eq_iff _ _).mpr
        ⟨List.pairwise_map.mpr (C.pairwise_orderedCrossings a), fun ⟨Q, t⟩ => ?_⟩
      obtain ⟨P, rfl⟩ := (C.wallImageEquiv e).surjective Q
      have hcr : (C.wallImageEquiv e P, t) ∈ WallComplement.crossings ((C.imagePrefunctor e).obj u)
          ((C.imagePrefunctor e).obj v) ↔ (P, t) ∈ WallComplement.crossings u v := by
        simp only [WallComplement.mem_crossings, imagePrefunctor_obj_val, wallImageEquiv_apply_coe]
        rw [← e.toAffineEquiv.apply_lineMap u.val v.val t, e.toAffineEquiv.injective.mem_set_image]
      exact hcr.trans ((List.mem_map_of_injective ((C.wallImageEquiv e).injective.prodMap
        Function.injective_id) (a := (P, t))).trans (C.mem_orderedCrossings a _)).symm |>.symm
    have hlet (P : C.walls) : (C.image e).crossingLetter ν' ((C.imagePrefunctor e).obj u)
        ((C.imagePrefunctor e).obj v) (C.wallImageEquiv e P) =
        FreeGroup.map (C.wallImageEquiv e) (C.crossingLetter ν u v P) := by
      have hv : e.toAffineEquiv.linear (v.val - u.val) = e v.val - e u.val :=
        e.toAffineEquiv.toAffineMap.linear_apply_vsub v.val u.val
      have hn := congrArg (fun f : V →ₗ[ℝ] ℝ => f (v.val - u.val)) (hν P)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hn
      simp only [crossingLetter_def, imagePrefunctor_obj_val, ← hv, hn]; split <;> simp
    simp only [segmentCrossingWord_def, hord, List.map_reverse, List.map_map, Function.comp_def,
      hlet, map_list_prod]
  induction p with
  | nil => simp
  | cons p a ih => simp [hseg, ih]

end TauCeti.FinitePolyhedralComplex
