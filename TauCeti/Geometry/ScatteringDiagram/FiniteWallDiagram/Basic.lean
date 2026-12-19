/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Map
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.JointMeridian
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Geometry.ScatteringDiagram.Path.Affine
import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex

/-!
# Finite group-labelled wall diagrams and path products

A finite wall diagram attaches a linear coorientation representative and a group element to each
wall of a finite rational polyhedral complex. Evaluating the signed crossing word of an admissible
polygonal path yields its path product (first crossing rightmost), invariant under positive
rescaling of normals, simultaneous reversal of normals with label inversion, path subdivision,
deletion of identity-labelled walls, and integral affine transport, and commuting with group
homomorphisms. Consistency is endpoint independence, equivalent to triviality on all loops, on
loops at any basepoint, and on all isolating joint meridians.

Follows Tom Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*,
[arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4), Definitions 2.1–2.2. Adapted from
`Mei/Geometry/ScatteringDiagram/{Finite,Restriction,AffineTransport/Basic}.lean` and
`Mei/Geometry/Convex/PolyhedralComplex/AffineTransport.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0; original author: Codex).
-/

public section

noncomputable section

open Set

namespace TauCeti.FinitePolyhedralComplex

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i : N →+ V} {i' : N' →+ V'}
  {h : Toric.IsIntegralLattice i} {h' : Toric.IsIntegralLattice i'}
  (C : FinitePolyhedralComplex h) (e : Toric.IntegralAffineEquiv h h')

/-- An integral affine equivalence identifies the walls of a complex with those of its image. -/
def wallImageEquiv : C.walls ≃ (C.image e).walls where
  toFun P := ⟨e '' (P : Set V), (C.mem_cellsOfCodimension_image e 1 _).mpr ⟨P.val, P.property, rfl⟩⟩
  invFun Q := ⟨e.symm '' (Q : Set V'), by
    have hm := ((C.image e).mem_cellsOfCodimension_image e.symm 1 _).mpr ⟨Q.val, Q.property, rfl⟩
    rwa [C.image_symm_image e] at hm⟩
  left_inv P := Subtype.ext (e.symm_image_image _)
  right_inv Q := Subtype.ext (e.image_symm_image _)

@[simp] theorem wallImageEquiv_coe (P : C.walls) :
    ((C.wallImageEquiv e P : (C.image e).walls) : Set V') = e '' (P : Set V) := (rfl)

private def wallMapPrefunctor {V₁ V₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {W₁ : ι₁ → Set V₁} {W₂ : ι₂ → Set V₂} (f : V₁ ≃ᴬ[ℝ] V₂) (r : ι₁ ≃ ι₂)
    (hW : ∀ a, W₂ (r a) = f '' W₁ a) : WallComplement W₁ ⥤q WallComplement W₂ :=
  f.wallComplementPrefunctor.comp <| WallComplement.coarsenPrefunctor
    (le_of_eq ((f.singularSupport_image r hW).trans
      (f.singularSupport_image (W := W₁) (Equiv.refl ι₁) (fun _ => rfl)).symm))
    (fun b _ hx => ⟨r.symm b, by rwa [← hW (r.symm b), Equiv.apply_symm_apply],
      by rw [← hW (r.symm b), Equiv.apply_symm_apply]⟩)

/-- Transport allowed vertices and admissible segments to the image complex. -/
def pathImage : WallComplement (fun P : C.walls => (P : Set V)) ⥤q
    WallComplement (fun Q : (C.image e).walls => (Q : Set V')) :=
  wallMapPrefunctor e.toContinuousAffineEquiv (C.wallImageEquiv e) (fun _ => by simp)
/-- Pull allowed vertices and admissible segments back from the image complex. -/
def pathPreimage : WallComplement (fun Q : (C.image e).walls => (Q : Set V')) ⥤q
    WallComplement (fun P : C.walls => (P : Set V)) :=
  wallMapPrefunctor e.symm.toContinuousAffineEquiv (C.wallImageEquiv e).symm (fun _ => by
    simp [wallImageEquiv])
@[simp] theorem pathImage_obj_val (x : WallComplement (fun P : C.walls => (P : Set V))) :
    ((C.pathImage e).obj x).val = e x.val := by simp [pathImage, wallMapPrefunctor]
@[simp] theorem pathPreimage_obj_val
    (x : WallComplement (fun Q : (C.image e).walls => (Q : Set V'))) :
    ((C.pathPreimage e).obj x).val = e.symm x.val := by simp [pathPreimage, wallMapPrefunctor]
theorem vertices_pathImage {x y : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) : ((C.pathImage e).mapPath p).vertices.map WallComplement.val =
      (p.vertices.map WallComplement.val).map e := by
  simp only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def, pathImage_obj_val]
theorem vertices_pathPreimage {x y : WallComplement (fun Q : (C.image e).walls => (Q : Set V'))}
    (p : AdmissiblePLPath x y) : ((C.pathPreimage e).mapPath p).vertices.map WallComplement.val =
      (p.vertices.map WallComplement.val).map e.symm := by
  simp only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def, pathPreimage_obj_val]

/-- Transporting a polygonal path transforms its crossing word by the induced free-group map. -/
theorem crossingWord_pathImage {x y : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (ν : C.walls → V →ₗ[ℝ] ℝ) (ν' : (C.image e).walls → V' →ₗ[ℝ] ℝ)
    (hν : ∀ P, (ν' (C.wallImageEquiv e P)).comp e.toAffineEquiv.linear.toLinearMap = ν P) :
    ((C.pathImage e).mapPath p).crossingWord ν' =
      FreeGroup.map (C.wallImageEquiv e) (p.crossingWord ν) := by
  have hseg {u v : WallComplement (fun P : C.walls => (P : Set V))} (a : u ⟶ v) :
      (C.image e).segmentCrossingWord ν' ((C.pathImage e).map a) =
        FreeGroup.map (C.wallImageEquiv e) (C.segmentCrossingWord ν a) := by
    have hord : (C.image e).orderedCrossings ((C.pathImage e).map a) =
        (C.orderedCrossings a).map fun b => (C.wallImageEquiv e b.1, b.2) := by
      refine ((C.image e).orderedCrossings_eq_iff _ _).mpr
        ⟨List.pairwise_map.mpr (C.pairwise_orderedCrossings a), fun ⟨Q, t⟩ => ?_⟩
      obtain ⟨P, rfl⟩ := (C.wallImageEquiv e).surjective Q
      have hcr : (C.wallImageEquiv e P, t) ∈ WallComplement.crossings ((C.pathImage e).obj u)
          ((C.pathImage e).obj v) ↔ (P, t) ∈ WallComplement.crossings u v := by
        simp only [WallComplement.mem_crossings, pathImage_obj_val, wallImageEquiv_coe]
        rw [← e.toAffineEquiv.apply_lineMap u.val v.val t, e.toAffineEquiv.injective.mem_set_image]
      exact hcr.trans ((List.mem_map_of_injective ((C.wallImageEquiv e).injective.prodMap
        Function.injective_id) (a := (P, t))).trans (C.mem_orderedCrossings a _)).symm |>.symm
    have hlet (P : C.walls) : (C.image e).crossingLetter ν' ((C.pathImage e).obj u)
        ((C.pathImage e).obj v) (C.wallImageEquiv e P) =
        FreeGroup.map (C.wallImageEquiv e) (C.crossingLetter ν u v P) := by
      have hv : e.toAffineEquiv.linear (v.val - u.val) = e v.val - e u.val :=
        e.toAffineEquiv.toAffineMap.linear_apply_vsub v.val u.val
      have hn := congrArg (fun f : V →ₗ[ℝ] ℝ => f (v.val - u.val)) (hν P)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hn
      simp only [crossingLetter_def, pathImage_obj_val, ← hv, hn]; split <;> simp
    simp only [segmentCrossingWord_def, hord, List.map_reverse, List.map_map, Function.comp_def,
      hlet, map_list_prod]
  induction p with
  | nil => simp
  | cons p a ih => simp [hseg, ih]

end TauCeti.FinitePolyhedralComplex

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

/-- Group labels and linear coorientation representatives on the walls of a finite rational
polyhedral complex. -/
@[ext]
structure FiniteWallDiagram (C : FinitePolyhedralComplex h) (H : Type*) where
  /-- Linear functional defining the coorientation of each wall. -/
  normal : C.walls → V →ₗ[ℝ] ℝ
  ker_normal : ∀ P, LinearMap.ker (normal P) = (affineSpan ℝ (P : Set V)).direction
  /-- Group element attached to each wall. -/
  label : C.walls → H

namespace FiniteWallDiagram

section Operations

variable {C C' : FinitePolyhedralComplex h} {H K J : Type*} (D : FiniteWallDiagram C H)

/-- Replace each coorientation representative by a positive scalar multiple. -/
def rescale (r : C.walls → ℝ) (hr : ∀ P, 0 < r P) : FiniteWallDiagram C H where
  normal P := r P • D.normal P
  ker_normal P := by rw [← D.ker_normal P]; ext v; simp [LinearMap.mem_ker, (hr P).ne']
  label := D.label
/-- Reverse selected normals and invert exactly their labels. -/
def reorient [Inv H] (s : C.walls → Bool) : FiniteWallDiagram C H where
  normal P := if s P then -D.normal P else D.normal P
  ker_normal P := by split <;> simp [D.ker_normal]
  label P := if s P then (D.label P)⁻¹ else D.label P
/-- Restrict a diagram to a complex whose walls are contained in those of `C`. -/
def restrict (hW : C'.walls ⊆ C.walls) : FiniteWallDiagram C' H where
  normal P := D.normal ⟨P.val, hW P.property⟩
  ker_normal P := D.ker_normal ⟨P.val, hW P.property⟩
  label P := D.label ⟨P.val, hW P.property⟩
/-- Map every wall label along a monoid or group homomorphism. -/
def relabel [MulOneClass H] [MulOneClass K] (f : H →* K) : FiniteWallDiagram C K where
  normal := D.normal
  ker_normal := D.ker_normal
  label P := f (D.label P)
@[simp] theorem relabel_id [MulOneClass H] : D.relabel (MonoidHom.id H) = D := by ext <;> rfl
@[simp] theorem relabel_comp [MulOneClass H] [MulOneClass K] [MulOneClass J]
    (f : H →* K) (g : K →* J) : (D.relabel f).relabel g = D.relabel (g.comp f) := by ext <;> rfl

/-- Transport a finite wall diagram along an integral affine equivalence. -/
def image {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {i' : N' →+ V'} {h' : Toric.IsIntegralLattice i'} (e : Toric.IntegralAffineEquiv h h') :
    FiniteWallDiagram (C.image e) H where
  normal Q := (D.normal ((C.wallImageEquiv e).symm Q)).comp e.toAffineEquiv.linear.symm.toLinearMap
  ker_normal Q := by
    obtain ⟨P, rfl⟩ := (C.wallImageEquiv e).surjective Q
    rw [Equiv.symm_apply_apply, LinearMap.ker_comp, D.ker_normal, C.wallImageEquiv_coe]
    have hmap := (affineSpan ℝ (P : Set V)).map_direction e.toAffineEquiv.toAffineMap
    rw [AffineSubspace.map_span] at hmap
    simp only [AffineEquiv.linear_toAffineMap, AffineEquiv.coe_toAffineMap] at hmap
    rw [hmap, Submodule.map_equiv_eq_comap_symm]
  label Q := D.label ((C.wallImageEquiv e).symm Q)

end Operations

section PathProduct

variable {C C' : FinitePolyhedralComplex h} {H K : Type*} [Group H] [Group K]
  (D : FiniteWallDiagram C H) {x y z : WallComplement (fun P : C.walls => (P : Set V))}

/-- Evaluate the signed crossing word of an admissible polygonal path in the label group, with the
first crossing rightmost. -/
def pathProduct (p : AdmissiblePLPath x y) : H := FreeGroup.lift D.label (p.crossingWord D.normal)

theorem pathProduct_def (p : AdmissiblePLPath x y) :
    D.pathProduct p = FreeGroup.lift D.label (p.crossingWord D.normal) := (rfl)
@[simp] theorem pathProduct_nil : D.pathProduct (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  simp [pathProduct_def]
@[simp] theorem pathProduct_cons (p : AdmissiblePLPath x y) (e : y ⟶ z) :
    D.pathProduct (p.cons e) = D.pathProduct e.toPath * D.pathProduct p := by
  simp [pathProduct_def, Quiver.Hom.toPath]
@[simp] theorem pathProduct_comp (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.pathProduct (p.comp q) = D.pathProduct q * D.pathProduct p := by simp [pathProduct_def]
@[simp] theorem pathProduct_reverse (p : AdmissiblePLPath x y) :
    D.pathProduct p.reverse = (D.pathProduct p)⁻¹ := by
  simp [pathProduct_def, p.crossingWord_reverse D.normal fun P => (D.ker_normal P).le]

theorem pathProduct_eq_of_isSubdivision {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    D.pathProduct q = D.pathProduct p := by
  rw [pathProduct_def, pathProduct_def, hpq.crossingWord_eq]

theorem pathProduct_subdivide {a : WallComplement (fun P : C.walls => (P : Set V))}
    (e : x ⟶ y) (e₁ : x ⟶ a) (e₂ : a ⟶ y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a.val = AffineMap.lineMap x.val y.val t) :
    D.pathProduct e.toPath = D.pathProduct e₂.toPath * D.pathProduct e₁.toPath := by
  simp only [pathProduct_def, Quiver.Path.crossingWord_toPath]
  rw [C.segmentCrossingWord_subdivide D.normal e e₁ e₂ ht ha, map_mul]

theorem pathProduct_toPath_eq_of_crossings_eq_singleton (e : x ⟶ y) {P : C.walls} {t : ℝ}
    (he : WallComplement.crossings x y = {(P, t)}) : D.pathProduct e.toPath =
      if 0 < D.normal P (y.val - x.val) then (D.label P)⁻¹ else D.label P := by
  have hl : C.orderedCrossings e = [(P, t)] :=
    (C.orderedCrossings_eq_iff e _).mpr ⟨List.pairwise_singleton _ _, by simp [he]⟩
  simp only [pathProduct_def, Quiver.Path.crossingWord_toPath, C.segmentCrossingWord_def, hl,
    List.reverse_singleton, List.map_singleton, List.prod_singleton, C.crossingLetter_def]
  split_ifs <;> simp

theorem pathProduct_eq_wallPathProduct
    (hcomm : ∀ P Q : C.walls, affineSpan ℝ (P : Set V) = affineSpan ℝ (Q : Set V) →
      Commute (D.label P) (D.label Q)) (p : AdmissiblePLPath x y) :
    D.pathProduct p = p.wallPathProduct D.normal D.label hcomm :=
  p.lift_crossingWord D.normal D.label hcomm
@[simp] theorem pathProduct_relabel (f : H →* K) (p : AdmissiblePLPath x y) :
    (D.relabel f).pathProduct p = f (D.pathProduct p) :=
  (FreeGroup.lift_unique (f.comp (FreeGroup.lift D.label)) (by simp [relabel])).symm
@[simp] theorem pathProduct_rescale (r : C.walls → ℝ) (hr : ∀ P, 0 < r P)
    (p : AdmissiblePLPath x y) : (D.rescale r hr).pathProduct p = D.pathProduct p := by
  simp [pathProduct_def, rescale, p.crossingWord_smul D.normal r hr]

@[simp] theorem pathProduct_reorient (s : C.walls → Bool) (p : AdmissiblePLPath x y) :
    (D.reorient s).pathProduct p = D.pathProduct p := by
  let r : C.walls → ℝ := fun P => if s P then -1 else 1
  have hr : ∀ P, r P ≠ 0 := fun P => by cases hs : s P <;> simp [r, hs]
  have hnorm : (D.reorient s).normal = fun P => r P • D.normal P := by
    ext P v; cases hs : s P <;> simp [reorient, r, hs]
  have hlift : (FreeGroup.lift D.label).comp (FreeGroup.lift fun Q => if 0 < r Q then
      FreeGroup.of Q else (FreeGroup.of Q)⁻¹) = FreeGroup.lift (D.reorient s).label :=
    FreeGroup.ext_hom _ _ fun Q => by cases hs : s Q <;> norm_num [reorient, r, hs]
  rw [pathProduct_def, pathProduct_def, hnorm, ← p.lift_crossingWord_smul_ite_inv D.normal
    (fun P => (D.ker_normal P).le) r hr, ← MonoidHom.comp_apply, hlift]

@[simp] theorem pathProduct_restrict (hW : C'.walls ⊆ C.walls)
    (hlabel : ∀ P : C.walls, P.val ∉ C'.walls → D.label P = 1) (p : AdmissiblePLPath x y) :
    (D.restrict hW).pathProduct ((WallComplement.restrictPrefunctor (fun P : C.walls => (P : Set V))
      fun P : C'.walls => (⟨P.val, hW P.property⟩ : C.walls)).mapPath p) = D.pathProduct p := by
  have hnormal : (D.restrict hW).normal = fun P => D.normal ⟨P.val, hW P.property⟩ := rfl
  rw [pathProduct_def, pathProduct_def, hnormal, p.crossingWord_restrictPrefunctor hW D.normal]
  refine FreeGroup.lift_unique ((FreeGroup.lift (D.restrict hW).label).comp (C.wallDeletion C')) ?_
  intro P; simp only [MonoidHom.comp_apply, FinitePolyhedralComplex.wallDeletion_of]
  split_ifs with hP <;> simp [restrict, hlabel, hP]

@[simp] theorem pathProduct_image {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {i' : N' →+ V'} {h' : Toric.IsIntegralLattice i'}
    (e : Toric.IntegralAffineEquiv h h') (p : AdmissiblePLPath x y) :
    (D.image e).pathProduct ((C.pathImage e).mapPath p) = D.pathProduct p := by
  rw [pathProduct_def, C.crossingWord_pathImage e p D.normal (D.image e).normal
    (fun P => by ext v; simp [image]), pathProduct_def]
  exact FreeGroup.lift_unique
    ((FreeGroup.lift (D.image e).label).comp (FreeGroup.map (C.wallImageEquiv e)))
    (by simp [image])

/-- A finite wall diagram is consistent when path products depend only on the endpoints. -/
def IsConsistent : Prop :=
  ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
    D.pathProduct p = D.pathProduct q

theorem isConsistent_iff : D.IsConsistent ↔
    ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
      D.pathProduct p = D.pathProduct q := Iff.rfl

theorem isConsistent_iff_loops : D.IsConsistent ↔
    ∀ (x : WallComplement (fun P : C.walls => (P : Set V))) (p : AdmissiblePLPath x x),
      D.pathProduct p = 1 := by
  refine ⟨fun hD x p => by simpa using hD p .nil, fun hloops x y p q => ?_⟩
  have he := hloops x (p.comp q.reverse)
  exact (inv_mul_eq_one.mp (by simpa only [pathProduct_comp, pathProduct_reverse] using he)).symm

theorem isConsistent_iff_loops_at (b : WallComplement (fun P : C.walls => (P : Set V))) :
    D.IsConsistent ↔ ∀ p : AdmissiblePLPath b b, D.pathProduct p = 1 := by
  rw [isConsistent_iff_loops]
  refine ⟨fun h => h b, fun h x p => ?_⟩
  obtain ⟨q⟩ := C.nonempty_admissiblePLPath b x
  have hp := h ((q.comp p).comp q.reverse)
  simp only [pathProduct_comp, pathProduct_reverse] at hp
  exact mul_eq_right.mp (inv_mul_eq_one.mp hp).symm

/-- A diagram is consistent exactly when its labels kill every isolating joint meridian word. -/
theorem isConsistent_iff_jointMeridianWords : D.IsConsistent ↔
    ∀ g ∈ C.jointMeridianWords D.normal Set.univ, FreeGroup.lift D.label g = 1 := by
  simpa only [IsConsistent, pathProduct_def, Set.subset_def, SetLike.mem_coe, MonoidHom.mem_ker]
    using C.lift_crossingWord_eq_iff_jointMeridianWords_subset_ker (fun P => (D.ker_normal P).le)
      D.label

theorem IsConsistent.relabel {D : FiniteWallDiagram C H} (hD : D.IsConsistent) (f : H →* K) :
    (D.relabel f).IsConsistent :=
  fun _ _ p q => by simpa only [pathProduct_relabel] using congrArg f (hD p q)

end PathProduct

end FiniteWallDiagram

end TauCeti
