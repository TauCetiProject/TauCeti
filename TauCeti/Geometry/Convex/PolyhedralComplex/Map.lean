/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Rational.Map
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic

/-!
# Integral affine transport of finite polyhedral complexes

An integral affine equivalence `e` carries every cell of a `TauCeti.FinitePolyhedralComplex` to its
image. Exposed sets are preserved by continuous affine equivalences, so faces of image cells are
images of faces, and rational normals are transported by the existing presentation API (the
translation of `e` and the offsets of the presentations are arbitrary). The image complex has
support `e '' C.support` (`TauCeti.FinitePolyhedralComplex.support_image`), and transport preserves
weak refinements, subdivisions, subcomplexes and the cells of each ambient codimension.
The induced bijection `C.walls ≃ (C.image e).walls` sends each wall to its image.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Map.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0).

The wall-image bijection and its use in path transport are adapted from
`Mei/Geometry/Convex/PolyhedralComplex/AffineTransport.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

variable {N N' V W : Type*} [AddCommGroup N] [AddCommGroup N']
  [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ V] [NormedSpace ℝ W]
  {i : N →+ V} {i' : N' →+ W}
  {h : TauCeti.Toric.IsIntegralLattice i} {h' : TauCeti.Toric.IsIntegralLattice i'}

/-- Integral affine equivalences preserve exposed subsets. -/
theorem IsExposed.image_integralAffineEquiv {P F : Set V} (hF : IsExposed ℝ P F)
    (e : TauCeti.Toric.IntegralAffineEquiv h h') : IsExposed ℝ (e '' P) (e '' F) := by
  simpa using hF.image_continuousAffineEquiv e.toContinuousAffineEquiv

namespace TauCeti

/-- Integral affine equivalences preserve faces. -/
theorem IsPolyhedralFace.image {P F : Set V} (hF : IsPolyhedralFace P F)
    (e : Toric.IntegralAffineEquiv h h') : IsPolyhedralFace (e '' P) (e '' F) :=
  ⟨hF.nonempty.image e, hF.isExposed.image_integralAffineEquiv e⟩

namespace FinitePolyhedralComplex

/-- Transport the cells of a complex by an integral affine equivalence. -/
noncomputable def image (C : FinitePolyhedralComplex h) (e : Toric.IntegralAffineEquiv h h') :
    FinitePolyhedralComplex h' :=
  open scoped Classical in
  { cells := C.cells.image (e '' ·)
    nonempty := by
      intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      exact (C.nonempty Q hQ).image e
    rational := by
      intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      exact (C.rational Q hQ).image e
    face_closed := by
      intro P hP F hF
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      have hback : IsPolyhedralFace Q (e.symm '' F) := by
        simpa only [e.symm_image_image] using hF.image e.symm
      exact Finset.mem_image.mpr ⟨e.symm '' F, C.face_closed Q hQ _ hback, e.image_symm_image F⟩
    inter_face := by
      intro P hP Q hQ hne
      obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQ
      rw [← Set.image_inter e.toAffineEquiv.injective] at hne ⊢
      exact (C.inter_face P₀ hP₀ Q₀ hQ₀ hne.of_image).image_integralAffineEquiv e }

@[simp]
theorem mem_cells_image {C : FinitePolyhedralComplex h} {e : Toric.IntegralAffineEquiv h h'}
    {P : Set W} : P ∈ (C.image e).cells ↔ ∃ Q ∈ C.cells, e '' Q = P := by
  classical
  exact Finset.mem_image

@[simp]
theorem support_image (C : FinitePolyhedralComplex h) (e : Toric.IntegralAffineEquiv h h') :
    (C.image e).support = e '' C.support := by
  ext x
  simp only [mem_support, mem_cells_image, Set.mem_image]
  aesop

@[simp]
theorem image_refl (C : FinitePolyhedralComplex h) :
    C.image (Toric.IntegralAffineEquiv.refl h) = C := by
  ext P
  simp [mem_cells_image]

theorem image_trans {N'' U : Type*} [AddCommGroup N''] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i'' : N'' →+ U} {h'' : Toric.IsIntegralLattice i''} (C : FinitePolyhedralComplex h)
    (e : Toric.IntegralAffineEquiv h h') (f : Toric.IntegralAffineEquiv h' h'') :
    (C.image e).image f = C.image (e.trans f) := by
  ext P
  simp [mem_cells_image, Set.image_image]

/-- Integral affine transport preserves weak refinement. -/
theorem IsWeakRefinement.image {C D : FinitePolyhedralComplex h} (hCD : C.IsWeakRefinement D)
    (e : Toric.IntegralAffineEquiv h h') : (C.image e).IsWeakRefinement (D.image e) := by
  rw [isWeakRefinement_iff] at hCD ⊢
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := mem_cells_image.mp hP
  obtain ⟨R, hR, hQR⟩ := hCD Q hQ
  exact ⟨e '' R, mem_cells_image.mpr ⟨R, hR, rfl⟩, Set.image_mono hQR⟩

/-- Integral affine transport preserves subdivision. -/
theorem IsSubdivision.image {C D : FinitePolyhedralComplex h} (hCD : C.IsSubdivision D)
    (e : Toric.IntegralAffineEquiv h h') : (C.image e).IsSubdivision (D.image e) :=
  isSubdivision_iff.mpr ⟨(isSubdivision_iff.mp hCD).1.image e, by
    rw [support_image, support_image, (isSubdivision_iff.mp hCD).2]⟩

/-- Integral affine transport preserves subcomplexes. -/
theorem IsSubcomplex.image {C D : FinitePolyhedralComplex h} (hCD : C.IsSubcomplex D)
    (e : Toric.IntegralAffineEquiv h h') : (C.image e).IsSubcomplex (D.image e) := by
  rw [isSubcomplex_iff] at hCD ⊢
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := mem_cells_image.mp hP
  exact mem_cells_image.mpr ⟨Q, hCD hQ, rfl⟩

/-- Transporting a complex and then applying the inverse equivalence recovers the complex. -/
@[simp]
theorem image_symm_image (C : FinitePolyhedralComplex h)
    (e : Toric.IntegralAffineEquiv h h') : (C.image e).image e.symm = C := by
  rw [image_trans, Toric.IntegralAffineEquiv.self_trans_symm, image_refl]

/-- Transporting back from the target and then forward recovers the target complex. -/
@[simp]
theorem image_image_symm (C : FinitePolyhedralComplex h')
    (e : Toric.IntegralAffineEquiv h h') : (C.image e.symm).image e = C := by
  rw [image_trans, Toric.IntegralAffineEquiv.symm_trans_self, image_refl]

/-- Transporting a complex along an integral affine equivalence is injective. -/
theorem image_injective (e : Toric.IntegralAffineEquiv h h') :
    Function.Injective (fun C : FinitePolyhedralComplex h => C.image e) :=
  Function.LeftInverse.injective (g := fun D => D.image e.symm) fun C => image_symm_image C e

/-- Two complexes have the same image under one integral affine equivalence iff they agree. -/
@[simp]
theorem image_inj {C D : FinitePolyhedralComplex h}
    (e : Toric.IntegralAffineEquiv h h') : C.image e = D.image e ↔ C = D :=
  (image_injective e).eq_iff

/-- Integral affine transport reflects weak refinement. -/
@[simp]
theorem isWeakRefinement_image_iff {C D : FinitePolyhedralComplex h}
    (e : Toric.IntegralAffineEquiv h h') :
    (C.image e).IsWeakRefinement (D.image e) ↔ C.IsWeakRefinement D :=
  ⟨fun hCD => by simpa using hCD.image e.symm, fun hCD => hCD.image e⟩

/-- Integral affine transport reflects subdivision. -/
@[simp]
theorem isSubdivision_image_iff {C D : FinitePolyhedralComplex h}
    (e : Toric.IntegralAffineEquiv h h') :
    (C.image e).IsSubdivision (D.image e) ↔ C.IsSubdivision D :=
  ⟨fun hCD => by simpa using hCD.image e.symm, fun hCD => hCD.image e⟩

/-- Integral affine transport reflects the subcomplex relation. -/
@[simp]
theorem isSubcomplex_image_iff {C D : FinitePolyhedralComplex h}
    (e : Toric.IntegralAffineEquiv h h') :
    (C.image e).IsSubcomplex (D.image e) ↔ C.IsSubcomplex D :=
  ⟨fun hCD => by simpa using hCD.image e.symm, fun hCD => hCD.image e⟩

/-- Integral affine transport carries the cells of each ambient codimension to the cells of the
same codimension of the image complex. -/
theorem mem_cellsOfCodimension_image (C : FinitePolyhedralComplex h)
    (e : Toric.IntegralAffineEquiv h h') (k : ℕ) (Q : Set W) :
    Q ∈ (C.image e).cellsOfCodimension k ↔ ∃ P ∈ C.cellsOfCodimension k, e '' P = Q := by
  have hd (P : Set V) : Module.finrank ℝ (affineSpan ℝ (e '' P)).direction =
      Module.finrank ℝ (affineSpan ℝ P).direction := by
    rw [direction_affineSpan, direction_affineSpan, ← AffineEquiv.coe_toAffineMap,
      ← AffineMap.map_vectorSpan]
    exact e.toAffineEquiv.linear.finrank_map_eq _
  have hv := e.toAffineEquiv.linear.finrank_eq
  simp only [mem_cellsOfCodimension, mem_cells_image]
  constructor
  · rintro ⟨⟨P, hP, rfl⟩, hdim⟩
    exact ⟨P, ⟨hP, by rwa [hd, ← hv] at hdim⟩, rfl⟩
  · rintro ⟨P, ⟨hP, hdim⟩, rfl⟩
    exact ⟨⟨P, hP, rfl⟩, by rw [hd, ← hv]; exact hdim⟩

end FinitePolyhedralComplex

end TauCeti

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

@[simp] theorem wallImageEquiv_apply_coe (P : C.walls) :
    ((C.wallImageEquiv e P : (C.image e).walls) : Set V') = e '' (P : Set V) := (rfl)

/-- The inverse wall correspondence takes the preimage under the affine equivalence. -/
@[simp] theorem wallImageEquiv_symm_apply_coe (Q : (C.image e).walls) :
    (((C.wallImageEquiv e).symm Q : C.walls) : Set V) = e.symm '' (Q : Set V') := (rfl)

/-- The direction of a transported wall is the linear image of its original direction. -/
theorem direction_affineSpan_wallImageEquiv (P : C.walls) :
    (affineSpan ℝ (C.wallImageEquiv e P : Set V')).direction =
      (affineSpan ℝ (P : Set V)).direction.map e.toAffineEquiv.linear.toLinearMap := by
  rw [C.wallImageEquiv_apply_coe]
  have hmap := (affineSpan ℝ (P : Set V)).map_direction e.toAffineEquiv.toAffineMap
  rw [AffineSubspace.map_span] at hmap
  simpa only [AffineEquiv.linear_toAffineMap, AffineEquiv.coe_toAffineMap] using hmap

end TauCeti.FinitePolyhedralComplex
