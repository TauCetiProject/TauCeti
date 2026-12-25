/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Affine
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.JointMeridian
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex
public import Mathlib.LinearAlgebra.Ray
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Perturbation

/-!
# Finite group-labelled wall diagrams and path products

A finite wall diagram attaches a ray of linear functionals and a group element to each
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

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

/-- Group labels and coorientations on the walls of a finite rational
polyhedral complex. -/
@[ext]
structure FiniteWallDiagram (C : FinitePolyhedralComplex h) (H : Type*) where
  /-- The positive ray of functionals selecting a side of each wall. -/
  coorientation : C.walls → Module.Ray ℝ (Module.Dual ℝ V)
  /-- A nonzero functional represents the coorientation and has the direction of the
  wall's affine span as its kernel. -/
  exists_normal : ∀ P, ∃ n : Module.Dual ℝ V, ∃ hn : n ≠ 0,
    rayOfNeZero ℝ n hn = coorientation P ∧
      LinearMap.ker n = (affineSpan ℝ (P : Set V)).direction
  /-- Group element attached to each wall. -/
  label : C.walls → H

namespace FiniteWallDiagram

section Operations

variable {C C' : FinitePolyhedralComplex h} {H K J : Type*} (D : FiniteWallDiagram C H)

/-- A representative of the coorientation, used to evaluate crossing words. -/
def normal (P : C.walls) : V →ₗ[ℝ] ℝ := (D.exists_normal P).choose

/-- The chosen representative of the coorientation is nonzero. -/
theorem normal_ne_zero (P : C.walls) : D.normal P ≠ 0 :=
  (D.exists_normal P).choose_spec.choose

@[simp] theorem ray_normal (P : C.walls) :
    rayOfNeZero ℝ (D.normal P) (D.normal_ne_zero P) = D.coorientation P :=
  (D.exists_normal P).choose_spec.choose_spec.1

/-- The kernel of the chosen normal is the direction of the wall's affine span. -/
theorem ker_normal (P : C.walls) :
    LinearMap.ker (D.normal P) = (affineSpan ℝ (P : Set V)).direction :=
  (D.exists_normal P).choose_spec.choose_spec.2

/-- Specify coorientations using any choice of defining linear functionals. -/
def ofNormals (n : C.walls → V →ₗ[ℝ] ℝ)
    (hn : ∀ P, LinearMap.ker (n P) = (affineSpan ℝ (P : Set V)).direction)
    (l : C.walls → H) : FiniteWallDiagram C H where
  coorientation P := rayOfNeZero ℝ (n P)
    (FinitePolyhedralComplex.ne_zero_of_ker_eq_wall_direction (P := P) (hn P))
  exists_normal P := ⟨n P,
    FinitePolyhedralComplex.ne_zero_of_ker_eq_wall_direction (P := P) (hn P), rfl, hn P⟩
  label := l

@[simp] theorem ofNormals_label (n : C.walls → V →ₗ[ℝ] ℝ) (hn) (l : C.walls → H) :
    (ofNormals n hn l).label = l := (rfl)

@[simp] theorem ofNormals_coorientation (n : C.walls → V →ₗ[ℝ] ℝ) (hn) (l : C.walls → H)
    (P : C.walls) :
    (ofNormals n hn l).coorientation P = rayOfNeZero ℝ (n P)
      (FinitePolyhedralComplex.ne_zero_of_ker_eq_wall_direction (P := P) (hn P)) := (rfl)

/-- The chosen normal is a positive multiple of any representative of the same ray. -/
theorem exists_pos_normal_eq_smul (P : C.walls) {n : V →ₗ[ℝ] ℝ} (hn : n ≠ 0)
    (hr : D.coorientation P = rayOfNeZero ℝ n hn) :
    ∃ c : ℝ, 0 < c ∧ D.normal P = c • n :=
  ((ray_eq_iff _ _).mp ((D.ray_normal P).trans hr)).exists_pos_right (D.normal_ne_zero P) hn

/-- Reverse selected normals and invert exactly their labels. -/
def reorient [Inv H] (s : C.walls → Bool) : FiniteWallDiagram C H :=
  ofNormals (fun P => if s P then -D.normal P else D.normal P)
    (fun P => by split <;> simp [D.ker_normal])
    (fun P => if s P then (D.label P)⁻¹ else D.label P)
/-- Restrict a diagram to a complex whose walls are contained in those of `C`. -/
def restrict (hW : C'.walls ⊆ C.walls) : FiniteWallDiagram C' H where
  coorientation P := D.coorientation ⟨P.val, hW P.property⟩
  exists_normal P := D.exists_normal ⟨P.val, hW P.property⟩
  label P := D.label ⟨P.val, hW P.property⟩
/-- Map every wall label along a monoid or group homomorphism. -/
def mapLabels [MulOneClass H] [MulOneClass K] (f : H →* K) : FiniteWallDiagram C K where
  coorientation := D.coorientation
  exists_normal := D.exists_normal
  label P := f (D.label P)
@[simp] theorem mapLabels_id [MulOneClass H] : D.mapLabels (MonoidHom.id H) = D := by ext <;> rfl
@[simp] theorem mapLabels_comp [MulOneClass H] [MulOneClass K] [MulOneClass J]
    (f : H →* K) (g : K →* J) : (D.mapLabels f).mapLabels g = D.mapLabels (g.comp f) := by
  ext <;> rfl

/-- Transport a finite wall diagram along an integral affine equivalence. -/
def image {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {i' : N' →+ V'} {h' : Toric.IsIntegralLattice i'} (e : Toric.IntegralAffineEquiv h h') :
    FiniteWallDiagram (C.image e) H :=
  ofNormals (fun Q =>
    (D.normal ((C.wallImageEquiv e).symm Q)).comp e.toAffineEquiv.linear.symm.toLinearMap)
    (fun Q => by
      obtain ⟨P, rfl⟩ := (C.wallImageEquiv e).surjective Q
      rw [Equiv.symm_apply_apply, LinearMap.ker_comp, D.ker_normal,
        C.direction_affineSpan_wallImageEquiv, Submodule.map_equiv_eq_comap_symm])
    (fun Q => D.label ((C.wallImageEquiv e).symm Q))

@[simp] theorem reorient_coorientation [Inv H] (s : C.walls → Bool) (P : C.walls) :
    (D.reorient s).coorientation P =
      if s P then -D.coorientation P else D.coorientation P := by
  rw [reorient, ofNormals_coorientation, ← D.ray_normal P]
  split <;> simp only [neg_rayOfNeZero]

@[simp] theorem restrict_coorientation (hW : C'.walls ⊆ C.walls) (P : C'.walls) :
    (D.restrict hW).coorientation P = D.coorientation ⟨P.val, hW P.property⟩ := (rfl)

@[simp] theorem image_coorientation
    {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {i' : N' →+ V'} {h' : Toric.IsIntegralLattice i'} (e : Toric.IntegralAffineEquiv h h')
    (P : (C.image e).walls) :
    (D.image e).coorientation P = Module.Ray.map e.toAffineEquiv.linear.symm.dualMap
      (D.coorientation ((C.wallImageEquiv e).symm P)) := by
  rw [image, ofNormals_coorientation, ← D.ray_normal, Module.Ray.map_apply]
  -- The dual map acts by precomposition, definitionally the functional used in image.
  rfl

@[simp] theorem reorient_label
    [Inv H] (s : C.walls → Bool) (P : C.walls) :
    (D.reorient s).label P =
      if s P then (D.label P)⁻¹ else D.label P := (rfl)

@[simp] theorem restrict_normal
    (hW : C'.walls ⊆ C.walls) (P : C'.walls) :
    (D.restrict hW).normal P =
      D.normal ⟨P.val, hW P.property⟩ := (rfl)

@[simp] theorem restrict_label
    (hW : C'.walls ⊆ C.walls) (P : C'.walls) :
    (D.restrict hW).label P =
      D.label ⟨P.val, hW P.property⟩ := (rfl)

@[simp] theorem mapLabels_coorientation [MulOneClass H] [MulOneClass K] (f : H →* K)
    (P : C.walls) : (D.mapLabels f).coorientation P = D.coorientation P := (rfl)

@[simp] theorem mapLabels_normal
    [MulOneClass H] [MulOneClass K] (f : H →* K) (P : C.walls) :
    (D.mapLabels f).normal P =
      D.normal P := (rfl)

@[simp] theorem mapLabels_label
    [MulOneClass H] [MulOneClass K] (f : H →* K) (P : C.walls) :
    (D.mapLabels f).label P =
      f (D.label P) := (rfl)

@[simp] theorem image_label
    {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {i' : N' →+ V'} {h' : Toric.IsIntegralLattice i'} (e : Toric.IntegralAffineEquiv h h')
    (P : (C.image e).walls) :
    (D.image e).label P =
      D.label ((C.wallImageEquiv e).symm P) := (rfl)

end Operations

section PathProduct

variable {C C' : FinitePolyhedralComplex h} {H K : Type*} [Group H] [Group K]
  (D : FiniteWallDiagram C H) {x y z : WallComplement (fun P : C.walls => (P : Set V))}

/-- Evaluate the signed crossing word of an admissible polygonal path in the label group, with the
first crossing rightmost. -/
def pathProduct (p : AdmissiblePLPath x y) : H := FreeGroup.lift D.label (p.crossingWord D.normal)

theorem pathProduct_def (p : AdmissiblePLPath x y) :
    D.pathProduct p = FreeGroup.lift D.label (p.crossingWord D.normal) := (rfl)

/-- The path product can be computed with any representatives of the coorientations. -/
theorem pathProduct_eq_lift_crossingWord (n : C.walls → V →ₗ[ℝ] ℝ)
    (hn : ∀ P, ∃ hP, D.coorientation P = rayOfNeZero ℝ (n P) hP)
    (p : AdmissiblePLPath x y) :
    D.pathProduct p = FreeGroup.lift D.label (p.crossingWord n) := by
  choose hP hr using hn
  choose r hpos he using fun P => D.exists_pos_normal_eq_smul P (hP P) (hr P)
  rw [pathProduct_def, funext he, p.crossingWord_smul n r hpos]

/-- Evaluate a segment with any representatives of the coorientations. -/
theorem pathProduct_toPath_of_coorientation (n : C.walls → V →ₗ[ℝ] ℝ)
    (hn : ∀ P, ∃ hP, D.coorientation P = rayOfNeZero ℝ (n P) hP) (e : x ⟶ y) :
    D.pathProduct e.toPath = ((C.orderedCrossings e).reverse.map fun a =>
      FreeGroup.lift D.label (C.crossingLetter n x y a.1)).prod := by
  simp only [D.pathProduct_eq_lift_crossingWord n hn, Quiver.Path.crossingWord_toPath,
    C.segmentCrossingWord_def, map_list_prod, List.map_map, Function.comp_def]

/-- The product along a segment evaluates its signed crossing letters in reverse time order. -/
theorem pathProduct_toPath (e : x ⟶ y) :
    D.pathProduct e.toPath = ((C.orderedCrossings e).reverse.map fun a =>
      FreeGroup.lift D.label (C.crossingLetter D.normal x y a.1)).prod :=
  D.pathProduct_toPath_of_coorientation D.normal (fun P => ⟨_, (D.ray_normal P).symm⟩) e

/-- Evaluating a path product with any representatives of the coorientations gives the
same result. -/
theorem pathProduct_ofNormals (n : C.walls → V →ₗ[ℝ] ℝ) (hn) (l : C.walls → H)
    (p : AdmissiblePLPath x y) :
    (ofNormals n hn l).pathProduct p = FreeGroup.lift l (p.crossingWord n) := by
  rw [pathProduct_eq_lift_crossingWord _ n (fun P => ⟨_, ofNormals_coorientation n hn l P⟩),
    ofNormals_label]

/-- Constant paths have trivial product. -/
@[simp] theorem pathProduct_nil : D.pathProduct (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  simp [pathProduct_def]
/-- Appending a segment multiplies on the left by its product. -/
@[simp] theorem pathProduct_cons (p : AdmissiblePLPath x y) (e : y ⟶ z) :
    D.pathProduct (p.cons e) = D.pathProduct e.toPath * D.pathProduct p := by
  simp [pathProduct_def, Quiver.Hom.toPath]
/-- Concatenation multiplies path products with the later path on the left. -/
@[simp] theorem pathProduct_comp (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.pathProduct (p.comp q) = D.pathProduct q * D.pathProduct p := by simp [pathProduct_def]
/-- Reversing a path inverts its product. -/
@[simp] theorem pathProduct_reverse (p : AdmissiblePLPath x y) :
    D.pathProduct p.reverse = (D.pathProduct p)⁻¹ := by
  simp [pathProduct_def, p.crossingWord_reverse D.normal fun P => (D.ker_normal P).le]

/-- Subdividing a path preserves its product. -/
theorem pathProduct_eq_of_isSubdivision {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    D.pathProduct q = D.pathProduct p := by
  rw [pathProduct_def, pathProduct_def, hpq.crossingWord_eq]

/-- Splitting a segment gives the product of its two parts in reverse order. -/
theorem pathProduct_subdivide {a : WallComplement (fun P : C.walls => (P : Set V))}
    (e : x ⟶ y) (e₁ : x ⟶ a) (e₂ : a ⟶ y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a.val = AffineMap.lineMap x.val y.val t) :
    D.pathProduct e.toPath = D.pathProduct e₂.toPath * D.pathProduct e₁.toPath := by
  simp only [pathProduct_def, Quiver.Path.crossingWord_toPath]
  rw [C.segmentCrossingWord_subdivide D.normal e e₁ e₂ ht ha, map_mul]

/-- A segment crossing one wall contributes its signed label. -/
theorem pathProduct_toPath_eq_of_single_wall (n : C.walls → V →ₗ[ℝ] ℝ)
    (hn : ∀ P, ∃ hP, D.coorientation P = rayOfNeZero ℝ (n P) hP)
    (e : x ⟶ y) {P : C.walls} {t : ℝ}
    (ht : (P, t) ∈ WallComplement.crossings x y)
    (hwall : ∀ {Q s}, (Q, s) ∈ WallComplement.crossings x y → Q = P) :
    D.pathProduct e.toPath =
      if 0 < n P (y.val - x.val) then (D.label P)⁻¹ else D.label P := by
  have hl : C.orderedCrossings e = [(P, t)] :=
    C.orderedCrossings_eq_singleton_of_single_wall e ht hwall
  simp only [D.pathProduct_toPath_of_coorientation n hn e, hl, List.reverse_singleton,
    List.map_singleton,
    List.prod_singleton, C.crossingLetter_def]
  split_ifs <;> simp

/-- When labels on walls with the same affine span commute, the path product equals
`wallPathProduct`, which combines simultaneous crossings. -/
theorem pathProduct_eq_wallPathProduct (n : C.walls → V →ₗ[ℝ] ℝ)
    (hn : ∀ P, ∃ hP, D.coorientation P = rayOfNeZero ℝ (n P) hP)
    (hcomm : ∀ P Q : C.walls, affineSpan ℝ (P : Set V) = affineSpan ℝ (Q : Set V) →
      Commute (D.label P) (D.label Q)) (p : AdmissiblePLPath x y) :
    D.pathProduct p = p.wallPathProduct n D.label hcomm :=
  (D.pathProduct_eq_lift_crossingWord n hn p).trans (p.lift_crossingWord n D.label hcomm)

/-- Mapping the labels applies the homomorphism to every path product. -/
@[simp] theorem pathProduct_mapLabels (f : H →* K) (p : AdmissiblePLPath x y) :
    (D.mapLabels f).pathProduct p = f (D.pathProduct p) := by
  rw [pathProduct_def, pathProduct_def, funext (D.mapLabels_normal f)]
  exact (FreeGroup.lift_unique (f.comp (FreeGroup.lift D.label)) (by simp [mapLabels])).symm
/-- Reversing selected normals and inverting their labels preserves path products. -/
@[simp] theorem pathProduct_reorient (s : C.walls → Bool) (p : AdmissiblePLPath x y) :
    (D.reorient s).pathProduct p = D.pathProduct p := by
  let r : C.walls → ℝ := fun P => if s P then -1 else 1
  have hr : ∀ P, r P ≠ 0 := fun P => by cases hs : s P <;> simp [r, hs]
  have hnorm : (fun P => if s P then -D.normal P else D.normal P) =
      fun P => r P • D.normal P := by
    ext P v; cases hs : s P <;> simp [r, hs]
  have hlift : (FreeGroup.lift D.label).comp (FreeGroup.lift fun Q => if 0 < r Q then
      FreeGroup.of Q else (FreeGroup.of Q)⁻¹) = FreeGroup.lift
        (fun P => if s P then (D.label P)⁻¹ else D.label P) :=
    FreeGroup.ext_hom _ _ fun Q => by cases hs : s Q <;> norm_num [r, hs]
  unfold reorient
  rw [pathProduct_ofNormals, pathProduct_def, hnorm, ← p.lift_crossingWord_smul_ite_inv D.normal
    (fun P => (D.ker_normal P).le) r hr, ← MonoidHom.comp_apply, hlift]

/-- After removing walls with trivial labels, the restricted path has the original product. -/
@[simp] theorem pathProduct_restrict (hW : C'.walls ⊆ C.walls)
    (hlabel : ∀ P : C.walls, P.val ∉ C'.walls → D.label P = 1) (p : AdmissiblePLPath x y) :
    (D.restrict hW).pathProduct ((WallComplement.restrictPrefunctor (fun P : C.walls => (P : Set V))
      fun P : C'.walls => (⟨P.val, hW P.property⟩ : C.walls)).mapPath p) = D.pathProduct p := by
  rw [pathProduct_def, pathProduct_def, funext (D.restrict_normal hW),
    p.crossingWord_restrictPrefunctor hW D.normal]
  refine FreeGroup.lift_unique ((FreeGroup.lift (D.restrict hW).label).comp (C.wallDeletion C')) ?_
  intro P; simp only [MonoidHom.comp_apply, FinitePolyhedralComplex.wallDeletion_of]
  split_ifs with hP <;> simp [restrict, hlabel, hP]

/-- Transporting a path along an integral affine equivalence preserves its path product. -/
@[simp] theorem pathProduct_image {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {i' : N' →+ V'} {h' : Toric.IsIntegralLattice i'}
    (e : Toric.IntegralAffineEquiv h h') (p : AdmissiblePLPath x y) :
    (D.image e).pathProduct ((C.imagePrefunctor e).mapPath p) = D.pathProduct p := by
  unfold image
  rw [pathProduct_ofNormals, C.crossingWord_mapPath_imagePrefunctor e p D.normal
    (fun Q => (D.normal ((C.wallImageEquiv e).symm Q)).comp e.toAffineEquiv.linear.symm.toLinearMap)
    (fun P => by ext v; simp), pathProduct_def]
  exact FreeGroup.lift_unique
    ((FreeGroup.lift (fun Q => D.label ((C.wallImageEquiv e).symm Q))).comp
      (FreeGroup.map (C.wallImageEquiv e)))
    (by simp)

/-- Sufficiently small perturbations of all vertices preserve the path product. -/
theorem exists_pos_pathProduct_eq_of_forall₂_dist_lt (D : FiniteWallDiagram C H)
    {x y : WallComplement (fun P : C.walls => (P : Set V))} (p : AdmissiblePLPath x y) :
    ∃ ε > 0, ∀ {x' y' : WallComplement (fun P : C.walls => (P : Set V))}
      (q : AdmissiblePLPath x' y'),
      List.Forall₂ (fun a b => dist a b < ε) (p.vertices.map WallComplement.val)
        (q.vertices.map WallComplement.val) → D.pathProduct q = D.pathProduct p := by
  obtain ⟨ε, hε, hq⟩ := p.exists_pos_crossingWord_eq_of_forall₂_dist_lt D.normal
    fun P => (D.ker_normal P).le
  exact ⟨ε, hε, fun q hdist => by rw [pathProduct_def, pathProduct_def, hq q hdist]⟩

/-- Path products depend only on the ambient vertex list. -/
theorem pathProduct_eq_of_vertices_eq (D : FiniteWallDiagram C H)
    {x y x' y' : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    D.pathProduct p = D.pathProduct q := by
  obtain ⟨ε, hε, hclose⟩ := D.exists_pos_pathProduct_eq_of_forall₂_dist_lt p
  exact (hclose q (hpq ▸ List.forall₂_same.mpr fun _ _ => by simpa using hε)).symm

/-- Pulling a path back from the image complex computes the transported path product. -/
@[simp] theorem pathProduct_mapPath_imageSymmPrefunctor {N' V' : Type*} [AddCommGroup N']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {i' : N' →+ V'} {h' : Toric.IsIntegralLattice i'}
    (e : Toric.IntegralAffineEquiv h h')
    {x' y' : WallComplement (fun Q : (C.image e).walls => (Q : Set V'))}
    (q : AdmissiblePLPath x' y') :
    D.pathProduct ((C.imageSymmPrefunctor e).mapPath q) = (D.image e).pathProduct q := by
  rw [← D.pathProduct_image e ((C.imageSymmPrefunctor e).mapPath q)]
  refine (D.image e).pathProduct_eq_of_vertices_eq _ _ ?_
  rw [C.vertices_mapPath_imagePrefunctor, C.vertices_mapPath_imageSymmPrefunctor, List.map_map]
  simp [Function.comp_def]

/-- A finite wall diagram is consistent when path products depend only on the endpoints. -/
def IsConsistent : Prop :=
  ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
    D.pathProduct p = D.pathProduct q

/-- In a consistent diagram any two paths with common endpoints give the same product. -/
theorem IsConsistent.pathProduct_eq {D : FiniteWallDiagram C H} (hD : D.IsConsistent)
    (p q : AdmissiblePLPath x y) : D.pathProduct p = D.pathProduct q :=
  hD p q

/-- Consistency means that only the endpoints determine transport. -/
theorem isConsistent_iff : D.IsConsistent ↔
    ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
      D.pathProduct p = D.pathProduct q := Iff.rfl

/-- Consistency is equivalent to trivial transport around every loop. -/
theorem isConsistent_iff_pathProduct_eq_one : D.IsConsistent ↔
    ∀ (x : WallComplement (fun P : C.walls => (P : Set V))) (p : AdmissiblePLPath x x),
      D.pathProduct p = 1 := by
  refine ⟨fun hD x p => by simpa using hD p .nil, fun hloops x y p q => ?_⟩
  have he := hloops x (p.comp q.reverse)
  exact (inv_mul_eq_one.mp (by simpa only [pathProduct_comp, pathProduct_reverse] using he)).symm

/-- It suffices to test loops based at a single allowed vertex. -/
theorem isConsistent_iff_pathProduct_eq_one_at
    (b : WallComplement (fun P : C.walls => (P : Set V))) :
    D.IsConsistent ↔ ∀ p : AdmissiblePLPath b b, D.pathProduct p = 1 := by
  rw [isConsistent_iff_pathProduct_eq_one]
  refine ⟨fun h => h b, fun h x p => ?_⟩
  obtain ⟨q⟩ := C.nonempty_admissiblePLPath b x
  have hp := h ((q.comp p).comp q.reverse)
  simp only [pathProduct_comp, pathProduct_reverse] at hp
  exact mul_eq_right.mp (inv_mul_eq_one.mp hp).symm

/-- A diagram is consistent exactly when its labels kill every isolating joint meridian word. -/
theorem isConsistent_iff_jointMeridianWords (n : C.walls → V →ₗ[ℝ] ℝ)
    (hn : ∀ P, ∃ hP, D.coorientation P = rayOfNeZero ℝ (n P) hP) :
    D.IsConsistent ↔ ∀ g ∈ C.jointMeridianWords n Set.univ, FreeGroup.lift D.label g = 1 := by
  have hker (P : C.walls) : (n P).ker ≤ (affineSpan ℝ (P : Set V)).direction := by
    obtain ⟨hP, hr⟩ := hn P
    obtain ⟨r, hr', he⟩ := D.exists_pos_normal_eq_smul P hP hr
    rw [← D.ker_normal P, he, LinearMap.ker_smul _ r hr'.ne']
  simpa only [IsConsistent, D.pathProduct_eq_lift_crossingWord n hn, Set.subset_def,
    SetLike.mem_coe, MonoidHom.mem_ker]
    using C.lift_crossingWord_eq_iff_jointMeridianWords_subset_ker hker D.label

/-- A group homomorphism on labels preserves consistency. -/
theorem IsConsistent.mapLabels {D : FiniteWallDiagram C H} (hD : D.IsConsistent) (f : H →* K) :
    (D.mapLabels f).IsConsistent :=
  fun _ _ p q => by simpa only [pathProduct_mapLabels] using congrArg f (hD p q)

variable {D} (hD : D.IsConsistent)

include hD in
/-- Between off-wall points of a consistent complex there is a unique common path product. -/
theorem IsConsistent.existsUnique_pathProduct
    (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    ∃! a, ∀ p : AdmissiblePLPath x y, D.pathProduct p = a := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  exact ⟨D.pathProduct p, fun q => hD.pathProduct_eq q p, fun _ ha => (ha p).symm⟩

/-- Transport between off-wall points of a consistent complex is their common path product. -/
def IsConsistent.transport (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    H :=
  (hD.existsUnique_pathProduct x y).exists.choose

/-- Every admissible path computes transport between its endpoints. -/
theorem IsConsistent.pathProduct_eq_transport (p : AdmissiblePLPath x y) :
    D.pathProduct p = hD.transport x y :=
  (hD.existsUnique_pathProduct x y).exists.choose_spec p

/-- Transport from a point to itself is the identity. -/
@[simp]
theorem IsConsistent.transport_self : hD.transport x x = 1 :=
  (hD.pathProduct_eq_transport Quiver.Path.nil).symm.trans D.pathProduct_nil

/-- Successive transports compose with the later transport on the left. -/
@[simp]
theorem IsConsistent.transport_mul_transport :
    hD.transport y z * hD.transport x y = hD.transport x z := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  obtain ⟨q⟩ := C.nonempty_admissiblePLPath y z
  rw [← hD.pathProduct_eq_transport q, ← hD.pathProduct_eq_transport p,
    ← D.pathProduct_comp, hD.pathProduct_eq_transport]

/-- Reversing the endpoints inverts transport. -/
theorem IsConsistent.transport_symm : hD.transport y x = (hD.transport x y)⁻¹ := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  rw [← hD.pathProduct_eq_transport p.reverse, D.pathProduct_reverse, hD.pathProduct_eq_transport]

/-- Transport commutes with homomorphisms on labels. -/
@[simp] theorem IsConsistent.transport_mapLabels
    (φ : H →* K) (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    (hD.mapLabels φ).transport x y = φ (hD.transport x y) := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  rw [← (hD.mapLabels φ).pathProduct_eq_transport p, ← hD.pathProduct_eq_transport p,
    pathProduct_mapLabels]

end PathProduct

end FiniteWallDiagram

end TauCeti
