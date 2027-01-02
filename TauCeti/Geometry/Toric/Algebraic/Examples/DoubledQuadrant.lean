/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.ConeComplex.Fan
public import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import TauCeti.Geometry.Convex.Cone.Basis

/-!
# Two quadrants glued along both boundary rays

Glue two copies `Q₀` and `Q₁` of the quadrant `ℝ²_{≥0}`, with its lattice `ℤ²`, along their common
boundary. The result is a cone complex with five cells: a zero cell, two rays `r₀` and `r₁`, and
the two quadrants, each containing both rays. The two quadrants share two faces of dimension one
and no largest common face. Two cones of a fan always meet in one common face, so this cone complex
is not the complex of any fan: cone complexes are strictly more general than fans.

The complex is built by pulling the complex of the faces of the quadrant back along the map that
folds the two quadrants onto one.

## Main declarations

* `TauCeti.Toric.DoubledQuadrantCell`: the poset of the five cells.
* `TauCeti.Toric.doubledQuadrant`: the cone complex.
* `TauCeti.Toric.DoubledQuadrantCell.not_exists_isGLB_quadrant`: the two quadrants have no largest
  common face.
* `TauCeti.Toric.face_doubledQuadrant`: its face morphisms are the inclusions of the faces of the
  quadrant.
* `TauCeti.Toric.isEmpty_iso_doubledQuadrant_ofFan`: it is not the complex of a fan.

The other two ways of attaching a single ray to a quadrant, along one boundary ray or along both, do
not give cone complexes, by `TauCeti.Toric.ConeComplex.four_le_natCard`.

## Implementation notes

The body of `doubledQuadrant` is exposed, so that the lattices and real vector spaces of its cells
reduce to those of the cones of a fan. The statement of `face_doubledQuadrant` needs this.

## References

* R. Cavalieri, M. Chan, M. Ulirsch and J. Wise, *A moduli stack of tropical curves*, §2.1.
-/

public section

namespace TauCeti.Toric

/-! ### The poset of cells -/

/-- The cells of two quadrants glued along both boundary rays. -/
inductive DoubledQuadrantCell
  /-- The zero cell. -/
  | zero
  /-- The ray spanned by the `k`-th basis vector, common to the two quadrants. -/
  | ray (k : Fin 2)
  /-- One of the two quadrants. -/
  | quadrant (k : Fin 2)
  deriving DecidableEq, Fintype

namespace DoubledQuadrantCell

/-- The basis vectors contained in a cell. -/
def generators : DoubledQuadrantCell → Finset (Fin 2)
  | zero => ∅
  | ray k => {k}
  | quadrant _ => Finset.univ

@[simp] theorem generators_zero : zero.generators = ∅ := (rfl)
@[simp] theorem generators_ray (k : Fin 2) : (ray k).generators = {k} := (rfl)
@[simp] theorem generators_quadrant (k : Fin 2) : (quadrant k).generators = Finset.univ := (rfl)

/-- Distinct cells are comparable exactly when one has fewer generators than the other: the zero
cell lies in both rays, and each ray lies in both quadrants. -/
instance : PartialOrder DoubledQuadrantCell where
  le a b := a = b ∨ a.generators ⊂ b.generators
  le_refl _ := .inl rfl
  le_trans := by
    rintro a b c (rfl | hab) (rfl | hbc)
    exacts [.inl rfl, .inr hbc, .inr hab, .inr (hab.trans hbc)]
  le_antisymm := by
    rintro a b (rfl | hab) (h | hba)
    exacts [rfl, rfl, h.symm, (hab.asymm hba).elim]

theorem le_iff {a b : DoubledQuadrantCell} :
    a ≤ b ↔ a = b ∨ a.generators ⊂ b.generators := Iff.rfl

instance : DecidableLE DoubledQuadrantCell := fun _ _ ↦ decidable_of_iff _ le_iff.symm

/-- Each ray is a face of each of the two quadrants. -/
theorem ray_le_quadrant (k l : Fin 2) : ray k ≤ quadrant l := by
  decide +revert

theorem generators_mono : Monotone generators := by
  rintro a b (rfl | h)
  exacts [le_rfl, h.le]

/-- Every set of generators of a cell spans exactly one cell below it. -/
theorem existsUnique_le_generators_eq :
    ∀ (b : DoubledQuadrantCell), ∀ A ⊆ b.generators, ∃! c, c ≤ b ∧ c.generators = A := by
  simp only [ExistsUnique]
  decide

/-- **The two quadrants have no largest common face.** -/
theorem not_exists_isGLB_quadrant : ¬ ∃ c, IsGLB {quadrant 0, quadrant 1} c := by
  rintro ⟨c, hc⟩
  have hc₀ : c ≤ quadrant 0 := hc.1 (by simp)
  have hc₁ : c ≤ quadrant 1 := hc.1 (by simp)
  have hr (k : Fin 2) : ray k ≤ c := hc.2 <| by
    simp [lowerBounds, ray_le_quadrant]
  clear hc
  revert hc₀ hc₁ hr
  decide +revert

end DoubledQuadrantCell

/-! ### The cone complex -/

/-- The quadrant `ℝ²_{≥0}`, spanned by the images of the standard basis vectors of `ℤ²`. -/
noncomputable def quadrant : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ
    (Set.range fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 2) (Pi.basisFun ℤ (Fin 2) k))

theorem quadrant_def : quadrant = PointedCone.hull ℝ
    (Set.range fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 2) (Pi.basisFun ℤ (Fin 2) k)) :=
  (rfl)

/-- A vector lies in the quadrant exactly when its two coordinates are nonnegative. -/
@[simp]
theorem mem_quadrant {x : Fin 2 → ℝ} : x ∈ quadrant ↔ ∀ k, 0 ≤ x k := by
  have h : (fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 2) (Pi.basisFun ℤ (Fin 2) k)) =
      Pi.basisFun ℝ (Fin 2) := by
    ext k l
    simp [Pi.single_apply]
  rw [quadrant_def, h, Module.Basis.mem_pointedCone_hull_range_iff]
  simp only [Pi.basisFun_repr]

/-- The quadrant is a toric cone for the standard lattice. -/
theorem isToricCone_quadrant :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrant := by
  have h := (isRegularCone_hull_image_basis (isIntegralLattice_intCast 2) (Pi.basisFun ℤ (Fin 2))
    Set.univ).toIsToricCone
  rwa [Set.image_univ, ← Set.range_comp] at h

/-- The map folding two quadrants glued along their boundary onto one quadrant: it sends a cell to
the face of the quadrant spanned by its generators. -/
noncomputable def doubledQuadrantFold : DoubledQuadrantCell →o
    (Fan.ofCone (isIntegralLattice_intCast 2) isToricCone_quadrant).cones where
  toFun c := (Fan.conesOfConeOrderIso _ _).symm <| (PointedCone.faceOrderIsoSet
    ((isIntegralLattice_intCast 2).linearIndependent_basis (Pi.basisFun ℤ (Fin 2)))
      quadrant_def).symm c.generators
  monotone' _ _ h := (OrderIso.monotone _) <| (OrderIso.monotone _) <|
    Finset.coe_subset.2 (DoubledQuadrantCell.generators_mono h)

/-- The fold sends a cell to the cone spanned by its generators. -/
@[simp]
theorem coe_doubledQuadrantFold (c : DoubledQuadrantCell) :
    (doubledQuadrantFold c : PointedCone ℝ (Fin 2 → ℝ)) = PointedCone.hull ℝ
      ((fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 2) (Pi.basisFun ℤ (Fin 2) k)) ''
        c.generators) :=
  (Fan.coe_conesOfConeOrderIso_symm _ _ _).trans
    (PointedCone.faceOrderIsoSet_symm_apply_toPointedCone _ _ _)

/-- The fold sends each of the two quadrants to the whole quadrant. -/
theorem coe_doubledQuadrantFold_quadrant (k : Fin 2) :
    (doubledQuadrantFold (.quadrant k) : PointedCone ℝ (Fin 2 → ℝ)) = quadrant := by
  rw [coe_doubledQuadrantFold, quadrant_def, DoubledQuadrantCell.generators_quadrant,
    Finset.coe_univ, Set.image_univ]

/-- The fold is bijective from the cells below a cell to the faces of its image. -/
theorem existsUnique_le_doubledQuadrantFold_eq (b : DoubledQuadrantCell) :
    ∀ τ ≤ doubledQuadrantFold b, ∃! c, c ≤ b ∧ doubledQuadrantFold c = τ := by
  intro τ hτ
  let e := (Fan.conesOfConeOrderIso (isIntegralLattice_intCast 2) isToricCone_quadrant).trans
    (PointedCone.faceOrderIsoSet
      ((isIntegralLattice_intCast 2).linearIndependent_basis (Pi.basisFun ℤ (Fin 2))) quadrant_def)
  have he (c : DoubledQuadrantCell) : doubledQuadrantFold c = τ ↔ (c.generators : Set _) = e τ :=
    e.symm_apply_eq
  obtain ⟨A, hA⟩ := (e τ).toFinite.exists_finset_coe
  have hb : A ⊆ b.generators := Finset.coe_subset.1 (hA.trans_le (e.le_symm_apply.1 hτ))
  simpa only [he, ← hA, Finset.coe_inj] using b.existsUnique_le_generators_eq A hb

/-- Two quadrants glued along both boundary rays, as a cone complex. -/
@[expose] noncomputable def doubledQuadrant : ConeComplex DoubledQuadrantCell :=
  (ConeComplex.ofFan _).comap doubledQuadrantFold existsUnique_le_doubledQuadrantFold_eq

/-- The doubled quadrant is the pullback of the complex of the faces of the quadrant along the
fold. -/
theorem doubledQuadrant_def : doubledQuadrant =
    (ConeComplex.ofFan _).comap doubledQuadrantFold existsUnique_le_doubledQuadrantFold_eq := (rfl)

/-- The cell of the doubled quadrant at `c` is the face of the quadrant spanned by the generators of
`c`. In particular the cells at `quadrant 0` and `quadrant 1` are both the quadrant, by
`TauCeti.Toric.coe_doubledQuadrantFold_quadrant`. -/
@[simp]
theorem cell_doubledQuadrant (c : DoubledQuadrantCell) :
    doubledQuadrant.cell c = .ofIsToricCone (isIntegralLattice_intCast 2)
      (Fan.isToricCone _ (doubledQuadrantFold c).property) := (rfl)

/-- The face morphisms of the doubled quadrant are the inclusions of faces of the quadrant. In
particular each ray is glued to both quadrants along the same boundary ray. -/
@[simp]
theorem face_doubledQuadrant {c d : DoubledQuadrantCell} (h : c ≤ d) :
    doubledQuadrant.face h = IntegralCone.inclusion (isIntegralLattice_intCast 2)
      (Fan.isToricCone _ (doubledQuadrantFold d).property)
      (Fan.isToricCone _ (doubledQuadrantFold c).property) (doubledQuadrantFold.monotone h) :=
  (rfl)

/-- The complex of two quadrants glued along both boundary rays is not isomorphic to the complex of
a fan. -/
theorem isEmpty_iso_doubledQuadrant_ofFan {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) :
    IsEmpty (doubledQuadrant.Iso (ConeComplex.ofFan Φ)) := by
  refine ⟨fun e ↦ DoubledQuadrantCell.not_exists_isGLB_quadrant
    ⟨e.orderIso.symm (e.orderIso (.quadrant 0) ⊓ e.orderIso (.quadrant 1)),
      .of_image e.orderIso.le_iff_le ?_⟩⟩
  rw [OrderIso.apply_symm_apply, Set.image_pair]
  exact isGLB_pair

end TauCeti.Toric
