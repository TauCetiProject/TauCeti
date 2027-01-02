/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.Algebra.TemperleyLieb.Category.Symmetry
public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Glue
import Mathlib.LinearAlgebra.Basis.Bilinear
import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# The vertical reflection dagger on the linear Temperley–Lieb category

* `TauCeti.TLCat.instDaggerCategory` and `TauCeti.TLCat.instDaggerPreadditive` give the additive
  vertical reflection dagger. The instances on Mathlib's `CategoryTheory.End` then make each
  endomorphism algebra a star ring.

The dagger uses `TauCeti.TLCat.verticalReflectHom`, which fixes the coefficients and
reverses composition by `TauCeti.TLCat.verticalReflectHom_comp`.

* `TauCeti.TLCat.verticalReflectHom_tensorHom` and `TauCeti.TLCat.instDaggerMonoidalCategory`:
  vertical reflection preserves tensor products, in the same order, so it is a contravariant
  monoidal involution.

* `TauCeti.TLCat.dagger_whiskerLeft_cup_whiskerRight`,
  `TauCeti.TLCat.dagger_whiskerLeft_cap_whiskerRight`: vertical reflection exchanges the cup and the
  cap with straight strands on both sides.

* `TauCeti.TLCat.dagger_diagBasis_glue`, `TauCeti.TLCat.star_of_diagBasis_glue`: turning the
  diagram glued from two half-diagrams upside down exchanges the two halves.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845,
  Definition 2.1.5 for the underlying reflection of diagrams.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

variable {R : Type*} [CommRing R] {δ : R}

/-- Turning diagrams upside down is an identity-on-objects contravariant involution. -/
noncomputable instance instDaggerCategory : DaggerCategory (TLCat R δ) where
  dagger := fun {X Y} => verticalReflectHom X.as Y.as
  dagger_id X := verticalReflectHom_id X.as
  dagger_comp f g := verticalReflectHom_comp f g
  dagger_dagger f := verticalReflectHom_verticalReflectHom _ _ f

/-- Simplify the dagger to linear vertical reflection so the diagram-basis and linear-map
simp lemmas apply. -/
@[simp]
theorem dagger_eq_verticalReflectHom {n m : ℕ} (f : (of n : TLCat R δ) ⟶ of m) :
    dagger f = verticalReflectHom n m f := (rfl)

/-- Vertical reflection is additive, so composition and the dagger give a star ring on each
endomorphism algebra. -/
instance instDaggerPreadditive : DaggerPreadditive (TLCat R δ) where
  dagger_add {X Y} f g := (verticalReflectHom X.as Y.as).map_add f g

/-- Vertical reflection leaves scalars unchanged. -/
theorem dagger_smul_eq_smul_dagger {X Y : TLCat R δ} (r : R) (f : X ⟶ Y) :
    dagger (r • f) = r • dagger f :=
  (verticalReflectHom X.as Y.as).map_smul r f

/-- With trivial scalar star, vertical reflection is compatible with the scalar involution. -/
instance instDaggerLinear [Star R] [TrivialStar R] : DaggerLinear R (TLCat R δ) where
  dagger_smul r f := by rw [star_trivial, dagger_smul_eq_smul_dagger]

/-- The diagram algebra star commutes with multiplication by any coefficient. -/
@[simp]
theorem star_smul_end (X : TLCat R δ) (r : R) (x : End X) :
    star (r • x) = r • star x := by
  ext
  simp only [End.star_asHom, End.smul_asHom, dagger_smul_eq_smul_dagger]

/-! ### Vertical reflection is monoidal -/

/-- **Vertical reflection preserves tensor products**: turning a juxtaposition upside down turns
each factor upside down and keeps their order. -/
@[simp]
theorem verticalReflectHom_tensorHom {n m n' m' : ℕ} (f : (of n : TLCat R δ) ⟶ of m)
    (g : (of n' : TLCat R δ) ⟶ of m') :
    verticalReflectHom (n + n') (m + m') (f ⊗ₘ g) =
      verticalReflectHom n m f ⊗ₘ verticalReflectHom n' m' g := by
  -- Both sides are bilinear in `f` and `g`, so it suffices to compare them on diagrams.
  let reflectAfter := (tensorHomLinear (R := R) (W := (of n : TLCat R δ)) (X := of m)
    (Y := of n') (Z := of m')).compr₂ (verticalReflectHom (n + n') (m + m')).toLinearMap
  let reflectBefore := (tensorHomLinear (R := R) (W := (of m : TLCat R δ)) (X := of n)
    (Y := of m') (Z := of n')).compl₁₂ (verticalReflectHom n m).toLinearMap
      (verticalReflectHom n' m').toLinearMap
  suffices h : reflectAfter = reflectBefore by
    simpa [reflectAfter, reflectBefore] using LinearMap.ext_iff₂.mp h f g
  apply LinearMap.ext_basis (diagBasis (of n) (of m)) (diagBasis (of n') (of m'))
  intro x y
  simp only [reflectAfter, reflectBefore, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    tensorHomLinear_apply, LinearEquiv.coe_toLinearMap]
  rw [diagBasis_eq_linearize_map, diagBasis_eq_linearize_map, ← linearize_map_tensorHom,
    verticalReflectHom_linearize_map, verticalReflectHom_linearize_map,
    verticalReflectHom_linearize_map]
  exact (congrArg (linearize R δ).map
    (TLDiagCat.hom_ext (TLDiagram.verticalReflect_tensor _ _))).trans (linearize_map_tensorHom _ _)

/-- **The linear Temperley–Lieb category is dagger monoidal**: vertical reflection is a
contravariant involution that preserves tensor products of morphisms, and the structure
isomorphisms, being transports, are unitary. -/
instance instDaggerMonoidalCategory : DaggerMonoidalCategory (TLCat R δ) where
  dagger_whiskerLeft X Y Z f := by
    obtain ⟨n⟩ := X; obtain ⟨m⟩ := Y; obtain ⟨p⟩ := Z
    rw [← id_tensorHom, ← id_tensorHom]
    simp only [tensorObj_of, dagger_eq_verticalReflectHom, verticalReflectHom_tensorHom,
      verticalReflectHom_id]
  dagger_whiskerRight {X Y} f Z := by
    obtain ⟨n⟩ := X; obtain ⟨m⟩ := Y; obtain ⟨p⟩ := Z
    rw [← tensorHom_id, ← tensorHom_id]
    simp only [tensorObj_of, dagger_eq_verticalReflectHom, verticalReflectHom_tensorHom,
      verticalReflectHom_id]
  isUnitary_associator _ _ _ := by rw [associator_hom]; exact isUnitary_eqToHom _
  isUnitary_leftUnitor _ := by rw [leftUnitor_hom]; exact isUnitary_eqToHom _
  isUnitary_rightUnitor _ := by rw [rightUnitor_hom]; exact isUnitary_eqToHom _

/-- A cup with straight strands on both sides, turned upside down, is the cap with the same straight
strands. The morphisms are between objects `of _` of sums, which agree with the tensor products by
definition (`TauCeti.TLCat.tensorObj_of`). -/
theorem dagger_whiskerLeft_cup_whiskerRight (a b : ℕ) :
    dagger ((of a ◁ cup : (of a : TLCat R δ) ⟶ of (a + 2)) ▷ of b :
        (of (a + b) : TLCat R δ) ⟶ of (a + 2 + b)) =
      ((of a ◁ cap : (of (a + 2) : TLCat R δ) ⟶ of a) ▷ of b :
        (of (a + 2 + b) : TLCat R δ) ⟶ of (a + b)) :=
  (dagger_whiskerRight _ _).trans (by simp)

/-- A cap with straight strands on both sides, turned upside down, is the cup with the same straight
strands. -/
theorem dagger_whiskerLeft_cap_whiskerRight (a b : ℕ) :
    dagger ((of a ◁ cap : (of (a + 2) : TLCat R δ) ⟶ of a) ▷ of b :
        (of (a + 2 + b) : TLCat R δ) ⟶ of (a + b)) =
      ((of a ◁ cup : (of a : TLCat R δ) ⟶ of (a + 2)) ▷ of b :
        (of (a + b) : TLCat R δ) ⟶ of (a + 2 + b)) := by
  rw [← dagger_whiskerLeft_cup_whiskerRight, dagger_dagger]

/-! ### Diagrams glued from half-diagrams -/

/-- Turning the diagram glued from half-diagrams `t` below and `s` above upside down gives the
diagram glued from `s` below and `t` above. -/
theorem dagger_diagBasis_glue {n m k : ℕ} (t : HalfDiagram n k) (s : HalfDiagram m k) :
    dagger (diagBasis (of n : TLCat R δ) (of m) (t.glue s)) =
      diagBasis (of m) (of n) (s.glue t) := by
  rw [dagger_eq_verticalReflectHom, diagBasis_eq_linearize_map, verticalReflectHom_linearize_map,
    TLDiagram.verticalReflect_mk_glue, ← diagBasis_eq_linearize_map]

/-- In the endomorphism algebra of `of n`, the star of the diagram glued from half-diagrams `t`
below and `s` above is the diagram glued from `s` below and `t` above. -/
@[simp]
theorem star_of_diagBasis_glue {n k : ℕ} (t s : HalfDiagram n k) :
    star (End.of (diagBasis (of n : TLCat R δ) (of n) (t.glue s))) =
      End.of (diagBasis (of n : TLCat R δ) (of n) (s.glue t)) := by
  rw [← End.of_dagger, dagger_diagBasis_glue]

end TauCeti.TLCat
