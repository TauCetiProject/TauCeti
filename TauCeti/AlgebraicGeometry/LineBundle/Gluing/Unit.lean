/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Units.Prod
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-!
# Comparing two local identifications of line bundles

On a commutative square of schemes, identifications on the two sides differ over the
corner by a unit. Its class modulo the ratios of units from the two sides is independent
of both identifications. On a conductor square of a nodal curve the corner is the scheme
of branches, so this retains separate values even at a self-intersection.

The unit is 1 exactly when the identifications agree on the corner (`gluingUnit_eq_one_iff`),
in particular for restrictions of a global isomorphism (`gluingUnit_mapIso`). It is
multiplicative under composition (`gluingUnit_trans`).

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, §§2–3.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

namespace CategoryTheory.CommSq

variable (h : CommSq i j f g)
    {L M : Z.Modules} [SheafOfModules.isInvertible Z M]
    (a : (pullback f).obj L ≅ (pullback f).obj M)
    (b : (pullback g).obj L ≅ (pullback g).obj M)

/-- The factor taking the identification via `X` to that via `Y` on `W`. -/
noncomputable def gluingUnit : Γ(W, ⊤)ˣ :=
  (((pullback j).obj ((pullback g).obj M)).existsUnique_comp_globalSectionsSmul_eq
    ((pullback i).mapIso a ≪≫ (pullbackCompIsoOfCommSq h).app M)
    ((pullbackCompIsoOfCommSq h).app L ≪≫ (pullback j).mapIso b)).choose

/-- The comparison unit is the unique unit reconciling the two pullbacks. -/
theorem eq_gluingUnit_iff (z : Γ(W, ⊤)ˣ) :
    z = h.gluingUnit a b ↔
      (pullback i).map a.hom ≫ (pullbackCompIsoOfCommSq h).hom.app M ≫ globalSectionsSmul _ z =
        (pullbackCompIsoOfCommSq h).hom.app L ≫ (pullback j).map b.hom := by
  rw [eq_comm]
  unfold gluingUnit
  simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_obj,
    Category.assoc] using
    (((pullback j).obj ((pullback g).obj M)).existsUnique_comp_globalSectionsSmul_eq
      ((pullback i).mapIso a ≪≫ (pullbackCompIsoOfCommSq h).app M)
      ((pullbackCompIsoOfCommSq h).app L ≪≫ (pullback j).mapIso b)).choose_eq_iff (a := z)

/-- Multiplication by the comparison unit reconciles the two pullbacks. -/
@[reassoc] theorem gluingUnit_spec :
    (pullback i).map a.hom ≫ (pullbackCompIsoOfCommSq h).hom.app M ≫
      globalSectionsSmul _ (h.gluingUnit a b) =
    (pullbackCompIsoOfCommSq h).hom.app L ≫ (pullback j).map b.hom :=
  (h.eq_gluingUnit_iff a b _).mp rfl

/-- The unit is 1 exactly when the two identifications agree on `W`. -/
theorem gluingUnit_eq_one_iff :
    h.gluingUnit a b = 1 ↔
      (pullback i).map a.hom ≫ (pullbackCompIsoOfCommSq h).hom.app M =
        (pullbackCompIsoOfCommSq h).hom.app L ≫ (pullback j).map b.hom := by
  rw [eq_comm, h.eq_gluingUnit_iff, Units.val_one, globalSectionsSmul_one, Category.comp_id]

/-- Restrictions of a global isomorphism have comparison unit 1. -/
@[simp] theorem gluingUnit_mapIso (e : L ≅ M) :
    h.gluingUnit ((pullback f).mapIso e) ((pullback g).mapIso e) = 1 :=
  (h.gluingUnit_eq_one_iff _ _).mpr ((pullbackCompIsoOfCommSq h).hom.naturality e.hom)

@[simp] theorem gluingUnit_refl :
    h.gluingUnit (L := M) (Iso.refl _) (Iso.refl _) = 1 := by
  simp [gluingUnit_eq_one_iff]

/-- Comparison units multiply under composition of identifications. -/
@[simp] theorem gluingUnit_trans {N : Z.Modules} [SheafOfModules.isInvertible Z N]
    (a' : (pullback f).obj M ≅ (pullback f).obj N)
    (b' : (pullback g).obj M ≅ (pullback g).obj N) :
    h.gluingUnit (a ≪≫ a') (b ≪≫ b') = h.gluingUnit a b * h.gluingUnit a' b' := by
  rw [eq_comm, h.eq_gluingUnit_iff]
  simp only [Iso.trans_hom, Functor.map_comp, Units.val_mul, globalSectionsSmul_mul,
    Functor.comp_obj, Category.assoc]
  rw [h.gluingUnit_spec_assoc a' b', ← globalSectionsSmul_naturality,
    h.gluingUnit_spec_assoc a b]

/-- Reversing both local identifications inverts the comparison unit. -/
@[simp] theorem gluingUnit_symm [SheafOfModules.isInvertible Z L] :
    h.gluingUnit a.symm b.symm = (h.gluingUnit a b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← h.gluingUnit_trans a b a.symm b.symm]
  simp

/-- After rescaling by `x` and `y`, the residual discrepancy is `z` precisely when
multiplying `z` by the ratio of the two rescalings recovers the original unit. -/
theorem mul_unitsDivHom_eq_gluingUnit_iff (x : Γ(X, ⊤)ˣ) (y : Γ(Y, ⊤)ˣ)
    (z : Γ(W, ⊤)ˣ) :
    z * MonoidHom.unitsDivHom i.appTop.hom.toMonoidHom j.appTop.hom.toMonoidHom (x, y) =
      h.gluingUnit a b ↔
    (pullback i).map (a.hom ≫ globalSectionsSmul _ x) ≫
      (pullbackCompIsoOfCommSq h).hom.app M ≫ globalSectionsSmul _ z =
    (pullbackCompIsoOfCommSq h).hom.app L ≫
      (pullback j).map (b.hom ≫ globalSectionsSmul _ y) := by
  symm
  simp only [Functor.map_comp, pullback_map_globalSectionsSmul, Category.assoc]
  rw [globalSectionsSmul_naturality_assoc, ← h.gluingUnit_spec_assoc a b]
  simp only [cancel_epi, Functor.comp_obj, ← globalSectionsSmul_mul]
  rw [(globalSectionsSmul_injective ((pullback j).obj ((pullback g).obj M))).eq_iff,
    MonoidHom.unitsDivHom_apply, ← mul_div_assoc, div_eq_iff_eq_mul, mul_comm (h.gluingUnit a b)]
  rw [Units.ext_iff]
  simp only [Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom]

/-- Rescaling both local identifications divides their comparison unit by the ratio of
the restrictions of the two rescaling units. -/
theorem gluingUnit_trans_globalSectionsSmul (x : Γ(X, ⊤)ˣ) (y : Γ(Y, ⊤)ˣ) :
    h.gluingUnit (a ≪≫ asIso (globalSectionsSmul _ x)) (b ≪≫ asIso (globalSectionsSmul _ y)) =
      h.gluingUnit a b /
        MonoidHom.unitsDivHom i.appTop.hom.toMonoidHom j.appTop.hom.toMonoidHom (x, y) := by
  rw [eq_comm, h.eq_gluingUnit_iff]
  simp only [Iso.trans_hom, asIso_hom]
  rw [← h.mul_unitsDivHom_eq_gluingUnit_iff, div_mul_cancel]

/-- For scalar automorphisms the comparison unit is the restriction of `y` divided
by the restriction of `x`. -/
@[simp] theorem gluingUnit_globalSectionsSmul (x : Γ(X, ⊤)ˣ) (y : Γ(Y, ⊤)ˣ) :
    h.gluingUnit (L := M) (asIso (globalSectionsSmul _ x)) (asIso (globalSectionsSmul _ y)) =
      (MonoidHom.unitsDivHom i.appTop.hom.toMonoidHom j.appTop.hom.toMonoidHom (x, y))⁻¹ := by
  simpa only [Iso.refl_trans, gluingUnit_refl, one_div] using
    h.gluingUnit_trans_globalSectionsSmul (L := M) (Iso.refl _) (Iso.refl _) x y

/-- Changing the local identifications preserves the class modulo ratios of units. -/
theorem gluingUnit_div_mem_range
    (a' : (pullback f).obj L ≅ (pullback f).obj M)
    (b' : (pullback g).obj L ≅ (pullback g).obj M) :
    h.gluingUnit a b / h.gluingUnit a' b' ∈
      (MonoidHom.unitsDivHom i.appTop.hom.toMonoidHom j.appTop.hom.toMonoidHom).range := by
  obtain ⟨x, hx, -⟩ := ((pullback f).obj M).existsUnique_comp_globalSectionsSmul_eq a a'
  obtain ⟨y, hy, -⟩ := ((pullback g).obj M).existsUnique_comp_globalSectionsSmul_eq b b'
  refine ⟨(x, y), ?_⟩
  have ex : a ≪≫ asIso (globalSectionsSmul _ x) = a' := Iso.ext (by simpa using hx)
  have ey : b ≪≫ asIso (globalSectionsSmul _ y) = b' := Iso.ext (by simpa using hy)
  rw [← ex, ← ey, h.gluingUnit_trans_globalSectionsSmul, div_div_cancel]

end CategoryTheory.CommSq
