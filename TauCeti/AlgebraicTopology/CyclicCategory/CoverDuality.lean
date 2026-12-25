/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Cover
public import TauCeti.AlgebraicTopology.CyclicCategory.Duality

/-!
# Cyclic duality and edgewise subdivision

Connes' duality descends to every cyclic cover `Λ_r`. Translation by `kr` periods on a morphism
induces translation by `-kr` periods on each adjoint. Edgewise subdivision changes the periods
and keeps the underlying monotone map on the integers, hence preserves these adjoints.

The two commutative squares of Nikolaus–Scholze, Proposition B.17, are equalities of functors
`TauCeti.ParacyclicCategory.subdivision_comp_leftAdjointFunctor` and
`TauCeti.CyclicCover.subdivision_comp_leftAdjointFunctor`. These identify the two orders of
subdivision and duality used in the cyclic indexing of the cyclotomic Frobenius.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203–409,
  Appendix B, Proposition B.17.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

namespace ParacyclicCategory

variable (r : ℕ) {a b : ParacyclicCategory}

/-- Taking left adjoints respects the congruence defining the cyclic cover. -/
lemma coverRel_leftAdjoint {f g : a ⟶ b} (h : coverRel r f g) :
    coverRel r (leftAdjoint f) (leftAdjoint g) := by
  obtain ⟨k, hk⟩ := (coverRel_iff r f g).1 h
  refine (coverRel_iff r _ _).2 ⟨-k, fun y ↦ eq_of_forall_ge_iff fun x ↦ ?_⟩
  rw [gc_leftAdjoint, hk, ← map_add_mul_len, ← gc_leftAdjoint, neg_mul, neg_mul,
    add_neg_le_iff_le_add]

/-- Taking right adjoints respects the congruence defining the cyclic cover. -/
lemma coverRel_rightAdjoint {f g : a ⟶ b} (h : coverRel r f g) :
    coverRel r (rightAdjoint f) (rightAdjoint g) := by
  obtain ⟨k, hk⟩ := (coverRel_iff r f g).1 h
  refine (coverRel_iff r _ _).2 ⟨-k, fun y ↦ eq_of_forall_le_iff fun x ↦ ?_⟩
  rw [← gc_rightAdjoint, hk, ← map_add_mul_len, gc_rightAdjoint, neg_mul, neg_mul,
    le_add_neg_iff_add_le]

variable [NeZero r]

/-- The left adjoint of a subdivided map is the subdivision of its left adjoint. -/
@[simp]
lemma leftAdjoint_subdivision_map (f : a ⟶ b) :
    leftAdjoint ((subdivision r).map f) = (subdivision r).map (leftAdjoint f) :=
  leftAdjoint_eq_of_gc (gc_leftAdjoint f)

/-- The right adjoint of a subdivided map is the subdivision of its right adjoint. -/
@[simp]
lemma rightAdjoint_subdivision_map (f : a ⟶ b) :
    rightAdjoint ((subdivision r).map f) = (subdivision r).map (rightAdjoint f) :=
  rightAdjoint_eq_of_gc (gc_rightAdjoint f)

/-- **Nikolaus–Scholze, Proposition B.17, first square.** Paracyclic subdivision commutes
with self-duality. -/
lemma subdivision_comp_leftAdjointFunctor :
    subdivision r ⋙ leftAdjointFunctor = leftAdjointFunctor ⋙ (subdivision r).op :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq <|
    congrArg Quiver.Hom.op (leftAdjoint_subdivision_map r f)

end ParacyclicCategory

namespace CyclicCover

open ParacyclicCategory (leftAdjoint rightAdjoint toCover)

variable (r : ℕ)

/-- The functor on `Λ_r` taking left adjoints of representatives. -/
@[expose]
def leftAdjointFunctor : CyclicCover r ⥤ (CyclicCover r)ᵒᵖ :=
  CategoryTheory.Quotient.lift _ (ParacyclicCategory.leftAdjointFunctor ⋙ (toCover r).op)
    fun _ _ _ _ h ↦ congrArg Quiver.Hom.op
      (CategoryTheory.Quotient.sound _ (ParacyclicCategory.coverRel_leftAdjoint r h))

/-- The functor on `Λ_r` taking right adjoints of representatives. -/
@[expose]
def rightAdjointFunctor : CyclicCover r ⥤ (CyclicCover r)ᵒᵖ :=
  CategoryTheory.Quotient.lift _ (ParacyclicCategory.rightAdjointFunctor ⋙ (toCover r).op)
    fun _ _ _ _ h ↦ congrArg Quiver.Hom.op
      (CategoryTheory.Quotient.sound _ (ParacyclicCategory.coverRel_rightAdjoint r h))

@[simp]
lemma leftAdjointFunctor_obj (X : CyclicCover r) : (leftAdjointFunctor r).obj X = op X := rfl

@[simp]
lemma rightAdjointFunctor_obj (X : CyclicCover r) : (rightAdjointFunctor r).obj X = op X := rfl

@[simp]
lemma leftAdjointFunctor_map_toCover_map {a b : ParacyclicCategory} (f : a ⟶ b) :
    (leftAdjointFunctor r).map ((toCover r).map f) = ((toCover r).map (leftAdjoint f)).op :=
  rfl

@[simp]
lemma rightAdjointFunctor_map_toCover_map {a b : ParacyclicCategory} (f : a ⟶ b) :
    (rightAdjointFunctor r).map ((toCover r).map f) = ((toCover r).map (rightAdjoint f)).op :=
  rfl

/-- Right adjoints undo left adjoints on the cyclic cover. -/
lemma rightAdjointFunctor_map_leftAdjointFunctor_map {X Y : CyclicCover r} (f : X ⟶ Y) :
    ((rightAdjointFunctor r).map ((leftAdjointFunctor r).map f).unop).unop = f := by
  induction f using CategoryTheory.Quotient.induction with
  | h f => exact congrArg (toCover r).map (ParacyclicCategory.rightAdjoint_leftAdjoint f)

/-- Left adjoints undo right adjoints on the cyclic cover. -/
lemma leftAdjointFunctor_map_rightAdjointFunctor_map {X Y : CyclicCover r} (f : X ⟶ Y) :
    ((leftAdjointFunctor r).map ((rightAdjointFunctor r).map f).unop).unop = f := by
  induction f using CategoryTheory.Quotient.induction with
  | h f => exact congrArg (toCover r).map (ParacyclicCategory.leftAdjoint_rightAdjoint f)

/-- The self-duality of the cyclic cover given by taking left adjoints, with inverse given
by taking right adjoints. -/
@[expose]
def dualEquiv : CyclicCover r ≌ (CyclicCover r)ᵒᵖ :=
  .mk (leftAdjointFunctor r) (rightAdjointFunctor r).leftOp
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
      ((rightAdjointFunctor_map_leftAdjointFunctor_map r f).symm.trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
      ((congrArg Quiver.Hom.op (leftAdjointFunctor_map_rightAdjointFunctor_map r f.unop)).trans
        (Category.id_comp _).symm))

@[simp]
lemma dualEquiv_functor : (dualEquiv r).functor = leftAdjointFunctor r := rfl

@[simp]
lemma dualEquiv_inverse : (dualEquiv r).inverse = (rightAdjointFunctor r).leftOp := rfl

/-- The projection from the cyclic cover commutes with duality. -/
lemma projection_comp_leftAdjointFunctor :
    projection r ⋙ CyclicCategory.leftAdjointFunctor =
      leftAdjointFunctor r ⋙ (projection r).op :=
  CategoryTheory.Quotient.lift_unique' _ _ _ rfl

/-- **Nikolaus–Scholze, Proposition B.17, second square.** Subdivision from `Λ_r` to `Λ`
commutes with self-duality. -/
lemma subdivision_comp_leftAdjointFunctor [NeZero r] :
    subdivision r ⋙ CyclicCategory.leftAdjointFunctor =
      leftAdjointFunctor r ⋙ (subdivision r).op := by
  apply CategoryTheory.Quotient.lift_unique'
  exact congrArg (· ⋙ ParacyclicCategory.toCyclic.op)
    (ParacyclicCategory.subdivision_comp_leftAdjointFunctor r)

end CyclicCover

end TauCeti
