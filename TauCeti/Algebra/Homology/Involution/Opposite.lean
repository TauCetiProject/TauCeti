/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import TauCeti.Algebra.Homology.ChainComplex.Opposite
public import TauCeti.Algebra.Homology.Involution.HomotopyFixedPoints
public import TauCeti.Algebra.Homology.Involution.HomotopyOrbits
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Homotopy orbits and homotopy fixed points are dual

Let `X` be a chain complex indexed by `ℤ` with an involution `T`, in a preadditive category with
countable coproducts. The opposite of `X`, regraded along `n ↦ -n` (`ChainComplex.opEquivalence`),
is a chain complex in the opposite category with the involution given by the opposite of `T`. Its
homotopy fixed points are the regraded opposite of the homotopy orbits of `T`
(`ChainComplex.homotopyOrbitsOpIso`), because the opposite of a coproduct is a product. The
isomorphism is natural, and takes the coefficients of the homotopy fixed points to the opposites of
the inclusions `x ↦ x ⊗ e_s`. So statements about homotopy fixed points in `Cᵒᵖ` give statements
about homotopy orbits in `C`.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite

universe v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable {X Y : ChainComplex C ℤ} {T : X ⟶ X} {T' : Y ⟶ Y}

/-- The opposite of an involution is an involution. -/
lemma opEquivalence_map_op_comp_self (hT : T ≫ T = 𝟙 X) :
    (opEquivalence C).functor.map T.op ≫ (opEquivalence C).functor.map T.op =
      𝟙 ((opEquivalence C).functor.obj (op X)) := by
  rw [← Functor.map_comp, ← op_comp, hT, op_id, CategoryTheory.Functor.map_id]

/-- The opposite of a chain map commuting with the involutions commutes with their opposites. -/
lemma opEquivalence_map_op_comm {f : X ⟶ Y} (hf : T ≫ f = f ≫ T') :
    (opEquivalence C).functor.map T'.op ≫ (opEquivalence C).functor.map f.op =
      (opEquivalence C).functor.map f.op ≫ (opEquivalence C).functor.map T.op := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hf]

variable [HasCoproductsOfShape ℕ C] (hT : T ≫ T = 𝟙 X) (hT' : T' ≫ T' = 𝟙 Y)

/-- The inclusions of the summands of `X_{hC₂}` are compatible with identifications of degrees. -/
@[reassoc]
private lemma homotopyOrbitsIncl_op_comp_XIsoOfEq {n a b : ℤ} (s : ℕ) (hab : a = b)
    (h : -a + s = -n) :
    (X.homotopyOrbitsIncl T hT s h).op ≫ (((opEquivalence C).functor.obj (op X)).XIsoOfEq hab).hom =
      (X.homotopyOrbitsIncl T hT s (hab ▸ h)).op := by
  subst hab
  simp

/-- The homotopy fixed points of the opposite of the involution `T`. -/
private abbrev opFixedPoints : ChainComplex Cᵒᵖ ℤ :=
  ((opEquivalence C).functor.obj (op X)).homotopyFixedPoints ((opEquivalence C).functor.map T.op)
    (opEquivalence_map_op_comp_self hT)

/-- The coefficient in position `s` of the homotopy fixed points of the opposite of `T`. -/
private abbrev opFixedPointsCoeff (n : ℤ) (s : ℕ) :
    (opFixedPoints hT).X n ⟶ ((opEquivalence C).functor.obj (op X)).X (n + s) :=
  ((opEquivalence C).functor.obj (op X)).homotopyFixedPointsCoeff _
    (opEquivalence_map_op_comp_self hT) n s

/-- The comparison between the opposite of the homotopy orbits of `T` and the homotopy fixed points
of the opposite of `T`: the coefficient in position `s` is the opposite of the inclusion
`x ↦ x ⊗ e_s`. -/
private def opOrbitsHom :
    (opEquivalence C).functor.obj (op (X.homotopyOrbits T hT)) ⟶ opFixedPoints hT where
  f n := homotopyFixedPointsLift _ _ _ n fun s ↦
    (X.homotopyOrbitsIncl T hT s (show -(n + s) + s = -n by omega)).op
  comm' n m h := by
    simp only [ComplexShape.down_Rel] at h
    refine homotopyFixedPoints_hom_ext fun s ↦ ?_
    rcases s with _ | s
    · have h' := X.homotopyOrbitsIncl_zero_d T hT (n := -m) (m := -n) (p := -(m + (0 : ℕ)))
        (q := -(n + (0 : ℕ))) (by omega) (by omega)
      simp [← op_comp, h']
    · have hs : (m + (s + 1 : ℕ)).negOnePow = (n + s).negOnePow := by
        congr 1; push_cast; omega
      have h' := X.homotopyOrbitsIncl_succ_d T hT (n := -m) (m := -n) s
        (p := -(m + (s + 1 : ℕ))) (q := -(n + (s + 1 : ℕ))) (by omega) (by omega)
        (by push_cast; omega)
      rw [Int.negOnePow_neg, hs] at h'
      simp [homotopyFixedPoints_d_coeff_succ _ _ _ h, ← op_comp, h',
        homotopyOrbitsIncl_op_comp_XIsoOfEq, homotopyOrbitsIncl_op_comp_XIsoOfEq_assoc,
        Units.smul_def]

@[reassoc]
private lemma opOrbitsHom_f_coeff (n : ℤ) (s : ℕ) (h : -(n + s) + s = -n) :
    (opOrbitsHom hT).f n ≫ opFixedPointsCoeff hT n s = (X.homotopyOrbitsIncl T hT s h).op :=
  homotopyFixedPointsLift_coeff _ _ _ n _ s

/-- The comparison is an isomorphism in each degree, because the opposite of a coproduct is a
product. -/
private instance isIso_opOrbitsHom_f (n : ℤ) : IsIso ((opOrbitsHom hT).f n) := by
  let g : (X.homotopyOrbits T hT).X (-n) ⟶ ((opFixedPoints hT).X n).unop :=
    X.homotopyOrbitsDesc T hT fun s p h ↦ (X.XIsoOfEq (show p = -(n + s) by omega)).hom ≫
      (opFixedPointsCoeff hT n s).unop
  have hg (s : ℕ) (h : -(n + s) + s = -n) :
      X.homotopyOrbitsIncl T hT s h ≫ g = (opFixedPointsCoeff hT n s).unop := by
    simp [g]
  refine ⟨g.op, Quiver.Hom.unop_inj ?_, homotopyFixedPoints_hom_ext fun s ↦ ?_⟩
  · refine homotopyOrbits_hom_ext (hT := hT) (n := -n) fun s p h ↦ ?_
    obtain rfl : p = -(n + s) := by omega
    rw [unop_comp, Quiver.Hom.unop_op, reassoc_of% hg s h, ← unop_comp,
      opOrbitsHom_f_coeff hT n s h]
    simp
  · rw [Category.assoc, opOrbitsHom_f_coeff hT n s (by omega), ← op_comp, hg]
    simp

private instance isIso_opOrbitsHom : IsIso (opOrbitsHom hT) := Hom.isIso_of_components _

/-- **Homotopy orbits and homotopy fixed points are dual.** The regraded opposite of the homotopy
orbits of an involution `T` is the complex of homotopy fixed points of the opposite of `T`. -/
def homotopyOrbitsOpIso :
    (opEquivalence C).functor.obj (op (X.homotopyOrbits T hT)) ≅
      ((opEquivalence C).functor.obj (op X)).homotopyFixedPoints
        ((opEquivalence C).functor.map T.op) (opEquivalence_map_op_comp_self hT) :=
  asIso (opOrbitsHom hT)

/-- Under `homotopyOrbitsOpIso`, the coefficient of the homotopy fixed points in position `s` is the
opposite of the inclusion `x ↦ x ⊗ e_s`. -/
@[reassoc]
lemma homotopyOrbitsOpIso_hom_f_coeff (n : ℤ) (s : ℕ) (h : -(n + s) + s = -n) :
    (homotopyOrbitsOpIso hT).hom.f n ≫
        ((opEquivalence C).functor.obj (op X)).homotopyFixedPointsCoeff
          ((opEquivalence C).functor.map T.op) (opEquivalence_map_op_comp_self hT) n s =
      (X.homotopyOrbitsIncl T hT s h).op :=
  opOrbitsHom_f_coeff hT n s h

/-- Under the inverse of `homotopyOrbitsOpIso`, the opposite of the inclusion `x ↦ x ⊗ e_s` is the
coefficient of the homotopy fixed points in position `s`. -/
@[reassoc]
lemma homotopyOrbitsOpIso_inv_f_op_homotopyOrbitsIncl (n : ℤ) (s : ℕ) (h : -(n + s) + s = -n) :
    (homotopyOrbitsOpIso hT).inv.f n ≫ (X.homotopyOrbitsIncl T hT s h).op =
      ((opEquivalence C).functor.obj (op X)).homotopyFixedPointsCoeff
        ((opEquivalence C).functor.map T.op) (opEquivalence_map_op_comp_self hT) n s := by
  rw [← homotopyOrbitsOpIso_hom_f_coeff hT n s h, inv_hom_id_f_assoc]

/-- The duality between homotopy orbits and homotopy fixed points is natural in equivariant chain
maps. -/
@[reassoc]
lemma homotopyOrbitsOpIso_hom_naturality (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    (opEquivalence C).functor.map (homotopyOrbitsMap hT hT' f hf).op ≫
        (homotopyOrbitsOpIso hT).hom =
      (homotopyOrbitsOpIso hT').hom ≫ homotopyFixedPointsMap
        (opEquivalence_map_op_comp_self hT') (opEquivalence_map_op_comp_self hT)
        ((opEquivalence C).functor.map f.op) (opEquivalence_map_op_comm hf) := by
  ext n : 1
  refine homotopyFixedPoints_hom_ext fun s ↦ ?_
  have h : -(n + s) + s = -n := by omega
  rw [comp_f, comp_f, Category.assoc, Category.assoc, homotopyFixedPointsMap_f_coeff,
    homotopyOrbitsOpIso_hom_f_coeff hT n s h, homotopyOrbitsOpIso_hom_f_coeff_assoc hT' n s h,
    opEquivalence_functor_map_f, opEquivalence_functor_map_f, ← op_comp, ← op_comp]
  simp

end ChainComplex
