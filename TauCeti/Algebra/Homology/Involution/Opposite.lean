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

/-- The comparison of the terms of degree `n` in `homotopyOrbitsOpIso`: the opposite of a coproduct
is the product of the opposites. -/
private def homotopyOrbitsOpXIso (n : ℤ) :
    ((opEquivalence C).functor.obj (op (X.homotopyOrbits T hT))).X n ≅
      (((opEquivalence C).functor.obj (op X)).homotopyFixedPoints
        ((opEquivalence C).functor.map T.op) (opEquivalence_map_op_comp_self hT)).X n :=
  -- The term of degree `k` of the regraded opposite of a complex `K` is by definition the opposite
  -- of `K.X (-k)`.
  opCoproductIsoProduct' (Z := fun s : ℕ ↦ X.X (-(n + s)))
    (X.homotopyOrbitsIsColimit T hT (n := -n) (fun s ↦ -(n + s)) fun s ↦ by omega)
    (((opEquivalence C).functor.obj (op X)).homotopyFixedPointsIsLimit
      ((opEquivalence C).functor.map T.op) (opEquivalence_map_op_comp_self hT) n)

@[reassoc (attr := simp)]
private lemma homotopyOrbitsOpXIso_hom_coeff (n : ℤ) (s : ℕ) :
    (homotopyOrbitsOpXIso hT n).hom ≫
        ((opEquivalence C).functor.obj (op X)).homotopyFixedPointsCoeff
          ((opEquivalence C).functor.map T.op) (opEquivalence_map_op_comp_self hT) n s =
      (X.homotopyOrbitsIncl T hT s (show -(n + s) + s = -n by omega)).op :=
  opCoproductIsoProduct'_hom_comp_proj _ _ s

/-- **Homotopy orbits and homotopy fixed points are dual.** The regraded opposite of the homotopy
orbits of an involution `T` is the complex of homotopy fixed points of the opposite of `T`. -/
def homotopyOrbitsOpIso :
    (opEquivalence C).functor.obj (op (X.homotopyOrbits T hT)) ≅
      ((opEquivalence C).functor.obj (op X)).homotopyFixedPoints
        ((opEquivalence C).functor.map T.op) (opEquivalence_map_op_comp_self hT) :=
  Hom.isoOfComponents (homotopyOrbitsOpXIso hT) fun n m h ↦ by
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

/-- Under `homotopyOrbitsOpIso`, the coefficient of the homotopy fixed points in position `s` is the
opposite of the inclusion `x ↦ x ⊗ e_s`. -/
@[reassoc]
lemma homotopyOrbitsOpIso_hom_f_coeff (n : ℤ) (s : ℕ) (h : -(n + s) + s = -n) :
    (homotopyOrbitsOpIso hT).hom.f n ≫
        ((opEquivalence C).functor.obj (op X)).homotopyFixedPointsCoeff
          ((opEquivalence C).functor.map T.op) (opEquivalence_map_op_comp_self hT) n s =
      (X.homotopyOrbitsIncl T hT s h).op :=
  homotopyOrbitsOpXIso_hom_coeff hT n s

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
