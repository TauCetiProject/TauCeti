/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Opposite

/-!
# Opposite morphisms of differential graded algebras

A DG algebra morphism induces a morphism of Koszul-signed opposite DG algebras, acting by the
original map on underlying elements. Preservation of degrees makes the two multiplication signs
agree, and the unchanged opposite differential commutes with the induced map.

`DGAlgHom.gradedOpposite` preserves identities and composition and is injective on morphisms.
This supplies the functorial algebra construction needed when transporting modules and their
restriction of scalars through graded opposites.

A DG algebra morphism `f : A → Bᵒᵖ` into an opposite is likewise read out of the opposites as the
DG algebra morphism `DGAlgHom.unopGradedOpposite hB f : Aᵒᵖ → B`, `x ↦ unop (f (unop x))`: on
homogeneous elements the Koszul signs of the two opposite products cancel.

The convention follows B. Keller, *Deriving DG categories*, Section 1, and B. Keller,
*Introduction to A-infinity algebras and modules*, Section 3.1.
-/

public section

namespace TauCeti

namespace DGAlgHom

universe uR uA uB uC

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {G : InternalGrading R A ℤ} {H : InternalGrading R B ℤ} {K : InternalGrading R C ℤ}
  [GradedAlgebra G.piece] [GradedAlgebra H.piece] [GradedAlgebra K.piece]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {hA : IsDGAlgebra G.piece dA} {hB : IsDGAlgebra H.piece dB}
  {hC : IsDGAlgebra K.piece dC}

/-- The morphism of Koszul-signed opposite DG algebras induced by a DG algebra morphism. -/
noncomputable def gradedOpposite (f : DGAlgHom hA hB) :
    DGAlgHom hA.gradedOpposite hB.gradedOpposite where
  toGradedAlgHom := GradedOpposite.map G H f.toGradedAlgHom
  map_d' x := by
    simp only [GradedOpposite.map_apply, coe_toGradedAlgHom,
      GradedOpposite.differential_op, GradedOpposite.differential_unop, map_d]

/-- The underlying graded map is the signed opposite of the original underlying graded map. -/
@[simp]
theorem gradedOpposite_toGradedAlgHom (f : DGAlgHom hA hB) :
    f.gradedOpposite.toGradedAlgHom = GradedOpposite.map G H f.toGradedAlgHom := (rfl)

/-- On underlying elements, the opposite DG morphism is the original morphism. -/
theorem gradedOpposite_apply (f : DGAlgHom hA hB) (x : GradedOpposite G) :
    f.gradedOpposite x = GradedOpposite.op H (f (GradedOpposite.unop G x)) :=
  GradedOpposite.map_apply G H f.toGradedAlgHom x

/-- The opposite DG morphism sends `op a` to `op (f a)`. -/
@[simp]
theorem gradedOpposite_op (f : DGAlgHom hA hB) (a : A) :
    f.gradedOpposite (GradedOpposite.op G a) = GradedOpposite.op H (f a) := by
  rw [gradedOpposite_apply, GradedOpposite.unop_op]

/-- Applying `unop` after the opposite DG morphism recovers the original morphism on `unop x`. -/
@[simp]
theorem unop_gradedOpposite (f : DGAlgHom hA hB) (x : GradedOpposite G) :
    GradedOpposite.unop H (f.gradedOpposite x) = f (GradedOpposite.unop G x) := by
  rw [gradedOpposite_apply, GradedOpposite.unop_op]

/-- Taking the opposite preserves the identity DG morphism. -/
@[simp]
theorem gradedOpposite_id : (DGAlgHom.id hA).gradedOpposite =
    DGAlgHom.id hA.gradedOpposite := by
  apply toGradedAlgHom_injective
  simp

/-- Taking the opposite preserves composition of DG morphisms. -/
@[simp]
theorem gradedOpposite_comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) :
    (g.comp f).gradedOpposite = g.gradedOpposite.comp f.gradedOpposite := by
  apply toGradedAlgHom_injective
  simp

/-- A DG algebra morphism is determined by its opposite. -/
theorem gradedOpposite_injective :
    Function.Injective (gradedOpposite : DGAlgHom hA hB → _) := by
  intro f g h
  apply toGradedAlgHom_injective
  apply GradedOpposite.map_injective G H
  simpa using congrArg toGradedAlgHom h

/-- The DG algebra morphism `Aᵒᵖ → B` read out of a DG algebra morphism `f : A → Bᵒᵖ` into an
opposite: `x` goes to `unop (f (unop x))`. On homogeneous elements of degrees `p` and `q` both
opposite products carry the Koszul sign `(-1) ^ (p * q)`, and the two signs cancel. The DG algebra
structure `hB` is explicit, since `f` determines it only up to proof irrelevance. -/
noncomputable def unopGradedOpposite (hB : IsDGAlgebra H.piece dB)
    (f : DGAlgHom hA hB.gradedOpposite) :
    DGAlgHom hA.gradedOpposite hB where
  toFun x := GradedOpposite.unop H (f (GradedOpposite.unop G x))
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]
  map_mul' x y := by
    induction x using DirectSum.Decomposition.inductionOn (ℳ := (GradedOpposite.grading G).piece)
      with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, GradedOpposite.unop_add, map_add, hx, hx']
    | homogeneous x =>
      induction y using
        DirectSum.Decomposition.inductionOn (ℳ := (GradedOpposite.grading G).piece) with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, GradedOpposite.unop_add, map_add, hy, hy']
      | homogeneous y =>
        have hfx : f (GradedOpposite.unop G x) ∈ (GradedOpposite.grading H).piece _ :=
          Graded.map_mem f ((GradedOpposite.mem_piece_iff G _ _).1 x.property)
        have hfy : f (GradedOpposite.unop G y) ∈ (GradedOpposite.grading H).piece _ :=
          Graded.map_mem f ((GradedOpposite.mem_piece_iff G _ _).1 y.property)
        -- The Koszul signs of the two opposite products cancel.
        rw [GradedOpposite.unop_mul G x.property y.property, Units.smul_def, map_zsmul,
          _root_.map_mul, zsmul_eq_mul, GradedOpposite.unop_zsmul,
          GradedOpposite.unop_mul H hfy hfx, ← Units.smul_def, smul_smul, @mul_comm ℤ,
          Int.units_mul_self, one_smul]
  map_mem hx := (GradedOpposite.mem_piece_iff H _ _).1
    (Graded.map_mem f ((GradedOpposite.mem_piece_iff G _ _).1 hx))
  map_d' x := by
    change dB (GradedOpposite.unop H (f (GradedOpposite.unop G x))) =
      GradedOpposite.unop H (f (GradedOpposite.unop G (GradedOpposite.differential G dA x)))
    rw [GradedOpposite.differential_unop, ← map_d, GradedOpposite.differential_unop]

/-- The DG algebra morphism read out of the opposites acts by `unop (f (unop x))`. -/
theorem unopGradedOpposite_apply (f : DGAlgHom hA hB.gradedOpposite) (x : GradedOpposite G) :
    f.unopGradedOpposite hB x = GradedOpposite.unop H (f (GradedOpposite.unop G x)) :=
  (rfl)

/-- The DG algebra morphism read out of the opposites sends `op a` to `unop (f a)`. -/
@[simp]
theorem unopGradedOpposite_op (f : DGAlgHom hA hB.gradedOpposite) (a : A) :
    f.unopGradedOpposite hB (GradedOpposite.op G a) = GradedOpposite.unop H (f a) := by
  simp only [unopGradedOpposite_apply, GradedOpposite.unop_op]

end DGAlgHom

end TauCeti
