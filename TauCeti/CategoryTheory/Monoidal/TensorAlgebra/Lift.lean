/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorAlgebra.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Lift

/-!
# The free monoid property of the coproduct tensor algebra

The inclusion of tensor length one represents maps from the generators into a monoid object.
On each length summand the extension is iterated multiplication in the target.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory GradedObject

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoproducts.{0} C]

/-- Include a generator as a tensor of length one. -/
def tensorAlgebraι (X : C) : X ⟶ tensorAlgebraObj X :=
  (ρ_ X).inv ≫ ιTotal (tensorPow X) 1

/-- The generator inclusion is the inverse right unitor followed by the first summand map. -/
theorem tensorAlgebraι_eq (X : C) :
    tensorAlgebraι X = (ρ_ X).inv ≫ ιTotal (tensorPow X) 1 := (rfl)

variable [∀ A : C, PreservesColimitsOfShape (Discrete ℕ) (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape (Discrete ℕ) (tensorRight A)]
  {X : C} {A : Mon C}

/-- The tensor algebra map sends a generator to the image generator. -/
@[reassoc (attr := simp)]
theorem tensorAlgebraι_naturality {Y : C} (f : X ⟶ Y) :
    tensorAlgebraι X ≫ (tensorAlgebraFunctor.map f).hom = f ≫ tensorAlgebraι Y := by
  rw [tensorAlgebraι_eq, tensorAlgebraι_eq, Category.assoc, ιTotal_tensorAlgebraFunctor_map_hom,
    tensorPowMap_succ, tensorPowMap_zero, tensorHom_id, rightUnitor_inv_naturality_assoc]

/-- Extend a map on generators to a morphism of monoid objects. -/
def tensorAlgebraLift (f : X ⟶ A.X) : Mon.mk (tensorAlgebraObj X) ⟶ A :=
  tensorAlgebraDesc X A (tensorPowLift f) (tensorPowLift_zero f)
    (tensorPowAddIso_hom_tensorPowLift f)

/-- Evaluation on a summand multiplies the images of its factors, in order. -/
@[reassoc (attr := simp)]
theorem ιTotal_tensorAlgebraLift_hom (f : X ⟶ A.X) (n : ℕ) :
    ιTotal (tensorPow X) n ≫ (tensorAlgebraLift f).hom = tensorPowLift f n :=
  ιTotal_tensorAlgebraDesc_hom ..

/-- Restricting the extension to the length-one generators recovers the original map. -/
@[reassoc (attr := simp)]
theorem tensorAlgebraι_tensorAlgebraLift_hom (f : X ⟶ A.X) :
    tensorAlgebraι X ≫ (tensorAlgebraLift f).hom = f := by
  simp [tensorAlgebraι]

private def tensorAlgebraFamily (g : Mon.mk (tensorAlgebraObj X) ⟶ A) : TensorPowHom X A.X where
  app n := ιTotal (tensorPow X) n ≫ g.hom
  app_zero := by simpa only [tensorAlgebra_one] using IsMonHom.one_hom g.hom
  app_add m n := by
    calc
      _ = (ιTotal (tensorPow X) m ⊗ₘ ιTotal (tensorPow X) n) ≫
          tensorAlgebraMul X ≫ g.hom := (ιTotal_tensorAlgebraMul_assoc ..).symm
      _ = _ := by rw [← tensorAlgebra_mul, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]

/-- The free monoid property of the coproduct tensor algebra. -/
def tensorAlgebraLiftEquiv : (X ⟶ A.X) ≃ (Mon.mk (tensorAlgebraObj X) ⟶ A) where
  toFun := tensorAlgebraLift
  invFun g := tensorAlgebraι X ≫ g.hom
  left_inv := tensorAlgebraι_tensorAlgebraLift_hom
  right_inv g := by
    apply tensorAlgebra_hom_ext
    intro n
    rw [ιTotal_tensorAlgebraLift_hom]
    have h : (tensorAlgebraFamily g).generator = tensorAlgebraι X ≫ g.hom := by
      apply (cancel_epi (ρ_ X).hom).1
      simp [tensorAlgebraι, tensorAlgebraFamily]
    exact (congrArg (fun f ↦ tensorPowLift f n) h.symm).trans
      ((tensorAlgebraFamily g).tensorPowLift_generator n)

@[simp]
theorem tensorAlgebraLiftEquiv_apply (f : X ⟶ A.X) :
    tensorAlgebraLiftEquiv f = tensorAlgebraLift f := (rfl)

@[simp]
theorem tensorAlgebraLiftEquiv_symm_apply (g : Mon.mk (tensorAlgebraObj X) ⟶ A) :
    tensorAlgebraLiftEquiv.symm g = tensorAlgebraι X ≫ g.hom := (rfl)

/-- Algebra morphisms out of the coproduct tensor algebra are determined by their generators. -/
@[ext]
theorem tensorAlgebra_hom_ext_generator {g h : Mon.mk (tensorAlgebraObj X) ⟶ A}
    (e : tensorAlgebraι X ≫ g.hom = tensorAlgebraι X ≫ h.hom) : g = h :=
  tensorAlgebraLiftEquiv.symm.injective e

end TauCeti
