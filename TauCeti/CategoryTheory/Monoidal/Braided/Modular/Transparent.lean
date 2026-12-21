/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.SMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Transparent simple objects and the S-matrix

Two objects `X` and `Y` of a braided category centralize each other when the double braiding
`(β_ X Y).hom ≫ (β_ Y X).hom` is the identity, and `X` is transparent when this holds for every
`Y`. If the simple objects `Sᵢ` and `Sⱼ` of a braided pivotal category centralize each other, then
`S_ij = d_i * d_j`. Hence the row of the S-matrix at a transparent simple class `i` is `d_i` times
the row of dimensions, which is the row at the class of the tensor unit. An invertible matrix has
no two proportional rows, so if the S-matrix is invertible then every transparent simple object is
isomorphic to the tensor unit.

## Main declarations

* `CategoryTheory.Iso.sMatrix_eq_simpleDim_mul_simpleDim_of_iso`: `S_ij = d_i * d_j` when
  representatives of the simple classes `i` and `j` centralize each other;
* `TauCeti.sMatrix_eq_simpleDim_smul`: the row of the S-matrix at a transparent simple class;
* `TauCeti.nonempty_iso_tensorUnit_of_isUnit_sMatrix`: if the S-matrix is invertible, every
  transparent simple object is isomorphic to the tensor unit.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.20, especially
  Theorem 8.20.7
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace TauCeti

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [Limits.HasKernels C] [Linear k C] [PivotalCategory C] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)] [BraidedCategory C]

/-- If representatives `X` and `Y` of the simple classes `i` and `j` have trivial double braiding,
then `S_ij = d_i * d_j`. -/
theorem _root_.CategoryTheory.Iso.sMatrix_eq_simpleDim_mul_simpleDim_of_iso
    {i j : SimpleClasses C} {X Y : C} (eX : i.repr ≅ X) (eY : j.repr ≅ Y)
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    sMatrix k C i j = simpleDim k C i * simpleDim k C j := by
  rw [eX.sMatrix_eq_of_iso eY, h, leftTrace_id, leftDim_tensor_eq_comp_of_braided, End.of_comp,
    map_mul, eX.simpleDim_eq_of_iso, eY.simpleDim_eq_of_iso, mul_comm]

/-- **The transparent rows of the S-matrix**: if the simple object `Sᵢ` has trivial double braiding
with every simple object, then the row of the S-matrix at `i` is `d_i` times the row of
dimensions. -/
theorem sMatrix_eq_simpleDim_smul {i : SimpleClasses C}
    (h : ∀ j : SimpleClasses C,
      (β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom = 𝟙 (i.repr ⊗ j.repr)) :
    sMatrix k C i = simpleDim k C i • simpleDim k C :=
  funext fun j ↦ (Iso.refl _).sMatrix_eq_simpleDim_mul_simpleDim_of_iso (Iso.refl _) (h j)

/-- If the S-matrix is invertible, the tensor unit is the only transparent simple object: every
simple object with trivial double braiding with all simple objects is isomorphic to `𝟙_ C`. -/
theorem nonempty_iso_tensorUnit_of_isUnit_sMatrix [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] (hS : IsUnit (sMatrix k C)) {X : C} [Simple X]
    (hX : ∀ Y : C, Simple Y → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    Nonempty (X ≅ 𝟙_ C) := by
  rw [← SimpleClasses.classOf_eq_iff_nonempty_iso]
  refine (Matrix.linearIndependent_rows_of_isUnit hS).eq_of_smul_apply_eq_smul_apply
    1 (simpleDim k C (SimpleClasses.classOf X)) _ _ one_ne_zero (funext fun j ↦ ?_)
  simpa using (SimpleClasses.classOfReprIso X).sMatrix_eq_simpleDim_mul_simpleDim_of_iso
    (k := k) (Iso.refl j.repr) (hX j.repr inferInstance)

end TauCeti
