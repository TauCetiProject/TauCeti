/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Bitorsor
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Rectangular horizontal maps of matrix difference systems

For an endomorphism `σ`, horizontal matrices from `B` to `A` satisfy `σ(G) B = A G`.
They are closed under composition, addition and scaling by fixed scalars.
For invertible square systems and an invertible map, this condition agrees with
membership in `horizontalIsos`.
-/

public section

namespace TauCeti.MatrixDifferenceSystem

variable {R F m n l : Type*}

section
variable [Semiring R] [FunLike F R R] [RingHomClass F R R] {σ : F}

section
variable [Fintype m] [Fintype n] {A : Matrix m m R} {B : Matrix n n R}

/-- A horizontal matrix from the system `B` to the system `A`. -/
def IsHorizontal (σ : F) (B : Matrix n n R) (A : Matrix m m R)
    (G : Matrix m n R) : Prop :=
  G.map σ * B = A * G

omit [RingHomClass F R R] in
theorem isHorizontal_iff (G : Matrix m n R) :
    IsHorizontal σ B A G ↔ G.map σ * B = A * G := Iff.rfl

@[simp] theorem isHorizontal_zero : IsHorizontal σ B A 0 := by
  rw [isHorizontal_iff, Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero]

theorem IsHorizontal.add {G H : Matrix m n R}
    (hg : IsHorizontal σ B A G) (hh : IsHorizontal σ B A H) :
    IsHorizontal σ B A (G + H) := by
  rw [isHorizontal_iff, Matrix.map_add _ (map_add _),
    Matrix.add_mul, Matrix.mul_add, (isHorizontal_iff G).mp hg,
    (isHorizontal_iff H).mp hh]

omit [RingHomClass F R R] in
theorem IsHorizontal.smul {S : Type*} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    [IsScalarTower S R R] {G : Matrix m n R}
    (hg : IsHorizontal σ B A G) (c : S) (hc : ∀ x : R, σ (c • x) = c • σ x) :
    IsHorizontal σ B A (c • G) := by
  rw [isHorizontal_iff, Matrix.map_smul σ c hc, Matrix.smul_mul, Matrix.mul_smul,
    (isHorizontal_iff G).mp hg]

/-- Identity matrices are horizontal. -/
@[simp] theorem isHorizontal_one [DecidableEq m] (σ : F) (A : Matrix m m R) :
    IsHorizontal σ A A 1 := by
  rw [isHorizontal_iff, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.one_mul]

/-- Horizontal matrices compose. -/
theorem IsHorizontal.mul [Fintype l] {D : Matrix l l R}
    {G : Matrix m n R} {H : Matrix n l R}
    (hg : IsHorizontal σ B A G) (hh : IsHorizontal σ D B H) :
    IsHorizontal σ D A (G * H) := by
  exact Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq σ hh hg

end

variable [Fintype n] [DecidableEq n] {A B G : Matrix n n R}

/-- For invertible systems, an invertible horizontal matrix from `A` to `B`
belongs to the horizontal isomorphisms for the endomorphism `σ`, and conversely. -/
theorem isHorizontal_iff_mem_horizontalIsos (σ : F) (ha : IsUnit A)
    (hb : IsUnit B) (g : (Matrix n n R)ˣ) :
    IsHorizontal σ A B g.val ↔
      g ∈ MatrixDifferenceSystem.horizontalIsos (RingHomClass.toRingHom σ)
        ha.unit hb.unit := by
  rw [isHorizontal_iff, MatrixDifferenceSystem.mem_horizontalIsos]
  simp only [IsUnit.unit_spec, RingHom.coe_coe]

end

section
variable [Ring R] [FunLike F R R] [RingHomClass F R R] {σ : F}
  [Fintype m] [Fintype n] {A : Matrix m m R} {B : Matrix n n R} {G H : Matrix m n R}

theorem IsHorizontal.neg (hg : IsHorizontal σ B A G) : IsHorizontal σ B A (-G) := by
  rw [isHorizontal_iff, Matrix.map_neg _ (map_neg _), Matrix.neg_mul, Matrix.mul_neg,
    (isHorizontal_iff G).mp hg]

theorem IsHorizontal.sub (hg : IsHorizontal σ B A G) (hh : IsHorizontal σ B A H) :
    IsHorizontal σ B A (G - H) := by
  rw [sub_eq_add_neg]
  exact hg.add hh.neg

variable [DecidableEq m] [DecidableEq n]

omit [RingHomClass F R R] in
/-- Expand the horizontal equation around the identity without any ideal hypothesis. -/
theorem isHorizontal_one_add_iff (G : Matrix m n R) :
    IsHorizontal σ (1 + B) (1 + A) G ↔
      G.map σ - G = A * G - G.map σ * B := by
  rw [isHorizontal_iff, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    add_comm G (A * G), ← sub_eq_sub_iff_add_eq_add]

end

variable [CommRing R] [FunLike F R R] [RingHomClass F R R] {σ : F}
  [Fintype n] [DecidableEq n] {A B G : Matrix n n R}

/-- The nonsingular inverse reverses horizontality, including the nonunit case. -/
theorem IsHorizontal.inv (hg : IsHorizontal σ B A G) : IsHorizontal σ A B G⁻¹ :=
  Matrix.map_nonsing_inv_mul_eq_of_map_mul_eq σ hg

end TauCeti.MatrixDifferenceSystem
