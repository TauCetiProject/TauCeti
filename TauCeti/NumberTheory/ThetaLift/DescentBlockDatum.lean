/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block

/-!
# Residue block data for theta descent

For the inclusion of the first summand, the residue datum of a descent pair is supported at
that inclusion at the chosen places. At the twist places it is the character of the determinant
of the top square block. We expand the datum into translates of the datum with top block `1`
at the twist places. Under a simultaneous source and target basis change, the inverse source
character cancels the determinant of the source change, leaving the inverse character of the
first diagonal block of the target change. This gives the finite character in the level law
for descent.

The datum, expansion and covariance are those of `New.DescentPair.blockDatum`,
`New.DescentPair.blockDatum_eq_sum_modDatum` and `New.DescentPair.omega_blockDatum_eq_smul`
in [lsernau/grh-lean, `New/UpperBound/Objects/AuxiliaryPair.lean`][auxiliary-pair].

[auxiliary-pair]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.ThetaLift

variable {ι κ C T R : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]
  {K : C → Type*} {L : T → Type*}

section Datum

variable [∀ w, Zero (K w)] [∀ w, One (K w)]

section PointDatum

variable [∀ w, Zero (L w)] [∀ w, One (L w)]

open Classical in
/-- The normalized residue datum for descent: the indicator of the standard inclusion at
chosen places and of identity top blocks at twist places. -/
def descentBlockPointDatum (R : Type*) [Zero R] [One R]
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) : R :=
  if (∀ w, X w = fromRows 1 0) ∧ (∀ w, (Y w).toRows₁ = 1) then 1 else 0

/-- Evaluate the normalized residue datum at its prescribed blocks. -/
theorem descentBlockPointDatum_apply (R : Type*) [Zero R] [One R]
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w))
    [Decidable ((∀ w, X w = fromRows 1 0) ∧ (∀ w, (Y w).toRows₁ = 1))] :
    descentBlockPointDatum R X Y =
      if (∀ w, X w = fromRows 1 0) ∧ (∀ w, (Y w).toRows₁ = 1) then 1 else 0 := by
  unfold descentBlockPointDatum
  congr

end PointDatum

variable [∀ w, CommRing (L w)]

open Classical in
/-- The residue block datum of a descent pair. At the chosen places `C` the matrix must be the
standard inclusion. Each twist place `T` contributes the character of the determinant of the
rows from the first summand, extended by zero at a noninvertible block. -/
def descentBlockDatum [CommMonoidWithZero R] (χ : ∀ w, MulChar (L w) R)
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) : R :=
  if ∀ w, X w = fromRows 1 0 then ∏ w, χ w (Y w).toRows₁.det else 0

/-- Evaluate the datum by checking the chosen-place condition and multiplying the twist factors. -/
theorem descentBlockDatum_apply [CommMonoidWithZero R] (χ : ∀ w, MulChar (L w) R)
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w))
    [Decidable (∀ w, X w = fromRows 1 0)] :
    descentBlockDatum χ X Y =
      if ∀ w, X w = fromRows 1 0 then ∏ w, χ w (Y w).toRows₁.det else 0 := by
  unfold descentBlockDatum
  congr

/-- The block datum is nonzero exactly when each chosen-place matrix is the inclusion and
all twist-place top blocks are invertible. -/
theorem descentBlockDatum_ne_zero_iff [CommMonoidWithZero R] [Nontrivial R]
    (χ : ∀ w, MulChar (L w) R) (X : ∀ w, Matrix (ι ⊕ κ) ι (K w))
    (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) :
    descentBlockDatum χ X Y ≠ 0 ↔ (∀ w, X w = fromRows 1 0) ∧
      (∀ w, IsUnit (Y w).toRows₁) := by
  classical
  by_cases h : ∀ w, X w = fromRows 1 0
  · rw [descentBlockDatum_apply, ite_eq_left h, and_iff_right h]
    simp_rw [isUnit_iff_isUnit_det]
    refine ⟨fun hn w ↦ (MulChar.apply_ne_zero_iff (χ := χ w)).mp fun hz ↦ hn ?_, fun hu ↦ ?_⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ w) hz
    · choose u hu using hu
      have he : (∏ w, χ w (Y w).toRows₁.det) = ↑(∏ w, (χ w).toUnitHom (u w)) := by
        rw [Units.coe_prod]
        exact Finset.prod_congr rfl fun w _ ↦ congrArg (χ w) (hu w).symm
      rw [he]
      exact (∏ w, (χ w).toUnitHom (u w)).ne_zero
  · simp [descentBlockDatum_apply, h]

open Classical in
/-- A twist factor is the sum of its values on invertible top blocks, each multiplied by the
indicator of that block. The test on the right is written as translation to the identity. -/
private theorem sum_twist_block [CommSemiring R] {k : Type*} [CommRing k] [Fintype (GL ι k)]
    (χ : MulChar k R) (U : Matrix ι ι k) :
    χ U.det = ∑ A : GL ι k,
      if U * (↑A⁻¹ : Matrix ι ι k) = 1 then χ (A : Matrix ι ι k).det else 0 := by
  classical
  have htest (A : GL ι k) : U * (↑A⁻¹ : Matrix ι ι k) = 1 ↔ U = (A : Matrix ι ι k) :=
    calc
      U * (↑A⁻¹ : Matrix ι ι k) = 1 ↔ U * (↑A⁻¹ : Matrix ι ι k) =
          (A : Matrix ι ι k) * (↑A⁻¹ : Matrix ι ι k) := by simp
      _ ↔ U = (A : Matrix ι ι k) := (Units.isUnit A⁻¹).mul_left_inj
  by_cases hU : IsUnit U
  · obtain ⟨A, rfl⟩ := hU
    simp only [htest, Units.val_inj]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · have hz (A : GL ι k) : ¬ U * (↑A⁻¹ : Matrix ι ι k) = 1 :=
      fun h ↦ hU ((htest A).mp h ▸ A.isUnit)
    rw [χ.map_nonunit (mt (isUnit_iff_isUnit_det U).mpr hU)]
    exact (Finset.sum_eq_zero fun A _ ↦ ite_eq_right (hz A)).symm

/-- Expand the block datum as a sum over independent changes of basis at the twist places.
The term for `A` is the normalized datum translated on the right by `A⁻¹`, weighted by
`∏ w, χ w (det (A w))`. -/
theorem descentBlockDatum_eq_sum [CommSemiring R] [DecidableEq T] [∀ w, Fintype (GL ι (L w))]
    (χ : ∀ w, MulChar (L w) R) (X : ∀ w, Matrix (ι ⊕ κ) ι (K w))
    (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) :
    descentBlockDatum χ X Y = ∑ A : ∀ w, GL ι (L w),
      (∏ w, χ w (A w : Matrix ι ι (L w)).det) *
        descentBlockPointDatum R X (fun w ↦ Y w * (↑(A w)⁻¹ : Matrix ι ι (L w))) := by
  classical
  by_cases hX : ∀ w, X w = fromRows 1 0
  · rw [descentBlockDatum_apply, ite_eq_left hX]
    have htop (w : T) (A : GL ι (L w)) :
        (Y w * (↑A⁻¹ : Matrix ι ι (L w))).toRows₁ = (Y w).toRows₁ * (↑A⁻¹ : Matrix ι ι (L w)) := by
      conv_lhs => rw [← fromRows_toRows (Y w), fromRows_mul, toRows₁_fromRows]
    have hprod : (∏ w, χ w (Y w).toRows₁.det) = ∏ w, ∑ A : GL ι (L w),
        if (Y w).toRows₁ * (↑A⁻¹ : Matrix ι ι (L w)) = 1 then
          χ w (A : Matrix ι ι (L w)).det else 0 :=
      Finset.prod_congr rfl fun w _ ↦ sum_twist_block (χ w) (Y w).toRows₁
    rw [hprod, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by
      simp only [descentBlockPointDatum_apply, and_iff_right hX, htop]
      by_cases hA : ∀ w, (Y w).toRows₁ * (↑(A w)⁻¹ : Matrix ι ι (L w)) = 1
      · rw [ite_eq_left hA, mul_one]
        exact Finset.prod_congr rfl fun w _ ↦ ite_eq_left (hA w)
      · obtain ⟨w, hw⟩ := not_forall.mp hA
        rw [Finset.prod_eq_zero (Finset.mem_univ w) (ite_eq_right hw),
          ite_eq_right (fun h ↦ hw (h w)), mul_zero]
  · simp [descentBlockDatum_apply, descentBlockPointDatum_apply, hX]

end Datum

section Covariance

variable [Fintype κ] [DecidableEq κ] [∀ w, CommRing (L w)]

/-- For a block lower triangular target matrix, the determinant of its upper left block gives
one character of the target level, with the inverse character convention for descent. -/
def descentBlockCharacter [CommMonoidWithZero R] (χ : ∀ w, MulChar (L w) R) :
    (∀ w, blockTriangularGroup (L w) (Sum.isLeft : ι ⊕ κ → Bool)) →* Rˣ :=
  ∏ w : T, ((χ w)⁻¹.toUnitHom.comp (det.comp (BlockTriangularGroup.diagBlock Sum.isLeft true))).comp
    (Pi.evalMonoidHom _ w)

/-- The character of the twist residue level is the product of the inverse determinant
characters on the first diagonal blocks. -/
@[simp]
theorem descentBlockCharacter_apply [CommMonoidWithZero R] (χ : ∀ w, MulChar (L w) R)
    (h : ∀ w, blockTriangularGroup (L w) (Sum.isLeft : ι ⊕ κ → Bool)) :
    (descentBlockCharacter χ h : R) =
      ∏ w, (χ w)⁻¹ (((h w : GL (ι ⊕ κ) (L w)) : Matrix (ι ⊕ κ) (ι ⊕ κ) (L w)).toBlocks₁₁.det) := by
  classical
  let e : ι ≃ {i : ι ⊕ κ // i.isLeft = true} := Equiv.sumIsLeft.symm
  simp only [descentBlockCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply,
    Pi.evalMonoidHom_apply, Units.coe_prod, MulChar.coe_toUnitHom, val_det_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [BlockTriangularGroup.coe_diagBlock, ← det_submatrix_equiv_self e]
  rfl

/-- The chosen-place test is unchanged by a simultaneous basis change preserving the
standard inclusion. -/
private theorem chosen_test {k : Type*} [CommRing k] (g : GL ι k) (h : GL (ι ⊕ κ) k)
    (X : Matrix (ι ⊕ κ) ι k)
    (hh : (h : Matrix (ι ⊕ κ) (ι ⊕ κ) k) * (fromRows 1 0 : Matrix (ι ⊕ κ) ι k) =
      (fromRows 1 0 : Matrix (ι ⊕ κ) ι k) * (g : Matrix ι ι k)) :
    (↑h⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) k) * X * (g : Matrix ι ι k) = fromRows 1 0 ↔
      X = fromRows 1 0 := by
  let I : Matrix (ι ⊕ κ) ι k := fromRows 1 0
  have he : (↑h⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) k) * I * (g : Matrix ι ι k) = I := by
    rw [Matrix.mul_assoc, ← hh, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
  let := (h⁻¹).invertible
  let := g.invertible
  calc
    _ ↔ (↑h⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) k) * X * (g : Matrix ι ι k) =
        (↑h⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) k) * I * (g : Matrix ι ι k) := by rw [he]
    _ ↔ X = I := (Matrix.mul_left_inj_of_invertible (g : Matrix ι ι k)).trans
      (Matrix.mul_right_inj_of_invertible (↑h⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) k))

/-- The inverse source character cancels the source determinant in the twist factor. -/
private theorem twist_factor {k : Type*} [CommRing k] [CommMonoidWithZero R]
    (χ : MulChar k R) (g : GL ι k) (h : blockTriangularGroup k (Sum.isLeft : ι ⊕ κ → Bool))
    (Y : Matrix (ι ⊕ κ) ι k) :
    χ (↑g⁻¹ : Matrix ι ι k).det * χ ((((h⁻¹ : blockTriangularGroup k Sum.isLeft) : GL (ι ⊕ κ) k) :
      Matrix (ι ⊕ κ) (ι ⊕ κ) k) * Y * (g : Matrix ι ι k)).toRows₁.det =
      (χ⁻¹) (((h : GL (ι ⊕ κ) k) : Matrix (ι ⊕ κ) (ι ⊕ κ) k).toBlocks₁₁.det) * χ Y.toRows₁.det := by
  let G : Matrix (ι ⊕ κ) (ι ⊕ κ) k := ↑((h⁻¹ : blockTriangularGroup k Sum.isLeft) : GL (ι ⊕ κ) k)
  have hblock : G.toBlocks₁₂ = 0 := by
    ext i j
    exact (mem_blockTriangularGroup_iff.mp ((h⁻¹).property)) (by simp)
  have htop : (G * Y * (g : Matrix ι ι k)).toRows₁ =
      G.toBlocks₁₁ * Y.toRows₁ * (g : Matrix ι ι k) := by
    conv_lhs => rw [← fromBlocks_toBlocks G, ← fromRows_toRows Y, fromBlocks_mul_fromRows,
      fromRows_mul, toRows₁_fromRows, hblock, Matrix.zero_mul, add_zero]
  let H : Matrix (ι ⊕ κ) (ι ⊕ κ) k := ↑(h : GL (ι ⊕ κ) k)
  have hinv : χ G.toBlocks₁₁.det = χ⁻¹ H.toBlocks₁₁.det := by
    -- Identify both determinants with the same diagonal-block homomorphism, applied to `h⁻¹`.
    let e : ι ≃ {i : ι ⊕ κ // i.isLeft = true} := Equiv.sumIsLeft.symm
    have hb (u : blockTriangularGroup k (Sum.isLeft : ι ⊕ κ → Bool)) :
        ↑(det (BlockTriangularGroup.diagBlock Sum.isLeft true u)) =
          ((u : GL (ι ⊕ κ) k) : Matrix (ι ⊕ κ) (ι ⊕ κ) k).toBlocks₁₁.det := by
      rw [val_det_apply, BlockTriangularGroup.coe_diagBlock, ← det_submatrix_equiv_self e]
      rfl
    dsimp only [G, H]
    rw [← hb h⁻¹, ← hb h, map_inv, map_inv, MulChar.inv_apply, Ring.inverse_unit]
  have hg : χ (↑g⁻¹ : Matrix ι ι k).det * χ (g : Matrix ι ι k).det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, map_one]
  rw [htop, det_mul, det_mul, map_mul, map_mul, hinv, ← mul_assoc, mul_right_comm, hg, one_mul]

/-- The residue covariance of the descent block datum. At each chosen place the basis changes
must preserve the inclusion; at a twist place the target change must preserve the complement.
The inverse source determinant twist leaves precisely the character of the target level. -/
theorem descentBlockDatum_transform [CommMonoidWithZero R] [∀ w, CommRing (K w)]
    (χ : ∀ w, MulChar (L w) R)
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w))
    (g : ∀ w, GL ι (K w)) (h : ∀ w, GL (ι ⊕ κ) (K w))
    (hg : ∀ w, (h w : Matrix (ι ⊕ κ) (ι ⊕ κ) (K w)) * (fromRows 1 0 : Matrix (ι ⊕ κ) ι (K w)) =
      (fromRows 1 0 : Matrix (ι ⊕ κ) ι (K w)) * (g w : Matrix ι ι (K w)))
    (a : ∀ w, GL ι (L w)) (b : ∀ w, blockTriangularGroup (L w) (Sum.isLeft : ι ⊕ κ → Bool)) :
    (∏ w, χ w (↑(a w)⁻¹ : Matrix ι ι (L w)).det) *
      descentBlockDatum χ
        (fun w ↦ (↑(h w)⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) (K w)) * X w * (g w : Matrix ι ι (K w)))
        (fun w ↦ (((b⁻¹ w : GL (ι ⊕ κ) (L w)) : Matrix (ι ⊕ κ) (ι ⊕ κ) (L w)) * Y w *
          (a w : Matrix ι ι (L w)))) =
      (descentBlockCharacter χ b : R) * descentBlockDatum χ X Y := by
  classical
  simp only [descentBlockDatum_apply, descentBlockCharacter_apply, chosen_test _ _ _ (hg _)]
  split_ifs
  · simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ twist_factor (χ w) (a w) (b w) (Y w)
  · simp

end Covariance

end TauCeti.ThetaLift
