/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.ArchimedeanCoordinates

/-!
# Archimedean bounds for last columns of adelic unitary translates

On adjoining a standard line to an adelically framed Hermitian space, translating by the
smaller group on the right fixes the last column. Its Euclidean length in a moved frame is
bounded by the square root of the number of infinite places times the product of the local
operator norms (`TauCeti.adelicUnitaryGroup.archMatrixAt`), for every right translate by the
smaller group. This lets decay in operator norm control
periods summed over last columns.

The estimates correspond to `New.Space.IsLastColumn.norm_archCoords_one_le` and
`New.Space.IsLastColumn.norm_archCoords_le` in
`grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). Here the bound is obtained directly by applying each local matrix to a unit
coordinate vector and adding the squares. The code is adapted from TauCetiProject/TauCeti#50317
by sqrt-of-2.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped Matrix.Norms.L2Operator NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- At each infinite place, the complex matrix of an adelic unitary matrix of positive size has
operator norm at least one, regardless of the signs of its form. -/
theorem adelicUnitaryGroup.one_le_norm_archMatrixAt [Nonempty ι] (w : InfinitePlace E)
    (g : adelicUnitaryGroup E s) : 1 ≤ ‖adelicUnitaryGroup.archMatrixAt w g‖ := by
  rw [adelicUnitaryGroup.archMatrixAt_eq_coe_proj_infinitePart]
  refine one_le_norm_val_of_mem_unitaryGroupOf ?_ (infiniteAdelicUnitaryGroup.proj s w _).property
  rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, Unitary.mem_iff]

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s)

local notation "ε₁" => (1 : Unit → ℤˣ)
local notation "W" => V.sum (FramedHermitianSpace.standard E Unit)
local notation "e" => (Sum.inr () : ι ⊕ Unit)
local notation "embedLeft" => adelicUnitaryGroup.sumHom E s ε₁
local notation "F" => InfiniteAdeleRing E

private theorem frame_sum_standard_fst_mulVec_single (x : adelicUnitaryGroup E s) :
    ((MulOpposite.op (embedLeft (x, 1)) • W).frame.1 : Matrix _ _ (InfiniteAdeleRing E)) *ᵥ
      Pi.single e 1 = Pi.single e 1 := by
  rw [sum_smul, MulOpposite.op_one, one_smul, frame_sum, frame_standard, Prod.fst_one,
    coe_fromBlocksGL, mulVec_single_one]
  ext i
  cases i with
  | inl i => simp
  | inr i => cases i; simp

/-- In the standard space, every standard basis vector has length `√f`, where `f` is the
number of infinite places. -/
@[simp]
theorem vectorLength_standard_single {κ : Type*} [Fintype κ] [DecidableEq κ] (j : κ) :
    (standard E κ).vectorLength (Pi.single j 1) = √(Fintype.card (InfinitePlace E) : ℝ) := by
  -- the standard frame is `1`, so the archimedean coordinates are those of the unit vector
  have hcoord (i : κ) (w : InfinitePlace E) :
      (standard E κ).archCoords (Pi.single j 1) (i, w) = (Pi.single j 1 : κ → ℂ) i := by
    rw [archCoords_apply, frame_standard, Prod.fst_one, inv_one, Units.val_one, one_mulVec,
      Function.comp_apply]
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, map_one, Pi.single_eq_same]
      simpa using map_one (infiniteAdeleToComplex E w)
    · rw [Pi.single_eq_of_ne h, map_zero, Pi.single_eq_of_ne h]
      simp
  rw [vectorLength_def, EuclideanSpace.norm_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp [hcoord, Pi.single_apply, apply_ite (fun z : ℂ ↦ ‖z‖ ^ 2)]

/-- In a frame moved by the smaller group, the standard last vector has length `√f`, where `f`
is the number of infinite places. -/
@[simp]
theorem vectorLength_smul_sum_standard_single (x : adelicUnitaryGroup E s) :
    (MulOpposite.op (embedLeft (x, 1)) • W).vectorLength (Pi.single e 1) =
      √(Fintype.card (InfinitePlace E) : ℝ) := by
  have hsingle : (Pi.single e 1 : ι ⊕ Unit → E) = Sum.elim (0 : ι → E) (Pi.single () 1) := by
    ext (i | i) <;> simp
  rw [sum_smul, MulOpposite.op_one, one_smul, hsingle, vectorLength_sum_elim_zero_left,
    vectorLength_standard_single]

/-- The archimedean coordinates of the rational last column of `γ` in the frame moved by
`x ⊕ 1` are the last column of `(x ⊕ 1)⁻¹ γ (k ⊕ 1)` at each infinite place, for any right
translate by `k ⊕ 1`. Here `γ` on the right denotes the rational embedding of the isometry. -/
theorem archCoords_smul_sum_standard_col (x k : adelicUnitaryGroup E s)
    (γ : unitaryGroupOf (W).gram) (i : ι ⊕ Unit) (w : InfinitePlace E) :
    (MulOpposite.op (embedLeft (x, 1)) • W).archCoords (γ.val.val.col e) (i, w) =
      adelicUnitaryGroup.archMatrixAt w
        ((embedLeft (x, 1))⁻¹ * (W).rationalEmbedding γ * embedLeft (k, 1)) i e := by
  let X := (embedLeft (x, 1) : GL (ι ⊕ Unit) F × GL (ι ⊕ Unit) 𝔸ᶠ[E]).1
  let K := (embedLeft (k, 1) : GL (ι ⊕ Unit) F × GL (ι ⊕ Unit) 𝔸ᶠ[E]).1
  let G := GeneralLinearGroup.map (algebraMap E F) (γ : GL (ι ⊕ Unit) E)
  have hvec : (algebraMap E F ∘ γ.val.val.col e) =
      (G : Matrix (ι ⊕ Unit) (ι ⊕ Unit) F) *ᵥ Pi.single e 1 := by
    ext j
    simp [G, GeneralLinearGroup.val_map_apply]
  have hfix : (((W).frame.1 * K : GL _ F) : Matrix _ _ F) *ᵥ Pi.single e 1 = Pi.single e 1 := by
    simpa only [frame_smul, MulOpposite.unop_op, Prod.fst_mul, K] using
      V.frame_sum_standard_fst_mulVec_single k
  have hcol : ((((W).frame.1 * X)⁻¹ * G * ((W).frame.1 * K)).val).col e =
      (((W).frame.1 * X)⁻¹ * G).val *ᵥ Pi.single e 1 := by
    rw [← mulVec_single_one, Units.val_mul, ← mulVec_mulVec, hfix]
  have hrel : (((embedLeft (x, 1))⁻¹ * (W).rationalEmbedding γ * embedLeft (k, 1) :
      adelicUnitaryGroup E (Sum.elim s ε₁)) : GL (ι ⊕ Unit) F × GL (ι ⊕ Unit) 𝔸ᶠ[E]).1 =
      ((W).frame.1 * X)⁻¹ * G * ((W).frame.1 * K) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv,
      coe_rationalEmbedding, X, K, G, _root_.mul_inv_rev, mul_assoc]
  rw [adelicUnitaryGroup.archMatrixAt_apply, archCoords_apply, hvec, mulVec_mulVec,
    ← Units.val_mul, frame_smul, MulOpposite.unop_op, Prod.fst_mul, hrel]
  simpa only [col_apply] using
    congrArg (fun z : ι ⊕ Unit → F ↦ InfinitePlace.Completion.extensionEmbedding w (z i w))
      hcol.symm

/-- The Euclidean length of the rational last column of `γ` in the frame moved by `x ⊕ 1` is
bounded by `√f` times the product over the infinite places of the operator norms of
`(x ⊕ 1)⁻¹ γ (k ⊕ 1)`, for every right translate by `k ⊕ 1`. -/
theorem vectorLength_smul_sum_standard_col_le (x k : adelicUnitaryGroup E s)
    (γ : unitaryGroupOf (W).gram) :
    (MulOpposite.op (embedLeft (x, 1)) • W).vectorLength (γ.val.val.col e) ≤
      √(Fintype.card (InfinitePlace E) : ℝ) * ∏ w : InfinitePlace E,
        ‖adelicUnitaryGroup.archMatrixAt w
          ((embedLeft (x, 1))⁻¹ * (W).rationalEmbedding γ * embedLeft (k, 1))‖ := by
  let A (w : InfinitePlace E) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ := adelicUnitaryGroup.archMatrixAt w
    ((embedLeft (x, 1))⁻¹ * (W).rationalEmbedding γ * embedLeft (k, 1))
  have hnorm (w : InfinitePlace E) : 1 ≤ ‖A w‖ := adelicUnitaryGroup.one_le_norm_archMatrixAt w _
  have hcol (w : InfinitePlace E) : ∑ i, ‖A w i e‖ ^ 2 ≤ ‖A w‖ ^ 2 := by
    simpa [mulVec_single_one, Pi.single_apply] using
      (A w).sum_norm_sq_mulVec_le (Pi.single e 1)
  have hprod (w : InfinitePlace E) : ‖A w‖ ≤ ∏ v, ‖A v‖ := by
    simpa only [Finset.prod_singleton] using
      Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun v ↦ ‖A v‖)
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ w))
        (fun _ _ ↦ norm_nonneg _) (fun v _ _ ↦ hnorm v)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [V.archCoords_smul_sum_standard_col x k γ]
  calc
    _ ≤ ∑ _w : InfinitePlace E, (∏ v, ‖A v‖) ^ 2 := Finset.sum_le_sum fun w _ ↦
      (hcol w).trans (pow_le_pow_left₀ (norm_nonneg _) (hprod w) 2)
    _ = _ := by simp [A, nsmul_eq_mul]

end FramedHermitianSpace

end TauCeti
