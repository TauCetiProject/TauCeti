/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Archimedean bounds for last columns of adelic unitary translates

On adjoining a standard line to an adelically framed Hermitian space, translating by the
smaller group on the right fixes the last column. Its Euclidean length in a moved frame is
bounded by the square root of the number of infinite places times the product of the local
operator norms, uniformly in the right translate. This lets decay in operator norm control
periods summed over last columns.

The estimates correspond to `New.Space.IsLastColumn.norm_archCoords_one_le` and
`New.Space.IsLastColumn.norm_archCoords_le` in the file `DeepLevelPoincarePeriod.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`. Here the bound is obtained directly
by applying each local matrix to a unit coordinate vector and adding the squares.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped Matrix.Norms.L2Operator NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

namespace infiniteAdelicUnitaryGroup

variable [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- At each infinite place, an adelic unitary matrix of positive size has operator norm at
least one in the complex Euclidean norm, regardless of the signs of its form. -/
theorem one_le_norm_map_place [Nonempty ι] (g : infiniteAdelicUnitaryGroup E s)
    (w : InfinitePlace E) :
    1 ≤ ‖((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)).map
      (fun a ↦ InfinitePlace.Completion.extensionEmbedding w (a w))‖ := by
  let f : InfiniteAdeleRing E →+* ℂ :=
    (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
  have hg := map_mem_unitaryGroupOf (f := f)
    (fun a ↦ InfiniteAdeleRing.extensionEmbedding_star_apply a w) g.property
  apply one_le_norm_val_of_mem_unitaryGroupOf _ hg
  rw [Matrix.diagonal_map (map_zero f), Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i
  simp only [map_intCast]
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, Unitary.mem_iff]

end infiniteAdelicUnitaryGroup

namespace FramedHermitianSpace

variable [Field E] [NumberField E] [IsCMField E] (V : FramedHermitianSpace E s)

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

/-- In a frame moved by the smaller group, the standard last vector has length `√f`, where `f`
is the number of infinite places. -/
@[simp]
theorem vectorLength_smul_sum_standard_single (x : adelicUnitaryGroup E s) :
    (MulOpposite.op (embedLeft (x, 1)) • W).vectorLength (Pi.single e 1) =
      √(Fintype.card (InfinitePlace E) : ℝ) := by
  set U := MulOpposite.op (embedLeft (x, 1)) • W
  have hvec : (algebraMap E (InfiniteAdeleRing E) ∘ (Pi.single e 1 : ι ⊕ Unit → E)) =
      Pi.single e 1 := by
    ext i
    by_cases h : i = e <;> simp [h]
  have hfix : (↑U.frame.1⁻¹ : Matrix _ _ (InfiniteAdeleRing E)) *ᵥ Pi.single e 1 =
      Pi.single e 1 := by
    have he : (U.frame.1 : Matrix _ _ (InfiniteAdeleRing E)) *ᵥ Pi.single e 1 = Pi.single e 1 :=
      V.frame_sum_standard_fst_mulVec_single x
    conv_lhs => rw [← he]
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hcoord (i : ι ⊕ Unit) (w : InfinitePlace E) :
      U.archCoords (Pi.single e 1) (i, w) =
        InfinitePlace.Completion.extensionEmbedding w
          ((Pi.single e 1 : ι ⊕ Unit → InfiniteAdeleRing E) i w) := by
    rw [archCoords_apply, hvec, hfix]
  rw [vectorLength_def, EuclideanSpace.norm_eq, Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  calc
    _ = ∑ _w : InfinitePlace E, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp_rw [hcoord]
      rw [Finset.sum_eq_single e]
      · have hone : (1 : F) w = 1 := rfl
        rw [Pi.single_eq_same, hone, map_one, norm_one, one_pow]
      · intro j _ hj
        simp [hj]
      · simp
    _ = _ := by simp

/-- The archimedean coordinates of the rational last column in the frame moved by `x ⊕ 1`
are the last column of `(x ⊕ 1)⁻¹ γ (k ⊕ 1)` in model coordinates, for any right translate by
`k ⊕ 1`. Here `γ` on the right denotes the rational embedding of the isometry. -/
theorem archCoords_smul_sum_standard_mulVec_single (x k : adelicUnitaryGroup E s)
    (γ : unitaryGroupOf (W).gram) (i : ι ⊕ Unit) (w : InfinitePlace E) :
    (MulOpposite.op (embedLeft (x, 1)) • W).archCoords
        (((γ : GL (ι ⊕ Unit) E) : Matrix _ _ E) *ᵥ Pi.single e 1) (i, w) =
      InfinitePlace.Completion.extensionEmbedding w
        (((adelicUnitaryGroup.infinitePart E (Sum.elim s ε₁)
          ((embedLeft (x, 1))⁻¹ * (W).rationalEmbedding γ * embedLeft (k, 1)) :
            GL (ι ⊕ Unit) (InfiniteAdeleRing E)) : Matrix _ _ (InfiniteAdeleRing E)) i e w) := by
  let X := (embedLeft (x, 1) : GL (ι ⊕ Unit) F × GL (ι ⊕ Unit) 𝔸ᶠ[E]).1
  let K := (embedLeft (k, 1) : GL (ι ⊕ Unit) F × GL (ι ⊕ Unit) 𝔸ᶠ[E]).1
  let G := GeneralLinearGroup.map (algebraMap E F) (γ : GL (ι ⊕ Unit) E)
  have hvec : (algebraMap E F ∘ ((γ : GL (ι ⊕ Unit) E).val *ᵥ Pi.single e 1)) =
      (G : Matrix (ι ⊕ Unit) (ι ⊕ Unit) F) *ᵥ Pi.single e 1 := by
    ext j
    simp [G, GeneralLinearGroup.val_map_apply]
  have hfix : (((W).frame.1 * K : GL _ F) : Matrix _ _ F) *ᵥ Pi.single e 1 = Pi.single e 1 := by
    simpa only [frame_smul, MulOpposite.unop_op, Prod.fst_mul, K] using
      V.frame_sum_standard_fst_mulVec_single k
  have hcol : ((((W).frame.1 * X)⁻¹ * G * ((W).frame.1 * K)).val).col e =
      (((W).frame.1 * X)⁻¹ * G).val *ᵥ Pi.single e 1 := by
    rw [← mulVec_single_one, Units.val_mul, ← mulVec_mulVec, hfix]
  have hrel : (adelicUnitaryGroup.infinitePart E (Sum.elim s ε₁)
      ((embedLeft (x, 1))⁻¹ * (W).rationalEmbedding γ * embedLeft (k, 1)) : GL (ι ⊕ Unit) F) =
      ((W).frame.1 * X)⁻¹ * G * ((W).frame.1 * K) := by
    simp only [adelicUnitaryGroup.coe_infinitePart, Subgroup.coe_mul, Subgroup.coe_inv,
      Prod.fst_mul, Prod.fst_inv, coe_rationalEmbedding, X, K, G, _root_.mul_inv_rev, mul_assoc]
  rw [archCoords_apply, hvec, mulVec_mulVec, ← Units.val_mul, frame_smul,
    MulOpposite.unop_op, Prod.fst_mul, hrel]
  exact congrArg (fun z : ι ⊕ Unit → F ↦ InfinitePlace.Completion.extensionEmbedding w (z i w))
    hcol.symm

/-- The Euclidean length of the rational last column is bounded by `√f` times the product of
local operator norms. The bound holds with an arbitrary right translate by the smaller group. -/
theorem vectorLength_smul_sum_standard_mulVec_single_le (x k : adelicUnitaryGroup E s)
    (γ : unitaryGroupOf (W).gram) :
    (MulOpposite.op (embedLeft (x, 1)) • W).vectorLength
        (((γ : GL (ι ⊕ Unit) E) : Matrix _ _ E) *ᵥ Pi.single e 1) ≤
      √(Fintype.card (InfinitePlace E) : ℝ) * ∏ w : InfinitePlace E,
        ‖(adelicUnitaryGroup.infinitePart E (Sum.elim s ε₁)
          ((embedLeft (x, 1))⁻¹ * (W).rationalEmbedding γ * embedLeft (k, 1)) :
            GL (ι ⊕ Unit) (InfiniteAdeleRing E)).val.map
              (fun a : F ↦ InfinitePlace.Completion.extensionEmbedding w (a w))‖ := by
  let g := adelicUnitaryGroup.infinitePart E (Sum.elim s ε₁)
    ((embedLeft (x, 1))⁻¹ * (W).rationalEmbedding γ * embedLeft (k, 1))
  let A (w : InfinitePlace E) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
    (g : GL (ι ⊕ Unit) (InfiniteAdeleRing E)).val.map
      (fun a ↦ InfinitePlace.Completion.extensionEmbedding w (a w))
  have hnorm (w : InfinitePlace E) : 1 ≤ ‖A w‖ :=
    infiniteAdelicUnitaryGroup.one_le_norm_map_place g w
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
  simp_rw [V.archCoords_smul_sum_standard_mulVec_single x k γ]
  calc
    _ ≤ ∑ _w : InfinitePlace E, (∏ v, ‖A v‖) ^ 2 := Finset.sum_le_sum fun w _ ↦
      (hcol w).trans (pow_le_pow_left₀ (norm_nonneg _) (hprod w) 2)
    _ = _ := by simp [A, g, nsmul_eq_mul]

end FramedHermitianSpace

end TauCeti
