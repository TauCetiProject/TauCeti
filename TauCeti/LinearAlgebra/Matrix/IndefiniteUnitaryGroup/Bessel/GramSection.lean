/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Real.Sqrt

/-!
# Realizing cross Gram matrices of Bessel frames

In the split Hermitian space, fix the standard frame of isotropic vectors followed by the
negative unit vector. For an invertible matrix `Z` whose inverse has last diagonal entry of
modulus at most one, we continuously choose a second frame with the same Gram matrix and with
cross Gram `Z` against the standard frame. These frames supply the prescribed columns of an
isometry realizing the cross Gram. Normalizing the second frame on the right by `Z⁻¹` reduces
the cross Gram condition to the identity.

The Bessel coordinates and open-cell condition are those of `New.RealPlace.gramSection` in
`grh/src/New/Spanning/Bessel/GramSection.lean` of lsernau/grh-lean, revision `72fead1`.
-/

public section

open Matrix

namespace TauCeti

open Fin

variable {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

-- The columns have cross Gram equal to the identity with the standard frame. The positive
-- coordinate at `k` corrects the norm of the last column without changing this cross Gram.
private noncomputable def normalizedFrame (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ) :
    Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  of fun i ↦ match i with
  | .inl j => lastCases (-star (a j.castSucc) * a (last r))
      (fun l ↦ -(star (a j.castSucc) * a l.castSucc) / 2)
  | .inr (.inl (.inl j)) => lastCases (if j = k then t else 0) (fun _ ↦ 0)
  | .inr (.inl (.inr _)) => lastCases (-1) (fun _ ↦ 0)
  | .inr (.inr j) => lastCases 0 (fun l ↦ if j = l then 1 else 0)

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))

private theorem normalizedFrame_cross (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ) :
    (J * normalizedFrame k a t).submatrix besselFrame id = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, normalizedFrame, Matrix.one_apply,
      Fin.castSucc_inj, eq_comm]

private theorem normalizedFrame_gram (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ)
    (ht : star t * t = 1 - star (a (last r)) * a (last r)) :
    (normalizedFrame k a t)ᴴ * J * normalizedFrame k a t = -vecMulVec (star a) a := by
  have ht' : starRingEnd ℂ t * t = 1 - star (a (last r)) * a (last r) := ht
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := star_ofNat 2
  rw [Matrix.mul_assoc]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, normalizedFrame, Matrix.one_apply,
      vecMulVec_apply, apply_ite, ite_mul, eq_comm, ht', htwo] <;> ring

omit [Fintype κ] in
private theorem continuous_normalizedFrame (k : κ) :
    Continuous (fun p : (Fin (r + 1) → ℂ) × ℂ ↦ normalizedFrame k p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  induction j using Fin.lastCases <;> rcases i with i | ((i | i) | i) <;>
    simp only [normalizedFrame, of_apply, lastCases_last, lastCases_castSucc] <;>
    first | fun_prop | split_ifs <;> fun_prop

/-- The algebraic frame construction for a fixed admissible cross Gram matrix. -/
private theorem normalizedFrame_mul_gram (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hZ : IsUnit Z) (h : ‖Z⁻¹ (last r) (last r)‖ ≤ 1) :
    let W := normalizedFrame k (Z⁻¹ (last r)) (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2)) * Z
    (J * W).submatrix besselFrame id = Z ∧ Wᴴ * J * W = single (last r) (last r) (-1) := by
  let a := Z⁻¹ (last r)
  let t := Real.sqrt (1 - ‖a (last r)‖ ^ 2)
  have ht : star (t : ℂ) * t = 1 - star (a (last r)) * a (last r) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
      Real.sq_sqrt (by dsimp only [a]; nlinarith [norm_nonneg (Z⁻¹ (last r) (last r))])]
    simp [Complex.sq_norm, Complex.mul_conj, mul_comm]
  constructor
  · rw [← Matrix.mul_assoc]
    rw [Matrix.submatrix_mul _ _ besselFrame id id Function.bijective_id,
      normalizedFrame_cross, Matrix.submatrix_id_id, Matrix.one_mul]
  · have hrow : a ᵥ* Z = Pi.single (last r) 1 := by
      ext j
      simpa only [a, vecMul, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congr_fun₂ (Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp hZ)) (last r) j
    calc
      _ = Zᴴ * ((normalizedFrame k a t)ᴴ * J * normalizedFrame k a t) * Z := by
        simp only [conjTranspose_mul, Matrix.mul_assoc, a, t]
      _ = -vecMulVec (star (a ᵥ* Z)) (a ᵥ* Z) := by
        rw [normalizedFrame_gram k a t ht, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_conjTranspose, star_star]
      _ = _ := by
        rw [hrow]
        ext i j
        by_cases hi : i = last r <;> by_cases hj : j = last r <;>
          simp [Matrix.single, vecMulVec_apply, hi, hj, eq_comm]

/-- There is a continuous choice of a second Bessel frame over the invertible matrices whose
inverse has last diagonal entry of norm at most one. Its cross Gram with the standard frame
is the parameter `Z`; its own Gram has the same last-corner entry `-1` as the standard frame.
The choice extends continuously to the whole invertible locus, although it need not satisfy
the Gram condition outside the stated norm range. -/
theorem exists_frame_of_open_cell_gram [Nonempty κ] :
    ∃ W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ,
      ContinuousOn W {Z | IsUnit Z} ∧ ∀ Z, IsUnit Z → ‖Z⁻¹ (last r) (last r)‖ ≤ 1 →
        (J * W Z).submatrix besselFrame id = Z ∧
          (W Z)ᴴ * J * W Z = single (last r) (last r) (-1) := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  refine ⟨fun Z ↦ normalizedFrame k (Z⁻¹ (last r))
    (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2)) * Z, ?_, normalizedFrame_mul_gram k⟩
  intro Z hZ
  have hinv : ContinuousAt Inv.inv Z := by
    refine continuousAt_matrix_inv Z ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det Z).mp hZ).ne_zero
  have hrow : ContinuousAt (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ ↦
      M⁻¹ (last r)) Z := (continuous_apply _).continuousAt.comp hinv
  have ha := (continuous_apply (last r)).continuousAt.comp hrow
  have ht : ContinuousAt (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ ↦
      (Real.sqrt (1 - ‖M⁻¹ (last r) (last r)‖ ^ 2) : ℂ)) Z := by
    exact Complex.continuous_ofReal.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (ha.norm.pow 2)))
  have hframe := (continuous_normalizedFrame k).continuousAt.comp (hrow.prodMk ht)
  exact ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
    (hframe.prodMk continuousAt_id)).continuousWithinAt

end TauCeti
