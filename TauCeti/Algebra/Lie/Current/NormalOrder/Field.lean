/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.NormalOrder.Basic
public import TauCeti.Algebra.Lie.Current.Field
public import TauCeti.Algebra.Vertex.NormalOrder
public import TauCeti.Algebra.BigOperators.Intervals
import Mathlib.Order.SuccPred.Int

/-!
# Normally ordered current fields act by the completed normally ordered modes

The normalized coefficient `[[n + 1]]` of `:J(x) J(y):` acts by the completed
mode `:x y:_n`. Both sides use the destination's existing current action and
completion. The finite window is `min (n + 1 - N) 0 ≤ m < N`, where `I_N` kills
the vector. No equality between fields and completed operators is assumed.

This supplies the coefficient step for Popov/Rastelli's state-field Sugawara
identification at faedf8eb9e3fe275d3ac09e645aac694e496e965, using the destination's
general smooth-module API instead of the source's rank-one polynomial action.
-/

public section
noncomputable section

open scoped TensorProduct VertexOperator
open VertexOperator Finset
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

namespace TauCeti.CurrentAlgebra

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]
  (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

variable [Module (CentralQuotient R
    (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M]
  [IsScalarTower R (CentralQuotient R
    (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M]
  (hM : smoothModules (fun N : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a N)
    (ModuleCat.of (CentralQuotient R
      (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M))

local notation "J" => currentField (envelopingAction (M := M) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (Eq.mp (congrArg (fun S ↦ S (ModuleCat.of _ M))
      (smoothModules_orderLeftIdeal_natCast Φ hΦ hΦs a)) hM))

private theorem ncoeff_currentField_eq_zero_of_orderLeftIdeal {v : M} {N : ℕ}
    (hv : ∀ c ∈ orderLeftIdeal Φ hΦ hΦs a N, c • v = 0)
    (x : L) {k : ℤ} (hk : (N : ℤ) ≤ k) : ((J x)[[k]]) v = 0 := by
  simpa only [ncoeff_currentField, envelopingAction_apply] using
    hv _ (envelopingι_mem_orderLeftIdeal (single_tmul_mem_orderSubmodule R L hk 1 x))

/-- The normal-ordered coefficient uses the same finite window as the completed mode. -/
theorem normalOrder_currentField_ncoeff_eq_sum (n : ℤ) (x y : L) {v : M} {N : ℕ}
    (hv : ∀ c ∈ orderLeftIdeal Φ hΦ hΦs a N, c • v = 0) :
    ((normalOrder (J x) (J y))[[n + 1]]) v =
      ∑ m ∈ Ico (min (n + 1 - N) 0) N,
        normalOrderedSummand Φ hΦ hΦs a 0 n m x y • v := by
  let P : ℕ := ((N : ℤ) - n - 1).toNat
  have hcut : -(P : ℤ) = min (n + 1 - N) 0 := by dsimp [P]; omega
  have hneg (f : ℤ → M) :
      ∑ m ∈ Ico (-(P : ℤ)) 0, f m = ∑ i ∈ range P, f (-(i : ℤ) - 1) := by
    rw [← sum_Ico_add_right_sub_eq (f := f) (-(P : ℤ)) 0 1,
      Ico_add_one_add_one_eq_Ioc, sum_Ioc_neg_zero_eq_sum_range]
  rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum _ _ _ _ (P := P) (Q := N)
    (fun i hi ↦ ncoeff_currentField_eq_zero_of_orderLeftIdeal Φ hΦ hΦs a hM hv y
      (by dsimp [P] at hi; omega))
    (fun i hi ↦ ncoeff_currentField_eq_zero_of_orderLeftIdeal Φ hΦ hΦs a hM hv x
      (by omega))]
  rw [← Ico_union_Ico_eq_Ico (min_le_right (n + 1 - N) 0) (Nat.cast_nonneg N),
    sum_union (Ico_disjoint_Ico_consecutive _ _ _), ← hcut]
  rw [hneg, show (N : ℤ) = 0 + (N : ℤ) by omega,
    sum_Ico_int_add_eq_sum_range]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [normalOrderedSummand_of_lt (by omega)]
    simp only [ncoeff_currentField, envelopingAction_apply, mul_smul]
    rw [show n + 1 + (i : ℤ) = n - (-(i : ℤ) - 1) by omega]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [normalOrderedSummand_of_le (by omega)]
    simp only [ncoeff_currentField, envelopingAction_apply, mul_smul, zero_add]
    rw [show n + 1 - (i : ℤ) - 1 = n - (i : ℤ) by omega]

/-- Coefficient `[[n+1]]` of the current normal ordering is the completed mode's action. -/
theorem normalOrder_currentField_ncoeff_eq_limSmul (n : ℤ) (x y : L) (v : M) :
    ((normalOrder (J x) (J y))[[n + 1]]) v =
      ModuleTower.limSmul hM (normalOrderedMode Φ hΦ hΦs a n x y) v := by
  obtain ⟨N, hv⟩ := smoothModules_iff.1 hM v
  rw [normalOrder_currentField_ncoeff_eq_sum Φ hΦ hΦs a hM n x y hv,
    limSmul_normalOrderedMode hM n x y hv]

end TauCeti.CurrentAlgebra
