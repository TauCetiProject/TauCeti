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
# Normally ordered current fields act by completed modes

Let R be a commutative ring, L an R-Lie algebra, and M a smooth module over the
level-a central quotient for an invariant symmetric form Φ. Write J(x) for its
current field and I_N for the left ideal orderLeftIdeal Φ hΦ hΦs a N.
If I_N kills v, coefficient [[n+1]] of :J(x)J(y): applied to v equals the sum
of normalOrderedSummand Φ hΦ hΦs a 0 n m x y • v over
min (n+1-N) 0 ≤ m < N. It therefore equals the action of the completed
normalOrderedMode Φ hΦ hΦs a n x y.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.5.10.
* V. G. Kac, *Vertex Algebras for Beginners*, 2nd ed., §2.3 and §5.7.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.1.
* F. K. Popov and L. Rastelli, [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
  VOA/Examples/HeisenbergConformal.lean, Y_omega_eq_sugawara,
  revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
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

/-- If orderLeftIdeal N kills v, coefficient [[n+1]] of :J x J y: applied to v is
 the sum of normalOrderedSummand Φ hΦ hΦs a 0 n m x y • v over
 m ∈ Ico (min (n+1-N) 0) N. -/
theorem ncoeff_normalOrder_currentField_apply_eq_sum (n : ℤ) (x y : L) {v : M} {N : ℕ}
    (hv : ∀ c ∈ orderLeftIdeal Φ hΦ hΦs a N, c • v = 0) :
    ((normalOrder (J x) (J y))[[n + 1]]) v =
      ∑ m ∈ Ico (min (n + 1 - N) 0) N,
        normalOrderedSummand Φ hΦ hΦs a 0 n m x y • v := by
  let P : ℕ := ((N : ℤ) - n - 1).toNat
  have hcut : -(P : ℤ) = min (n + 1 - N) 0 := by dsimp [P]; omega
  rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum _ _ _ _ (P := P) (Q := N)
    (fun i hi ↦ ncoeff_currentField_eq_zero_of_orderLeftIdeal Φ hΦ hΦs a hM hv y
      (by dsimp [P] at hi; omega))
    (fun i hi ↦ ncoeff_currentField_eq_zero_of_orderLeftIdeal Φ hΦ hΦs a hM hv x
      (by omega))]
  rw [← Ico_union_Ico_eq_Ico (min_le_right (n + 1 - N) 0) (Nat.cast_nonneg N),
    sum_union (Ico_disjoint_Ico_consecutive _ _ _), ← hcut]
  have hpos := sum_Ico_int_add_eq_sum_range (0 : ℤ) N
    (fun m ↦ normalOrderedSummand Φ hΦ hΦs a 0 n m x y • v)
  simp only [zero_add] at hpos
  rw [sum_Ico_neg_zero_eq_sum_range, hpos]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [normalOrderedSummand_of_lt (by omega)]
    simp only [ncoeff_currentField, envelopingAction_apply, mul_smul]
    have hindex : n + 1 + (i : ℤ) = n - (-(i : ℤ) - 1) := by omega
    rw [hindex]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [normalOrderedSummand_of_le (by omega)]
    simp only [ncoeff_currentField, envelopingAction_apply, mul_smul]
    have hindex : n + 1 - (i : ℤ) - 1 = n - (i : ℤ) := by omega
    rw [hindex]

/-- Coefficient `[[n+1]]` of the current normal ordering is the completed mode's action. -/
theorem ncoeff_normalOrder_currentField_apply_eq_limSmul (n : ℤ) (x y : L) (v : M) :
    ((normalOrder (J x) (J y))[[n + 1]]) v =
      ModuleTower.limSmul hM (normalOrderedMode Φ hΦ hΦs a n x y) v := by
  obtain ⟨N, hv⟩ := smoothModules_iff.1 hM v
  rw [ncoeff_normalOrder_currentField_apply_eq_sum Φ hΦ hΦs a hM n x y hv,
    limSmul_normalOrderedMode hM n x y hv]

/-- Contracting normally ordered currents with any tensor acts coefficientwise by the
corresponding contraction of the completed normally ordered modes. -/
theorem ncoeff_lift_normalOrder_currentField_apply_eq_limSmul
    (n : ℤ) (t : L ⊗[R] L) (v : M) :
    ((TensorProduct.lift (normalOrderₗ.compl₁₂ J J) t)[[n + 1]]) v =
      ModuleTower.limSmul hM (TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a n) t) v := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      simpa only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, normalOrderₗ_apply] using
        ncoeff_normalOrder_currentField_apply_eq_limSmul Φ hΦ hΦs a hM n x y v
  | add t u ht hu =>
      simp only [map_add, Pi.add_apply, LinearMap.add_apply, ModuleTower.add_limSmul, ht, hu]

end TauCeti.CurrentAlgebra
