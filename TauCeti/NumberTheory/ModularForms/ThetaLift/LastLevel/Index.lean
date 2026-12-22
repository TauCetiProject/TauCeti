/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.FieldIndex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Index

/-!
# The last-level index of a theta-lift chain

At fixed split places the last level is principal. At the twist places it is block upper
triangular, with the original space as the first block and one block for each lift. Dividing
out the row weights and the first-lift matrix counts leaves the same residue-field factors
as for the single lifts, times an inverse power of the twist norm.

This calculation corresponds to `New.Data.exists_stdLevelIndex_lastLevel_eq` in
[`New/Determinant/Chain/ChainNorms.lean` of grh-lean][chain-norms]; the single-lift factor is
that of `New.DescentPair.gramFactor_div_card` in `New/Determinant/Norms/AdjointThetaLift.lean`.

[chain-norms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/ChainNorms.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix NumberField

namespace TauCeti.ThetaLift

/-- The factor from a twist place of residue size `q` in the Gram operator of a single lift
from rank `r` to rank `r+t`: `q^(rt) ∏_{i=t+1}^{t+r} (1 - q⁻ⁱ)`. -/
def rallisResidueFactor (r t : ℕ) (q : ℚ) : ℚ :=
  q ^ (r * t) * qPochhammer (q⁻¹ ^ (t + 1)) q⁻¹ r

/-- The residue factor as a product of the individual Euler factors. -/
theorem rallisResidueFactor_eq_prod (r t : ℕ) (q : ℚ) :
    rallisResidueFactor r t q = q ^ (r * t) *
      ∏ i ∈ Finset.range r, (1 - q⁻¹ ^ (t + 1 + i)) := by
  simp only [rallisResidueFactor, qPochhammer_def, pow_add]

/-- The normalized index of the last level of the chain. For distinct, pairwise non-conjugate
places `w`, take principal reduction at `A` and block upper triangular reduction at `B`, with
initial block `N` and `m` copies of `T`. Write `I` for the index in the standard integral
unitary group, `g₀` and `g j` for the general linear group orders in the initial space and the
space with `j` extra blocks, and `D` for the first-lift rectangular-matrix count. Then
`I * g₀ * g(1)^m / g(m) / D^m` is its fixed-place value times the product of the single-lift
factors at the twist places to the `m`th power, divided by a power of their product norm. -/
theorem relIndex_residueLevel_mul_div_eq_prod_rallisResidueFactor {E A B N T : Type*}
    [Field E] [NumberField E] [IsCMField E] [Fintype A] [Fintype B]
    [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T] (m : ℕ)
    {w : A ⊕ B → HeightOneSpectrum (𝓞 E)} (hw : Function.Injective w)
    (hc : ∀ i j, (w i).conjPlace ≠ w j) :
    let k (i : A ⊕ B) := ResidueField ((w i).adicCompletionIntegers E)
    let q (i : A ⊕ B) : ℚ := Nat.card (k i)
    let r := Fintype.card N
    let t := Fintype.card T
    let g₀ (i : A ⊕ B) : ℚ := Nat.card (GL N (k i))
    let g (j : ℕ) (i : A ⊕ B) : ℚ := Nat.card (GL (N ⊕ Fin j × T) (k i))
    let D (i : A ⊕ B) : ℚ := Nat.card (Matrix (N ⊕ Fin 1 × T) N (k i))
    let H : ∀ i, Subgroup (GL (N ⊕ Fin m × T) (k i)) :=
      Sum.rec (fun _ ↦ ⊥) (fun b ↦ blockTriangularGroup (k (.inr b))
        (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin m × T → Fin (m + 1)))
    let J := residueLevel E (N ⊕ Fin m × T) w (Subgroup.pi Set.univ H)
    let I : ℚ := J.relIndex (integralAdelicUnitaryGroup E (N ⊕ Fin m × T))
    I * (∏ i, g₀ i) * (∏ i, g 1 i) ^ m / (∏ i, g m i) / (∏ i, D i) ^ m =
      ((∏ a : A, g₀ (.inl a)) * (∏ a : A, g 1 (.inl a) / D (.inl a)) ^ m) *
        (∏ b : B, rallisResidueFactor r t (q (.inr b))) ^ m /
          (∏ b : B, q (.inr b)) ^ (m * r * t + m.choose 2 * t ^ 2) := by
  intro k q r t g₀ g D H J I
  let gT (b : B) : ℚ := Nat.card (GL T (k (.inr b)))
  let e := r * m * t + m.choose 2 * t ^ 2
  let flagOrder (b : B) := g₀ (.inr b) * gT b ^ m * q (.inr b) ^ e
  -- Cancel the full residue group orders using the integral adelic identity.
  have hIndexRatio : I / (∏ i, g m i) = ∏ b, (flagOrder b)⁻¹ := by
    have hAdelic : I * (∏ b, flagOrder b) = ∏ i, g m i := by
      simpa only [I, J, H, flagOrder, g₀, gT, q, e, r, t, g, Nat.cast_mul, Nat.cast_prod,
        Nat.cast_pow, Nat.card_eq_fintype_card (α := N), Nat.card_eq_fintype_card (α := T)] using
          congrArg (Nat.cast : ℕ → ℚ)
            (relIndex_residueLevel_principal_flag_mul_prod_natCard (N := N) (U := T) hw hc m)
    have hI : I ≠ 0 := by
      apply left_ne_zero_of_mul (b := ∏ b, flagOrder b)
      rw [hAdelic]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← hAdelic, div_mul_cancel_left₀ hI, ← Finset.prod_inv_distrib]
  have hB (b : B) : (flagOrder b)⁻¹ * g₀ (.inr b) * g 1 (.inr b) ^ m / D (.inr b) ^ m =
      (rallisResidueFactor r t (q (.inr b))) ^ m / q (.inr b) ^ e := by
    -- Put the reciprocal flag order in the form used by the local normalization.
    have hOrder : ((H (.inr b)).index : ℚ) * flagOrder b = g m (.inr b) := by
      simpa only [H, flagOrder, g₀, gT, q, e, r, t, g, Nat.cast_mul, Nat.cast_pow,
        Nat.card_eq_fintype_card (α := N), Nat.card_eq_fintype_card (α := T)] using
          congrArg (Nat.cast : ℕ → ℚ) (blockTriangularGroup_index_mul_natCard_GL N T m (k (.inr b)))
    have hIndex : ((H (.inr b)).index : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (H (.inr b)).index_ne_zero_of_finite
    have hD : D (.inr b) = q (.inr b) ^ (r * (r + t)) := by
      simp only [D, Matrix.card_matrix, Nat.cast_pow, q, Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, one_mul, r, t]
    rw [← div_mul_cancel_left₀ hIndex (flagOrder b), hOrder, div_mul_eq_mul_div₀,
      div_mul_eq_mul_div₀, hD]
    refine (blockTriangularGroup_index_ratio_eq_qPochhammer N T (k (.inr b)) m).trans ?_
    have hq : q (.inr b) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp only [rallisResidueFactor, mul_pow, ← pow_mul, Nat.mul_right_comm r t m, e, pow_add]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ hq)).symm
  calc
    _ = I / (∏ i, g m i) * ((∏ i, g₀ i) * (∏ i, g 1 i / D i) ^ m) := by
      rw [Finset.prod_div_distrib, div_pow]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = ((∏ a : A, g₀ (.inl a)) * (∏ a : A, g 1 (.inl a) / D (.inl a)) ^ m) *
        ∏ b : B, (flagOrder b)⁻¹ * g₀ (.inr b) * g 1 (.inr b) ^ m / D (.inr b) ^ m := by
      rw [hIndexRatio, Fintype.prod_sum_type (f := g₀),
        Fintype.prod_sum_type (f := fun i ↦ g 1 i / D i), mul_pow]
      simp only [div_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
    _ = _ := by
      simp_rw [hB]
      simp only [Finset.prod_div_distrib, Finset.prod_pow, mul_div_assoc, e, Nat.mul_comm r m]

end TauCeti.ThetaLift
