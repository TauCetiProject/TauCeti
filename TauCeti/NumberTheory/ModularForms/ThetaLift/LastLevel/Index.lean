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
  have hIndexRatio : I / (∏ i, g m i) = 1 / ∏ b, flagOrder b := by
    apply (div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Finset.prod_ne_zero_iff.mpr fun b _ ↦
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))).mpr
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.card_eq_fintype_card (α := N),
      Nat.card_eq_fintype_card (α := T), one_mul] using congrArg (Nat.cast : ℕ → ℚ)
        (relIndex_residueLevel_principal_flag_mul_prod_natCard (N := N) (U := T) hw hc m)
  have hB (b : B) : g₀ (.inr b) * (g 1 (.inr b) / D (.inr b)) ^ m / flagOrder b =
      (rallisResidueFactor r t (q (.inr b))) ^ m / q (.inr b) ^ e := by
    have hD : D (.inr b) = q (.inr b) ^ (r * (r + t)) := by
      simp only [D, Matrix.card_matrix, Nat.cast_pow, q, Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, one_mul, r, t]
    let firstIndex := ((blockTriangularGroup (k (.inr b))
      (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin 1 × T → Fin 2)).index : ℚ)
    have hGL : firstIndex * (g₀ (.inr b) * gT b * q (.inr b) ^ (r * t)) = g 1 (.inr b) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.card_eq_fintype_card (α := N),
        Nat.card_eq_fintype_card (α := T), pow_one, Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
        mul_one, zero_mul, add_zero] using congrArg (Nat.cast : ℕ → ℚ)
          (blockTriangularGroup_index_mul_natCard_GL N T 1 (k (.inr b)))
    have hP : firstIndex * g₀ (.inr b) / D (.inr b) =
        qPochhammer ((q (.inr b))⁻¹ ^ (t + 1)) (q (.inr b))⁻¹ r := by
      rw [hD]
      exact blockTriangularGroup_index_mul_natCard_GL_div_eq_qPochhammer N T (k (.inr b))
    have hfirst : g 1 (.inr b) / D (.inr b) = rallisResidueFactor r t (q (.inr b)) * gT b := by
      rw [← hGL, rallisResidueFactor, ← hP]
      ring
    simp only [hfirst, mul_pow, flagOrder]
    have hg₀ : g₀ (.inr b) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hgT : gT b ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hq : q (.inr b) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp [hg₀, hgT, hq]
  calc
    _ = I / (∏ i, g m i) * ((∏ i, g₀ i) * (∏ i, g 1 i / D i) ^ m) := by
      rw [Finset.prod_div_distrib, div_pow]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = ((∏ a : A, g₀ (.inl a)) * (∏ a : A, g 1 (.inl a) / D (.inl a)) ^ m) *
        ∏ b : B, g₀ (.inr b) * (g 1 (.inr b) / D (.inr b)) ^ m / flagOrder b := by
      rw [hIndexRatio, one_div, Fintype.prod_sum_type (f := g₀),
        Fintype.prod_sum_type (f := fun i ↦ g 1 i / D i), mul_pow]
      simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      simp only [hB, Finset.prod_div_distrib, Finset.prod_pow, mul_div_assoc, e, Nat.mul_comm r m]

end TauCeti.ThetaLift
