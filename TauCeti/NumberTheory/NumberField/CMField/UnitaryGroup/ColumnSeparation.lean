/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ModEq

/-!
# Separation of rational columns at principal level

In the orthogonal sum with a standard line, right translation by the smaller unitary group
fixes the added basis vector. When two rational points contribute at the same principal level,
the difference of their last columns divided by the level generator is integral in the moved
frame. Its Euclidean length is bounded below by the first minimum of the smaller space. This
is the arithmetic separation needed for summing the nonidentity terms of an unfolded period.

The separation estimate is that of `New.Space.IsLastColumn.le_norm_archCoords_sub` in
`New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The finite component of a block translate on the smaller space does not affect the last
column. -/
private theorem finite_col_translate (V : FramedHermitianSpace E s)
    (x k : adelicUnitaryGroup E s) (γ : unitaryGroupOf (V.sum (standard E Unit)).gram) :
    let Z := V.sum (standard E Unit)
    let l := adelicUnitaryGroup.sumHom E s (1 : Unit → ℤˣ)
    let g := adelicUnitaryGroup.finitePart E _ ((l (x, 1))⁻¹ * Z.rationalEmbedding γ * l (k, 1))
    g.val.val.col (Sum.inr ()) =
      (↑((MulOpposite.op (l (x, 1)) • Z).frame.2)⁻¹ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝔸ᶠ[E]) *ᵥ
        (algebraMap E 𝔸ᶠ[E] ∘ γ.val.val.col (Sum.inr ())) := by
  intro Z l g
  let X := (MulOpposite.op (l (x, 1)) • Z).frame.2
  let D := fromBlocksGL (V.frame.2 * k.val.2, (1 : GL Unit 𝔸ᶠ[E]))
  let A := GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) γ.val
  have hgl : g.val = X⁻¹ * A * D := by
    simp only [g, X, A, D, l, Z, Subgroup.coe_mul, Subgroup.coe_inv,
      adelicUnitaryGroup.coe_finitePart, coe_rationalEmbedding, frame_smul, Prod.snd_mul,
      Prod.snd_inv, MulOpposite.unop_op, adelicUnitaryGroup.coe_sumHom, frame_sum, frame_standard,
      Prod.snd_one, OneMemClass.coe_one, ← map_mul, Prod.mk_mul_mk, mul_one, mul_assoc]
    rw [← mul_assoc, ← _root_.mul_inv_rev, ← map_mul, Prod.mk_mul_mk, mul_one]
  have hD : D.val.col (Sum.inr ()) = Pi.single (Sum.inr ()) 1 := by
    ext i
    cases i <;> simp [D, Matrix.col, coe_fromBlocksGL]
  have hA : A.val.col (Sum.inr ()) = algebraMap E 𝔸ᶠ[E] ∘ γ.val.val.col (Sum.inr ()) := by
    funext i
    simpa only [A, Matrix.col, transpose_apply, Function.comp_apply] using
      GeneralLinearGroup.map_apply (algebraMap E 𝔸ᶠ[E]) i (Sum.inr ()) γ.val
  rw [hgl, Units.val_mul, Units.val_mul, col_mul_eq_mulVec_col, hD, ← mulVec_mulVec,
    mulVec_single_one, hA]

/-- The last column of a contributing rational point is congruent to the last basis vector
in the moved finite frame. -/
private theorem modEq_finite_col_translate (V : FramedHermitianSpace E s)
    (x k : adelicUnitaryGroup E s) (a : 𝓞 E) (γ : unitaryGroupOf (V.sum (standard E Unit)).gram) :
    let Z := V.sum (standard E Unit)
    let l := adelicUnitaryGroup.sumHom E s (1 : Unit → ℤˣ)
    let g := adelicUnitaryGroup.finitePart E _ ((l (x, 1))⁻¹ * Z.rationalEmbedding γ * l (k, 1))
    g ∈ principalUnitaryLevel E _ (Ideal.span {a}) → ∀ i,
      FiniteAdeleRing.ModEq a
        (((↑((MulOpposite.op (l (x, 1)) • Z).frame.2)⁻¹ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝔸ᶠ[E]) *ᵥ
          (algebraMap E 𝔸ᶠ[E] ∘ γ.val.val.col (Sum.inr ()))) i)
        ((1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝔸ᶠ[E]) i (Sum.inr ())) := by
  intro Z l g hg i
  obtain ⟨B, hB, hBa⟩ := mem_principalUnitaryLevel_iff.mp hg
  have hBi := FiniteAdeleRing.integralGL_apply B i (Sum.inr ())
  rw [hB] at hBi
  have hcol : g.val.val i (Sum.inr ()) =
      ((↑((MulOpposite.op (l (x, 1)) • Z).frame.2)⁻¹ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝔸ᶠ[E]) *ᵥ
        (algebraMap E 𝔸ᶠ[E] ∘ γ.val.val.col (Sum.inr ()))) i := by
    simpa only [Matrix.col, transpose_apply] using congrFun (finite_col_translate V x k γ) i
  rw [← hcol, hBi]
  have h := (FiniteAdeleRing.modEq_iff_sub_mem_completedIdeal _ _).mpr (hBa i (Sum.inr ()))
  by_cases hi : i = Sum.inr () <;>
    simpa only [Matrix.one_apply, hi, ite_true, ite_false, Subalgebra.coe_one, Subalgebra.coe_zero]
      using h

/-- At a principal level, different rational last columns in the orthogonal sum with the
standard line are separated in the frame translated by `x ⊕ 1`. The separation is at least
`R` times the smaller space's truncated first minimum, where `R` bounds the infinite-place
absolute values of the level generator from below. -/
theorem le_norm_archCoords_sub_of_principalLevel (V : FramedHermitianSpace E s)
    (x k k' : adelicUnitaryGroup E s) (a : 𝓞 E) {R : ℝ}
    (hR : ∀ w : InfinitePlace E, R ≤ w (a : E))
    (γ γ' : unitaryGroupOf (V.sum (standard E Unit)).gram) :
    let Z := V.sum (standard E Unit)
    let l := adelicUnitaryGroup.sumHom E s (1 : Unit → ℤˣ)
    let y := γ.val.val.col (Sum.inr ())
    let y' := γ'.val.val.col (Sum.inr ())
    adelicUnitaryGroup.finitePart E _ ((l (x, 1))⁻¹ * Z.rationalEmbedding γ * l (k, 1)) ∈
        principalUnitaryLevel E _ (Ideal.span {a}) →
    adelicUnitaryGroup.finitePart E _ ((l (x, 1))⁻¹ * Z.rationalEmbedding γ' * l (k', 1)) ∈
        principalUnitaryLevel E _ (Ideal.span {a}) →
    y ≠ y' →
    R * (MulOpposite.op x • V).firstMinimum ≤
      ‖(MulOpposite.op (l (x, 1)) • Z).archCoords y -
        (MulOpposite.op (l (x, 1)) • Z).archCoords y'‖ := by
  intro Z l y y' hγ hγ' hne
  let Zx := MulOpposite.op (l (x, 1)) • Z
  by_cases h : 0 < R
  · have ha : a ≠ 0 := by
      intro ha
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
      simpa [ha, not_le.mpr h] using hR w
    have ha' : (a : E) ≠ 0 := (map_ne_zero_iff _ (RingOfIntegers.coe_injective)).2 ha
    let v := (a : E)⁻¹ • (y - y')
    have hv : a.val • v = y - y' := by simp [v, smul_smul, ha']
    have hv₀ : v ≠ 0 := fun hzero ↦ hne (sub_eq_zero.mp (by simpa [hzero] using hv.symm))
    have hvL : v ∈ Zx.lattice := by
      rw [mem_lattice_iff]
      intro i
      have hmod := modEq_finite_col_translate V x k a γ hγ i
      have hmod' := modEq_finite_col_translate V x k' a γ' hγ' i
      have hd := (FiniteAdeleRing.modEq_iff_inv_mul_mem ha).mp (hmod.trans hmod'.symm)
      have hmap : algebraMap E 𝔸ᶠ[E] ∘ v = algebraMap E 𝔸ᶠ[E] (a : E)⁻¹ •
          ((algebraMap E 𝔸ᶠ[E] ∘ y) - (algebraMap E 𝔸ᶠ[E] ∘ y')) := by
        funext q
        simp [v]
      simpa only [hmap, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Zx, Z, l, y, y'] using hd
    have hmin : (MulOpposite.op x • V).firstMinimum ≤ Zx.firstMinimum := by
      dsimp only [Zx, Z, l]
      rw [V.sum_smul, MulOpposite.op_one, one_smul]
      simpa only [firstMinimum_standard, min_eq_left (firstMinimum_le_one _)] using
        (MulOpposite.op x • V).min_firstMinimum_le_firstMinimum_sum (standard E Unit)
    rw [← archCoords_sub, ← vectorLength_def]
    calc R * (MulOpposite.op x • V).firstMinimum ≤ R * Zx.vectorLength v := by
          gcongr
          exact hmin.trans (Zx.firstMinimum_le_vectorLength hvL hv₀)
      _ ≤ Zx.vectorLength (a.val • v) := Zx.mul_vectorLength_le_vectorLength_smul _ _ hR
      _ = Zx.vectorLength (y - y') := congrArg Zx.vectorLength hv
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (firstMinimum_pos _).le).trans
      (norm_nonneg _)

end TauCeti.FramedHermitianSpace
