/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
import Mathlib.NumberTheory.NumberField.House
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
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
  have hframe : Z.frame.2 * (l (k, 1)).val.2 = D := by
    simp [Z, l, D, ← map_mul]
  -- The rational embedding conjugates by the original frame. The left translate combines
  -- with its inverse to give `X⁻¹`; the right translate combines with the frame to give `D`.
  have hgl : g.val = X⁻¹ * A * D := by
    simp [g, X, A, ← hframe, _root_.mul_inv_rev, mul_assoc]
  have hD : D.val.col (Sum.inr ()) = Pi.single (Sum.inr ()) 1 := by
    ext i
    cases i <;> simp [D, Matrix.col, coe_fromBlocksGL]
  have hA : A.val.col (Sum.inr ()) = algebraMap E 𝔸ᶠ[E] ∘ γ.val.val.col (Sum.inr ()) := by
    funext i
    simp [A, Matrix.col_apply]
  simp [hgl, col_mul_eq_mulVec_col, hD, hA, X]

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

/-- A scaled nonzero lattice vector in the sum with the standard line has length at least
`R` times the first minimum of the smaller space when `R` bounds the scalar at every place. -/
private theorem mul_firstMinimum_le_vectorLength_sum_standard (V : FramedHermitianSpace E s)
    {v : ι ⊕ Unit → E} (hv : v ∈ (V.sum (standard E Unit)).lattice) (hv₀ : v ≠ 0)
    (a : E) {R : ℝ} (hR : ∀ w : InfinitePlace E, R ≤ w a) :
    R * V.firstMinimum ≤ (V.sum (standard E Unit)).vectorLength (a • v) := by
  let Z := V.sum (standard E Unit)
  by_cases h : 0 ≤ R
  · obtain ⟨hl, hr⟩ := (V.mem_lattice_sum_iff _).1 hv
    have hmin : V.firstMinimum ≤ Z.vectorLength v := by
      by_cases hL : v ∘ Sum.inl = 0
      · have hvR : v (Sum.inr ()) ≠ 0 := by
          intro hR₀
          apply hv₀
          exact funext fun i ↦ Sum.casesOn i (congrFun hL) fun () ↦ hR₀
        obtain ⟨z, hz⟩ := mem_lattice_standard_iff.mp hr ()
        have hz' : (z : E) = v (Sum.inr ()) := hz
        have hz₀ : z ≠ 0 := fun hzero ↦ hvR (by simpa [hzero] using hz'.symm)
        obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm hz₀
        let w := InfinitePlace.mk σ
        have hw : 1 ≤ w (v (Sum.inr ())) := hz' ▸ hσ
        refine V.firstMinimum_le_one.trans (hw.trans ?_)
        rw [← InfiniteAdeleRing.norm_algebraMap_apply]
        simpa [Z, ← map_inv, fromBlocks_mulVec] using
          Z.norm_inv_frame_mulVec_apply_le_vectorLength v (Sum.inr ()) w
      · refine (V.firstMinimum_le_vectorLength hl hL).trans ?_
        rw [← sq_le_sq₀ (V.vectorLength_nonneg _) (Z.vectorLength_nonneg _)]
        -- The left block contributes the same coordinates to the sum of squares.
        simp [Z, vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          Fintype.sum_sum_type, ← map_inv, fromBlocks_mulVec, Function.comp_assoc,
          Finset.sum_nonneg]
    refine (mul_le_mul_of_nonneg_left hmin h).trans ?_
    rw [vectorLength_def, vectorLength_def, ← norm_smul_of_nonneg h]
    apply PiLp.norm_mono
    rintro ⟨i, w⟩
    have hmap : algebraMap E (InfiniteAdeleRing E) ∘ (a • v) =
        algebraMap E (InfiniteAdeleRing E) a • (algebraMap E (InfiniteAdeleRing E) ∘ v) := by
      funext j
      exact map_mul _ _ _
    -- Measure both coordinates in the completion, where the diagonal adele has norm `w a`.
    have hnorm (c : w.Completion) : ‖InfinitePlace.Completion.extensionEmbedding w c‖ = ‖c‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) c
    simp only [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg h, archCoords_apply, hnorm]
    rw [hmap, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, InfiniteAdeleRing.mul_apply,
      norm_mul, InfiniteAdeleRing.norm_algebraMap_apply]
    exact mul_le_mul_of_nonneg_right (hR w) (norm_nonneg _)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) V.firstMinimum_pos.le).trans
      (Z.vectorLength_nonneg _)

/-- At a principal level, different rational last columns in the orthogonal sum with the
standard line are separated in the frame translated by `x ⊕ 1`. The separation is at least
`R` times the smaller space's truncated first minimum, where `R` bounds the infinite-place
absolute values of the level generator from below. -/
theorem le_norm_archCoords_sub_of_mem_principalUnitaryLevel (V : FramedHermitianSpace E s)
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
      let T : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝔸ᶠ[E] := ↑Zx.frame.2⁻¹
      -- Express the column congruence in the same moved frame as the lattice condition.
      have hd : algebraMap E 𝔸ᶠ[E] (a : E)⁻¹ *
          ((T *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)) i - (T *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y')) i) ∈
          FiniteAdeleRing.integralAdeles (𝓞 E) E :=
        (FiniteAdeleRing.modEq_iff_inv_mul_mem ha).mp (hmod.trans hmod'.symm)
      have hmap : algebraMap E 𝔸ᶠ[E] ∘ v = algebraMap E 𝔸ᶠ[E] (a : E)⁻¹ •
          ((algebraMap E 𝔸ᶠ[E] ∘ y) - (algebraMap E 𝔸ᶠ[E] ∘ y')) := by
        funext q
        simp [v]
      rw [hmap, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact hd
    have hframe : (MulOpposite.op (l (x, 1)) • Z) =
        (MulOpposite.op x • V).sum (standard E Unit) := by
      simp [Z, l, V.sum_smul]
    rw [← archCoords_sub, ← vectorLength_def, ← hv, hframe]
    exact mul_firstMinimum_le_vectorLength_sum_standard _ (hframe ▸ hvL) hv₀ _ hR
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (firstMinimum_pos _).le).trans
      (norm_nonneg _)

end TauCeti.FramedHermitianSpace
