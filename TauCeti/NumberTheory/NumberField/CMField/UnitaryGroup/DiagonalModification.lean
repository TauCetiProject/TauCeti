/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits

/-!
# Diagonal modifications of a finite adelic unitary point

Scaling one coordinate at specified finite places forces the inverse scaling at their
conjugates. Take the quotient of a supported idele by its conjugate to make these two changes
with a single unitary matrix. The coordinate formula also describes the modified local
lattices in the standard frame.

The level-prime application is the pair of points `New.Data.diagPointN` and
`New.Data.dualPointN` in `grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public noncomputable section

open IsDedekindDomain HeightOneSpectrum Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

open FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E]

/-- The idele used before imposing the unitary condition on the marked coordinate. -/
private def diagonalModificationIdele (S : Finset (HeightOneSpectrum (𝓞 E))) (a : ℚˣ) :
    𝔸ᶠ[E]ˣ :=
  ∏ w ∈ S, unitsOfAdicCompletion E w (Units.map (algebraMap ℚ (w.adicCompletion E)) a)

open Classical in
private theorem diagonalModificationIdele_apply (S : Finset (HeightOneSpectrum (𝓞 E)))
    (a : ℚˣ) (w : HeightOneSpectrum (𝓞 E)) :
    (diagonalModificationIdele S a : 𝔸ᶠ[E]) w = if w ∈ S then ((a : ℚ) : w.adicCompletion E)
      else 1 := by
  classical
  rw [← coe_unitsProj_apply, diagonalModificationIdele, unitsProj_prod_unitsOfAdicCompletion]
  split_ifs <;> simp

variable [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scale the coordinate `l` by the rational unit `a` at the places in `S` and by its
inverse at their conjugates. At places occurring on both sides, the scalings cancel. The
other coordinates are unchanged. -/
def diagonalModification (S : Finset (HeightOneSpectrum (𝓞 E))) (a : ℚˣ) (l : ι) :
    finiteAdelicUnitaryGroup E ι := by
  let u := diagonalModificationIdele S a
  let z := u * (star u)⁻¹
  refine ⟨GeneralLinearGroup.diagonal (fun i ↦ if i = l then z else 1),
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr ?_⟩
  rw [GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i
  split_ifs
  · apply z.isUnit.mem_unitary_of_star_mul_self
    simpa only [z, Units.val_mul, Units.coe_star, Units.val_one] using
      congrArg Units.val (Unitary.star_mul_self_of_mem (Unitary.mul_star_inv_mem u))
  · exact one_mem _

open Classical in
/-- The local matrix scales the marked coordinate by a factor `a` for membership of the place
in `S`, and by a factor `a⁻¹` for membership of its conjugate in `S`. -/
@[simp]
theorem coe_proj_diagonalModification (S : Finset (HeightOneSpectrum (𝓞 E))) (a : ℚˣ)
    (l : ι) (w : HeightOneSpectrum (𝓞 E)) :
    (proj E ι w (diagonalModification S a l) : Matrix ι ι (w.adicCompletion E)) =
      Matrix.diagonal fun i ↦ if i = l then
        (if w ∈ S then ((a : ℚ) : w.adicCompletion E) else 1) /
          (if w.conjPlace ∈ S then ((a : ℚ) : w.adicCompletion E) else 1) else 1 := by
  classical
  have hstar : (star (diagonalModificationIdele S a : 𝔸ᶠ[E])) w =
      if w.conjPlace ∈ S then ((a : ℚ) : w.adicCompletion E) else 1 := by
    have hw := eq_conjPlace_iff.mp (conjPlace_conjPlace w).symm
    rw [star_apply_eq_adicCompletionCongr hw, diagonalModificationIdele_apply]
    split_ifs <;> simp
  ext i j
  rw [proj_apply, diagonalModification, GeneralLinearGroup.coe_diagonal_apply_apply,
      Matrix.diagonal_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]
    by_cases hi : i = l
    · simp only [hi, ite_true, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
        Units.coe_star, diagonalModificationIdele_apply, hstar, div_eq_mul_inv]
    · simp [hi]
  · simp [hij]

open Classical in
/-- Inverting a diagonal modification inverts the rational scaling factor. -/
@[simp]
theorem diagonalModification_inv (S : Finset (HeightOneSpectrum (𝓞 E))) (a : ℚˣ) (l : ι) :
    (diagonalModification S a l)⁻¹ = diagonalModification S a⁻¹ l := by
  classical
  refine ext_proj fun w ↦ Units.ext ?_
  rw [map_inv, coe_inv_of_coe_eq_diagonal (coe_proj_diagonalModification S a l w),
    coe_proj_diagonalModification]
  congr 1
  funext i
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, Rat.cast_inv]
  split_ifs <;> simp

open Classical in
/-- Multiplying a diagonal modification by `a⁻¹` on `S \ T` by the diagonal modification by `a`
on `S` gives the diagonal modification by `a` on `S ∩ T`. -/
theorem diagonalModification_sdiff_inv_mul (S T : Finset (HeightOneSpectrum (𝓞 E)))
    (a : ℚˣ) (l : ι) :
    diagonalModification (S \ T) a⁻¹ l * diagonalModification S a l =
      diagonalModification (S ∩ T) a l := by
  classical
  refine ext_proj fun w ↦ Units.ext ?_
  rw [map_mul, Units.val_mul, coe_proj_diagonalModification, coe_proj_diagonalModification,
    coe_proj_diagonalModification, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Units.val_inv_eq_inv_val, Rat.cast_inv, Finset.mem_sdiff, Finset.mem_inter]
  by_cases hi : i = l
  · subst hi
    by_cases hw : w ∈ S <;> by_cases hwc : w.conjPlace ∈ S <;>
      by_cases hT : w ∈ T <;> by_cases hTc : w.conjPlace ∈ T <;>
      simp [hw, hwc, hT, hTc, Units.ne_zero]
  · simp [hi]

open Classical in
/-- In the standard local frame, the lattice obtained by a diagonal modification consists of
vectors integral off the marked coordinate, with the marked coordinate integral after undoing
its scaling at the place and its conjugate. -/
theorem mem_range_proj_diagonalModification_mulVec_iff (S : Finset (HeightOneSpectrum (𝓞 E)))
    (a : ℚˣ) (l : ι) {w : HeightOneSpectrum (𝓞 E)} (x : ι → w.adicCompletion E) :
    x ∈ Set.range (fun y : ι → w.adicCompletionIntegers E ↦
      (proj E ι w (diagonalModification S a l) : Matrix ι ι (w.adicCompletion E)) *ᵥ
        fun i ↦ (y i : w.adicCompletion E)) ↔
    (∀ i ≠ l, x i ∈ w.adicCompletionIntegers E) ∧
      x l / ((if w ∈ S then ((a : ℚ) : w.adicCompletion E) else 1) /
        (if w.conjPlace ∈ S then ((a : ℚ) : w.adicCompletion E) else 1)) ∈
          w.adicCompletionIntegers E := by
  simp only [coe_proj_diagonalModification, Set.mem_range]
  set c := (if w ∈ S then ((a : ℚ) : w.adicCompletion E) else 1) /
    (if w.conjPlace ∈ S then ((a : ℚ) : w.adicCompletion E) else 1) with hc_def
  have hc : c ≠ 0 := by
    rw [hc_def]
    split_ifs <;> simp [Units.ne_zero]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa only [mulVec_diagonal, ite_eq_right hi, one_mul] using (y i).property
    · rw [mulVec_diagonal, ite_eq_left rfl, mul_div_cancel_left₀ _ hc]
      exact (y l).property
  · rintro ⟨hx, hl⟩
    use fun i ↦ if h : i = l then ⟨x i / c, h.symm ▸ hl⟩ else ⟨x i, hx i h⟩
    funext i
    rw [mulVec_diagonal]
    by_cases hi : i = l
    · subst i
      rw [ite_eq_left rfl, dite_eq_left rfl, mul_comm, div_mul_cancel₀ _ hc]
    · simp only [ite_eq_right hi, dite_eq_right hi, Subtype.coe_mk, one_mul]

end TauCeti.finiteAdelicUnitaryGroup
