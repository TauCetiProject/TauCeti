/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.EvenGluedBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.OddGluedBasis
import Mathlib.RingTheory.Coprime.Basic

/-!
# Congruence levels for glued Hermitian lattices

A unitary matrix on the definite block extends by the identity on the string. In the
odd glued basis, the extension is integral if the last row fixes the last coordinate
modulo the level factor `p` and `p` is coprime to `star p`. Congruence to the identity
is preserved under reduction wherever `p * star p` is a unit. In the even case the
extension commutes with the change of basis.

The congruence calculation follows the statements `New.Grading.inclXFin_mem_stdLevel` and
`New.Grading.inclXFin_mem_levelOf` in `New/UpperBound/Seesaw/GluedLevel.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open Matrix

namespace TauCeti

variable {X O R : Type*} [Fintype X] [DecidableEq X]

/-- In even gluing, the change of basis commutes with the extension of any matrix on the
unchanged definite block. -/
theorem fromBlocks_mul_evenGluedBasis [Semiring R] [StarMul R] (r : ℕ)
    (u : unitary R) (a : Rˣ) (H : Matrix X X R) :
    fromBlocks H 0 0 (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) R) * (evenGluedBasis r u a).val =
      (evenGluedBasis r u a).val * fromBlocks H 0 0 1 := by
  rw [evenGluedBasis_val]
  ext (i | i) (j | j) <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

section Odd

variable [CommRing O] [StarRing O] [CommRing R] [StarRing R]

/-- The middle block of the extended matrix in glued coordinates. The vectors `c` and `t`
are the divided last column and row; `w` is the divided diagonal defect. -/
private def oddGluedMiddleLevel (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O)
    (p : O) (c t : X → O) (w : O) : Matrix (X ⊕ Fin 2) (X ⊕ Fin 2) O :=
  fromBlocks (of fun i j : X ↦ H (.inl i) (.inl j))
    (of fun i (j : Fin 2) ↦ if j = 0 then 0 else c i)
    (of fun (i : Fin 2) j ↦ if i = 0 then -t j else p * star p * t j)
    !![1, -w; 0, H (.inr ()) (.inr ())]

private theorem odd_middle_intertwine (f : O →+* R) (u : unitary R) (π : Rˣ) {p : O}
    (hp : f p = π) (hs : f (star p) = star (π : R))
    (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O) (c t : X → O) (w : O)
    (hc : ∀ i, H (.inl i) (.inr ()) = star p * c i)
    (ht : ∀ j, H (.inr ()) (.inl j) = p * t j)
    (hw : H (.inr ()) (.inr ()) - 1 = (p * star p) * w) :
    let B := fromBlocks (1 : Matrix X X R) 0 0
      !![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R)); 0, star (↑π⁻¹ : R)]
    let H₀ := fromBlocks (of fun i j : X ↦ f (H (.inl i) (.inl j)))
      (of fun i (j : Fin 2) ↦ if j = 0 then 0 else f (H (.inl i) (.inr ())))
      (of fun (i : Fin 2) j ↦ if i = 0 then 0 else f (H (.inr ()) (.inl j)))
      !![1, 0; 0, f (H (.inr ()) (.inr ()))]
    B * (oddGluedMiddleLevel H p c t w).map f = H₀ * B := by
  have hπ := π.inv_mul
  have hπs := (star π).inv_mul
  rw [Units.coe_star, Units.coe_star_inv] at hπs
  have hboth : (↑π⁻¹ * star (↑π⁻¹ : R)) * (↑π * star (↑π : R)) = 1 := by
    linear_combination (↑π⁻¹ * (π : R)) * hπs + hπ
  have hw' : f (H (.inr ()) (.inr ())) = 1 + (↑π * star (↑π : R)) * f w := by
    rw [sub_eq_iff_eq_add] at hw
    simp [hw, hp, hs, add_comm]
  intro B H₀
  dsimp only [B, H₀]
  simp only [oddGluedMiddleLevel, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · ext i j
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hs]
    linear_combination -f (c i) * hπs
  · ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht, hp, hs]
    · linear_combination (u : R) * f (t j) * hboth
    · linear_combination (π : R) * f (t j) * hπs
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hw']
    · linear_combination (u : R) * f w * hboth
    · ring

omit [Fintype X] [DecidableEq X] [StarRing R] in
/-- Reorder the extension by the identity on the string into the odd glued layout. -/
private theorem reindex_fromBlocks_oddGlued (r : ℕ) (H : Matrix (X ⊕ Unit) (X ⊕ Unit) R) :
    reindex (oddGluedIndexEquiv X r) (oddGluedIndexEquiv X r) (fromBlocks H 0 0 1) =
      fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0
        (fromBlocks (fromBlocks (of fun i j : X ↦ H (.inl i) (.inl j))
          (of fun i (j : Fin 2) ↦ if j = 0 then 0 else H (.inl i) (.inr ()))
          (of fun (i : Fin 2) j ↦ if i = 0 then 0 else H (.inr ()) (.inl j))
          !![1, 0; 0, H (.inr ()) (.inr ())]) 0 0 (1 : Matrix (Fin r) (Fin r) R)) := by
  ext (a | (x | i) | b) (c | (y | j) | d) <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.reindex_apply, Matrix.submatrix_apply,
      oddGluedIndexEquiv_symm_inl,
      oddGluedIndexEquiv_symm_inr_inl_inl, oddGluedIndexEquiv_symm_inr_inl_inr_zero,
      oddGluedIndexEquiv_symm_inr_inl_inr_one, oddGluedIndexEquiv_symm_inr_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, of_apply] <;> try rfl
  all_goals simp only [Fin.ext_iff]
  all_goals split_ifs <;> first | rfl | omega

omit [Fintype X] in
private theorem oddGluedMiddleLevel_map_eq_one {S : Type*} [CommRing S] (g : O →+* S)
    (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O) {p : O} (c t : X → O) (w : O)
    (hc : ∀ i, H (.inl i) (.inr ()) = star p * c i)
    (ht : ∀ j, H (.inr ()) (.inl j) = p * t j)
    (hw : H (.inr ()) (.inr ()) - 1 = (p * star p) * w)
    (hg : IsUnit (g (p * star p))) (hH : H.map g = 1) :
    (oddGluedMiddleLevel H p c t w).map g = 1 := by
  have hentry (i j : X ⊕ Unit) : g (H i j) = (1 : Matrix _ _ S) i j :=
    congrFun (congrFun hH i) j
  rw [map_mul] at hg
  have hc' (i : X) : g (c i) = 0 := by
    have h := congrArg g (hc i)
    apply (isUnit_of_mul_isUnit_right hg).mul_left_cancel
    simpa [hentry] using h.symm
  have ht' (j : X) : g (t j) = 0 := by
    have h := congrArg g (ht j)
    apply (isUnit_of_mul_isUnit_left hg).mul_left_cancel
    simpa [hentry] using h.symm
  have hw' : g w = 0 := by
    have h := congrArg g hw
    apply hg.mul_left_cancel
    simpa [hentry, mul_assoc] using h.symm
  ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp [oddGluedMiddleLevel, hentry, hc', ht', hw', Matrix.one_apply]

/-- A unitary matrix whose last row fixes the last coordinate modulo `p` extends by the
identity on the string to an integral invertible matrix in the odd glued basis. Here `f`
includes the coefficient ring into the ambient ring where the level factor is inverted.
For any reduction in which `p * star p` is a unit, the extension preserves congruence to
identity. -/
theorem exists_oddGluedBasis_level (f : O →+* R) (hf : Function.Injective f)
    (r : ℕ) (u : unitary R) (π : Rˣ) {p : O} (hp : f p = π)
    (hs : f (star p) = star (π : R)) (hcop : IsCoprime p (star p))
    (H : Matrix.unitaryGroup (X ⊕ Unit) O) (hrow : ∀ j, p ∣ (H.val - 1) (.inr ()) j) :
    ∃ B : GL (SplitIndex r (X ⊕ Fin 2)) O,
      oddGluedBasis r u π * B.val.map f =
        reindex (oddGluedIndexEquiv X r) (oddGluedIndexEquiv X r)
          (fromBlocks (H.val.map f) 0 0 1) * oddGluedBasis r u π ∧
      ∀ {S : Type*} [CommRing S] (g : O →+* S), IsUnit (g (p * star p)) →
        H.val.map g = 1 → B.val.map g = 1 := by
  -- Taking the adjoint gives a column congruence for the inverse, hence for `H` as well.
  have hcol (i : X ⊕ Unit) : star p ∣ (H.val - 1) i (.inr ()) := by
    have hc (j : X ⊕ Unit) : star p ∣ (1 - H.valᴴ) j (.inr ()) := by
      obtain ⟨c, hc⟩ := hrow j
      refine ⟨-star c, ?_⟩
      have h := congrArg star hc
      simp only [Matrix.sub_apply, star_sub, star_mul, conjTranspose_apply] at h ⊢
      rcases j with j | ⟨⟩ <;> simp at h ⊢ <;> grind
    have he : H.val * (1 - H.valᴴ) = H.val - 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mem_unitaryGroup_iff.mp H.property]
    rw [← he, Matrix.mul_apply]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hc j) _
  choose t ht using fun j : X ↦ hrow (.inl j)
  choose c hc using fun i : X ↦ hcol (.inl i)
  obtain ⟨w, hw⟩ := hcop.mul_dvd (hrow (.inr ())) (hcol (.inr ()))
  simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr_ne_inl, Sum.inl_ne_inr, ite_false,
    ite_true, sub_zero] at ht hc hw
  let B := fromBlocks (1 : Matrix (Fin r) (Fin r) O) 0 0
    (fromBlocks (oddGluedMiddleLevel H.val p c t w) 0 0 (1 : Matrix (Fin r) (Fin r) O))
  have hB : oddGluedBasis r u π * B.map f =
      reindex (oddGluedIndexEquiv X r) (oddGluedIndexEquiv X r)
        (fromBlocks (H.val.map f) 0 0 1) * oddGluedBasis r u π := by
    rw [reindex_fromBlocks_oddGlued, oddGluedBasis_def]
    simpa only [B, Matrix.fromBlocks_map, Matrix.map_zero _ f.map_zero,
      Matrix.map_one _ f.map_zero f.map_one, Matrix.map_apply,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one] using congrArg
        (fun M ↦ fromBlocks ((u : R) • (1 : Matrix (Fin r) (Fin r) R)) 0 0
          (fromBlocks M 0 0 ((u : R) • (1 : Matrix (Fin r) (Fin r) R))))
        (odd_middle_intertwine f u π hp hs H.val c t w hc ht hw)
  have hdet : B.det = H.val.det := by
    apply hf
    have h := congrArg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, mul_comm (H.val.map f).det] at h
    rw [f.map_det, f.map_det]
    exact (isUnit_det_oddGluedBasis r u π).mul_left_cancel h
  have hunit : IsUnit B.det := hdet ▸ (Matrix.isUnit_iff_isUnit_det _).mp
    (Unitary.isUnit_coe (U := H))
  have hval : (Matrix.GeneralLinearGroup.mk'' B hunit).val = B := rfl
  refine ⟨Matrix.GeneralLinearGroup.mk'' B hunit, ?_, ?_⟩
  · rwa [hval]
  intro S _ g hg hH
  simp only [hval, B, Matrix.fromBlocks_map,
    Matrix.map_one _ g.map_zero g.map_one, Matrix.map_zero _ g.map_zero,
    oddGluedMiddleLevel_map_eq_one g H.val c t w hc ht hw hg hH, Matrix.fromBlocks_one]

end Odd

end TauCeti
