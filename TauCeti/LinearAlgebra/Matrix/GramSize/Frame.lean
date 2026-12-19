/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Determinant
public import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Pairing minors from bounded frame representatives

Nearness of a frame gives size information about an isometry only after multiplication by a
flag-preserving shear. A leading pairing minor can nevertheless be bounded using the two small
representatives: upper unitriangular changes of the frames preserve that minor. Using the
forward matrices on the Gram columns avoids bounding either inverse representative.

The frame estimate follows `New.Floors.Size.leadingMinor_mem_ofSize` in
`grh/src/New/Spanning/Frames/TwoGauges.lean` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/TwoGauges.lean
-/

public section

open Matrix

namespace TauCeti.GramSize

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  {J : Matrix ι ι A} (S : GramSize J)

/-- Bound a leading cross-pairing minor from bounded matrices `ξ g` and `η γ⁻¹ g`.
The actions of `ξ` and `η` on the respective frames must be upper unitriangular.
The column budgets apply to the Gram columns of the truncated frames. -/
theorem det_submatrix_castLE_pairing_mem_of_bounded_representatives {n l : ℕ} (hl : l ≤ n)
    (hJi : IsUnit J) (g γ ξ η : unitaryGroupOf J)
    {F G : Matrix ι (Fin n) A} {P Q : Matrix (Fin n) (Fin n) A} {i j : ℕ}
    {r c : Fin l → ℕ}
    (hP : P.BlockUnitriangular id) (hQ : Q.BlockUnitriangular id)
    (hξ : ((ξ : GL ι A) : Matrix ι ι A) * F = F * P)
    (hη : ((η : GL ι A) : Matrix ι ι A) * G = G * Q)
    (hu : (((ξ * g : unitaryGroupOf J) : GL ι A) : Matrix ι ι A) ∈ S.matsOfSize i)
    (hv : (((η * γ⁻¹ * g : unitaryGroupOf J) : GL ι A) : Matrix ι ι A) ∈ S.matsOfSize j)
    (hF : ∀ a, (Jᴴ * F).col (Fin.castLE hl a) ∈ S.vecsOfSize (r a))
    (hG : ∀ b, (J * G).col (Fin.castLE hl b) ∈ S.vecsOfSize (c b)) :
    ((Fᴴ * J * (((γ : GL ι A) : Matrix ι ι A) * G)).submatrix (Fin.castLE hl)
      (Fin.castLE hl)).det ∈ S.ofSize
      ((∑ a, r a) + (∑ b, c b) + l * (i + j + 5) + (l - 1)) := by
  let u := ξ * g
  let v := η * γ⁻¹ * g
  let U : Matrix ι ι A := (u : GL ι A)
  let V : Matrix ι ι A := (v : GL ι A)
  let T : Matrix ι ι A := (↑((v : GL ι A)⁻¹) : Matrix ι ι A)
  -- Replace `γ` by the bounded representatives, modulo the two frame changes.
  have heq : ((γ : GL ι A) : Matrix ι ι A) = (↑((ξ : GL ι A)⁻¹) : Matrix ι ι A) *
      (U * T) * (η : GL ι A) := by
    simp only [U, T, ← Units.val_mul]
    congr 1
    simp [u, v, mul_assoc]
  rw [heq, det_submatrix_castLE_frame_mul_mul (inv_mem ξ.property) hP hQ (by simpa using hξ) hη]
  -- Replace the inverse of `v` by its Gram adjoint and select the columns of the minor.
  have hmatrix : Fᴴ * J * ((U * T) * G) =
      (Uᴴ * (Jᴴ * F))ᴴ * (J⁻¹ * (Vᴴ * (J * G))) := by
    simp only [T, val_inv_of_mem_unitaryGroupOf hJi v.property, star_eq_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, V]
  rw [hmatrix]
  simp only [submatrix_mul _ _ _ id _ Function.bijective_id, ← conjTranspose_submatrix,
    submatrix_id_id]
  have hcols {k d : ℕ} {W : Matrix ι ι A} {B : Matrix ι (Fin n) A} {a : Fin l}
      (hW : W ∈ S.matsOfSize k) (hB : B.col (Fin.castLE hl a) ∈ S.vecsOfSize d) :
      (Wᴴ * B.submatrix id (Fin.castLE hl)).col a ∈ S.vecsOfSize (k + d + 1) := by
    rw [col_mul_eq_mulVec_col, col_submatrix_eq_comp, Function.comp_id]
    exact S.mulVec_mem_vecsOfSize (S.conjTranspose_mem_matsOfSize_iff.mpr hW) hB
  apply S.mem_of_le (S.det_conjTranspose_mul_mul_mem_of_col_sizes S.gram_inv_mem_matsOfSize
    (fun a ↦ hcols hu (hF a)) (fun b ↦ hcols hv (hG b)))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_id]
  exact le_of_eq (by ring)

omit S in
/-- At a hyperbolic frame vector, both Gram columns (of the Gram matrix and its adjoint)
have only zero and unit entries. -/
private theorem splitGram_besselFrame_castSucc_col_mem {ϱ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A)
    (s : GramSize (splitGram ϱ T)) (a : Fin ϱ) :
    (splitGram ϱ T).col (besselFrame a.castSucc) ∈ s.vecsOfSize 0 ∧
      ((splitGram ϱ T)ᴴ).col (besselFrame a.castSucc) ∈ s.vecsOfSize 0 := by
  have h (x : BesselIndex ϱ κ) : splitGram ϱ T x (.inl a) ∈ s.ofSize 0 ∧
      splitGram ϱ T (.inl a) x ∈ s.ofSize 0 := by
    rcases x with (x | x | x)
    · simp
    · simp
    · by_cases h : x = a
      · simp [h]
      · simp [h, Ne.symm h]
  exact ⟨s.mem_vecsOfSize.mpr fun x ↦ by simpa using (h x).1,
    s.mem_vecsOfSize.mpr fun x ↦ by simpa [s.star_mem_iff] using (h x).2⟩

omit S in
/-- For a split Bessel frame, the leading minor of order `l` of `frameGram T γ` has
size `9l` when the two representatives have size one and their changes on the truncated
frame are upper unitriangular. The hyperbolic frame vectors have size-zero Gram columns;
only the last vector can cost one size step. -/
theorem det_submatrix_frameGram_mem_of_bounded_representatives {ϱ l : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}
    (s : GramSize (splitGram ϱ T)) (hl : l ≤ ϱ + 1) (hT : IsUnit T)
    (g γ ξ η : unitaryGroupOf (splitGram ϱ T))
    {P Q : Matrix (Fin l) (Fin l) A} (hP : P.BlockUnitriangular id)
    (hQ : Q.BlockUnitriangular id)
    (hξ : ((ξ : GL (BesselIndex ϱ κ) A) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A).submatrix
      id (besselFrame ∘ Fin.castLE hl) =
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A).submatrix
          id (besselFrame ∘ Fin.castLE hl) * P)
    (hη : ((η : GL (BesselIndex ϱ κ) A) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A).submatrix
      id (besselFrame ∘ Fin.castLE hl) =
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A).submatrix
          id (besselFrame ∘ Fin.castLE hl) * Q)
    (hu : (((ξ * g : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) ∈ s.matsOfSize 1)
    (hv : (((η * γ⁻¹ * g : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) ∈ s.matsOfSize 1) :
    ((frameGram T (↑(γ : GL (BesselIndex ϱ κ) A))).submatrix (Fin.castLE hl)
      (Fin.castLE hl)).det ∈ s.ofSize (9 * l) := by
  let e : Fin l → BesselIndex ϱ κ := besselFrame ∘ Fin.castLE hl
  let F : Matrix (BesselIndex ϱ κ) (Fin l) A := (1 : Matrix _ _ A).submatrix id e
  have hselect (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) : M * F = M.submatrix id e := by
    simpa [F] using mul_submatrix_one (Equiv.refl _) e M
  let r (a : Fin l) : ℕ := if Fin.castLE hl a = Fin.last ϱ then 1 else 0
  have hcol (a : Fin l) : (splitGram ϱ T * F).col a ∈ s.vecsOfSize (r a) ∧
      ((splitGram ϱ T)ᴴ * F).col a ∈ s.vecsOfSize (r a) := by
    rw [hselect, hselect]
    induction h : Fin.castLE hl a using Fin.lastCases with
    | last =>
      constructor <;> refine s.mem_vecsOfSize.mpr fun x ↦ ?_
      · simpa [r, e, h] using s.gram_mem x (BesselIndex.z ϱ κ)
      · simpa [r, e, h, s.star_mem_iff] using s.gram_mem (BesselIndex.z ϱ κ) x
    | cast i => simpa [r, e, h, col_submatrix_eq_comp, (Fin.castSucc_lt_last i).ne] using
        splitGram_besselFrame_castSucc_col_mem T s i
  have hsum : ∑ a, r a ≤ 1 := by
    classical
    unfold r
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    exact Finset.card_le_one.mpr fun a ha b hb ↦ (Fin.castLE_injective hl)
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have h := s.det_submatrix_castLE_pairing_mem_of_bounded_representatives (le_refl l)
    (isUnit_splitGram ϱ hT) g γ ξ η (F := F) (G := F) hP hQ (by rw [hselect]; exact hξ)
    (by rw [hselect]; exact hη) hu hv (r := r) (c := r)
    (by simpa using fun a ↦ (hcol a).2) (by simpa using fun a ↦ (hcol a).1)
  let M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A := (γ : GL (BesselIndex ϱ κ) A)
  have heq : Fᴴ * splitGram ϱ T * (M * F) =
      (frameGram T M).submatrix (Fin.castLE hl) (Fin.castLE hl) := calc
    _ = Fᴴ * (splitGram ϱ T * M) * F := by simp only [Matrix.mul_assoc]
    _ = (splitGram ϱ T * M).submatrix e e := by
      simp only [F, conjTranspose_submatrix, conjTranspose_one, submatrix_one_mul_mul_submatrix_one]
    _ = _ := by ext a b; simp [e]
  rw [← heq]
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · simp
  · exact s.mem_of_le h (by omega)

end TauCeti.GramSize
