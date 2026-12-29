/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedBasis
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Extensions of unitary matrices in the glued basis

Let `H` be a matrix on `X ⊕ Unit` whose last column, last row and last diagonal defect are
divisible by `star p`, `p` and `p * star p`: `H (inl i) (inr ()) = star p * c i`,
`H (inr ()) (inl j) = p * t j` and `H (inr ()) (inr ()) - 1 = p * star p * w`. Its extension by
the identity on the string then has an integral matrix in the odd glued basis, whenever `f` sends
`p` to the level factor `π` and `star p` to `star π`
(`TauCeti.oddGluedBasis_mul_map_oddGluedExtension`). That matrix has the middle block
`oddGluedExtension H p c t w` and an identity block on each side of it. In any reduction where
`p * star p` becomes a unit, the middle block is congruent to the identity whenever `H` is
(`TauCeti.oddGluedExtension_map_eq_one`). The middle block has the determinant of `H`
(`TauCeti.det_oddGluedExtension`), so for unitary `H` whose last row is congruent to that of `1`
modulo `p`, with `p` coprime to `star p`, the integral matrix lies in `GL` over the coefficient
ring (`TauCeti.exists_oddGluedBasis_mul_map_eq`): the extension stabilises the glued lattice.
The same holds for the glued basis `TauCeti.gradedGluedBasis` of a string of either parity
(`TauCeti.exists_gradedGluedBasis_mul_map_eq`); for an even string the extension commutes with the
glued basis (`TauCeti.commute_fromBlocks_evenGluedBasis`) and serves as its own integral matrix.

The construction follows the divided-entry argument behind `New.Grading.inclXFin_mem_stdLevel` in
`grh/src/New/UpperBound/Seesaw/GluedLevel.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), as adapted in TauCetiProject/TauCeti#48928 by sqrt-of-2. The divided entries are
the coordinates of `H` on the overlattice spanned by the glued vector.
-/

public section

open Matrix

namespace TauCeti

variable {X O R : Type*} [Fintype X] [DecidableEq X] [CommRing O] [StarRing O]

/-- The middle block, on `X ⊕ Fin 2`, of the extension of `H` in the odd glued basis. Here `c`
and `t` are the last column and row of `H` divided by `star p` and `p`, and `w` is its last
diagonal defect divided by `p * star p`. Slot `0` is the middle string vector and slot `1` the
glued vector. -/
def oddGluedExtension (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O) (p : O) (c t : X → O) (w : O) :
    Matrix (X ⊕ Fin 2) (X ⊕ Fin 2) O :=
  fromBlocks (of fun i j : X ↦ H (.inl i) (.inl j))
    (of fun i (j : Fin 2) ↦ if j = 0 then 0 else c i)
    (of fun (i : Fin 2) j ↦ if i = 0 then -t j else p * star p * t j)
    !![1, -w; 0, H (.inr ()) (.inr ())]

omit [Fintype X] [DecidableEq X] in
/-- The block form of `oddGluedExtension`, for use without unfolding the definition. -/
theorem oddGluedExtension_def (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O) (p : O) (c t : X → O)
    (w : O) :
    oddGluedExtension H p c t w =
      fromBlocks (of fun i j : X ↦ H (.inl i) (.inl j))
        (of fun i (j : Fin 2) ↦ if j = 0 then 0 else c i)
        (of fun (i : Fin 2) j ↦ if i = 0 then -t j else p * star p * t j)
        !![1, -w; 0, H (.inr ()) (.inr ())] :=
  (rfl)

/-- Reorders `X ⊕ Fin 2` to put the middle string vector first, for the determinant of
`oddGluedExtension`. -/
private def oddGluedSlotEquiv (X : Type*) : X ⊕ Fin 2 ≃ Unit ⊕ (X ⊕ Unit) where
  toFun
    | .inl i => .inr (.inl i)
    | .inr j => if j = 0 then .inl () else .inr (.inr ())
  invFun
    | .inl _ => .inr 0
    | .inr (.inl i) => .inl i
    | .inr (.inr _) => .inr 1
  left_inv := by rintro (i | j) <;> [rfl; (fin_cases j <;> rfl)]
  right_inv := by rintro (_ | i | _) <;> rfl

/-- The middle block `oddGluedExtension H p c t w` has the determinant of `H`, when `c` and `t`
are the last column and row of `H` divided by `star p` and `p`. -/
theorem det_oddGluedExtension (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O) {p : O}
    {c t : X → O} (w : O) (hc : ∀ i, H (.inl i) (.inr ()) = star p * c i)
    (ht : ∀ j, H (.inr ()) (.inl j) = p * t j) :
    (oddGluedExtension H p c t w).det = H.det := by
  -- Expanding along the middle string vector leaves `H` with `star p` moved from its last column
  -- to its last row (`Matrix.det_mul_offDiag_row_eq_det_mul_offDiag_col`).
  -- `N` is `H` with its last column divided by `star p`.
  let N : Matrix (X ⊕ Unit) (X ⊕ Unit) O := of fun i j ↦
    if j = .inr () ∧ i ≠ .inr () then Sum.elim c (fun _ ↦ 0) i else H i j
  have hH : H = of fun i j ↦ if j = .inr () ∧ i ≠ .inr () then star p * N i j else N i j := by
    ext (i | i) (j | j) <;> simp [N, hc]
  have hblocks : reindex (oddGluedSlotEquiv X) (oddGluedSlotEquiv X)
      (oddGluedExtension H p c t w) = fromBlocks 1 (of fun _ j ↦ Sum.elim (fun k ↦ -t k)
        (fun _ ↦ -w) j) 0
        (of fun i j ↦ if i = .inr () ∧ j ≠ .inr () then star p * N i j else N i j) := by
    ext (_ | i | _) (_ | j | _) <;>
      simp [oddGluedSlotEquiv, oddGluedExtension_def, N, ht, mul_left_comm (star p), mul_assoc]
  rw [← det_reindex_self (oddGluedSlotEquiv X), hblocks, det_fromBlocks_zero₂₁, det_one, one_mul,
    det_mul_offDiag_row_eq_det_mul_offDiag_col, ← hH]

variable [CommRing R] [StarMul R]

/-- The middle-block intertwining behind `oddGluedBasis_mul_map_oddGluedExtension`. -/
private theorem oddGluedExtension_intertwine (f : O →+* R) (u : unitary R) (π : Rˣ) {p : O}
    (hp : f p = π) (hs : f (star p) = star (π : R)) (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O)
    {c t : X → O} {w : O} (hc : ∀ i, H (.inl i) (.inr ()) = star p * c i)
    (ht : ∀ j, H (.inr ()) (.inl j) = p * t j)
    (hw : H (.inr ()) (.inr ()) - 1 = p * star p * w) :
    fromBlocks (1 : Matrix X X R) 0 0
        !![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R)); 0, star (↑π⁻¹ : R)] *
      (oddGluedExtension H p c t w).map f =
    fromBlocks (of fun i j : X ↦ f (H (.inl i) (.inl j)))
        (of fun i (j : Fin 2) ↦ if j = 0 then 0 else f (H (.inl i) (.inr ())))
        (of fun (i : Fin 2) j ↦ if i = 0 then 0 else f (H (.inr ()) (.inl j)))
        !![1, 0; 0, f (H (.inr ()) (.inr ()))] *
      fromBlocks (1 : Matrix X X R) 0 0
        !![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R)); 0, star (↑π⁻¹ : R)] := by
  have hπ := π.inv_mul
  have hπs := (star π).inv_mul
  rw [Units.coe_star, Units.coe_star_inv] at hπs
  have hboth : (↑π⁻¹ * star (↑π⁻¹ : R)) * (↑π * star (↑π : R)) = 1 := by
    linear_combination (↑π⁻¹ * (π : R)) * hπs + hπ
  have hw' : f (H (.inr ()) (.inr ())) = 1 + (↑π * star (↑π : R)) * f w := by
    rw [sub_eq_iff_eq_add] at hw
    simp [hw, hp, hs, add_comm]
  simp only [oddGluedExtension_def, fromBlocks_map, fromBlocks_multiply, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · ext i j
    fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hs]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hs]
      linear_combination -f (c i) * hπs
  · ext i j
    fin_cases i
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ht, hp, hs]
      linear_combination (u : R) * f (t j) * hboth
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ht, hp, hs]
      linear_combination (π : R) * f (t j) * hπs
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hw']
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hw']
      linear_combination (u : R) * f w * hboth
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hw']
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hw']
      ring

/-- In the odd glued basis, the extension of `H` by the identity on the string has matrix the
image under `f` of the integral matrix with middle block `oddGluedExtension` and an identity block
on each side, when `f` sends `p` to the level factor `π` and `star p` to `star π`, and the last
column, row and diagonal defect of `H` are divided as above. -/
theorem oddGluedBasis_mul_map_oddGluedExtension (f : O →+* R) (r : ℕ) (u : unitary R) (π : Rˣ)
    {p : O} (hp : f p = π) (hs : f (star p) = star (π : R))
    (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O) {c t : X → O} {w : O}
    (hc : ∀ i, H (.inl i) (.inr ()) = star p * c i) (ht : ∀ j, H (.inr ()) (.inl j) = p * t j)
    (hw : H (.inr ()) (.inr ()) - 1 = p * star p * w) :
    oddGluedBasis r u π *
        (fromBlocks (1 : Matrix (Fin r) (Fin r) O) 0 0
          (fromBlocks (oddGluedExtension H p c t w) 0 0 1)).map f =
      reindex (oddGluedIndexEquiv X r) (oddGluedIndexEquiv X r) (fromBlocks (H.map f) 0 0 1) *
        oddGluedBasis r u π := by
  rw [reindex_fromBlocks_oddGluedIndexEquiv, oddGluedBasis_def]
  simpa only [fromBlocks_map, Matrix.map_zero _ f.map_zero, Matrix.map_one _ f.map_zero f.map_one,
    Matrix.map_apply, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one] using congrArg
      (fun M ↦ fromBlocks ((u : R) • (1 : Matrix (Fin r) (Fin r) R)) 0 0
        (fromBlocks M 0 0 ((u : R) • (1 : Matrix (Fin r) (Fin r) R))))
      (oddGluedExtension_intertwine f u π hp hs H hc ht hw)

omit [Fintype X] in
/-- If `p * star p` becomes a unit under `g` and `H` reduces to the identity, then so does
`oddGluedExtension H p c t w`, when `c`, `t` and `w` are the divided last column, last row and
diagonal defect of `H`, as in `oddGluedBasis_mul_map_oddGluedExtension`. -/
theorem oddGluedExtension_map_eq_one {S : Type*} [CommRing S] (g : O →+* S)
    (H : Matrix (X ⊕ Unit) (X ⊕ Unit) O) {p : O} {c t : X → O} {w : O}
    (hc : ∀ i, H (.inl i) (.inr ()) = star p * c i) (ht : ∀ j, H (.inr ()) (.inl j) = p * t j)
    (hw : H (.inr ()) (.inr ()) - 1 = p * star p * w) (hg : IsUnit (g (p * star p)))
    (hH : H.map g = 1) :
    (oddGluedExtension H p c t w).map g = 1 := by
  have hentry (i j : X ⊕ Unit) : g (H i j) = (1 : Matrix _ _ S) i j :=
    congrFun (congrFun hH i) j
  rw [map_mul] at hg
  have hc' (i : X) : g (c i) = 0 := by
    apply (isUnit_of_mul_isUnit_right hg).mul_left_cancel
    simpa [hentry] using (congrArg g (hc i)).symm
  have ht' (j : X) : g (t j) = 0 := by
    apply (isUnit_of_mul_isUnit_left hg).mul_left_cancel
    simpa [hentry] using (congrArg g (ht j)).symm
  have hw' : g w = 0 := by
    apply hg.mul_left_cancel
    simpa [hentry, mul_assoc] using (congrArg g hw).symm
  ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp [oddGluedExtension_def, hentry, hc', ht', hw', Matrix.one_apply]

/-- **Unitary extensions stabilise the glued lattice.** If `H` is unitary and its last row is
congruent to that of `1` modulo `p`, with `p` coprime to `star p`, then in the odd glued basis the
extension of `H` by the identity on the string is the image under `f` of a matrix `B` in `GL`
over `O`. In every reduction where `p * star p` becomes a unit and `H` becomes `1`, so does `B`. -/
theorem exists_oddGluedBasis_mul_map_eq (f : O →+* R) (r : ℕ) (u : unitary R) (π : Rˣ)
    {p : O} (hp : f p = π) (hs : f (star p) = star (π : R)) (hcop : IsCoprime p (star p))
    {H : Matrix (X ⊕ Unit) (X ⊕ Unit) O} (hH : H ∈ unitaryGroup (X ⊕ Unit) O)
    (hrow : ∀ j, p ∣ (H - 1) (.inr ()) j) :
    ∃ B : GL (SplitIndex r (X ⊕ Fin 2)) O,
      oddGluedBasis r u π * B.val.map f =
        reindex (oddGluedIndexEquiv X r) (oddGluedIndexEquiv X r) (fromBlocks (H.map f) 0 0 1) *
          oddGluedBasis r u π ∧
      ∀ {S : Type*} [CommRing S] (g : O →+* S), IsUnit (g (p * star p)) → H.map g = 1 →
        B.val.map g = 1 := by
  have hcol := star_dvd_sub_one_apply_of_mem_unitary hH hrow
  choose t ht using fun j : X ↦ hrow (.inl j)
  choose c hc using fun i : X ↦ hcol (.inl i)
  obtain ⟨w, hw⟩ := hcop.mul_dvd (hrow (.inr ())) (hcol (.inr ()))
  simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr_ne_inl, Sum.inl_ne_inr, ite_false,
    ite_true, sub_zero] at ht hc hw
  -- The integral matrix has the determinant of `H`, which is a unit.
  have hB : IsUnit (fromBlocks (1 : Matrix (Fin r) (Fin r) O) 0 0
      (fromBlocks (oddGluedExtension H p c t w) 0 0 (1 : Matrix (Fin r) (Fin r) O))).det := by
    rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul, mul_one,
      det_oddGluedExtension H w hc ht]
    exact isUnit_det_of_left_inverse (mem_unitaryGroup_iff'.mp hH)
  refine ⟨GeneralLinearGroup.mk'' _ hB, ?_, fun g hg hHg ↦ ?_⟩
  · rw [GeneralLinearGroup.val_mk'']
    exact oddGluedBasis_mul_map_oddGluedExtension f r u π hp hs H hc ht hw
  · rw [GeneralLinearGroup.val_mk'', fromBlocks_map, fromBlocks_map,
      oddGluedExtension_map_eq_one g H hc ht hw hg hHg]
    simp only [Matrix.map_one _ g.map_zero g.map_one, Matrix.map_zero _ g.map_zero,
      fromBlocks_one]

omit [Fintype X] [DecidableEq X] in
/-- Read on the string of length `s`, the extension by the identity on the string of length
`2 * (s / 2)` is the extension by the identity on the string of length `s`. -/
private theorem fromBlocks_submatrix_gradedGluedEvenEquiv {S : Type*} [Zero S] [One S] {s : ℕ}
    (hs : Even s) (A : Matrix (X ⊕ Unit) (X ⊕ Unit) S) :
    (fromBlocks A 0 0 (1 : Matrix (Fin (2 * (s / 2))) (Fin (2 * (s / 2))) S)).submatrix
      (gradedGluedEvenEquiv X s hs) (gradedGluedEvenEquiv X s hs) = fromBlocks A 0 0 1 := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, Fin.ext_iff]

omit [Fintype X] [DecidableEq X] in
/-- Read back from the odd gluing layout, the extension by the identity on the string of length
`2 * (s / 2) + 1` is the extension by the identity on the string of length `s`. -/
private theorem reindex_fromBlocks_submatrix_gradedGluedOddEquiv {S : Type*} [Zero S] [One S]
    {s : ℕ} (hs : ¬ Even s) (A : Matrix (X ⊕ Unit) (X ⊕ Unit) S) :
    (reindex (oddGluedIndexEquiv X (s / 2)) (oddGluedIndexEquiv X (s / 2))
      (fromBlocks A 0 0 (1 : Matrix (Fin (2 * (s / 2) + 1)) (Fin (2 * (s / 2) + 1)) S))).submatrix
      (gradedGluedOddEquiv X s hs) (gradedGluedOddEquiv X s hs) = fromBlocks A 0 0 1 := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, Fin.ext_iff]

/-- **Unitary extensions stabilise the glued lattice, for a string of either parity.** If `H` is
unitary and its last row is congruent to that of `1` modulo `p`, with `p` coprime to `star p`,
`f p = π` and `f (star p) = star π`, then in the glued basis `gradedGluedBasis X s u a π` the
extension of `H` by the identity on the string is the image under `f` of a matrix `B` in `GL`
over `O`. In every reduction where `p * star p` becomes a unit and `H` becomes `1`, so does `B`.
For even `s`, one can take `B` to be the extension of `H` itself. -/
theorem exists_gradedGluedBasis_mul_map_eq (f : O →+* R) (s : ℕ) (u : unitary R) (a π : Rˣ)
    {p : O} (hp : f p = π) (hs : f (star p) = star (π : R)) (hcop : IsCoprime p (star p))
    {H : Matrix (X ⊕ Unit) (X ⊕ Unit) O} (hH : H ∈ unitaryGroup (X ⊕ Unit) O)
    (hrow : ∀ j, p ∣ (H - 1) (.inr ()) j) :
    ∃ B : GL ((X ⊕ Unit) ⊕ Fin s) O,
      gradedGluedBasis X s u a π * B.val.map f =
        fromBlocks (H.map f) 0 0 1 * gradedGluedBasis X s u a π ∧
      ∀ {S : Type*} [CommRing S] (g : O →+* S), IsUnit (g (p * star p)) → H.map g = 1 →
        B.val.map g = 1 := by
  by_cases he : Even s
  · -- The even glued basis commutes with the extension of `H`, which is integral.
    refine ⟨fromBlocksGL (Unitary.toUnits ⟨H, hH⟩, 1), ?_, fun g _ hg ↦ ?_⟩
    · -- Push `f` into the blocks, then read the even glued basis on the string of length `s`.
      simp only [coe_fromBlocksGL, Unitary.val_toUnits_apply, Units.val_one, fromBlocks_map,
        Matrix.map_zero _ f.map_zero, Matrix.map_one _ f.map_zero f.map_one,
        gradedGluedBasis_of_even he]
      simp only [← fromBlocks_submatrix_gradedGluedEvenEquiv he, submatrix_mul_equiv,
        (commute_fromBlocks_evenGluedBasis (s / 2) u a (H.map f)).eq]
    · simp [fromBlocks_map, hg]
  · -- The odd case, read back from the odd gluing layout.
    obtain ⟨B, hB, hred⟩ := exists_oddGluedBasis_mul_map_eq f (s / 2) u π hp hs hcop hH hrow
    have hval : (GeneralLinearGroup.reindex O (gradedGluedOddEquiv X s he).symm B).val =
        B.val.submatrix (gradedGluedOddEquiv X s he) (gradedGluedOddEquiv X s he) := by
      simp [GeneralLinearGroup.reindex_apply]
    refine ⟨GeneralLinearGroup.reindex O (gradedGluedOddEquiv X s he).symm B, ?_,
      fun g hg hHg ↦ ?_⟩
    · rw [hval, ← submatrix_map, gradedGluedBasis_of_not_even he, submatrix_mul_equiv, hB,
        ← submatrix_mul_equiv _ _ _ (gradedGluedOddEquiv X s he),
        reindex_fromBlocks_submatrix_gradedGluedOddEquiv]
    · rw [hval, ← submatrix_map, hred g hg hHg, submatrix_one_equiv]

end TauCeti
