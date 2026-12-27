/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Hermitian
public import TauCeti.Algebra.Cellular.Semisimple
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Small
import Mathlib.Analysis.Complex.Basic

/-!
# Cell forms on two and three strands

At zero loop value the two-strand algebra fails to be semisimple, since the
defect-free Gram matrix is zero. On three strands the algebra is semisimple at zero,
yet the Hermitian cell form with one defect takes both signs.

Each one-defect half-diagram on three strands has a single arc, on the left or on the right.
Their Gram matrix has diagonal `δ` and off-diagonal `1`.

For the distinction between the even and odd cases see Ridout and Saint-Aubin,
*Standard modules, induction and the structure of the Temperley–Lieb algebra*,
Corollary 4.8 and Proposition 4.9.
-/

public section

namespace TauCeti.TLAlg

variable {R : Type*} [CommRing R] (δ : R)

/-- Semisimplicity is equivalent to nonvanishing of the Gram determinants for cells
below the all-through cell with the same parity as the strand count. -/
theorem isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero {K : Type*} [Field K] (δ : K)
    (n : ℕ) : IsSemisimpleRing (TLAlg K δ n) ↔
      ∀ k : Fin (n + 1), k ≠ Fin.last n → Even (n + k.val) →
        ((cellularBasis K δ n).gramMatrix k).det ≠ 0 := by
  rw [(cellularBasis K δ n).isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero]
  refine ⟨fun h k _ _ ↦ h k, fun h k ↦ ?_⟩
  by_cases hk : k = Fin.last n
  · rw [hk, det_gramMatrix_cellularBasis_last]
    exact one_ne_zero
  rcases Nat.even_or_odd (n + k.val) with he | ho
  · exact h k hk he
  · rw [det_gramMatrix_cellularBasis_of_odd δ ho]
    exact one_ne_zero

/-- The Gram determinant of the defect-free cell on two strands is the loop value `δ`. -/
@[simp]
theorem det_gramMatrix_cellularBasis_two_zero :
    ((cellularBasis R δ 2).gramMatrix 0).det = δ := by
  have hc : Fintype.card (HalfDiagram 2 0) = 1 := by simp [halfCount_succ_zero]
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (hc ▸ Nat.zero_lt_one)
  rw [Matrix.det_eq_elem_of_card_eq_one hc s, gramMatrix_cellularBasis]
  have : Subsingleton (PlanarMatching 2) := PlanarMatching.subsingleton_of_le_two le_rfl
  have hcup : (⟨(HalfDiagram.id 0).glue s, 0⟩ : TLDiagram 0 2) = TLDiagram.cup :=
    TLDiagram.ext (Subsingleton.elim _ _) TLDiagram.circles_cup.symm
  have hcap : (⟨s.glue (HalfDiagram.id 0), 0⟩ : TLDiagram 2 0) = TLDiagram.cap :=
    TLDiagram.ext (Subsingleton.elim _ _) TLDiagram.circles_cap.symm
  simp [hcup, hcap, TLDiagram.cup_comp_cap]

/-- The two-strand diagram algebra over a field is semisimple exactly away from zero. -/
theorem isSemisimpleRing_two_iff {K : Type*} [Field K] (δ : K) :
    IsSemisimpleRing (TLAlg K δ 2) ↔ δ ≠ 0 := by
  simp [isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero, Fin.forall_fin_succ,
    Nat.even_iff]

/-! ### The two one-defect half-diagrams -/

open HalfDiagram (arc arc_bijective circles_comp_arc)

private theorem gram_arc (i j : Fin 2) :
    (cellularBasis R δ 3).gramMatrix 1 (arc i) (arc j) = if i = j then δ else 1 := by
  rw [gramMatrix_cellularBasis]
  simp only [Fin.val_one, TLDiagram.through_one_left, ↓reduceIte, circles_comp_arc]
  split <;> simp

/-- The Gram matrix of the one-defect cell on three strands has diagonal `δ`
and off-diagonal `1`. -/
@[simp]
theorem gramMatrix_cellularBasis_three_one (s t : HalfDiagram 3 1) :
    (cellularBasis R δ 3).gramMatrix 1 s t = if s = t then δ else 1 := by
  obtain ⟨i, rfl⟩ := arc_bijective.surjective s
  obtain ⟨j, rfl⟩ := arc_bijective.surjective t
  simp only [gram_arc, arc_bijective.injective.eq_iff]

/-- The three-strand Gram determinant with one through strand is the quantum integer
`[3] = δ² - 1`. -/
@[simp]
theorem det_gramMatrix_cellularBasis_three_one :
    ((cellularBasis R δ 3).gramMatrix 1).det = δ ^ 2 - 1 := by
  let e := Equiv.ofBijective arc arc_bijective
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp [Matrix.submatrix_apply, sq]

/-- The three-strand diagram algebra over a field is semisimple exactly when `δ ^ 2 ≠ 1`.
The excluded values `1` and `-1` coincide in characteristic two. -/
theorem isSemisimpleRing_three_iff {K : Type*} [Field K] (δ : K) :
    IsSemisimpleRing (TLAlg K δ 3) ↔ δ ^ 2 ≠ 1 := by
  simp [isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero, Fin.forall_fin_succ,
    Nat.even_iff, sub_eq_zero]

section Star

variable [StarRing R]

/-- The three-strand sesquilinear cell form takes value `2 * (δ + 1)` on the sum
of two distinct one-defect basis vectors paired with itself. -/
theorem cellSesqForm_cellularBasis_three_one_add_add_self (s t : HalfDiagram 3 1) (h : s ≠ t) :
    (cellularBasis R δ 3).cellSesqForm 1
      ((cellularBasis R δ 3).cellBasis 1 s + (cellularBasis R δ 3).cellBasis 1 t)
      ((cellularBasis R δ 3).cellBasis 1 s + (cellularBasis R δ 3).cellBasis 1 t) =
        2 * (δ + 1) := by
  simp [LinearMap.add_apply, h, h.symm]
  ring

/-- The three-strand sesquilinear cell form takes value `2 * (δ - 1)` on the difference
of two distinct one-defect basis vectors paired with itself. -/
theorem cellSesqForm_cellularBasis_three_one_sub_sub_self (s t : HalfDiagram 3 1) (h : s ≠ t) :
    (cellularBasis R δ 3).cellSesqForm 1
      ((cellularBasis R δ 3).cellBasis 1 s - (cellularBasis R δ 3).cellBasis 1 t)
      ((cellularBasis R δ 3).cellBasis 1 s - (cellularBasis R δ 3).cellBasis 1 t) =
        2 * (δ - 1) := by
  simp [LinearMap.sub_apply, h, h.symm]
  ring

/-- The one-defect form on three strands is positive semidefinite precisely
for loop values at least one in the star order. -/
theorem isPosSemidef_cellSesqForm_cellularBasis_three_one_iff [PartialOrder R]
    [StarOrderedRing R] [PosMulReflectLE R] :
    ((cellularBasis R δ 3).cellSesqForm 1).IsPosSemidef ↔ 1 ≤ δ := by
  constructor
  · intro h
    have hm := cellSesqForm_cellularBasis_three_one_sub_sub_self δ (arc 0) (arc 1)
      (arc_bijective.injective.ne (by decide))
    have hx := (LinearMap.isNonneg_def.mp h.isNonneg)
      ((cellularBasis R δ 3).cellBasis 1 (arc 0) - (cellularBasis R δ 3).cellBasis 1 (arc 1))
    rw [hm] at hx
    nontriviality R
    apply sub_nonneg.mp
    exact le_of_mul_le_mul_left (by rwa [mul_zero]) (zero_lt_two (α := R))
  · intro h
    rw [LinearMap.isPosSemidef_iff_posSemidef_toMatrix ((cellularBasis R δ 3).cellBasis 1),
      CellularBasis.toMatrix₂_cellBasis_cellSesqForm]
    let u : HalfDiagram 3 1 → R := fun _ ↦ 1
    have hg : (cellularBasis R δ 3).gramMatrix 1 =
        Matrix.diagonal (fun _ ↦ δ - 1) + Matrix.vecMulVec u (star u) := by
      ext i j
      by_cases hij : i = j <;>
        simp [Matrix.vecMulVec, u, hij]
    rw [hg]
    exact (Matrix.PosSemidef.diagonal (fun _ ↦ sub_nonneg.mpr h)).add
      (Matrix.posSemidef_vecMulVec_self_star u)

/-- The one-defect form takes both signs strictly between the two singular loop values.
The sum gives a positive vector and the difference a negative one. -/
theorem exists_pos_and_neg_cellSesqForm_cellularBasis_three_one [PartialOrder R]
    [IsOrderedAddMonoid R] (hl : -1 < δ) (hr : δ < 1) :
    ∃ x y, 0 < (cellularBasis R δ 3).cellSesqForm 1 x x ∧
      (cellularBasis R δ 3).cellSesqForm 1 y y < 0 := by
  let b := (cellularBasis R δ 3).cellBasis 1
  have h : arc 0 ≠ arc 1 := arc_bijective.injective.ne (by decide)
  refine ⟨b (arc 0) + b (arc 1), b (arc 0) - b (arc 1), ?_⟩
  rw [cellSesqForm_cellularBasis_three_one_add_add_self δ _ _ h,
    cellSesqForm_cellularBasis_three_one_sub_sub_self δ _ _ h, two_mul, two_mul]
  exact ⟨add_pos (neg_lt_iff_pos_add.mp hl) (neg_lt_iff_pos_add.mp hl),
    add_neg (sub_neg.mpr hr) (sub_neg.mpr hr)⟩

end Star

open scoped ComplexOrder

-- The zero loop parameter distinguishes the two parities. On three strands even
-- semisimplicity of the whole algebra does not imply positivity of the cell form.
example : ¬ IsSemisimpleRing (TLAlg ℂ 0 2) ∧ IsSemisimpleRing (TLAlg ℂ 0 3) ∧
    ¬ ((cellularBasis ℂ 0 3).cellSesqForm 1).IsPosSemidef := by
  rw [isSemisimpleRing_two_iff, isSemisimpleRing_three_iff,
    isPosSemidef_cellSesqForm_cellularBasis_three_one_iff]
  simp [Complex.le_def]

-- At positive loop value 1/2 the Gram determinant is negative and the Hermitian form
-- is nondegenerate and indefinite.
example :
    let c := cellularBasis ℂ ((1 / 2 : ℝ) : ℂ) 3
    (c.gramMatrix 1).det = -3 / 4 ∧ (c.cellSesqForm 1).IsSymm ∧
      (c.cellSesqForm 1).Nondegenerate ∧
      ∃ x y, 0 < c.cellSesqForm 1 x x ∧ c.cellSesqForm 1 y y < 0 := by
  dsimp only
  refine ⟨?_, isSymm_cellSesqForm_cellularBasis _, ?_, ?_⟩
  · rw [det_gramMatrix_cellularBasis_three_one]
    norm_num
  · rw [CellularBasis.nondegenerate_cellSesqForm_iff_cellRadical_eq_bot,
      CellularBasis.cellRadical_eq_bot_iff_det_gramMatrix_ne_zero,
      det_gramMatrix_cellularBasis_three_one]
    norm_num
  · apply exists_pos_and_neg_cellSesqForm_cellularBasis_three_one <;> norm_num [Complex.lt_def]

end TauCeti.TLAlg
