/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Hermitian
public import TauCeti.Algebra.Cellular.Semisimple
import Mathlib.Analysis.Complex.Basic
import all TauCeti.Combinatorics.Enumerative.PerfectMatching
import all TauCeti.Combinatorics.PlanarMatching.Basic
import all TauCeti.Combinatorics.PlanarMatching.HalfDiagram
import all TauCeti.Combinatorics.PlanarMatching.TLDiagram
import all TauCeti.Combinatorics.PlanarMatching.Through
import all TauCeti.Combinatorics.PlanarMatching.Glue
import all TauCeti.Combinatorics.PlanarMatching.Compose

/-!
# Cell forms on two and three strands

At zero loop value the two-strand algebra fails to be semisimple, since the
defect-free Gram matrix is zero. On three strands the algebra is semisimple at zero,
yet the Hermitian cell form with one defect takes both signs.

Each one-defect half-diagram on three strands has a single arc, on the left or on the right.
Their Gram matrix has diagonal `δ` and off-diagonal `1`.

We compute the closures in the kernel using the matching and composition definitions,
as in `TauCeti.Combinatorics.PlanarMatching.Generator`. For the distinction between the
even and odd cases see Ridout and Saint-Aubin, *Standard modules, induction and the
structure of the Temperley–Lieb algebra*, Corollary 4.8 and Proposition 4.9.
-/

public section

namespace TauCeti.TLAlg

variable {R : Type*} [CommRing R] (δ : R)

/-- Closing the unique defect-free half-diagram on two strands produces a single loop. -/
@[simp]
theorem det_gramMatrix_cellularBasis_two_zero :
    ((cellularBasis R δ 2).gramMatrix 0).det = δ := by
  have hc : Fintype.card (HalfDiagram 2 0) = 1 := by simp [halfCount_succ_zero]
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (hc ▸ Nat.zero_lt_one)
  rw [Matrix.det_eq_elem_of_card_eq_one hc s]
  refine (gramMatrix_cellularBasis (δ := δ) (n := 2) ⟨0, by decide⟩ s s).trans ?_
  dsimp only
  have : Subsingleton (PlanarMatching 2) := PlanarMatching.subsingleton_of_le_two le_rfl
  have hcup : (⟨(HalfDiagram.id 0).glue s, 0⟩ : TLDiagram 0 2) = TLDiagram.cup :=
    TLDiagram.ext (Subsingleton.elim _ _) TLDiagram.circles_cup.symm
  have hcap : (⟨s.glue (HalfDiagram.id 0), 0⟩ : TLDiagram 2 0) = TLDiagram.cap :=
    TLDiagram.ext (Subsingleton.elim _ _) TLDiagram.circles_cap.symm
  simp [hcup, hcap, TLDiagram.cup_comp_cap]

/-- The two-strand diagram algebra over a field is semisimple exactly away from zero. -/
theorem isSemisimpleRing_two_iff {K : Type*} [Field K] (δ : K) :
    IsSemisimpleRing (TLAlg K δ 2) ↔ δ ≠ 0 := by
  rw [(cellularBasis K δ 2).isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero]
  constructor
  · intro h
    simpa using h 0
  · intro h k
    fin_cases k
    · exact (det_gramMatrix_cellularBasis_two_zero δ).trans_ne h
    · rw [det_gramMatrix_cellularBasis_of_odd δ (by decide)]
      exact one_ne_zero
    · rw [Matrix.det_eq_elem_of_card_eq_one (by simp) (HalfDiagram.id 2)]
      exact (gramMatrix_cellularBasis_last δ _ _).trans_ne one_ne_zero

/-! ### The two one-defect half-diagrams -/

private def arc (i : Fin 2) : HalfDiagram 3 1 :=
  ⟨Equiv.swap i.castSucc i.succ, by fin_cases i <;> decide +kernel⟩

-- Write the two boundary permutations explicitly so that the kernel can count
-- circles without evaluating the order isomorphisms between the defect sets.
private def arcMatching (i : Fin 2) : PlanarMatching 4 :=
  if i = 0 then
    ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide +kernel⟩, by decide +kernel⟩
  else PlanarMatching.nested 2

private theorem arc_glue_id (i : Fin 2) :
    (arc i).glue (HalfDiagram.id 1) = arcMatching i := by
  apply TLDiagram.matching_eq_of_halves
    (D := ⟨(arc i).glue (HalfDiagram.id 1), 0⟩) (E := ⟨arcMatching i, 0⟩)
  · rw [HalfDiagram.bottomHalf_glue_val]
    fin_cases i <;> decide +kernel
  · rw [HalfDiagram.topHalf_glue_val]
    fin_cases i <;> decide +kernel

private theorem id_glue_arc (i : Fin 2) :
    (HalfDiagram.id 1).glue (arc i) = arcMatching i := by
  have h := TLDiagram.verticalReflect_mk_glue (arc i) (HalfDiagram.id 1) 0
  rw [arc_glue_id] at h
  refine (congrArg TLDiagram.matching h).symm.trans ?_
  fin_cases i <;> decide +kernel

private theorem closure_arc (i j : Fin 2) :
    ((⟨(HalfDiagram.id 1).glue (arc j), 0⟩ : TLDiagram 1 3).comp
      ⟨(arc i).glue (HalfDiagram.id 1), 0⟩).circles =
      (if i = j then 1 else 0) := by
  rw [arc_glue_id, id_glue_arc]
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem gram_arc (i j : Fin 2) :
    (cellularBasis R δ 3).gramMatrix 1 (arc i) (arc j) = if i = j then δ else 1 := by
  refine (gramMatrix_cellularBasis (δ := δ) (n := 3) ⟨1, by decide⟩ (arc i) (arc j)).trans ?_
  dsimp only
  rw [closure_arc]
  have ht (D : TLDiagram 1 1) : D.through = 1 := by
    have := D.through_le_bottom
    obtain ⟨m, hm⟩ := D.even_bottom_sub_through
    omega
  simp only [ht, ↓reduceIte]
  split <;> simp

private theorem bijective_arc : Function.Bijective arc := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · simp [halfCount_succ_succ, halfCount_succ_zero]

/-- The Gram matrix of the one-defect cell on three strands has diagonal `δ`
and off-diagonal `1`. -/
@[simp]
theorem gramMatrix_cellularBasis_three_one (s t : HalfDiagram 3 1) :
    (cellularBasis R δ 3).gramMatrix 1 s t = if s = t then δ else 1 := by
  obtain ⟨i, rfl⟩ := bijective_arc.surjective s
  obtain ⟨j, rfl⟩ := bijective_arc.surjective t
  simp only [gram_arc, bijective_arc.injective.eq_iff]

/-- The three-strand Gram determinant with one through strand is the quantum integer
`[3] = δ² - 1`. -/
@[simp]
theorem det_gramMatrix_cellularBasis_three_one :
    ((cellularBasis R δ 3).gramMatrix 1).det = δ ^ 2 - 1 := by
  let e := Equiv.ofBijective arc bijective_arc
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp [Matrix.submatrix_apply, sq]

/-- On three strands the two possible singular loop values are `1` and `-1`, including
in positive characteristic where they may coincide. -/
theorem isSemisimpleRing_three_iff {K : Type*} [Field K] (δ : K) :
    IsSemisimpleRing (TLAlg K δ 3) ↔ δ ^ 2 ≠ 1 := by
  rw [(cellularBasis K δ 3).isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero]
  constructor
  · intro h
    simpa [sub_eq_zero] using h 1
  · intro h k
    fin_cases k
    · rw [det_gramMatrix_cellularBasis_of_odd δ (by decide)]
      exact one_ne_zero
    · exact (det_gramMatrix_cellularBasis_three_one δ).trans_ne (sub_ne_zero.mpr h)
    · rw [det_gramMatrix_cellularBasis_of_odd δ (by decide)]
      exact one_ne_zero
    · rw [Matrix.det_eq_elem_of_card_eq_one (by simp) (HalfDiagram.id 3)]
      exact (gramMatrix_cellularBasis_last δ _ _).trans_ne one_ne_zero

section Star

variable [StarRing R]

/-- The values on the sum and difference of distinct half-diagrams. -/
theorem cellSesqForm_three_one_add_sub (s t : HalfDiagram 3 1) (h : s ≠ t) :
    let b := (cellularBasis R δ 3).cellBasis 1
    let H := (cellularBasis R δ 3).cellSesqForm 1
    H (b s + b t) (b s + b t) = 2 * (δ + 1) ∧
    H (b s - b t) (b s - b t) = 2 * (δ - 1) := by
  simp [LinearMap.add_apply, LinearMap.sub_apply, h, h.symm]
  constructor <;> ring

/-- The one-defect form on three strands is positive semidefinite precisely
for loop values at least one in the star order. -/
theorem isPosSemidef_cellSesqForm_three_one_iff [PartialOrder R] [StarOrderedRing R]
    [PosMulReflectLE R] :
    ((cellularBasis R δ 3).cellSesqForm 1).IsPosSemidef ↔ 1 ≤ δ := by
  constructor
  · intro h
    have hm := (cellSesqForm_three_one_add_sub δ (arc 0) (arc 1)
      (bijective_arc.injective.ne (by decide))).2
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
theorem exists_pos_and_neg_cellSesqForm_three_one [PartialOrder R] [IsOrderedAddMonoid R]
    (hl : -1 < δ) (hr : δ < 1) :
    ∃ x y, 0 < (cellularBasis R δ 3).cellSesqForm 1 x x ∧
      (cellularBasis R δ 3).cellSesqForm 1 y y < 0 := by
  let b := (cellularBasis R δ 3).cellBasis 1
  obtain ⟨hp, hn⟩ := cellSesqForm_three_one_add_sub δ (arc 0) (arc 1)
    (bijective_arc.injective.ne (by decide))
  refine ⟨b (arc 0) + b (arc 1), b (arc 0) - b (arc 1), ?_⟩
  rw [hp, hn, two_mul, two_mul]
  exact ⟨add_pos (neg_lt_iff_pos_add.mp hl) (neg_lt_iff_pos_add.mp hl),
    add_neg (sub_neg.mpr hr) (sub_neg.mpr hr)⟩

end Star

open scoped ComplexOrder

-- The zero loop parameter distinguishes the two parities. On three strands even
-- semisimplicity of the whole algebra does not imply positivity of the cell form.
example : ¬ IsSemisimpleRing (TLAlg ℂ 0 2) ∧ IsSemisimpleRing (TLAlg ℂ 0 3) ∧
    ¬ ((cellularBasis ℂ 0 3).cellSesqForm 1).IsPosSemidef := by
  rw [isSemisimpleRing_two_iff, isSemisimpleRing_three_iff, isPosSemidef_cellSesqForm_three_one_iff]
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
  · apply exists_pos_and_neg_cellSesqForm_three_one <;> norm_num [Complex.lt_def]

end TauCeti.TLAlg
