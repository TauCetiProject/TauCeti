/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.FractionRing
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Form
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Cellular
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Polynomial
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.BaseChange
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Seminormal
import TauCeti.Combinatorics.Young.RowStandardTableau.Dominance
import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Gram determinants of Murphy's Specht modules

Over a field where the quantum integers through the number of strands are nonzero, the Gram
determinant in the Murphy tableau basis is a product of explicit seminormal norms. The invariant
form on the seminormal representation is diagonal with weights `seminormalGamma`. To compute
the determinant in the fixed Murphy basis, we normalize the intertwiner on the row-reading
vector and compute its leading coefficients by exchanges of consecutive labels. Over the
fraction field of the integral Laurent polynomials the product itself belongs to the Laurent
polynomial ring. Its evaluation gives the determinant at every unit parameter.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*, J. Reine Angew. Math.
  619 (2008), 141–173, Theorem 3.12.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open BraidGroup YoungTableau StandardYoungTableau
open OrderDual (toDual ofDual)
open YoungDiagram (ofPartition card_ofPartition)
open scoped TauCeti.PartitionLex

/-- The Coxeter length of the permutation carrying the row-reading tableau to `t`. -/
private noncomputable abbrev tableauLength {μ : YoungDiagram} (t : StandardYoungTableau μ) : ℕ :=
  (permCoxeterSystem μ.card).length (rowYoungConjugator t.toTableau)

/-- Swapping consecutive labels in the higher and lower rows increases the length by one. -/
private theorem tableauLength_swap_of_rowIndex_lt {μ : YoungDiagram}
    (t : StandardYoungTableau μ) (i : Fin (μ.card - 1))
    (h : |axialDistance t.toTableau i (by omega)| ≠ 1)
    (hr : rowIndex t.toTableau (strand i) < rowIndex t.toTableau (strandSucc i)) :
    tableauLength (t.swap i (by omega) h) = tableauLength t + 1 := by
  have hasc : ¬(permCoxeterSystem μ.card).IsLeftDescent (rowYoungConjugator t.toTableau) i := by
    rw [← toRowStandard_toTableau t, RowStandardTableau.isLeftDescent_rowYoungConjugator_iff]
    simpa only [toRowStandard_toTableau] using hr.not_gt
  have hs := (permCoxeterSystem μ.card).length_simple_mul (rowYoungConjugator t.toTableau) i
  have hlen := hs.resolve_right fun hlen ↦ hasc (by
    unfold CoxeterSystem.IsLeftDescent
    omega)
  simpa only [tableauLength, toTableau_swap, rowYoungConjugator_relabel,
    permCoxeterSystem_simple, transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc] using hlen

/-- Every admissible exchange changes the length by at most one. -/
private theorem tableauLength_swap_le {μ : YoungDiagram} (t : StandardYoungTableau μ)
    (i : Fin (μ.card - 1)) (h : |axialDistance t.toTableau i (by omega)| ≠ 1) :
    tableauLength t ≤ tableauLength (t.swap i (by omega) h) + 1 := by
  have hs := (permCoxeterSystem μ.card).length_simple_mul (rowYoungConjugator t.toTableau) i
  simp only [tableauLength, toTableau_swap, rowYoungConjugator_relabel, mk_eq_strand,
    mk_eq_strandSucc]
  rw [permCoxeterSystem_simple, transposition_eq_swap] at hs
  omega

/-- If the larger consecutive label is higher, it is also strictly to the right and their axial
distance exceeds one. -/
private theorem one_lt_axialDistance_of_rowIndex_lt {μ : YoungDiagram}
    (t : StandardYoungTableau μ) (i : Fin (μ.card - 1))
    (hr : rowIndex t.toTableau (strandSucc i) < rowIndex t.toTableau (strand i)) :
    1 < axialDistance t.toTableau i (by omega) := by
  have hc : colIndex t.toTableau (strand i) < colIndex t.toTableau (strandSucc i) := by
    by_contra! h
    let a := strandSucc i
    let b := strand i
    have hne : t.toTableau.symm a ≠ t.toTableau.symm b :=
      fun he ↦ hr.ne (by simpa only [rowIndex_def] using congrArg (fun c ↦ c.val.1) he)
    rw [rowIndex_def, rowIndex_def] at hr
    rw [colIndex_def, colIndex_def] at h
    have hlt := t.apply_lt_apply_of_le hr.le h hne
    have ha : t (t.toTableau.symm a) = a := t.toTableau.apply_symm_apply a
    have hb : t (t.toTableau.symm b) = b := t.toTableau.apply_symm_apply b
    rw [ha, hb] at hlt
    simp [a, b, Fin.lt_def] at hlt
  rw [axialDistance_def, mk_eq_strandSucc, mk_eq_strand, labelContent_eq_colIndex_sub_rowIndex,
    labelContent_eq_colIndex_sub_rowIndex]
  omega

section Field

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
variable (p : n.Partition)
variable (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

local notation "μ" => ofPartition (ofDual (toDual p))
local notation "S" => StandardYoungTableau μ
local notation "C" => murphyCellularBasis q n
local notation "v" => CellularBasis.cellBasis C (toDual p)
local notation "t₀" => rowSuperstandard μ
local notation "card_eq" => card_ofPartition (ofDual (toDual p))
local notation "Γ" => seminormalGamma ((q : K) ^ 2)

/-- The Specht-to-seminormal equivalence can be normalized by the row-reading vector. -/
private theorem exists_normalized_murphy_seminormalEquiv :
    ∃ e : (C).CellModule (toDual p) ≃ₗ[K] (S → K),
      (∀ a x, e (a • x) = seminormalBlockRep hn (ofDual (toDual p)) a (e x)) ∧
      e (v t₀) = Pi.single t₀ 1 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_cellModule_murphyCellularBasis_seminormal hn (toDual p)
  let x := e.symm (Pi.single t₀ 1)
  have hx := he (youngRowSymmetrizer q (ofDual (toDual p))) x
  have hsym := (C).basis_smul (toDual p) t₀ t₀ x
  have hb : (C).basis ⟨toDual p, t₀, t₀⟩ = youngRowSymmetrizer q (ofDual (toDual p)) :=
    murphyCellularBasis_basis_rowSuperstandard q n (toDual p)
  rw [hb] at hsym
  rw [hsym, map_smul, LinearEquiv.apply_symm_apply] at hx
  have hx := hx.trans (seminormalBlockRep_youngRowSymmetrizer_single_rowSuperstandard
    hn (ofDual (toDual p)))
  have hfact : qFactorial ((q : K) ^ 2) n ≠ 0 := by
    rw [qFactorial_eq_prod_Icc]
    exact Finset.prod_ne_zero_iff.mpr fun d hd ↦ by
      simpa only [additiveContent_natCast] using
        hn d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
  have hγ : (p.parts.map (qFactorial ((q : K) ^ 2))).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h ↦ ?_
    obtain ⟨r, hr, hzero⟩ := Multiset.mem_map.mp h
    obtain ⟨b, hb⟩ := qFactorial_dvd_of_le ((q : K) ^ 2) (Nat.Partition.le_of_mem_parts hr)
    exact hfact (by rw [hb, hzero, zero_mul])
  have hx' : (C).cellForm (toDual p) (v t₀) x • e (v t₀) =
      ((p.parts.map (qFactorial ((q : K) ^ 2))).prod) • Pi.single t₀ 1 := by
    simpa only [qFactorial_eq_prod_Icc, ← pow_mul, OrderDual.ofDual_toDual] using hx
  let a := (C).cellForm (toDual p) (v t₀) x / (p.parts.map (qFactorial ((q : K) ^ 2))).prod
  have ha : a ≠ 0 := div_ne_zero (by
    intro h
    rw [h, zero_smul] at hx'
    exact smul_ne_zero hγ (Pi.single_ne_zero_iff.mpr one_ne_zero) hx'.symm) hγ
  refine ⟨e.trans (LinearEquiv.smulOfNeZero K (S → K) a ha), fun b y ↦ ?_, ?_⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, he, map_smul]
  · simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, a]
    rw [div_eq_inv_mul, ← smul_smul, hx', smul_smul, inv_mul_cancel₀ hγ, one_smul]

/-- Along a descent in dominance the Murphy basis vector is obtained by applying one generator
to the vector at the exchanged tableau. -/
private theorem cast_T_smul_cellBasis_swap (t : S) (i : Fin ((μ).card - 1))
    (h : |axialDistance t.toTableau i (by omega)| ≠ 1)
    (hr : rowIndex t.toTableau (strand i) < rowIndex t.toTableau (strandSucc i)) :
    AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) card_eq (T q i) • v t =
      v (t.swap i (by omega) h) := by
  let p' := ofDual (toDual p)
  have ha := cast_T_smul_murphyCellModuleVector_of_rowIndex_lt q p'
    (u := t.toRowStandard) (i := i) (by simpa only [toRowStandard_toTableau] using hr)
  have hswap : (t.swap i (by omega) h).toRowStandard = transposition i • t.toRowStandard := by
    rw [toRowStandard_swap, transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc]
  rw [← hswap, murphyCellModuleVector_toRowStandard, murphyCellModuleVector_toRowStandard] at ha
  exact ha

include hn in
/-- On an exchange that increases the Coxeter length, the off-diagonal entry scales the
leading coefficient by the quotient of the two seminormal weights and one factor of `q⁻¹`. -/
private theorem mul_seminormalOffDiag_murphy_leading (t : S) (i : Fin ((μ).card - 1))
    (h : |axialDistance t.toTableau i (by omega)| ≠ 1)
    (hd : 1 < axialDistance t.toTableau i (by omega)) :
    let u := t.swap i (by omega) h
    (↑q⁻¹ : K) * (seminormalOffDiag ((q : K) ^ 2) (axialDistance t.toTableau i (by omega)) *
      ((↑q⁻¹ : K) ^ tableauLength u * Γ t₀ / Γ u)) =
      (↑q⁻¹ : K) ^ (tableauLength u + 1) * Γ t₀ / Γ t := by
  intro u
  have hΓ (w : S) : Γ w ≠ 0 :=
    seminormalGamma_ne_zero (pow_ne_zero 2 q.ne_zero)
      (fun d hd hdμ ↦ hn d hd (hdμ.trans_eq card_eq)) w
  have hweight := seminormalGamma_swap_mul ((q : K) ^ 2) t i (by omega) h
  rw [seminormalOffDiag_of_lt_neg_one (by omega : -axialDistance t.toTableau i _ < -1),
    mul_one] at hweight
  have hratio : seminormalOffDiag ((q : K) ^ 2) (axialDistance t.toTableau i (by omega)) /
      Γ u = 1 / Γ t :=
    (div_eq_div_iff (hΓ u) (hΓ t)).mpr (by
      rw [one_mul, mul_comm]
      exact hweight.symm)
  calc
    _ = (seminormalOffDiag ((q : K) ^ 2) (axialDistance t.toTableau i (by omega)) / Γ u) *
        ((↑q⁻¹ : K) ^ tableauLength u * ↑q⁻¹ * Γ t₀) := by ring
    _ = _ := by rw [hratio, pow_succ (↑q⁻¹ : K) (tableauLength u)]; ring

/-- In the seminormal coordinates of a Murphy basis vector the largest length is its own.
At that length the only nonzero coordinate is its own, with an explicit coefficient. -/
private theorem murphy_seminormalEquiv_apply_of_length_le
    (e : (C).CellModule (toDual p) ≃ₗ[K] (S → K))
    (he : ∀ a x, e (a • x) = seminormalBlockRep hn (ofDual (toDual p)) a (e x))
    (h₀ : e (v t₀) = Pi.single t₀ 1) (t s : S)
    (h : tableauLength t ≤ tableauLength s) :
    e (v t) s = if s = t then (↑q⁻¹ : K) ^ tableauLength t * Γ t₀ / Γ t else 0 := by
  have hΓ := seminormalGamma_ne_zero (pow_ne_zero 2 q.ne_zero)
    (fun d hd hdμ ↦ hn d hd (hdμ.trans_eq card_eq)) t₀
  refine induction_swap (P := fun (t : S) ↦ ∀ (s : S), tableauLength t ≤ tableauLength s →
    e (v t) s = if s = t then (↑q⁻¹ : K) ^ tableauLength t * Γ t₀ / Γ t else 0) ?_ ?_ t s h
  · intro s _
    simp only [h₀, Pi.single_apply, tableauLength, rowYoungConjugator_rowSuperstandard,
      CoxeterSystem.length_one, pow_zero, one_mul, div_self hΓ]
  · intro t k hk hrow ih s hlen
    let i : Fin ((μ).card - 1) := ⟨k, by omega⟩
    have ht : |axialDistance t.toTableau i (by omega)| ≠ 1 :=
      t.abs_axialDistance_ne_one_of_rowIndex_lt hk hrow
    let u := t.swap k hk ht
    have hu : |axialDistance u.toTableau i (by omega)| ≠ 1 := by
      rwa [axialDistance_swap, abs_neg]
    have hi : strand i = (⟨k, by omega⟩ : Fin (μ).card) := Fin.ext (val_strand i)
    have hi' : strandSucc i = (⟨k + 1, hk⟩ : Fin (μ).card) := Fin.ext (val_strandSucc i)
    have hrow' : rowIndex u.toTableau (strand i) < rowIndex u.toTableau (strandSucc i) := by
      simpa only [u, toTableau_swap, rowIndex_relabel, Equiv.swap_inv, hi, hi',
        Equiv.swap_apply_left, Equiv.swap_apply_right] using hrow
    have hswap : u.swap i (by omega) hu = t := t.swap_swap _ _ _ _
    have hstep : tableauLength t = tableauLength u + 1 := by
      simpa only [hswap] using tableauLength_swap_of_rowIndex_lt u i hu hrow'
    have hlarge : tableauLength u < tableauLength s := by omega
    have hne : s ≠ u := fun heq ↦ hlarge.ne (congrArg tableauLength heq.symm)
    have haction := (cast_T_smul_cellBasis_swap (q := q) p u i hu hrow').trans
      (congrArg v hswap)
    have himage : e (v t) = seminormalRep q μ
        (fun d hd hdμ ↦ hn d hd (hdμ.le.trans_eq card_eq)) (T q i) (e (v u)) := by
      rw [← haction, he, seminormalBlockRep_apply_eq_seminormalRep, cast_T, cast_T,
        Fin.cast_cast, Fin.cast_eq_self]
    rw [himage, seminormalRep_T_apply, ih s hlarge.le, ite_eq_right hne, mul_zero, zero_add]
    by_cases hst : s = t
    · subst s
      rw [dite_eq_right ht, ite_eq_left rfl]
      rw [ih u le_rfl, ite_eq_left rfl, hstep]
      exact mul_seminormalOffDiag_murphy_leading p hn t i ht
        (one_lt_axialDistance_of_rowIndex_lt t i (by rwa [hi', hi]))
    · rw [ite_eq_right hst]
      by_cases hs : |axialDistance s.toTableau i (by omega)| = 1
      · rw [dite_eq_left hs, mul_zero]
      · have hsu : s.swap i (by omega) hs ≠ u := by
          intro hsu
          refine hst (StandardYoungTableau.ext fun c ↦ ?_)
          have hc := congrArg (fun (w : S) ↦ w c) hsu
          rw [← hswap, swap_apply, ← hc, swap_apply, Equiv.swap_apply_self]
        have hle : tableauLength u ≤ tableauLength (s.swap i (by omega) hs) := by
          have := tableauLength_swap_le s i hs
          omega
        rw [dite_eq_right hs, ih _ hle, ite_eq_right hsu, mul_zero, mul_zero]

open Matrix _root_.LinearMap

/-- The determinant of the change of coordinates is the product of its leading coefficients.
Tableaux of equal length form a diagonal block. -/
private theorem det_toMatrix_normalized_murphy_seminormalEquiv
    (e : (C).CellModule (toDual p) ≃ₗ[K] (S → K))
    (he : ∀ a x, e (a • x) = seminormalBlockRep hn (ofDual (toDual p)) a (e x))
    (h₀ : e (v t₀) = Pi.single t₀ 1) :
    (LinearMap.toMatrix v (Pi.basisFun K S) e.toLinearMap).det =
      ∏ t : S, (↑q⁻¹ : K) ^ tableauLength t * Γ t₀ / Γ t := by
  set P := LinearMap.toMatrix v (Pi.basisFun K S) e.toLinearMap with hPdef
  let d (t : S) := (↑q⁻¹ : K) ^ tableauLength t * Γ t₀ / Γ t
  have hΓ (t : S) := seminormalGamma_ne_zero (pow_ne_zero 2 q.ne_zero)
    (fun d hd hdμ ↦ hn d hd (hdμ.trans_eq card_eq)) t
  have hd (t : S) : d t ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ q⁻¹.ne_zero) (hΓ t₀)) (hΓ t)
  have hP (s t : S) (hst : tableauLength t ≤ tableauLength s) :
      P s t = if s = t then d t else 0 := by
    rw [hPdef, LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearEquiv.coe_toLinearMap]
    exact murphy_seminormalEquiv_apply_of_length_le p hn e he h₀ t s hst
  set U := P * diagonal (fun t ↦ (d t)⁻¹) with hdef
  have hU : U.BlockUnitriangular tableauLength := by
    refine blockUnitriangular_iff.mpr ⟨fun {s t} h ↦ ?_, fun {s t} h ↦ ?_⟩
    · have hne : s ≠ t := fun heq ↦ (ne_of_gt h) (congrArg tableauLength heq)
      simp only [hdef, mul_diagonal, hP s t h.le, ite_eq_right hne, zero_mul]
    · simp only [hdef, mul_diagonal, hP s t h.ge]
      by_cases hst : s = t
      · subst s
        rw [ite_eq_left rfl, one_apply_eq, mul_inv_cancel₀ (hd _)]
      · rw [ite_eq_right hst, one_apply_ne hst, zero_mul]
  have hPD : P = U * diagonal d := by
    ext s t
    rw [hdef, mul_diagonal, mul_diagonal, mul_assoc, inv_mul_cancel₀ (hd t), mul_one]
  rw [hPD, det_mul, hU.det_eq_one, one_mul, det_diagonal]

/-- The invariant Murphy form in the normalized seminormal coordinates is scaled by its value on
the row-reading vector divided by that vector's seminormal weight. -/
private theorem cellForm_eq_seminormalForm_comp
    (e : (C).CellModule (toDual p) ≃ₗ[K] (S → K))
    (he : ∀ a x, e (a • x) = seminormalBlockRep hn (ofDual (toDual p)) a (e x))
    (h₀ : e (v t₀) = Pi.single t₀ 1) :
    (C).cellForm (toDual p) =
      (((p.parts.map (qFactorial ((q : K) ^ 2))).prod / Γ t₀) •
        seminormalForm ((q : K) ^ 2) μ).comp e.toLinearMap e.toLinearMap := by
  let B := BilinForm.congr e ((C).cellForm (toDual p))
  have hself (i : Fin ((μ).card - 1)) :
      B.IsSelfAdjoint (seminormalRep q μ
        (fun d hd hdμ ↦ hn d hd (hdμ.le.trans_eq card_eq)) (T q i)) := by
    intro x y
    set a := AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) card_eq (T q i) with ha
    have hact (w : S → K) : seminormalRep q μ
        (fun d hd hdμ ↦ hn d hd (hdμ.le.trans_eq card_eq)) (T q i) w =
        e (a • e.symm w) := by
      rw [he, e.apply_symm_apply, seminormalBlockRep_apply_eq_seminormalRep, ha, cast_T, cast_T,
        Fin.cast_cast, Fin.cast_eq_self]
    rw [hact x, hact y]
    simp only [B, BilinForm.congr_apply, e.symm_apply_apply]
    rw [CellularBasis.cellForm_smul, murphyCellularBasis_antiInvolution, unop_reverseOpEquiv,
      ha, cast_T, reverse_T]
  obtain ⟨c, hc⟩ := (forall_isSelfAdjoint_seminormalRep_T_iff
    (fun d hd hdμ ↦ hn d hd (hdμ.trans_eq card_eq)) (B := B)).mp hself
  have hval := congrArg (fun (F : LinearMap.BilinForm K (S → K)) ↦ F (e (v t₀)) (e (v t₀))) hc
  simp only [B, BilinForm.congr_apply, e.symm_apply_apply, CellularBasis.cellForm_cellBasis,
    LinearMap.smul_apply, smul_eq_mul] at hval
  rw [h₀, seminormalForm_single_single, ite_eq_left rfl] at hval
  have hΓ := seminormalGamma_ne_zero (pow_ne_zero 2 q.ne_zero)
    (fun d hd hdμ ↦ hn d hd (hdμ.trans_eq card_eq)) t₀
  have hc' : c = (p.parts.map (qFactorial ((q : K) ^ 2))).prod / Γ t₀ :=
    (eq_div_iff hΓ).mpr (hval.symm.trans (by
      simpa only [OrderDual.ofDual_toDual] using
        gramMatrix_murphyCellularBasis_rowSuperstandard q n (toDual p)))
  ext x y
  have hxy := congrArg (fun (F : LinearMap.BilinForm K (S → K)) ↦ F (e x) (e y)) hc
  simpa only [B, BilinForm.congr_apply, e.symm_apply_apply, hc', LinearMap.BilinForm.comp_apply,
    LinearEquiv.coe_toLinearMap] using hxy

include hn in
/-- The Gram determinant of Murphy's Specht module at a separated parameter is the product of
its seminormal norms. With `Q = q²`, `t₀` the row-reading tableau, and `ℓ(t)` the length of the
permutation carrying `t₀` to `t`, the factor at `t` is the row quantum-factorial product times
`q^(-2ℓ(t)) Γ(t₀) / Γ(t)`, where `Γ` is `TauCeti.TypeAHeckeAlgebra.seminormalGamma Q`. -/
theorem det_gramMatrix_murphyCellularBasis_eq_prod :
    ((C).gramMatrix (toDual p)).det =
      ∏ t : StandardYoungTableau (ofPartition p), (p.parts.map (qFactorial ((q : K) ^ 2))).prod *
        ((↑q⁻¹ : K) ^
          (permCoxeterSystem (ofPartition p).card).length (rowYoungConjugator t.toTableau)) ^ 2 *
        Γ (rowSuperstandard (ofPartition p)) / Γ t := by
  obtain ⟨e, he, h₀⟩ := exists_normalized_murphy_seminormalEquiv p hn
  let c := (p.parts.map (qFactorial ((q : K) ^ 2))).prod / Γ t₀
  have hdiag : BilinForm.toMatrix (Pi.basisFun K S) (c • seminormalForm ((q : K) ^ 2) μ) =
      diagonal (fun t ↦ c * Γ t) := by
    ext s t
    simp only [BilinForm.toMatrix_apply, LinearMap.smul_apply, smul_eq_mul, Pi.basisFun_apply,
      seminormalForm_single_single, diagonal_apply, mul_ite, mul_zero]
  have hform := cellForm_eq_seminormalForm_comp p hn e he h₀
  rw [← CellularBasis.toMatrix_cellBasis_cellForm, hform,
    BilinForm.toMatrix_comp (Pi.basisFun K S) v, hdiag, det_mul, det_mul, det_transpose,
    det_toMatrix_normalized_murphy_seminormalEquiv p hn e he h₀, det_diagonal,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hΓ (t : S) := seminormalGamma_ne_zero (pow_ne_zero 2 q.ne_zero)
    (fun d hd hdμ ↦ hn d hd (hdμ.trans_eq card_eq)) t
  dsimp only [c, tableauLength]
  field_simp [hΓ t, hΓ t₀]
  simp only [OrderDual.ofDual_toDual]
  ring_nf
  rfl

end Field

section Specialization

open LaurentPolynomial
  (genericUnit fractionGenericUnit val_fractionGenericUnit)

local notation "F" => FractionRing (LaurentPolynomial ℤ)
local notation "Q" => (fractionGenericUnit : F) ^ 2

/-- Form the product of the seminormal norms over the fraction field of `ℤ[v, v⁻¹]`.
It is a Laurent polynomial with integer coefficients. Evaluating that Laurent polynomial at
any unit parameter gives the Gram determinant in the Murphy basis over the given commutative
ring, including when some quantum integers vanish. -/
theorem existsUnique_laurentPolynomial_det_gramMatrix_murphyCellularBasis
    {n : ℕ} (p : n.Partition) :
    ∃! f : LaurentPolynomial ℤ,
      algebraMap (LaurentPolynomial ℤ) F f =
        (∏ t : StandardYoungTableau (ofPartition p),
          (p.parts.map (qFactorial Q)).prod *
            ((↑fractionGenericUnit⁻¹ : F) ^
              (permCoxeterSystem (ofPartition p).card).length
                (rowYoungConjugator t.toTableau)) ^ 2 *
            seminormalGamma Q (rowSuperstandard (ofPartition p)) / seminormalGamma Q t) ∧
      ∀ {R : Type*} [CommRing R] (q : Rˣ),
        ((murphyCellularBasis q n).gramMatrix (toDual p)).det = laurentEval (R := ℤ) q f := by
  let f := ((murphyCellularBasis (genericUnit ℤ) n).gramMatrix (toDual p)).det
  have hf := det_gramMatrix_murphyCellularBasis_eq_algebraMap
    (q := genericUnit ℤ) (q' := fractionGenericUnit) val_fractionGenericUnit.symm n (toDual p)
  rw [det_gramMatrix_murphyCellularBasis_eq_prod p
    (fun _ hd _ ↦ additiveContent_fractionGenericUnit_ne_zero hd)] at hf
  refine ⟨f, ⟨hf.symm, ?_⟩, fun g hg ↦
    IsFractionRing.injective (LaurentPolynomial ℤ) F (hg.1.trans hf)⟩
  intro R _ q
  let : Algebra (LaurentPolynomial ℤ) R := (laurentEval (R := ℤ) q).toRingHom.toAlgebra
  exact det_gramMatrix_murphyCellularBasis_eq_algebraMap (laurentEval_genericUnit q) n (toDual p)

end Specialization

end TauCeti.TypeAHeckeAlgebra
