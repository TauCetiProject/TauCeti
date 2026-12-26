/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import TauCeti.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.RingTheory.Derivation.Determinant

/-!
# Additive compound matrices

The signed replacement formula describes the action of a matrix on exterior coordinates.
Multiplicative compounds use the native `Matrix.compound` API.
-/

public noncomputable section

open Finset Matrix
open Set.powersetCard (ofFinEmbEquiv mem_range_ofFinEmbEquiv_symm_iff_mem)
open scoped BigOperators

namespace TauCeti

/-- Sum of the jet indices in an exterior coordinate, coerced to an integer. -/
@[expose] public def exteriorIndexSum (I : Set.powersetCard (Fin s) r) : ℤ :=
  ∑ i ∈ I.val, (i.val : ℤ)

/-- The weight `r k + 2 ∑ i∈I, i` of the covariant-jet exterior coordinate `I`. -/
@[expose] public def exteriorCoordinateWeight (k : ℤ) (I : Set.powersetCard (Fin s) r) : ℤ :=
  (r : ℤ) * k + 2 * exteriorIndexSum I

/-- Native first-order ODE uniqueness identifies every analytic exterior-system solution with a
unique constant linear combination of the columns of an invertible fundamental matrix. -/
public theorem existsUnique_exteriorSolution_eq_fundamental_mulVec
    (U : Set ℂ) (hU : IsOpen U) (hU_conn : IsPreconnected U) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (A : ℂ → (Set.powersetCard (Fin s) r → ℂ) →L[ℂ] (Set.powersetCard (Fin s) r → ℂ))
    (hA : AnalyticAt ℂ A z₀)
    (Phi : ℂ → Matrix (Set.powersetCard (Fin s) r) (Set.powersetCard (Fin s) r) ℂ)
    (hPhi₀ : IsUnit (Phi z₀))
    (hPhi : ∀ c z, z ∈ U →
      HasDerivAt (fun w ↦ Phi w *ᵥ c) (A z (Phi z *ᵥ c)) z)
    (u : ℂ → Set.powersetCard (Fin s) r → ℂ)
    (hu : ∀ z, z ∈ U → HasDerivAt u (A z (u z)) z) :
    ∃! c, Set.EqOn u (fun z ↦ Phi z *ᵥ c) U := by
  classical
  have hdet : IsUnit (Phi z₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hPhi₀
  let c := (Phi z₀)⁻¹ *ᵥ u z₀
  have hc₀ : Phi z₀ *ᵥ c = u z₀ := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨c, ?_, ?_⟩
  · apply eqOn_of_hasDerivAt_clm_apply_add (b := fun _ ↦ 0) hU hU_conn hz₀ hA
    · exact fun z hz ↦ (hu z hz).differentiableAt.differentiableWithinAt
    · exact fun z hz ↦ (hPhi c z hz).differentiableAt.differentiableWithinAt
    · filter_upwards [hU.mem_nhds hz₀] with z hz
      simpa using hu z hz
    · filter_upwards [hU.mem_nhds hz₀] with z hz
      simpa using hPhi c z hz
    · exact hc₀.symm
  · intro d hd
    have hmul : Phi z₀ *ᵥ c = Phi z₀ *ᵥ d := hc₀.trans (hd hz₀)
    have hinv := congrArg (fun v ↦ (Phi z₀)⁻¹ *ᵥ v) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
    exact hinv.symm

/-- Delete `j` and insert `l`.  If `l` was already present away from `j`, this has cardinality
`r - 1`, and its exterior contribution is therefore zero. -/
@[expose] public def exteriorReplacement (I : Finset (Fin s)) (j l : Fin s) : Finset (Fin s) :=
  insert l (erase I j)

theorem card_exteriorReplacement (I : Set.powersetCard (Fin s) r) (j l : Fin s)
    (hj : j ∈ I.val) (hl : l ∉ erase I.val j) :
    (exteriorReplacement I.val j l).card = r := by
  have _hr : 0 < r := by
    rw [← I.property]
    exact card_pos.mpr ⟨j, hj⟩
  rw [exteriorReplacement, card_insert_of_notMem hl, card_erase_of_mem hj, I.property]
  omega

/-- The canonical exterior coordinate obtained by a non-repeated replacement. -/
@[expose] public def exteriorReplacementIndex (I : Set.powersetCard (Fin s) r) (j l : Fin s)
    (hj : j ∈ I.val) (hl : l ∉ erase I.val j) : Set.powersetCard (Fin s) r :=
  ⟨exteriorReplacement I.val j l, card_exteriorReplacement I j l hj hl⟩

/-- Replacing a selected index changes its integer index sum by exactly `l - j`. -/
public theorem sum_exteriorReplacement (I : Finset (Fin s)) (j l : Fin s)
    (hj : j ∈ I) (hl : l ∉ erase I j) :
    (∑ i ∈ exteriorReplacement I j l, (i.val : ℤ)) =
      (∑ i ∈ I, (i.val : ℤ)) - j.val + l.val := by
  rw [exteriorReplacement, sum_insert hl,
    ← I.sum_erase_add (fun i : Fin s ↦ (i.val : ℤ)) hj]
  ring

/-- Position of `j` in the increasing enumeration of `I`. -/
@[expose] public def exteriorPosition (I : Finset (Fin s)) (j : Fin s) : ℕ :=
  (I.filter fun i ↦ i < j).card

/-- Position at which a non-repeated index is inserted into the erased coordinate. -/
@[expose] public def exteriorInsertionPosition (I : Set.powersetCard (Fin s) r) (j l : Fin s)
    (hj : j ∈ I.val) : Fin r := by
  refine ⟨exteriorPosition (erase I.val j) l, ?_⟩
  have hle : exteriorPosition (erase I.val j) l ≤ (erase I.val j).card :=
    card_filter_le _ _
  rw [card_erase_of_mem hj, I.property] at hle
  have _hr : 0 < r := by
    rw [← I.property]
    exact card_pos.mpr ⟨j, hj⟩
  omega

theorem exteriorPosition_replacement_inserted (I : Set.powersetCard (Fin s) r) (j l : Fin s)
    (hj : j ∈ I.val) (hl : l ∉ erase I.val j) :
    exteriorPosition (exteriorReplacementIndex I j l hj hl).val l =
      exteriorPosition (erase I.val j) l := by
  simp [exteriorPosition, exteriorReplacementIndex, exteriorReplacement, Finset.filter_insert]

/-- The inserted index occurs at its position statistic in the sorted replacement coordinate. -/
public theorem exteriorReplacementIndex_orderEmb_insertionPosition
    (I : Set.powersetCard (Fin s) r) (j l : Fin s) (hj : j ∈ I.val) (hl : l ∉ erase I.val j) :
    (ofFinEmbEquiv.symm (exteriorReplacementIndex I j l hj hl))
      (exteriorInsertionPosition I j l hj) = l := by
  let J := exteriorReplacementIndex I j l hj hl
  have hlJ : l ∈ J.val := by
    simp [J, exteriorReplacementIndex, exteriorReplacement]
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_eq_iff J.val (Set.powersetCard.card_eq J)
    (exteriorInsertionPosition I j l hj) l).2
    ⟨hlJ, exteriorPosition_replacement_inserted I j l hj hl⟩

/-- Deleting the old and new distinguished positions leaves the same increasing tuple. -/
public theorem exteriorReplacementIndex_removeNth_orderEmb
    (I : Set.powersetCard (Fin s) (n + 1)) (p : Fin (n + 1)) (l : Fin s)
    (hl : l ∉ erase I.val (ofFinEmbEquiv.symm I p)) :
    Fin.removeNth (exteriorInsertionPosition I (ofFinEmbEquiv.symm I p) l
        ((mem_range_ofFinEmbEquiv_symm_iff_mem I _).1 ⟨p, rfl⟩))
        (ofFinEmbEquiv.symm (exteriorReplacementIndex I (ofFinEmbEquiv.symm I p) l
          ((mem_range_ofFinEmbEquiv_symm_iff_mem I _).1 ⟨p, rfl⟩) hl)) =
      Fin.removeNth p (ofFinEmbEquiv.symm I) := by
  let j := (ofFinEmbEquiv.symm I) p
  have hj : j ∈ I.val := (mem_range_ofFinEmbEquiv_symm_iff_mem I _).1 ⟨p, rfl⟩
  let J := exteriorReplacementIndex I j l hj hl
  let q := exteriorInsertionPosition I j l hj
  have hcard : (erase I.val j).card = n := by
    rw [card_erase_of_mem hj, I.property]
    simp
  have hremove (S : Set.powersetCard (Fin s) (n + 1)) (a : Fin (n + 1))
      (x : Fin s) (hx : x ∈ S.val) (ha : ofFinEmbEquiv.symm S a = x)
      (hc : (S.val.erase x).card = n) :
      a.removeNth (ofFinEmbEquiv.symm S) = (S.val.erase x).orderEmbOfFin hc := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at ha ⊢
    have he : (S.val.orderIsoOfFin S.prop).symm ⟨x, hx⟩ = a := by
      apply (S.val.orderIsoOfFin S.prop).injective
      rw [OrderIso.apply_symm_apply]
      exact Subtype.ext ha.symm
    rw [← he]
    exact Finset.removeNth_orderEmbOfFin_symm_eq x S.val hx S.prop hc
  have herase : erase J.val l = erase I.val j := Finset.erase_insert hl
  have hlJ : l ∈ J.val := Finset.mem_insert_self _ _
  have hql := exteriorReplacementIndex_orderEmb_insertionPosition I j l hj hl
  calc
    q.removeNth (ofFinEmbEquiv.symm J) = (J.val.erase l).orderEmbOfFin
        (herase.symm ▸ hcard) := hremove J q l hlJ hql _
    _ = (I.val.erase j).orderEmbOfFin hcard := by simp [herase]
    _ = p.removeNth (ofFinEmbEquiv.symm I) := (hremove I p j hj rfl hcard).symm

/-- Sign incurred by deleting `j` and inserting `l`, expressed in increasing coordinates. -/
@[expose] public def exteriorReplacementSign (I : Finset (Fin s)) (j l : Fin s) : ℤ :=
  (-1) ^ (exteriorPosition I j + exteriorPosition (erase I j) l)

@[simp]
theorem exteriorReplacement_self (I : Finset (Fin s)) (j : Fin s) (hj : j ∈ I) :
    exteriorReplacement I j j = I := by
  simp [exteriorReplacement, hj]

@[simp]
theorem exteriorPosition_erase_self (I : Finset (Fin s)) (j : Fin s) :
    exteriorPosition (erase I j) j = exteriorPosition I j := by
  simp [exteriorPosition, Finset.filter_erase]

@[simp]
theorem exteriorReplacementSign_self (I : Finset (Fin s)) (j : Fin s) :
    exteriorReplacementSign I j j = 1 := by
  unfold exteriorReplacementSign
  rw [exteriorPosition_erase_self, ← two_mul, pow_mul]
  norm_num

/-- A non-repeated replacement is reversed by replacing the inserted index by the erased one. -/
public theorem exteriorReplacement_reverse (I : Finset (Fin s)) (j l : Fin s)
    (hj : j ∈ I) (hl : l ∉ erase I j) :
    exteriorReplacement (exteriorReplacement I j l) l j = I := by
  rw [exteriorReplacement, show erase (exteriorReplacement I j l) l = erase I j from
    Finset.erase_insert hl]
  exact insert_erase hj

/-- Forward and reverse non-repeated replacements carry the same alternating sign. -/
public theorem exteriorReplacementSign_reverse (I : Set.powersetCard (Fin s) r) (j l : Fin s)
    (hj : j ∈ I.val) (hl : l ∉ erase I.val j) :
    exteriorReplacementSign
        (exteriorReplacementIndex I j l hj hl).val l j =
      exteriorReplacementSign I.val j l := by
  unfold exteriorReplacementSign
  rw [exteriorPosition_replacement_inserted I j l hj hl]
  rw [show erase (exteriorReplacementIndex I j l hj hl).val l = erase I.val j by
    exact Finset.erase_insert hl]
  rw [exteriorPosition_erase_self]
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ n) (add_comm _ _)

/-- A non-repeated row replacement is its sorted solution minor times the explicit replacement
sign. -/
public theorem solutionMinor_updateRow_eq_replacementSign [CommRing R]
    (v : Fin s → Fin (n + 1) → R) (I : Set.powersetCard (Fin s) (n + 1))
    (p : Fin (n + 1)) (l : Fin s) (hl : l ∉ erase I.val (ofFinEmbEquiv.symm I p)) :
    ((of fun i q ↦ v (ofFinEmbEquiv.symm I i) q).updateRow p (fun q ↦ v l q)).det =
      (exteriorReplacementSign I.val (ofFinEmbEquiv.symm I p) l : R) *
        (of fun i q ↦ v
          ((ofFinEmbEquiv.symm (exteriorReplacementIndex I (ofFinEmbEquiv.symm I p) l
            ((mem_range_ofFinEmbEquiv_symm_iff_mem I _).1 ⟨p, rfl⟩) hl)) i) q).det := by
  let j := ofFinEmbEquiv.symm I p
  have hj : j ∈ I.val := (mem_range_ofFinEmbEquiv_symm_iff_mem I _).1 ⟨p, rfl⟩
  let J := exteriorReplacementIndex I j l hj hl
  let q := exteriorInsertionPosition I j l hj
  let B := (of fun i b ↦ v (ofFinEmbEquiv.symm I i) b).updateRow p (v l)
  let C := of fun i b ↦ v (ofFinEmbEquiv.symm J i) b
  have hremove := exteriorReplacementIndex_removeNth_orderEmb I p l hl
  have hq : ofFinEmbEquiv.symm J q = l :=
    exteriorReplacementIndex_orderEmb_insertionPosition I j l hj hl
  have hminor (b : Fin (n + 1)) :
      B.submatrix p.succAbove b.succAbove = C.submatrix q.succAbove b.succAbove := by
    ext i a
    simp only [B, C, Matrix.submatrix_apply, Matrix.updateRow_ne (p.succAbove_ne i),
      Matrix.of_apply]
    exact congrArg (fun x ↦ v x (b.succAbove a)) (congrFun hremove i).symm
  have hp : exteriorPosition I.val j = p.val := by
    change #{i ∈ I.val | i < ofFinEmbEquiv.symm I p} = p.val
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact Finset.card_filter_lt_orderEmbOfFin I.val I.prop p
  have hs : (exteriorReplacementSign I.val j l : R) =
      (-1 : R) ^ p.val * (-1 : R) ^ q.val := by
    unfold exteriorReplacementSign
    rw [hp, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add]
    rfl
  change B.det = (exteriorReplacementSign I.val j l : R) * C.det
  rw [Matrix.det_succ_row B p, Matrix.det_succ_row C q, hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [B, C, Matrix.updateRow_self, Matrix.of_apply, hq, hminor, pow_add]
  have hsq : (-1 : R) ^ q.val * (-1) ^ q.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    _ = ((-1 : R) ^ p.val * (-1) ^ b.val * v l b *
        (C.submatrix q.succAbove b.succAbove).det) *
          ((-1 : R) ^ q.val * (-1) ^ q.val) := by rw [hsq, mul_one]
    _ = _ := by ring

/-- One summand of the induced exterior-power coefficient matrix. -/
@[expose] public def exteriorReplacementTerm [CommRing R] (A : Matrix (Fin s) (Fin s) R)
    (I J : Set.powersetCard (Fin s) r) (j l : Fin s) : R :=
  if j ∈ I.val ∧ l ∉ erase I.val j ∧ exteriorReplacement I.val j l = J.val then
    (exteriorReplacementSign I.val j l : R) * A j l
  else 0

theorem exteriorReplacement_relation_symm (I J : Set.powersetCard (Fin s) r) (j l : Fin s) :
    (j ∈ I.val ∧ l ∉ erase I.val j ∧ exteriorReplacement I.val j l = J.val) ↔
      (l ∈ J.val ∧ j ∉ erase J.val l ∧ exteriorReplacement J.val l j = I.val) := by
  constructor
  · rintro ⟨hj, hl, hJ⟩
    have hlmem : l ∈ J.val := by
      rw [← hJ]
      simp [exteriorReplacement]
    have herase : erase J.val l = erase I.val j := by
      rw [← hJ]
      exact Finset.erase_insert hl
    refine ⟨hlmem, ?_, ?_⟩
    · rw [herase]
      exact Finset.notMem_erase j I.val
    · rw [← hJ]
      exact exteriorReplacement_reverse I.val j l hj hl
  · rintro ⟨hl, hj, hI⟩
    have hlmem : j ∈ exteriorReplacement J.val l j := by
      simp [exteriorReplacement]
    have herase : erase (exteriorReplacement J.val l j) j = erase J.val l :=
      Finset.erase_insert hj
    refine ⟨hI ▸ hlmem, ?_, ?_⟩
    · rw [← hI, herase]
      exact Finset.notMem_erase l J.val
    · rw [← hI]
      exact exteriorReplacement_reverse J.val l j hl hj

/-- Transposition commutes with the infinitesimal exterior replacement coefficient. -/
theorem exteriorReplacementTerm_transpose [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (I J : Set.powersetCard (Fin s) r) (j l : Fin s) :
    exteriorReplacementTerm A.transpose I J j l =
      exteriorReplacementTerm A J I l j := by
  unfold exteriorReplacementTerm
  by_cases h : j ∈ I.val ∧ l ∉ erase I.val j ∧ exteriorReplacement I.val j l = J.val
  · have h' := (exteriorReplacement_relation_symm I J j l).mp h
    rw [ite_eq_left h, ite_eq_left h']
    obtain ⟨hj, hl, hJ⟩ := h
    have hsign := exteriorReplacementSign_reverse I j l hj hl
    change exteriorReplacementSign (exteriorReplacement I.val j l) l j =
      exteriorReplacementSign I.val j l at hsign
    rw [hJ] at hsign
    simp only [Matrix.transpose_apply, hsign]
  · have h' : ¬(l ∈ J.val ∧ j ∉ erase J.val l ∧ exteriorReplacement J.val l j = I.val) :=
      fun h' => h ((exteriorReplacement_relation_symm I J j l).mpr h')
    rw [ite_eq_right h, ite_eq_right h']

/-- The infinitesimal matrix induced by `A` on canonical exterior coordinates. -/
@[expose] public def exteriorSystemMatrix [CommRing R] (A : Matrix (Fin s) (Fin s) R) :
    Matrix (Set.powersetCard (Fin s) r) (Set.powersetCard (Fin s) r) R :=
  fun I J ↦ ∑ j : Fin s, ∑ l : Fin s, exteriorReplacementTerm A I J j l

/-- The infinitesimal exterior-system construction commutes with transposition. -/
public theorem exteriorSystemMatrix_transpose [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) :
    exteriorSystemMatrix (r := r) A.transpose =
      (exteriorSystemMatrix (r := r) A).transpose := by
  ext I J
  unfold exteriorSystemMatrix
  simp_rw [exteriorReplacementTerm_transpose]
  rw [sum_comm]
  rfl

end TauCeti

end
