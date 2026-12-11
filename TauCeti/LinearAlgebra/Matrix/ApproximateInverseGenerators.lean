/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Finiteness.Nakayama.SMul
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Dual.RowRank
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Relative

/-!
# Few generators from an approximate inverse over a valuation ring

Suppose a matrix admits a right inverse up to a scalar and a sufficiently small error, and that
the images of the approximate inverse and of a split summand lie in a common submodule `C`. Let
`S` be a residue subspace containing the reduction of every `v` with `u • v ∈ C`, where `u` is
the error scalar. Then `dim S` bounds how many generators must be added to the image of the
summand to capture the scalar multiple of the target.

The error here is measured by divisibility in a valuation ring; for norm-error forms of
approximate inverses see `TauCeti.Analysis.Matrix.ApproximateInverse`.

## Main results

* `Matrix.exists_finset_card_add_card_le_finrank_and_smul_top_le_sup_span`: the generator bound.

This is the generator bound used for the edge pairing in lsernau/grh-lean,
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`,
`New.exists_finset_card_le_smul_top_le_sup_span` (revision `72fead1`; Copyright 2026 Anthropic,
PBC; Apache 2.0).
Adapted from Tau Ceti PR #50400 by sqrt-of-2.
-/

public section

open IsLocalRing Module Submodule
open scoped Pointwise

namespace Matrix

variable {O ι κ : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
  [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [IsDomain O] [ValuationRing O] in
/-- If `A * B ≡ a • 1` modulo `a * z` with `z` in the maximal ideal, and the image of `A * B`
lies in `G ⊔ (a * z) • ⊤`, then `a • ⊤ ≤ G`, by Nakayama's lemma. -/
private theorem smul_top_le_of_range_mul_le [IsLocalRing O] (A : Matrix ι κ O)
    {B : Matrix κ ι O} {a z : O} (hz : z ∈ maximalIdeal O) {G : Submodule O (ι → O)}
    (hAB : ∀ i j, a * z ∣ (A * B - a • (1 : Matrix ι ι O)) i j)
    (hG : (A * B).mulVecLin.range ≤ G ⊔ (a * z) • ⊤) :
    a • (⊤ : Submodule O (ι → O)) ≤ G := by
  choose c hc using hAB
  have hE : A * B - a • (1 : Matrix ι ι O) = (a * z) • of c := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact hc i j
  have hfg : (a • (⊤ : Submodule O (ι → O))).FG := by
    rw [Submodule.pointwise_smul_def]
    exact Module.Finite.fg_top.map _
  refine G.smul_top_le_of_le_sup_mul_smul_top hfg ((ringJacobson_eq_maximalIdeal O).ge hz)
    fun _ hv ↦ ?_
  obtain ⟨v, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hv
  have hABv : A *ᵥ (B *ᵥ v) ∈ G ⊔ (a * z) • ⊤ := by
    rw [mulVec_mulVec]
    exact hG (LinearMap.mem_range_self _ v)
  have hEq : A *ᵥ (B *ᵥ v) - a • v = (a * z) • (of c *ᵥ v) := by
    simpa only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] using
      congrArg (· *ᵥ v) hE
  rw [← sub_sub_cancel (A *ᵥ (B *ᵥ v)) (a • v), hEq]
  exact sub_mem hABv (mem_sup_right (smul_mem_pointwise_smul _ _ _ trivial))

/-- If `A * B` agrees with `a • 1` modulo `u`, where `u` is `a` times an element of the
maximal ideal, the image of `A * Q` can be enlarged to contain `a • ⊤` with at most
`dim S - card ι` further generators. Here `Q` is split, its image and the image of `B` lie
in `C`, and `S` contains the reductions of all vectors carried into `C` by `u`. -/
theorem exists_finset_card_add_card_le_finrank_and_smul_top_le_sup_span (A : Matrix ι κ O)
    {L : Matrix ι κ O} {Q B : Matrix κ ι O}
    {a u : O} {C : Submodule O (κ → O)} {S : Submodule (ResidueField O) (κ → ResidueField O)}
    (hL : L * Q = 1) (hu : ∃ z ∈ maximalIdeal O, u = a * z)
    (hAB : ∀ i j, u ∣ (A * B - a • (1 : Matrix ι ι O)) i j)
    (hQ : Q.mulVecLin.range ≤ C) (hB : B.mulVecLin.range ≤ C)
    (hS : ∀ v : κ → O, u • v ∈ C → (fun i ↦ residue O (v i)) ∈ S) :
    ∃ s : Finset (ι → O),
      Fintype.card ι + s.card ≤ finrank (ResidueField O) S ∧
      a • (⊤ : Submodule O (ι → O)) ≤ (A * Q).mulVecLin.range ⊔ span O (s : Set (ι → O)) := by
  classical
  obtain ⟨U, d, hker, hspan⟩ := Q.exists_range_sup_range_eq_range_sup_span_smul_col (B := B) hL
  let J := Finset.univ.filter fun j ↦ d j ≠ 0 ∧ d j ∣ u
  let s := J.image fun j ↦ A *ᵥ (U : Matrix κ κ O).col j
  have hcol (j) : d j • (U : Matrix κ κ O).col j ∈ C :=
    (hspan.ge.trans (sup_le hQ hB)) (mem_sup_right (subset_span ⟨j, rfl⟩))
  -- The reductions of the columns of `Q` and of the selected columns of `U` lie in `S`.
  have hQS (i : ι) : (fun k ↦ residue O (Q k i)) ∈ S :=
    hS _ (C.smul_mem u (hQ (Q.col_mem_range_mulVecLin i)))
  have hUS (j) (hj : j ∈ J) : (fun k ↦ residue O ((U : Matrix κ κ O) k j)) ∈ S := by
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hj).2.2
    apply hS
    rw [hz, mul_comm, mul_smul]
    exact C.smul_mem _ (hcol j)
  -- Count with a single block, reindexing `κ` as `Unit × κ`.
  let e : κ ≃ Unit × κ := (Equiv.punitProd κ).symm
  have hcount : Fintype.card ι + J.card ≤ finrank (ResidueField O) S := by
    simpa using (Q.reindex e (.refl ι)).card_add_card_le_mul_finrank_of_left_inv (residue O)
      (R := L.reindex (.refl ι) e) (U := GeneralLinearGroup.reindex O e U)
      (J := J.map e.toEmbedding) (S := S) (by simp [submatrix_mul_equiv, hL])
      (Finset.forall_mem_map.mpr fun j hj ↦ by
        rw [reindex_apply, submatrix_mulVec_equiv]
        exact funext fun _ ↦ congrFun (hker j (Finset.mem_filter.mp hj).2.1) _)
      (by simpa [e] using hQS) (by simpa [e] using hUS)
  refine ⟨s, (Nat.add_le_add_left Finset.card_image_le _).trans hcount, ?_⟩
  let G := (A * Q).mulVecLin.range ⊔ span O (s : Set (ι → O))
  -- The omitted columns vanish modulo `u`; the selected ones are paid for by the residue count.
  have hmap : (Q.mulVecLin.range ⊔ B.mulVecLin.range).map A.mulVecLin ≤ G ⊔ u • ⊤ := by
    rw [hspan, Submodule.map_sup]
    refine sup_le ?_ ((map_span_le _ _ _).mpr ?_)
    · rw [← LinearMap.range_comp, ← mulVecLin_mul]
      exact le_sup_left.trans le_sup_left
    rintro _ ⟨j, rfl⟩
    rw [map_smul, mulVecLin_apply]
    by_cases hj : j ∈ J
    · exact mem_sup_left (smul_mem _ _ (mem_sup_right (subset_span (Finset.mem_image_of_mem _ hj))))
    · have hd : u ∣ d j := by
        rcases eq_or_ne (d j) 0 with hz | hz
        · simp [hz]
        · exact (ValuationRing.dvd_total u (d j)).resolve_right fun h ↦ hj (by simp [J, hz, h])
      obtain ⟨z, hz⟩ := hd
      rw [hz, mul_smul]
      exact mem_sup_right (smul_mem_pointwise_smul _ _ _ trivial)
  obtain ⟨z, hz, rfl⟩ := hu
  refine A.smul_top_le_of_range_mul_le hz hAB ?_
  rw [mulVecLin_mul, LinearMap.range_comp]
  exact (Submodule.map_mono le_sup_right).trans hmap

end Matrix
