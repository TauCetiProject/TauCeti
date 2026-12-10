/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nakayama
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Relative

/-!
# Few generators from an approximate inverse over a valuation ring

Suppose a matrix admits a right inverse up to a scalar and a sufficiently small error. If
that approximate inverse and a split summand satisfy the same integral conditions, the
residue dimension of those conditions bounds how many generators must be added to the
image of the summand to capture the scalar multiple of the target.

The error here is measured by divisibility in a valuation ring; for norm-error forms of
approximate inverses see `TauCeti.Analysis.Matrix.ApproximateInverse`.

## Main results

* `Submodule.smul_top_le_of_le_sup_mul_smul_top`: for a finite module, `a • ⊤ ≤ N ⊔ (a * z) • ⊤`
  with `z` in the Jacobson radical implies `a • ⊤ ≤ N`.
* `Matrix.exists_finset_card_le_smul_top_le_sup_span`: the generator bound.

This is the generator bound used for the edge pairing in lsernau/grh-lean,
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`,
`New.exists_finset_card_le_smul_top_le_sup_span` (revision `72fead1`; Copyright 2026 Anthropic,
PBC; Apache 2.0).
Adapted from Tau Ceti PR #50400 by sqrt-of-2.
-/

public section

open IsLocalRing Module Submodule
open scoped Pointwise

namespace Submodule

/-- **Nakayama cancellation for scalar multiples.** For a finite module `M`, if `a • ⊤` lies in
`N` up to the smaller multiple `(a * z) • ⊤` with `z` in the Jacobson radical, then
`a • ⊤ ≤ N`. -/
theorem smul_top_le_of_le_sup_mul_smul_top {O M : Type*} [CommRing O]
    [AddCommGroup M] [Module O M] [Module.Finite O M] {N : Submodule O M} {a z : O}
    (hz : z ∈ Ring.jacobson O) (h : a • (⊤ : Submodule O M) ≤ N ⊔ (a * z) • ⊤) :
    a • (⊤ : Submodule O M) ≤ N := by
  refine le_of_le_smul_of_le_jacobson (I := Ring.jacobson O)
    ((Module.Finite.fg_top : (⊤ : Submodule O M).FG).map _) le_rfl
    (h.trans (sup_le_sup_left (fun _ hw ↦ ?_) _))
  obtain ⟨w, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hw
  rw [mul_comm, mul_smul]
  exact smul_mem_smul hz (smul_mem_pointwise_smul _ _ _ trivial)

end Submodule

namespace Matrix

variable {O ι κ : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
  [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [ValuationRing O] [IsDomain O] in
/-- The selected Smith columns whose factors divide the error scalar occupy independent
residue directions alongside the columns of the original split inclusion. -/
private theorem card_add_card_smith_le [IsLocalRing O] [DecidableEq κ]
    {Q : Matrix κ ι O} {L : Matrix ι κ O}
    (hL : L * Q = 1) (U : GL κ O) (d : κ → O) (u : O) (J : Finset κ)
    (hJ : ∀ j ∈ J, d j ∣ u)
    {C : Submodule O (κ → O)} {S : Submodule (ResidueField O) (κ → ResidueField O)}
    (hQ : Q.mulVecLin.range ≤ C) (hcol : ∀ j ∈ J, d j • (U : Matrix κ κ O).col j ∈ C)
    (hker : ∀ j ∈ J, L *ᵥ (U : Matrix κ κ O).col j = 0)
    (hS : ∀ v : κ → O, u • v ∈ C → (fun i ↦ residue O (v i)) ∈ S) :
    Fintype.card ι + J.card ≤ finrank (ResidueField O) S := by
  classical
  let Qbar := Q.map (residue O)
  let Lbar := L.map (residue O)
  let Ubar := (U : Matrix κ κ O).map (residue O)
  have hLQ : Lbar * Qbar = 1 := by
    simpa only [Qbar, Lbar, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (·.map (residue O)) hL
  have hLU (j : J) : Lbar *ᵥ Ubar.col j = 0 := by
    funext i
    exact ((residue O).map_mulVec L ((U : Matrix κ κ O).col j) i).symm.trans
      (by simp [hker j j.property])
  let v : ι ⊕ J → κ → ResidueField O := Sum.elim Qbar.col fun j : J ↦ Ubar.col j
  have hQli : LinearIndependent (ResidueField O) Qbar.col := by
    rw [← mulVec_injective_iff]
    exact Function.LeftInverse.injective (fun w ↦ by rw [mulVec_mulVec, hLQ, one_mulVec] :
      Function.LeftInverse Lbar.mulVec Qbar.mulVec)
  have hUli : LinearIndependent (ResidueField O) Ubar.col :=
    linearIndependent_col_iff_isUnit.mpr (U.isUnit.map (RingHom.mapMatrix (residue O)))
  have hli : LinearIndependent (ResidueField O) v := by
    apply linearIndependent_sum.mpr
    refine ⟨hQli, hUli.comp _ Subtype.val_injective, disjoint_iff_inf_le.mpr ?_⟩
    rintro x ⟨hxQ, hxU⟩
    have hsU : span (ResidueField O) (Set.range fun j : J ↦ Ubar.col j) ≤ Lbar.mulVecLin.ker :=
      span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hLU j)
    have hzero : Lbar.mulVecLin x = 0 := hsU hxU
    dsimp only [v, Function.comp_def, Sum.elim_inl] at hxQ
    rw [← range_mulVecLin] at hxQ
    obtain ⟨w, rfl⟩ := hxQ
    have hw : w = 0 := by simpa [mulVec_mulVec, hLQ] using hzero
    simp [hw]
  have hv (j : ι ⊕ J) : v j ∈ S := by
    cases j with
    | inl j =>
      exact hS _ (C.smul_mem u (hQ ⟨Pi.single j 1, mulVec_single_one Q j⟩))
    | inr j =>
      obtain ⟨z, hz⟩ := hJ j j.property
      apply hS
      rw [hz, mul_comm, mul_smul]
      exact C.smul_mem _ (hcol j j.property)
  have hdim := Submodule.finrank_mono (span_le.mpr (Set.range_subset_iff.mpr hv))
  rwa [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_coe] at hdim

/-- If `A * B` agrees with `a • 1` modulo `u`, where `u` is `a` times an element of the
maximal ideal, the image of `A * Q` can be enlarged to contain `a • ⊤` with at most
`dim S - card ι` further generators. Here `Q` is split, its image and the image of `B` lie
in `C`, and `S` contains the reductions of all vectors carried into `C` by `u`. -/
theorem exists_finset_card_le_smul_top_le_sup_span {A L : Matrix ι κ O} {Q B : Matrix κ ι O}
    {a u : O} {C : Submodule O (κ → O)} {S : Submodule (ResidueField O) (κ → ResidueField O)}
    (hL : L * Q = 1) (hu : ∃ z ∈ maximalIdeal O, u = a * z)
    (hAB : ∀ i j, u ∣ (A * B - a • (1 : Matrix ι ι O)) i j)
    (hQ : Q.mulVecLin.range ≤ C) (hB : B.mulVecLin.range ≤ C)
    (hS : ∀ v : κ → O, u • v ∈ C → (fun i ↦ residue O (v i)) ∈ S) :
    ∃ s : Finset (ι → O),
      Fintype.card ι + s.card ≤ finrank (ResidueField O) S ∧
      a • (⊤ : Submodule O (ι → O)) ≤ (A * Q).mulVecLin.range ⊔ span O (s : Set (ι → O)) := by
  classical
  obtain ⟨U, d, hker, hspan⟩ := exists_range_sup_range_eq_range_sup_span_smul_col (B := B) hL
  let J := Finset.univ.filter fun j ↦ d j ≠ 0 ∧ d j ∣ u
  let s := J.image fun j ↦ A *ᵥ (U : Matrix κ κ O).col j
  have hcol (j) : d j • (U : Matrix κ κ O).col j ∈ C :=
    (hspan.ge.trans (sup_le hQ hB)) (mem_sup_right (subset_span ⟨j, rfl⟩))
  have hcount := card_add_card_smith_le hL U d u J (fun _ hj ↦ (Finset.mem_filter.mp hj).2.2)
    hQ (fun j _ ↦ hcol j) (fun j hj ↦ hker j (Finset.mem_filter.mp hj).2.1) hS
  refine ⟨s, (Nat.add_le_add_left Finset.card_image_le _).trans hcount, ?_⟩
  let G := (A * Q).mulVecLin.range ⊔ span O (s : Set (ι → O))
  -- The omitted columns vanish modulo `u`; the selected ones are paid for by the residue count.
  have hmap : (Q.mulVecLin.range ⊔ B.mulVecLin.range).map A.mulVecLin ≤ G ⊔ u • ⊤ := by
    rw [hspan, Submodule.map_sup]
    refine sup_le ?_ ((map_span_le _ _ _).mpr ?_)
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact mem_sup_left (mem_sup_left ⟨v, by simp [mulVec_mulVec]⟩)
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
  choose c hc using hAB
  have hE : A * B - a • (1 : Matrix ι ι O) = u • of c := ext hc
  obtain ⟨z, hz, rfl⟩ := hu
  refine smul_top_le_of_le_sup_mul_smul_top ((ringJacobson_eq_maximalIdeal O).ge hz)
    fun _ hv ↦ ?_
  obtain ⟨v, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hv
  have hABv : A *ᵥ (B *ᵥ v) ∈ G ⊔ (a * z) • ⊤ :=
    hmap (mem_map.mpr ⟨B *ᵥ v, mem_sup_right ⟨v, rfl⟩, rfl⟩)
  have hEq : A *ᵥ (B *ᵥ v) - a • v = (a * z) • (of c *ᵥ v) := by
    simpa only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] using
      congrArg (· *ᵥ v) hE
  rw [← sub_sub_cancel (A *ᵥ (B *ᵥ v)) (a • v), hEq]
  exact sub_mem hABv (mem_sup_right (smul_mem_pointwise_smul _ _ _ trivial))

end Matrix
