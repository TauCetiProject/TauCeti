/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.ColumnDiagram
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FullColumns
public import TauCeti.NumberTheory.NumberField.CMType.WeightJumps
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.WeylEquiv
import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic

/-!
# Column weights as Young diagrams

The weight `(κ, e)` with `κ τ h` columns of height `h` at the infinite place `τ` has the highest
weights of the column diagrams `YoungDiagram.columnDiagram n (κ τ)` twisted by `e`
(`TauCeti.columnEmbeddingWeight_eq_shift`). Hence its representation on Weyl modules
(`TauCeti.CMType.columnWeightRep`) is equivalent to the one on tableau coordinates
(`TauCeti.CMType.schurWeightRep`). Every family of diagrams `ν` with at most `n` rows is of this
form up to full columns: the weight `(ν, e)` is equivalent to the column weight of the column
multiplicities of `ν`, with `e` raised by the numbers of full columns. If the shifted sums
`-∑_{j < h < n} (κ h + 1)` of the column multiplicities at a place have no small relations, so do
`n` of the Hodge–Tate jumps of the column weight there.

## Main results

* `TauCeti.CMType.nonempty_equiv_schurWeightRep_columnWeightRep`: the two models of a column
  weight are equivalent.
* `TauCeti.CMType.nonempty_equiv_schurWeightRep_columnWeightRep_stripCol`: every weight with at
  most `n` rows is equivalent to a column weight.
* `TauCeti.CMType.exists_hasNoSmallRelations_mem_weightJumps`: free jumps of a column weight.

## Attribution

Adapted from `New.HasNoSmallRelations.exists_mem_jumps` and from the construction of the weights of
the seeds in `New.GaloisRep.exists_rep_of_free_weight`, in `src/Lib/GaloisRep/Main/SplitCase.lean`
of https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).
-/

public section

noncomputable section

open Finset NumberField YoungDiagram

namespace TauCeti

/-- The highest weights of `(κ, e)` are those of the column diagrams twisted by `e`. -/
theorem columnEmbeddingWeight_eq_shift {E : Type*} [Field E] (n : ℕ)
    (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) :
    columnEmbeddingWeight n κ e = fun τ ↦ (weightOfShape n (columnDiagram n (κ τ))).shift (e τ) :=
  EmbeddingWeight.ext fun τ p ↦ by
    rw [columnEmbeddingWeight_apply_coe, columnHighestWeight_def, DominantWeight.shift_apply,
      weightOfShape_apply, rowLen_columnDiagram]
    push_cast
    ring

namespace CMType

section Equiv

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n : ℕ}

omit [IsCMField E] in
/-- The Schur representation of the column diagrams is the coefficient representation of any
weight equal to their highest weights. -/
theorem nonempty_equiv_ofGL_prodSchurRep_coefficientRep {κ : InfinitePlace E → ℕ → ℕ}
    {e : InfinitePlace E → ℤ} [∀ τ, DecidableEq (BoundedSSYT n (columnDiagram n (κ τ)))]
    {a : EmbeddingWeight (InfinitePlace E) n}
    (ha : a = fun τ ↦ (weightOfShape n (columnDiagram n (κ τ))).shift (e τ)) :
    Nonempty ((Representation.ofGL (DualWeylModule.prodSchurRep (R := ℂ)
      (N := fun _ : InfinitePlace E ↦ n) (fun τ ↦ columnDiagram n (κ τ)) e)).Equiv
        a.coefficientRep) := by
  subst ha
  rw [EmbeddingWeight.coefficientRep_eq]
  exact DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep
    (fun _ : InfinitePlace E ↦ n) (fun τ ↦ columnDiagram n (κ τ)) e
    fun τ ↦ colLen_zero_columnDiagram_le n (κ τ)

/-- **The two models of a column weight.** The representation of weight `(κ, e)` on tableau
coordinates of the column diagrams is equivalent to the one on Weyl modules. -/
theorem nonempty_equiv_schurWeightRep_columnWeightRep (Φ : CMType E) {κ : InfinitePlace E → ℕ → ℕ}
    {e : InfinitePlace E → ℤ} [∀ τ, DecidableEq (BoundedSSYT n (columnDiagram n (κ τ)))] :
    Nonempty ((Φ.schurWeightRep n (fun τ ↦ columnDiagram n (κ τ)) e).Equiv
      (Φ.columnWeightRep n κ e)) := by
  obtain ⟨e₀⟩ := nonempty_equiv_ofGL_prodSchurRep_coefficientRep
    (columnEmbeddingWeight_eq_shift n κ e)
  refine ⟨.mk ((DualWeylModule.WeylCoord.toCoords _ _).trans e₀.toLinearEquiv) fun z ↦ ?_⟩
  ext ξ
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.trans_apply, DualWeylModule.WeylCoord.toCoords_apply,
    coords_schurWeightRep_apply, columnWeightRep_apply]
  have h := Representation.IntertwiningMap.isIntertwining _ _ e₀.toIntertwiningMap
    (fun τ ↦ Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ))
    ξ.coords
  rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at h
  exact h

/-- **Every weight with at most `n` rows is a column weight.** The representation of weight
`(ν, e)` is equivalent to the column weight of the column multiplicities of `ν`, with the
determinant powers raised by the numbers of full columns. -/
theorem nonempty_equiv_schurWeightRep_columnWeightRep_stripCol (Φ : CMType E)
    (ν : InfinitePlace E → YoungDiagram) (hν : ∀ τ, (ν τ).colLen 0 ≤ n)
    (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (ν τ))] :
    Nonempty ((Φ.schurWeightRep n ν e).Equiv
      (Φ.columnWeightRep n (fun τ ↦ (ν τ).stripCol) (fun τ ↦ e τ + (ν τ).rowLen (n - 1)))) := by
  classical
  obtain ⟨e₂⟩ := Φ.nonempty_equiv_schurWeightRep_columnWeightRep (n := n)
    (κ := fun τ ↦ (ν τ).stripCol) (e := fun τ ↦ e τ + (ν τ).rowLen (n - 1))
  exact ⟨(Φ.schurWeightRepFullColumnsEquiv e (fun τ ↦ colLen_zero_columnDiagram_le n _) hν
    fun τ _ hi ↦ (ν τ).rowLen_eq_rowLen_columnDiagram_add hi).trans e₂⟩

end Equiv

variable {E : Type*} [Field E]

/-- **Free jumps of a column weight.** Let `κ_h` be the column multiplicities of the weight
`(κ, e)` at the infinite place of `σ`. If the `n` integers `-∑_{j < h < n} (κ_h + 1)`, for `j < n`,
have no small relations up to `B`, then the jumps of the weight at `σ` contain `n` integers with no
small relations up to `B`. -/
theorem exists_hasNoSmallRelations_mem_weightJumps (Φ : CMType E) {n B : ℕ}
    (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) (σ : E →+* ℂ)
    (h_free : HasNoSmallRelations B fun j : Fin n ↦
      -((∑ h ∈ Ioo (j : ℕ) n, (κ (InfinitePlace.mk σ) h + 1) : ℕ) : ℤ)) :
    ∃ f : Fin n → ℤ, HasNoSmallRelations B f ∧
      ∀ i, f i ∈ Φ.weightJumps (columnEmbeddingWeight n κ e) σ := by
  -- The jumps are, up to a common sign and shift, the free integers of `h_free`.
  have h_sum (i : Fin n) :
      ((∑ h ∈ Ioo (i : ℕ) n, (κ (InfinitePlace.mk σ) h + 1) : ℕ) : ℤ) =
        ∑ h ∈ Ioo (i : ℕ) n, (κ (InfinitePlace.mk σ) h : ℤ) + (n - 1 - i) := by
    rw [sum_add_distrib, ← card_eq_sum_ones, Nat.card_Ioo]
    push_cast
    have := i.isLt
    omega
  by_cases hσ : σ ∈ Φ
  · refine ⟨_, h_free.const_add_zsmul (n - 1 - e (InfinitePlace.mk σ)) isUnit_one, fun i ↦ ?_⟩
    rw [Φ.mem_weightJumps_of_mem _ hσ]
    refine ⟨i, ?_⟩
    simp only [columnEmbeddingWeight_apply_coe, columnHighestWeight_def, h_sum]
    ring
  · refine ⟨_, h_free.const_add_zsmul (e (InfinitePlace.mk σ)) isUnit_one.neg, fun i ↦ ?_⟩
    rw [Φ.weightJumps_of_notMem _ hσ, DominantWeight.mem_hodgeMultiset]
    refine ⟨i, ?_⟩
    simp only [DominantWeight.hodgeShift_apply, columnEmbeddingWeight_apply_coe,
      columnHighestWeight_def, h_sum]
    ring

end CMType

end TauCeti
