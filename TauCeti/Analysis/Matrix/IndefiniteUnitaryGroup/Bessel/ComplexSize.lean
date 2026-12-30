/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.GramSize.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The norm-based `GramSize` at the complex place

Let `J = TauCeti.splitGram ϱ (TauCeti.middleGram (κ := κ) (1 : ℂ))` be the split form with middle
block `diag(1_κ, -1)` over `ℂ`. For any real scale `L ≥ #(BesselIndex ϱ κ) + 1`, this file defines
the norm-based size `TauCeti.complexSize L hL : GramSize J`, in which a number has size `j` when
its modulus is at most `L ^ j`, together with its vector and matrix membership characterizations,
its operator-norm bound at size `1`, and the compactness of the bounded-size subsets of
`unitaryGroupOf J`.

## Main definitions

* `TauCeti.complexSize L hL`: the norm-based `GramSize` of scale `L` on `J`.

## Main results

* `TauCeti.ofSize_complexSize`, `TauCeti.mem_complexSize_ofSize`,
  `TauCeti.mem_vecsOfSize_complexSize`, `TauCeti.mem_matsOfSize_complexSize`: membership
  characterizations for numbers, vectors, and matrices.
* `TauCeti.mem_matsOfSize_complexSize_one_of_norm_le`: a matrix of `ℓ²` operator norm at most `ρ`
  has size `1` for any scale `L ≥ ρ`.
* `TauCeti.isCompact_ofSize_complexSize`: the numbers of size `j` form a compact set.
* `TauCeti.isCompact_setOf_mem_matsOfSize_complexSize`: elements of `unitaryGroupOf J` whose
  matrices have size `j` form a compact set.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The split form with middle block `diag(1_κ, -1)` over `ℂ`. -/
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))

/-- The norm-based `GramSize` on `J` of scale `L`: a number has size `j` when its modulus is at
most `L ^ j`. -/
noncomputable def complexSize (L : ℝ) (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) :
    GramSize J :=
  have h_gram (a b : BesselIndex ϱ κ) : ‖J a b‖ ≤ L :=
    (entry_norm_bound_of_unitary splitGram_middleGram_one_mem_unitary a b).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hL)
  .ofNorm L hL h_gram (by rwa [inv_splitGram_middleGram_one])

/-- A number has size `j` for `complexSize L hL` if and only if its modulus is at most `L ^ j`. -/
theorem ofSize_complexSize {L : ℝ} (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) (j : ℕ) :
    (complexSize L hL).ofSize j = {c : ℂ | ‖c‖ ≤ L ^ j} := by
  ext c
  exact GramSize.mem_ofNorm_ofSize

/-- Scalar membership characterization for `complexSize L hL`. -/
@[simp]
theorem mem_complexSize_ofSize {L : ℝ} {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L}
    {j : ℕ} {c : ℂ} :
    c ∈ (complexSize L hL).ofSize j ↔ ‖c‖ ≤ L ^ j := by
  rw [ofSize_complexSize, Set.mem_ofPred_eq]

/-- A vector has size `j` for `complexSize L hL` if and only if all its entries have modulus at
most `L ^ j`. -/
theorem mem_vecsOfSize_complexSize {L : ℝ} {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L}
    {j : ℕ} {ν : Type*} {v : ν → ℂ} :
    v ∈ (complexSize L hL).vecsOfSize j ↔ ∀ k, ‖v k‖ ≤ L ^ j := by
  simp [GramSize.mem_vecsOfSize, ofSize_complexSize]

/-- A matrix has size `j` for `complexSize L hL` if and only if all its entries have modulus at
most `L ^ j`. -/
theorem mem_matsOfSize_complexSize {L : ℝ} {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L}
    {j : ℕ} {ν ν' : Type*} {M : Matrix ν ν' ℂ} :
    M ∈ (complexSize L hL).matsOfSize j ↔ ∀ a b, ‖M a b‖ ≤ L ^ j := by
  simp [GramSize.mem_matsOfSize, ofSize_complexSize]

/-- A matrix of `ℓ²` operator norm at most `ρ` has size `1` for `complexSize L hL` whenever
`ρ ≤ L`. -/
theorem mem_matsOfSize_complexSize_one_of_norm_le {L ρ : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} (hρ : ρ ≤ L) {ν ν' : Type*}
    [Fintype ν] [Fintype ν'] [DecidableEq ν'] {M : Matrix ν ν' ℂ}
    (hM : ‖M‖ ≤ ρ) :
    M ∈ (complexSize L hL).matsOfSize 1 := by
  rw [mem_matsOfSize_complexSize, pow_one]
  exact fun a b ↦ (norm_apply_le_l2_opNorm M a b).trans (hM.trans hρ)

/-- The numbers of size `j` for `complexSize L hL` form a compact set. -/
theorem isCompact_ofSize_complexSize {L : ℝ} {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L}
    (j : ℕ) : IsCompact ((complexSize L hL).ofSize j) := by
  have h : (complexSize L hL).ofSize j = Metric.closedBall 0 (L ^ j) := by
    ext c
    simp
  exact h ▸ isCompact_closedBall _ _

/-- Elements of `unitaryGroupOf J` whose matrices have size `j` for `complexSize L hL` form a
compact set. -/
theorem isCompact_setOf_mem_matsOfSize_complexSize {L : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} (j : ℕ) :
    IsCompact {y : unitaryGroupOf J |
      ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (complexSize L hL).matsOfSize j} := by
  have h_emb := unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (isUnit_one (M := ℂ))))
  refine h_emb.isCompact_preimage ?_
  have h_eq : ((complexSize L hL).matsOfSize j :
      Set (Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      ((complexSize L hL).ofSize j).matrix :=
    Set.ext fun _ ↦ (complexSize L hL).mem_matsOfSize.trans Set.mem_matrix.symm
  exact h_eq ▸ (isCompact_ofSize_complexSize j).matrix

end TauCeti
