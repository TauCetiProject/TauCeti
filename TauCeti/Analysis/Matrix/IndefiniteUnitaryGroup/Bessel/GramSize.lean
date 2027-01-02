/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GramSize.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SplitGram
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The size of scale `L` for the split form over `ℂ`

For the split form of `diag(1_κ, -1)` over `ℂ` with `ϱ` hyperbolic planes, whose rank is
`r = #κ + 2 ϱ + 1`, and a real scale `L ≥ r + 1`, the numbers of modulus at most `L ^ j` are the
numbers of size `j` of a size (`TauCeti.GramSize`): the split form is unitary and is its own
inverse, so its entries and those of its inverse have modulus at most `1`.

## Main definitions

* `TauCeti.complexGramSize L hL`: the size of scale `L`.

## Main results

* `TauCeti.mem_complexGramSize_ofSize`, `TauCeti.mem_complexGramSize_vecsOfSize`,
  `TauCeti.mem_complexGramSize_matsOfSize`: numbers, vectors and matrices of size `j` are those with
  entries of modulus at most `L ^ j`.
* `TauCeti.isCompact_complexGramSize_ofSize`, `TauCeti.isCompact_complexGramSize_matsOfSize`: the
  numbers and matrices of size `j` form compact sets.

## Attribution

The size at the complex place follows leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0, descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealPlaceGauge.lean`, declaration `New.Floors.RealPlaceSizes.gauge`.
-/

public section

open Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℝ}

/-- The size of scale `L` for the split form of `diag(1_κ, -1)` over `ℂ`: a number has size `j` if
its modulus is at most `L ^ j`. -/
noncomputable def complexGramSize (L : ℝ)
    (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) :
    GramSize (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) :=
  have h_gram (a b : BesselIndex ϱ κ) : ‖splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) a b‖ ≤ L :=
    (entry_norm_bound_of_unitary splitGram_middleGram_one_mem_unitary a b).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hL)
  .ofNorm L hL h_gram (by rwa [inv_splitGram_middleGram_one])

variable {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} {j : ℕ}

/-- A number has size `j` if its modulus is at most `L ^ j`. -/
@[simp]
theorem mem_complexGramSize_ofSize {c : ℂ} : c ∈ (complexGramSize L hL).ofSize j ↔ ‖c‖ ≤ L ^ j :=
  GramSize.mem_ofNorm_ofSize

/-- A vector has size `j` if its entries have modulus at most `L ^ j`. -/
@[simp]
theorem mem_complexGramSize_vecsOfSize {ν : Type*} {v : ν → ℂ} :
    v ∈ (complexGramSize L hL).vecsOfSize j ↔ ∀ k, ‖v k‖ ≤ L ^ j := by
  simp [GramSize.mem_vecsOfSize]

/-- A matrix has size `j` if its entries have modulus at most `L ^ j`. -/
@[simp]
theorem mem_complexGramSize_matsOfSize {ν ν' : Type*} {M : Matrix ν ν' ℂ} :
    M ∈ (complexGramSize L hL).matsOfSize j ↔ ∀ a b, ‖M a b‖ ≤ L ^ j := by
  simp [GramSize.mem_matsOfSize]

/-- The numbers of size `j` form a compact set. -/
theorem isCompact_complexGramSize_ofSize : IsCompact ((complexGramSize L hL).ofSize j) := by
  have h : (complexGramSize L hL).ofSize j = Metric.closedBall (0 : ℂ) (L ^ j) := by
    ext c
    simp
  exact h ▸ isCompact_closedBall _ _

/-- The matrices of size `j` form a compact set. -/
theorem isCompact_complexGramSize_matsOfSize {ν ν' : Type*} :
    IsCompact ((complexGramSize L hL).matsOfSize j : Set (Matrix ν ν' ℂ)) :=
  (complexGramSize L hL).isCompact_matsOfSize isCompact_complexGramSize_ofSize

end TauCeti
