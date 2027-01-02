/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GramSize.Lengths
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SplitGram
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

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
  `TauCeti.mem_complexGramSize_matsOfSize`, `TauCeti.isHead_complexGramSize_iff`: numbers, vectors,
  matrices and heads for `complexGramSize L hL` characterized by entrywise modulus bounds.
* `TauCeti.isCompact_complexGramSize_ofSize`, `TauCeti.isCompact_complexGramSize_matsOfSize`,
  `TauCeti.isCompact_mem_complexGramSize_matsOfSize`: the numbers, matrices and unitary group
  elements of size `j` form compact sets.
* `TauCeti.eventually_isHead_complexGramSize`: strict modulus bounds up to `j` make every nearby
  sequence a head of length `j`.

## Attribution

The size at the complex place follows leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0, descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealPlaceGauge.lean`, declaration `New.Floors.RealPlaceSizes.gauge`.
-/

public section

open Matrix Topology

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

/-- A sequence `r` is a head of length `j` for `TauCeti.complexGramSize L hL` iff its inverse
partial products up to `j` have modulus at most `L`. -/
@[simp]
theorem isHead_complexGramSize_iff {r : ℕ → ℂˣ} :
    (complexGramSize L hL).IsHead j r ↔
      ∀ i ≤ j, ‖(((∏ a ∈ Finset.range i, r a)⁻¹ : ℂˣ) : ℂ)‖ ≤ L := by
  simp [GramSize.isHead_iff]

/-- The set of unitary group elements whose matrix has size `j` for `TauCeti.complexGramSize` is
compact. -/
theorem isCompact_mem_complexGramSize_matsOfSize :
    IsCompact {y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) |
      ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (complexGramSize L hL).matsOfSize j} :=
  (unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) isUnit_one))).isCompact_preimage
    isCompact_complexGramSize_matsOfSize

/-- If the inverse partial products of `p` up to `j` have modulus strictly below `L`, then every
sequence in a neighborhood of `p` is a head of length `j` for `TauCeti.complexGramSize L hL`. -/
theorem eventually_isHead_complexGramSize {p : ℕ → ℂˣ}
    (hp_lt : ∀ i ≤ j, ‖(((∏ a ∈ Finset.range i, p a)⁻¹ : ℂˣ) : ℂ)‖ < L) :
    ∀ᶠ c in 𝓝 p, (complexGramSize L hL).IsHead j c := by
  simp_rw [isHead_complexGramSize_iff]
  refine (Set.finite_Iic j).eventually_all.2 fun i hi ↦ ?_
  have h_val : Continuous fun c : ℕ → ℂˣ ↦ (((∏ a ∈ Finset.range i, c a)⁻¹ : ℂˣ) : ℂ) := by
    simp_rw [Units.val_inv_eq_inv_val]
    refine Continuous.inv₀ ?_ fun c ↦ (∏ a ∈ Finset.range i, c a).ne_zero
    have h_prod : (fun c : ℕ → ℂˣ ↦ ((∏ a ∈ Finset.range i, c a : ℂˣ) : ℂ)) =
        fun c ↦ ∏ a ∈ Finset.range i, (c a : ℂ) := funext fun c ↦ by
      simp
    rw [h_prod]
    fun_prop
  exact (h_val.norm.continuousAt.eventually_lt continuousAt_const (hp_lt i hi)).mono
    fun c hc ↦ hc.le

end TauCeti
