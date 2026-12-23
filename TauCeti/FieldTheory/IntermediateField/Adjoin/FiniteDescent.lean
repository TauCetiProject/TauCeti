/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RingTheory.Polynomial.FiniteDescent

/-!
# Algebraic relations over `k(x)` descend to a finitely generated subfield of `k`

Let `K₀ → k → F` be field extensions and `x ∈ F`. An element `y ∈ F` algebraic over `k⟮x⟯` is a
root of a nonzero polynomial whose coefficients are quotients of polynomials in `x` with
coefficients in `k`. Only finitely many elements of `k` occur, so they generate a finitely
generated intermediate field `k₀` of `k / K₀`, and `y` is already algebraic over `L⟮x⟯` for every
intermediate field `L` of `k / K₀` containing `k₀`
(`TauCeti.exists_fg_forall_isAlgebraic_adjoin_simple`). Finitely many such elements descend
together.

This is the coefficient step in descending an algebraic function field over `k`, and the finitely
many functions on it one cares about, to a finitely generated field of constants.
-/

public section

open IntermediateField Polynomial
open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

variable (K₀ : Type*) [Field K₀] [Algebra K₀ k] in
/-- **Algebraic relations over `k(x)` descend to a finitely generated field of constants.** If
finitely many elements of `F` are algebraic over `k⟮x⟯`, then there is an intermediate field `k₀`
of `k / K₀`, finitely generated over `K₀`, such that they are algebraic over `L⟮x⟯` for every
intermediate field `L ⊇ k₀` of `k / K₀`. No hypothesis on `x` is needed. -/
theorem exists_fg_forall_isAlgebraic_adjoin_simple {x : F} {T : Set F} (hT : T.Finite)
    (halg : ∀ y ∈ T, IsAlgebraic k⟮x⟯ y) :
    ∃ k₀ : IntermediateField K₀ k, k₀.FG ∧
      ∀ L : IntermediateField K₀ k, k₀ ≤ L → ∀ y ∈ T, IsAlgebraic L⟮x⟯ y := by
  classical
  -- For each `y ∈ T`, a nonzero polynomial over `F` with coefficients in `k⟮x⟯` killing `y`,
  -- with each coefficient written as a quotient of polynomials in `x` over `k`.
  have hpoly (y : F) (hy : y ∈ T) : ∃ p : F[X], p ≠ 0 ∧ p.eval y = 0 ∧
      ∀ n, ∃ r s : k[X], p.coeff n = aeval x r / aeval x s := by
    obtain ⟨p, hp0, hpy⟩ := halg y hy
    refine ⟨p.map (algebraMap k⟮x⟯ F), (Polynomial.map_ne_zero_iff
      (algebraMap k⟮x⟯ F).injective).mpr hp0, by rwa [eval_map_algebraMap], fun n ↦ ?_⟩
    rw [coeff_map]
    exact (mem_adjoin_simple_iff k _).mp (p.coeff n).property
  choose! p hp0 hpy r s hrs using hpoly
  -- The numerators and denominators of all nonzero coefficients.
  let Q : Finset k[X] := hT.toFinset.biUnion fun y ↦
    ((p y).support.image (r y)) ∪ ((p y).support.image (s y))
  obtain ⟨k₀, hfg, hlifts⟩ := TauCeti.Polynomial.exists_intermediateField_fg_lifts_finset K₀ Q
  refine ⟨k₀, hfg, fun L hL y hy ↦ ?_⟩
  have hmem (q : k[X]) (hq : q ∈ Q) : aeval x q ∈ L⟮x⟯ := by
    obtain ⟨q', rfl⟩ := (mem_lifts q).mp (hlifts L hL q hq)
    rw [aeval_map_algebraMap]
    exact algebra_adjoin_le_adjoin L {x} (aeval_mem_adjoin_singleton L x)
  have hcoeff (n : ℕ) : (p y).coeff n ∈ L⟮x⟯ := by
    by_cases hn : n ∈ (p y).support
    · have hy' : y ∈ hT.toFinset := hT.mem_toFinset.mpr hy
      rw [hrs y hy n]
      exact div_mem
        (hmem _ (Finset.mem_biUnion.mpr
          ⟨y, hy', Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)⟩))
        (hmem _ (Finset.mem_biUnion.mpr
          ⟨y, hy', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)⟩))
    · rw [notMem_support_iff.mp hn]
      exact zero_mem _
  obtain ⟨q, hq⟩ := (mem_lifts _).mp <|
    (lifts_iff_coeff_lifts (f := algebraMap L⟮x⟯ F) (p y)).mpr fun n ↦ ⟨⟨_, hcoeff n⟩, rfl⟩
  refine ⟨q, fun h ↦ hp0 y hy (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  rw [← eval_map_algebraMap, hq, hpy y hy]

end TauCeti
