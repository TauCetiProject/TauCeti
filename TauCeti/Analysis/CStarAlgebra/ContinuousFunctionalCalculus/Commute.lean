/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Commutation of real continuous functional calculi

If two elements `a` and `b` of an algebra with a real continuous functional calculus commute, then
`cfc f a` and `cfc g b` commute for arbitrary real functions `f` and `g`
(`Commute.cfc_real_cfc_real`). Consequently, applying real functions pointwise preserves pairwise
commutation of any indexed family (`TauCeti.pairwise_commute_cfc_real`).
-/

public section

open Function

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [TopologicalSpace A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [IsTopologicalRing A] [T2Space A]

/-- If `a` and `b` commute, then `cfc f a` and `cfc g b` commute for any real functions `f` and
`g`. -/
theorem Commute.cfc_real_cfc_real {a b : A} (h : Commute a b) (f g : ℝ → ℝ) :
    Commute (cfc f a) (cfc g b) :=
  ((h.cfc_real f).symm.cfc_real g).symm

/-- Applying real functions pointwise preserves pairwise commutation under the real continuous
functional calculus. -/
theorem TauCeti.pairwise_commute_cfc_real {ι : Type*} {s : Set ι} {a : ι → A}
    (hC : s.Pairwise (Commute on a)) (f : ι → ℝ → ℝ) :
    s.Pairwise (Commute on fun i ↦ cfc (f i) (a i)) :=
  fun _ hi _ hj hij ↦ (hC hi hj hij).cfc_real_cfc_real _ _
