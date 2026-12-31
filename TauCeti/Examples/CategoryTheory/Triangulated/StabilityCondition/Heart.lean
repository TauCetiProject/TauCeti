/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.FiniteDimensionalVectorSpace

/-!
# Checks: pre-stability conditions and hearts

Let `k` be a division ring. On the bounded derived category of finite-dimensional `k`-vector spaces,
with the Euler characteristic as class map, the stability functions `-dim` and `i·dim` on the
standard heart are the cases `z = -1` and `z = i` of `TauCeti.HeartPair.finrankMul`. The two
pre-stability conditions have the same heart (`tStructure_finrankMul`) and different slicings
(`slicing_neg_one_ne_slicing_I`). A nonzero vector space in degree zero lies in `P(1)` for the first
(`slicing_P_one_singleFunctor`) and in `P(1/2)` for the second
(`slicing_P_one_half_singleFunctor`). So the heart determines a pre-stability condition only
together with `Z`.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.DerivedCategory.Bounded

namespace TauCeti.Examples.PreStabilityCondition

universe w w' u v

variable (k : Type u) [DivisionRing k] [HasDerivedCategory.{w'} (FGModuleCat.{v} k)]
  [EssentiallySmall.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k))]

/-- The t-structure of the pre-stability condition with central charge `n ↦ n z` is the standard
one, for every `z` with `0 < arg z`. -/
theorem tStructure_finrankMul (z : ℂ) (hz : 0 < z.arg) :
    (HeartPair.finrankMul.{w} k z hz).toPreStabilityCondition.slicing.tStructure 0 =
      (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded := by
  simp

/-- For `Z = -dim`, a vector space placed in degree zero lies in `P(1)`. -/
theorem slicing_P_one_singleFunctor (V : FGModuleCat.{v} k) :
    (HeartPair.finrankMul.{w} k (-1) (by simp [Real.pi_pos])).toPreStabilityCondition.slicing.P 1
      ((singleFunctor _ 0).obj V) := by
  simpa [Complex.arg_neg_one, Real.pi_ne_zero] using
    HeartPair.finrankMul_slicing_P_singleFunctor.{w} (z := -1) (hz := by simp [Real.pi_pos]) V

/-- For `Z = i·dim`, a vector space placed in degree zero lies in `P(1/2)`. -/
theorem slicing_P_one_half_singleFunctor (V : FGModuleCat.{v} k) :
    (HeartPair.finrankMul.{w} k Complex.I (by simp [Real.pi_pos])).toPreStabilityCondition.slicing.P
      (1 / 2) ((singleFunctor _ 0).obj V) := by
  have h := HeartPair.finrankMul_slicing_P_singleFunctor.{w} (z := Complex.I)
    (hz := by simp [Real.pi_pos]) V
  rwa [show Complex.I.arg / Real.pi = 1 / 2 by rw [Complex.arg_I]; field_simp] at h

/-- **The heart alone need not determine a pre-stability condition**: the stability functions
`-dim` and `i·dim` give pre-stability conditions with the same heart (`tStructure_finrankMul`) and
different slicings, when there is a nonzero vector space in the universe considered. -/
theorem slicing_neg_one_ne_slicing_I {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (HeartPair.finrankMul.{w} k (-1) (by simp [Real.pi_pos])).toPreStabilityCondition.slicing ≠
      (HeartPair.finrankMul.{w} k Complex.I
        (by simp [Real.pi_pos])).toPreStabilityCondition.slicing := fun h ↦ by
  have h₁ := slicing_P_one_singleFunctor.{w} k V
  rw [h] at h₁
  exact hV <| (_root_.DerivedCategory.singleFunctor _ 0).isZero_of_isZero_obj <|
    (ObjectProperty.ι _).map_isZero <| Slicing.isZero_of_lt _ (by norm_num) h₁
      (slicing_P_one_half_singleFunctor k V)

end TauCeti.Examples.PreStabilityCondition
