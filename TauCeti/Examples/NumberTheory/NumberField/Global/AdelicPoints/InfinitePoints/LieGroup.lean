/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.Geometry.Lie.SchwartzFunction.Basic
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup

/-!
# Examples of the real Lie group of infinite adelic points

* For a smooth affine group `G` over a number field `K`, the types of test functions and of
  Schwartz functions on a real Lie group apply to `G(K_∞)`, and the type of adelic test functions
  applies to `G(K_∞) × G(𝔸_{K,f})`.
* A test function on `G(K_∞)` pulls back to a smooth function along every curve in `G(K_∞)`
  with smooth coordinates.
* On the multiplicative group, `G(K_∞) = K_∞ˣ`, the coordinate at each infinite place is analytic.
-/

public section

open NumberField

open scoped ContDiff LaurentPolynomial Manifold NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

variable (K H : Type*) [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H]

/-- Test functions on `G(K_∞)`. -/
noncomputable example : Type _ :=
  LieTestFunction (infinitePointsModel K H) (InfinitePoints K H)

/-- Schwartz functions on `G(K_∞)`, relative to a height. -/
noncomputable example (h : GroupHeight (InfinitePoints K H)) : Type _ :=
  LieSchwartzFunction (infinitePointsModel K H) h

omit [Algebra.Smooth K H] in
/-- Adelic test functions on `G(K_∞) × G(𝔸_{K,f})`, for every affine group `G` of finite type over
`K`, in particular for a reductive group: `G` is smooth by Cartier's theorem. -/
noncomputable example [Algebra.FiniteType K H] : Type _ :=
  letI := HopfAlgebra.smooth_of_charZero K H
  AdelicTestFunction (infinitePointsModel K H) (InfinitePoints K H) (FiniteAdelicPoints (𝓞 K) K H)

variable {K H}

/-- A test function on `G(K_∞)` is smooth along every curve whose coordinates are smooth. -/
example (a : LieTestFunction (infinitePointsModel K H) (InfinitePoints K H))
    {c : ℝ → InfinitePoints K H} (hc : ∀ w h, ContDiff ℝ ∞ fun t ↦ c t h w) :
    ContDiff ℝ ∞ (a ∘ c) :=
  (a.contMDiff.comp (contMDiff_infinitePoints_iff_apply.2 fun w h ↦ (hc w h).contMDiff)).contDiff

/-- The coordinate at an infinite place is an analytic function on `𝔾ₘ(K_∞) = K_∞ˣ`. -/
example (w : InfinitePlace K) :
    letI := HopfAlgebra.smooth_of_charZero K K[T;T⁻¹]
    ContMDiff (infinitePointsModel K K[T;T⁻¹]) 𝓘(ℝ, w.Completion) ω
      fun x : InfinitePoints K K[T;T⁻¹] ↦ x (LaurentPolynomial.T 1) w :=
  letI := HopfAlgebra.smooth_of_charZero K K[T;T⁻¹]
  contMDiff_infinitePoints_apply w _

end TauCeti.AdelicPoints
