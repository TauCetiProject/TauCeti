/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Flow.SetFlowOut
public import TauCeti.Geometry.Symplectic.Liouville.RelativeSkeleton
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# The plane with equally spaced stops

The power map `z ↦ z ^ k` multiplies radial flow time by `k`. For positive `k`, the
preimage of a unit direction `a` gives `k` equally spaced stops on the unit circle.
Their relative skeleton is the inverse image of the closed ray through `a`, including
the origin. Taking `a = 1` places the stops at the roots of unity.

This computes the plane example of WrappedFukayaCategoriesDictionary §§4.1–4.2.
-/

public section

open Set Polynomial
open scoped Manifold

namespace TauCeti

/-- Radial saturation commutes with pullback along a positive power map. -/
theorem flowOut_dilation_preimage_pow (c : ℝ) {k : ℕ} (hk : k ≠ 0) (s : Set ℂ) :
    flowOut (I := 𝓘(ℝ, ℂ)) (fun z : ℂ ↦ c • z) ((· ^ k) ⁻¹' s) =
      (· ^ k) ⁻¹' flowOut (I := 𝓘(ℝ, ℂ)) (fun z : ℂ ↦ c • z) s := by
  ext z
  have h (t : ℝ) :
      (Real.exp (c * t) • z) ^ k = Real.exp (c * (k * t)) • z ^ k := by
    rw [Complex.real_smul, Complex.real_smul, mul_pow, ← Complex.ofReal_pow,
      ← Real.exp_natCast_mul, mul_left_comm]
  have aux (x : ℂ) (V : Set ℂ) := mem_flowOut (I := 𝓘(ℝ, ℂ))
    (Z := fun y : ℂ ↦ c • y) (V := V) (x := x)
  refine (aux z ((· ^ k) ⁻¹' s)).trans (Iff.trans ?_ (aux (z ^ k) s).symm)
  simp only [mem_preimage, flowOf_dilation, h]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨k * t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t / k, ?_⟩⟩
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]

/-- The relative skeleton of the plane stopped at the `k`th roots of `a`
consists of the rays on which the `k`th power lies on the ray through `a`. -/
theorem relativeLiouvilleSkeleton_dilation_nthRootsFinset {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : k ≠ 0) (a : ℂ) :
    relativeLiouvilleSkeleton (I := 𝓘(ℝ, ℂ)) (fun z : ℂ ↦ c • z)
      (nthRootsFinset k a : Set ℂ) = (· ^ k) ⁻¹' halfLine 0 a := by
  have hs : (nthRootsFinset k a : Set ℂ) = (· ^ k) ⁻¹' {a} :=
    nthRootsFinset_toSet (Nat.pos_of_ne_zero hk) a
  rw [hs, ← relativeLiouvilleSkeleton_dilation_singleton hc]
  ext z
  have aux (x : ℂ) (V : Set ℂ) :
      x ∈ relativeLiouvilleSkeleton (I := 𝓘(ℝ, ℂ)) (fun y : ℂ ↦ c • y) V ↔
        x = 0 ∨ x ∈ flowOut (I := 𝓘(ℝ, ℂ)) (fun y : ℂ ↦ c • y) V := by
    refine (mem_relativeLiouvilleSkeleton (I := 𝓘(ℝ, ℂ)) (Z := fun y : ℂ ↦ c • y)
      (F := V) (x := x)).trans ?_
    rw [liouvilleSkeleton_dilation hc]
    exact or_congr Iff.rfl (mem_flowOut (I := 𝓘(ℝ, ℂ))
      (Z := fun y : ℂ ↦ c • y) (V := V) (x := x)).symm
  refine (aux z ((· ^ k) ⁻¹' {a})).trans (Iff.trans ?_ (aux (z ^ k) {a}).symm)
  rw [flowOut_dilation_preimage_pow c hk, pow_eq_zero_iff hk]
  rfl

end TauCeti
