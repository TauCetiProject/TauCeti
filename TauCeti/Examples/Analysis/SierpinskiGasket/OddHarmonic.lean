/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Symmetry.Harmonic

/-!
# Odd harmonic functions on the Sierpiński gasket

The reflection of the plane in the perpendicular bisector of the side joining `p₁` and `p₂` maps
the gasket `K` onto itself and exchanges `p₁` and `p₂`. A harmonic function `f` continuous on `K`
is odd on `K` under this reflection exactly when its corner values are `(0, b, -b)` for some `b`
(`forall_apply_reflection_eq_neg_iff`); the corner values `(0, 1, -1)` give the basic example
(`apply_reflection_eq_neg`). Such a function, for any `b`, vanishes at all points of `K` on the axis
of the reflection (`apply_eq_zero_of_mem_perpBisector`), among them `p₀` and the midpoint of the
opposite side. By `exists_isHarmonic` and `IsHarmonic.eqOn_of_isAttractor` there is, up to its
values off `K`, exactly one harmonic function continuous on `K` with given corner values.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Theorem 4.7.
-/

public section

open EuclideanGeometry AffineSubspace

namespace TauCeti.Examples.SierpinskiGasketOddHarmonic

open SierpinskiGasket

variable {f : Plane → ℝ} {K : Set Plane}

/-- **Odd harmonic functions.** A harmonic function continuous on the gasket is odd there under
the reflection exchanging `p₁` and `p₂` exactly when it vanishes at `p₀` and has opposite values at
`p₁` and `p₂`. -/
theorem forall_apply_reflection_eq_neg_iff (hK : sierpinskiIFS.IsAttractor K) (hf : IsHarmonic f)
    (hc : ContinuousOn f K) :
    (∀ x ∈ K, f (reflection (perpBisector (corner 1) (corner 2)) x) = -f x) ↔
      f (corner 0) = 0 ∧ f (corner 2) = -f (corner 1) := by
  have h := hf.eqOn_comp_affineMap_iff hK (isHarmonic_neg_iff.2 hf) hc hc.neg
    (σ := (reflection (perpBisector (corner 1) (corner 2))).toAffineEquiv.toAffineMap)
    (reflection_perpBisector_corner 1 2)
  refine h.trans ⟨fun h ↦ ?_, fun ⟨h₀, h₂⟩ i ↦ ?_⟩
  · have h₀ := h 0
    have h₁ := h 1
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h₀
    rw [Equiv.swap_apply_left] at h₁
    exact ⟨self_eq_neg.1 h₀, h₁⟩
  · rw [Pi.neg_apply]
    fin_cases i <;> simp [Equiv.swap_apply_def, h₀, h₂]

/-- A harmonic function with corner values `(0, 1, -1)` that is continuous on the gasket is odd
there under the reflection exchanging `p₁` and `p₂`. -/
theorem apply_reflection_eq_neg (hK : sierpinskiIFS.IsAttractor K) (hf : IsHarmonic f)
    (hc : ContinuousOn f K) (hb : f ∘ corner = ![0, 1, -1]) {x : Plane} (hx : x ∈ K) :
    f (reflection (perpBisector (corner 1) (corner 2)) x) = -f x := by
  have hv (j : Fin 3) : f (corner j) = ![0, 1, -1] j := congrFun hb j
  exact (forall_apply_reflection_eq_neg_iff hK hf hc).2 (by simp [hv]) x hx

/-- A harmonic function that is continuous on the gasket and odd there under the reflection
exchanging `p₁` and `p₂`, that is, with corner values `(0, b, -b)`, vanishes at the points of the
gasket equidistant from `p₁` and `p₂`. -/
theorem apply_eq_zero_of_mem_perpBisector (hK : sierpinskiIFS.IsAttractor K) (hf : IsHarmonic f)
    (hc : ContinuousOn f K) (hb : f (corner 0) = 0 ∧ f (corner 2) = -f (corner 1)) {x : Plane}
    (hx : x ∈ K) (hx' : x ∈ perpBisector (corner 1) (corner 2)) : f x = 0 := by
  have h := (forall_apply_reflection_eq_neg_iff hK hf hc).2 hb x hx
  rwa [(reflection_eq_self_iff x).2 hx', self_eq_neg] at h

end TauCeti.Examples.SierpinskiGasketOddHarmonic
