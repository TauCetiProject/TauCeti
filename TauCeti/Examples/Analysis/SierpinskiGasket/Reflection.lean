/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Symmetry
import TauCeti.Analysis.SierpinskiGasket.Dirichlet

/-!
# Harmonic functions on the Sierpiński gasket that are odd under a reflection

The reflection in the perpendicular bisector of the corners `p₁` and `p₂` exchanges these two
corners, fixes `p₀` and maps the gasket onto itself. A harmonic function continuous on the gasket is
odd under it exactly when its corner values have the form `(0, t, -t)`
(`forall_reflection_eq_neg_iff`), and even exactly when they have the form `(s, t, t)`
(`forall_reflection_eq_iff`).

The function with corner values `(0, 1, -1)` is an example (`exists_odd_harmonic`). It vanishes at
every point of the gasket on the axis of the reflection (`eq_zero_of_mem_perpBisector`), hence at
the midpoint `q₀` of the side `p₁p₂`, and takes the values `-1/5` and `1/5` at the midpoints of the
other two sides (`apply_midpoint`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Theorem 4.7 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208.
-/

public section

open Set AffineSubspace EuclideanGeometry

namespace TauCeti.Examples.SierpinskiGasketReflection

open TauCeti SierpinskiGasket

variable {K : Set Plane} {f : Plane → ℝ}

/-- A harmonic function continuous on the gasket is odd under the reflection exchanging `p₁` and
`p₂` exactly when it vanishes at `p₀` and has opposite values at `p₁` and `p₂`. -/
theorem forall_reflection_eq_neg_iff (hK : sierpinskiIFS.IsAttractor K) (hf : IsHarmonic f)
    (hc : ContinuousOn f K) :
    (∀ x ∈ K, f (reflection (perpBisector (corner 1) (corner 2)) x) = -f x) ↔
      f (corner 0) = 0 ∧ f (corner 2) = -f (corner 1) := by
  rw [← symmetry_swap]
  constructor
  · intro h
    have h₀ := h _ (corner_mem_of_isAttractor hK 0)
    have h₁ := h _ (corner_mem_of_isAttractor hK 1)
    rw [symmetry_corner, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h₀
    rw [symmetry_corner, Equiv.swap_apply_left] at h₁
    exact ⟨by linarith, h₁⟩
  · rintro ⟨h₀, h₂⟩ x hx
    rw [← neg_one_mul]
    refine hf.apply_symmetry_eq_mul hK hc (fun i ↦ ?_) hx
    fin_cases i <;> simp [Equiv.swap_apply_def, h₀, h₂]

/-- A harmonic function continuous on the gasket is even under the reflection exchanging `p₁` and
`p₂` exactly when it has the same value at `p₁` and `p₂`. -/
theorem forall_reflection_eq_iff (hK : sierpinskiIFS.IsAttractor K) (hf : IsHarmonic f)
    (hc : ContinuousOn f K) :
    (∀ x ∈ K, f (reflection (perpBisector (corner 1) (corner 2)) x) = f x) ↔
      f (corner 2) = f (corner 1) := by
  rw [← symmetry_swap]
  constructor
  · intro h
    have h₁ := h _ (corner_mem_of_isAttractor hK 1)
    rwa [symmetry_corner, Equiv.swap_apply_left] at h₁
  · intro h₂ x hx
    rw [← one_mul (f x)]
    refine hf.apply_symmetry_eq_mul hK hc (fun i ↦ ?_) hx
    fin_cases i <;> simp [Equiv.swap_apply_def, h₂]

/-- **The harmonic function with corner values `(0, 1, -1)`** exists on the gasket and is odd under
the reflection exchanging `p₁` and `p₂`. -/
theorem exists_odd_harmonic (hK : sierpinskiIFS.IsAttractor K) :
    ∃ f : Plane → ℝ, IsHarmonic f ∧ ContinuousOn f K ∧ f ∘ corner = ![0, 1, -1] ∧
      ∀ x ∈ K, f (reflection (perpBisector (corner 1) (corner 2)) x) = -f x := by
  obtain ⟨f, hf, hc, hb⟩ := exists_isHarmonic hK ![0, 1, -1]
  exact ⟨f, hf, hc, funext hb,
    (forall_reflection_eq_neg_iff hK hf hc).2 ⟨by simp [hb], by simp [hb]⟩⟩

/-- The harmonic function with corner values `(0, 1, -1)` vanishes at every point of the gasket on
the axis of the reflection, the points at the same distance from `p₁` and `p₂`. -/
theorem eq_zero_of_mem_perpBisector (hK : sierpinskiIFS.IsAttractor K) (hf : IsHarmonic f)
    (hc : ContinuousOn f K) (hb : f ∘ corner = ![0, 1, -1]) {x : Plane} (hx : x ∈ K)
    (hx' : x ∈ perpBisector (corner 1) (corner 2)) : f x = 0 := by
  have hb' (i : Fin 3) : f (corner i) = ![0, 1, -1] i := congrFun hb i
  have h := (forall_reflection_eq_neg_iff hK hf hc).2 ⟨by simp [hb'], by simp [hb']⟩ x hx
  rw [(reflection_eq_self_iff x).2 hx'] at h
  linarith

/-- The harmonic function with corner values `(0, 1, -1)` has the values `0, -1/5, 1/5` at the
midpoints of the sides opposite `p₀, p₁, p₂`. -/
theorem apply_midpoint (hf : IsHarmonic f) (hb : f ∘ corner = ![0, 1, -1]) (i : Fin 3) :
    f (midpoint ℝ (corner (i + 1)) (corner (i + 2))) = ![0, -1 / 5, 1 / 5] i := by
  have hb' (i : Fin 3) : f (corner i) = ![0, 1, -1] i := congrFun hb i
  have h := followsRule_iff.1 (isHarmonic_iff_followsRule.1 hf) [] i
  simp only [IFS.wordMap_nil, id_eq, hb'] at h
  rw [h]
  fin_cases i <;> norm_num [Fin.add_def]

end TauCeti.Examples.SierpinskiGasketReflection
