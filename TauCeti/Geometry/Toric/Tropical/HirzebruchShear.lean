/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Inequivalent fan charts along a vertexless line

Consider the product of a line with the coordinate quadrants in the plane. Project away
the line and shear the left half-plane. This bends the negative horizontal ray to
`(-1, -k)`, in the sign convention of `TauCeti.Toric.hirzebruchGenerator`.
For `k = 0` and `k = -1` this gives the square fan and the fan of the first Hirzebruch
surface in the vertex counterexample of §3.2 of the toric dictionary.

We work on the transverse plane since the projection is surjective. Every shear gives
the same quotient coordinates on the four open stars, but even an additive change of
target coordinates can identify two such charts only for equal parameters.
-/

public section

namespace TauCeti.Toric

/-- The piecewise integral shear fixing the right half-plane and adding `k * x` to
the height on the left. -/
def hirzebruchShear (k : ℤ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, p.2 + k * min p.1 0)
  invFun p := (p.1, p.2 - k * min p.1 0)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace hirzebruchShear

variable (k : ℤ)

/-- Above and below the origin the vertical ray spans the kernel of the first
coordinate, which is unchanged on both open stars. -/
@[simp]
theorem fst (p : ℝ × ℝ) : (hirzebruchShear k p).1 = p.1 := (rfl)

/-- On the right star the quotient by the horizontal axis is the height. -/
theorem of_nonneg {p : ℝ × ℝ} (hp : 0 ≤ p.1) : hirzebruchShear k p = p := by
  change (p.1, p.2 + k * min p.1 0) = p
  simp [min_eq_right hp]

/-- On the left star the quotient coordinate killing the ray `(-1, -k)` recovers
the original height. -/
theorem quotient_of_nonpos {p : ℝ × ℝ} (hp : p.1 ≤ 0) :
    (hirzebruchShear k p).2 - k * (hirzebruchShear k p).1 = p.2 := by
  change p.2 + k * min p.1 0 - k * p.1 = p.2
  simp [min_eq_left hp]

/-- Images of the left quadrants and their faces, taking the height set to be
either closed half-line or the singleton zero. -/
theorem image_left (s : Set ℝ) :
    hirzebruchShear k '' (Set.Iic 0 ×ˢ s) =
      {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 - k * p.1 ∈ s} := by
  ext p
  obtain ⟨q, rfl⟩ := (hirzebruchShear k).surjective p
  constructor
  · rintro ⟨p, ⟨hp, hs⟩, he⟩
    obtain rfl := (hirzebruchShear k).injective he
    exact ⟨hp, by rwa [quotient_of_nonpos k hp]⟩
  · rintro ⟨hq, hs⟩
    rw [fst] at hq
    rw [quotient_of_nonpos k hq] at hs
    exact ⟨q, ⟨hq, hs⟩, rfl⟩

/-- The failure to preserve the sum of opposite horizontal generators detects
the parameter, even after an additive change of coordinates between charts. -/
theorem exists_addMonoidHom_iff (l : ℤ) :
    (∃ e : (ℝ × ℝ) →+ (ℝ × ℝ), ∀ p, e (hirzebruchShear k p) = hirzebruchShear l p) ↔
      k = l := by
  refine ⟨?_, by rintro rfl; exact ⟨AddMonoidHom.id _, fun _ ↦ rfl⟩⟩
  rintro ⟨e, he⟩
  have fix (p : ℝ × ℝ) (hp : 0 ≤ p.1) : e p = p := by
    simpa only [of_nonneg k hp, of_nonneg l hp] using he p
  have h := he (-1, 0)
  have hn : e (-1, 0) = (-1, 0) := by
    simpa using (map_neg e (1, 0)).trans (congrArg Neg.neg (fix (1, 0) zero_le_one))
  have hv := fix (0, -(k : ℝ)) le_rfl
  have hs : e ((-1, 0) + (0, -(k : ℝ))) = (-1, -(l : ℝ)) := by
    simpa [hirzebruchShear, min_eq_left (neg_nonpos.mpr zero_le_one)] using h
  rw [map_add, hn, hv] at hs
  simpa using congrArg Prod.snd hs

end hirzebruchShear

end TauCeti.Toric
