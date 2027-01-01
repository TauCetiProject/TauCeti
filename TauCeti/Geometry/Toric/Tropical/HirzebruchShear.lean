/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Topology.Homeomorph.Prod

/-!
# Inequivalent fan charts along a vertexless line

Consider the product of a line with the coordinate quadrants in the plane. Project away
the line and shear the left half-plane. This bends the negative horizontal ray to
`(-1, -k)`, in the sign convention of `TauCeti.Toric.hirzebruchGenerator`.
For `k = 0` and `k = -1` this gives the square fan and the fan of the first Hirzebruch
surface, respectively.

We work on the transverse plane since the projection is surjective. Every shear gives
the same quotient coordinates on the four open stars, but even an additive change of
target coordinates can identify two such charts only for equal parameters.
-/

public section

namespace TauCeti.Toric

/-- The piecewise integral shear fixing the right half-plane and adding `k * x` to
the height on the left. -/
def hirzebruchShear (k : ℤ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  Homeomorph.prodShear (Homeomorph.refl ℝ) (fun x ↦ (Equiv.subRight ((k : ℝ) * min x 0)).symm)
    (continuous_snd.add (continuous_const.mul (continuous_fst.min continuous_const)))
    (continuous_snd.sub (continuous_const.mul (continuous_fst.min continuous_const)))

namespace hirzebruchShear

variable (k : ℤ)

/-- The shear translates each vertical fiber by the truncated linear function. -/
theorem apply (p : ℝ × ℝ) :
    hirzebruchShear k p = (p.1, p.2 + k * min p.1 0) := (rfl)

/-- The inverse shear subtracts the same vertical displacement. -/
theorem symm_apply (p : ℝ × ℝ) :
    (hirzebruchShear k).symm p = (p.1, p.2 - k * min p.1 0) := (rfl)

/-- Above and below the origin the vertical ray spans the kernel of the first
coordinate, which is unchanged on both open stars. -/
@[simp]
theorem fst (p : ℝ × ℝ) : (hirzebruchShear k p).1 = p.1 := (rfl)

/-- On the right star the quotient by the horizontal axis is the height. -/
theorem of_nonneg {p : ℝ × ℝ} (hp : 0 ≤ p.1) : hirzebruchShear k p = p := by
  simp [apply, min_eq_right hp]

/-- On the left star the quotient coordinate killing the ray `(-1, -k)` recovers
the original height. -/
theorem quotient_of_nonpos {p : ℝ × ℝ} (hp : p.1 ≤ 0) :
    (hirzebruchShear k p).2 - k * (hirzebruchShear k p).1 = p.2 := by
  simp [apply, min_eq_left hp]

/-- Image of the left half-plane restricted to an arbitrary set of heights.
Taking the two closed half-lines at zero or the singleton zero gives the images
of the two left quadrants or their common horizontal ray, respectively. -/
theorem image_left (s : Set ℝ) :
    hirzebruchShear k '' (Set.Iic 0 ×ˢ s) =
      {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 - k * p.1 ∈ s} := by
  apply (Set.eq_preimage_iff_image_eq (hirzebruchShear k).bijective).mp
  ext p
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_preimage, Set.mem_ofPred_eq]
  exact and_congr_right fun hp ↦ by rw [quotient_of_nonpos k hp]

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
    simpa [apply, min_eq_left (neg_nonpos.mpr zero_le_one)] using h
  rw [map_add, hn, hv] at hs
  simpa using congrArg Prod.snd hs

end hirzebruchShear

end TauCeti.Toric
