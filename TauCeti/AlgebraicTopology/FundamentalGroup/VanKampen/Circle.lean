/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Components
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Circle

import TauCeti.Topology.PathComponent

/-!
# The missing generator in the two-arc cover of the circle

For the arcs of `TauCeti.AlgebraicTopology.FundamentalGroupoid.Circle`, the free product
of the two based groups fails to generate at every common basepoint. The component map
recovers the full fundamental group. At `1`, the generator from the two-basepoint pushout
(`TauCeti.CircleArcs.zpowersHom_bijective`) crosses at `-1`, in the other component.

## References

* R. Brown, *Topology and Groupoids*, 3rd ed., Sections 6.7–6.8.
-/

public section

open Metric Set

namespace TauCeti.CircleArcs

/-- The two open arcs satisfy the interior cover hypothesis of van Kampen. -/
lemma interior_upper_union_interior_lower : interior upper ∪ interior lower = univ := by
  rw [isOpen_upper.interior_eq, isOpen_lower.interior_eq, upper_union_lower]

variable {x : sphere (0 : ℂ) 1} (hu : x ∈ upper) (hl : x ∈ lower)

/-- No single common basepoint makes the free-product map onto the fundamental group. -/
theorem not_surjective_vanKampenLift :
    ¬ Function.Surjective (vanKampenLift upper lower x hu hl) := by
  rw [vanKampenLift_surjective_iff hu hl interior_upper_union_interior_lower
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)]
  intro h
  exact not_joinedIn_one_neg_one (h.joinedIn 1 (by simp [Complex.ext_iff]) (-1)
    (by simp [Complex.ext_iff]))

/-- Recording the component where a loop switches arcs recovers the entire fundamental
group of the circle, at any common basepoint. -/
theorem vanKampenComponentHom_bijective :
    Function.Bijective (vanKampenComponentHom hu hl interior_upper_union_interior_lower) := by
  rw [vanKampenComponentHom_bijective_iff hu hl interior_upper_union_interior_lower
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)]
  simp

/-- The component of `-1` is a non-base component when the basepoint is `1`. -/
theorem mk_neg_one_ne_mk_one :
    ZerothHomotopy.mk (⟨-1, by simp [Complex.ext_iff]⟩ : ↥(upper ∩ lower)) ≠
      .mk ⟨1, by simp [Complex.ext_iff]⟩ := by
  intro h
  exact not_joinedIn_one_neg_one ((joinedIn_iff_joined (by simp [Complex.ext_iff])
    (by simp [Complex.ext_iff])).mpr (ZerothHomotopy.mk_eq_mk_iff.mp h.symm))

/-- The integer coordinate of a loop in the two-basepoint calculation
`TauCeti.CircleArcs.zpowersHom_bijective` is the exponent of the letter for `-1`. -/
theorem vanKampenComponentHom_eq_zpow_iff (p q : Path (1 : sphere (0 : ℂ) 1) (-1))
    (hp : ∀ t, p t ∈ upper) (hq : ∀ t, q t ∈ lower)
    (g : FundamentalGroup (sphere (0 : ℂ) 1) 1) (n : ℤ) :
    vanKampenComponentHom (x := 1) (A := upper) (B := lower)
        (by simp [Complex.ext_iff]) (by simp [Complex.ext_iff])
        interior_upper_union_interior_lower g =
        FreeGroup.of ⟨_, mk_neg_one_ne_mk_one⟩ ^ n ↔
      g = FundamentalGroup.fromPath (.mk (p.trans q.symm)) ^ n := by
  have hu : (1 : sphere (0 : ℂ) 1) ∈ upper := by simp [Complex.ext_iff]
  have hl : (1 : sphere (0 : ℂ) 1) ∈ lower := by simp [Complex.ext_iff]
  rw [← (vanKampenComponentHom_bijective hu hl).injective.eq_iff (a := g)
    (b := FundamentalGroup.fromPath (.mk (p.trans q.symm)) ^ n), map_zpow,
    vanKampenComponentHom_fromPath_trans_symm hu hl interior_upper_union_interior_lower p q hp hq,
    dite_eq_left mk_neg_one_ne_mk_one]

end TauCeti.CircleArcs
