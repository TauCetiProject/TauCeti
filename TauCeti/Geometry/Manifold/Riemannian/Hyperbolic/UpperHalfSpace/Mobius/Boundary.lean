/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Basic
public import TauCeti.Topology.Compactification.OnePoint.Stabilizer

/-!
# Boundary action and the action on hyperbolic three-space

The Möbius action of `PSL(2, ℂ)` on hyperbolic three-space `ℍ³ = UpperHalfSpace ℂ` is faithful
(`FaithfulSMul PSL(2, ℂ) (UpperHalfSpace ℂ)`), and its boundary action on the Riemann sphere
`OnePoint ℂ` is sharply 3-transitive (`OnePoint.MultipleTransitivity`). This file records the
bridge between the two: an element of `PSL(2, ℂ)` fixing three distinct boundary points is the
identity, hence acts trivially on `ℍ³`; consequently the boundary action on three distinct points
determines an element of `PSL(2, ℂ)` (and therefore its action on `ℍ³`) uniquely.

## Main results

* `TauCeti.UpperHalfSpace.eq_one_of_fixes_three_boundary`: if `g : PSL(2, ℂ)` fixes three pairwise
  distinct points of `OnePoint ℂ`, then `g = 1`.
* `TauCeti.UpperHalfSpace.smul_eq_self_of_fixes_three_boundary`: such a `g` fixes every point of
  `UpperHalfSpace ℂ`.
* `TauCeti.UpperHalfSpace.eq_of_agree_on_three_boundary`: if two elements of `PSL(2, ℂ)` agree on
  three pairwise distinct boundary points, then they are equal.
-/

public section

noncomputable section

open scoped MatrixGroups OnePoint
open MulAction

namespace TauCeti.UpperHalfSpace

/-- If `g : PSL(2, ℂ)` fixes three pairwise distinct points of the Riemann sphere, then `g = 1`.
The proof uses that the subgroup of `PSL(2, ℂ)` fixing three distinct points of `OnePoint ℂ` is
trivial (`OnePoint.fixingSubgroup_psl_eq_bot`). -/
theorem eq_one_of_fixes_three_boundary {g : PSL(2, ℂ)} {a b c : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : g • a = a) (hb : g • b = b) (hc : g • c = c) : g = 1 := by
  have hmem : g ∈ fixingSubgroup (PSL(2, ℂ)) ({a, b, c} : Set (OnePoint ℂ)) := by
    rw [mem_fixingSubgroup_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hbot : fixingSubgroup (PSL(2, ℂ)) ({a, b, c} : Set (OnePoint ℂ)) = ⊥ :=
    OnePoint.fixingSubgroup_psl_eq_bot (K := ℂ) hab hac hbc
  rw [hbot] at hmem
  exact Subgroup.mem_bot.mp hmem

/-- If `g : PSL(2, ℂ)` fixes three pairwise distinct boundary points, then it fixes every point of
hyperbolic three-space. -/
theorem smul_eq_self_of_fixes_three_boundary {g : PSL(2, ℂ)} {a b c : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : g • a = a) (hb : g • b = b) (hc : g • c = c) (p : UpperHalfSpace ℂ) :
    g • p = p := by
  rw [eq_one_of_fixes_three_boundary hab hac hbc ha hb hc, one_smul]

/-- Two elements of `PSL(2, ℂ)` which agree on three pairwise distinct boundary points are equal;
hence their actions on `ℍ³` agree. -/
theorem eq_of_agree_on_three_boundary {g h : PSL(2, ℂ)} {a b c : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : g • a = h • a) (hb : g • b = h • b) (hc : g • c = h • c) : g = h := by
  have hfixa : (g⁻¹ * h) • a = a := by
    rw [mul_smul, ← ha]
    exact inv_smul_smul g a
  have hfixb : (g⁻¹ * h) • b = b := by
    rw [mul_smul, ← hb]
    exact inv_smul_smul g b
  have hfixc : (g⁻¹ * h) • c = c := by
    rw [mul_smul, ← hc]
    exact inv_smul_smul g c
  exact inv_mul_eq_one.mp
    (eq_one_of_fixes_three_boundary hab hac hbc hfixa hfixb hfixc)

end TauCeti.UpperHalfSpace

end

end
