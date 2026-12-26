/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Quasifibration.Basic
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.UnitInterval.Contractible

/-!
# Two halves of the interval do not form a quasifibration

The map `[0, 1/2] ⊔ [1/2, 1] → [0, 1]` given by the two inclusions is surjective, and all the
relative homotopy sets `π_{n+1}(E, p⁻¹(b))` of its total space `E` are trivial, as are those of
`[0, 1]`. But it is not a quasifibration: `[0, 1]` is contractible, so the homotopy fibre over `0`
has the homotopy type of `E`, which has two path components, while the fibre over `0` is one point.
So the clause on path components in
`TopCat.Hom.isQuasifibration_iff_exists_joined_and_bijective_relHomotopyGroupMap` cannot be dropped.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K.
-/

open unitInterval

/-- The two inclusions `[0, 1/2] ⊔ [1/2, 1] → [0, 1]` do not form a quasifibration: the point `1` of
the second half is not joined to the fibre over `0`. -/
example : ¬ (⟨Sum.elim Subtype.val Subtype.val, by fun_prop⟩ :
    C({t : I | (t : ℝ) ≤ 1 / 2} ⊕ {t : I | 1 / 2 ≤ (t : ℝ)}, I)).IsQuasifibration := by
  intro h
  obtain ⟨⟨x, hx₀⟩, hx⟩ :=
    (ContinuousMap.isQuasifibration_iff_of_contractibleSpace.1 h 0).exists_joined
      (.inr ⟨1, by norm_num⟩)
  obtain x | x := x
  · -- The two halves are different components.
    have hside := (hx.map (f := Sum.elim (fun _ ↦ false) fun _ ↦ true)
      (by fun_prop)).eq_of_totallyDisconnectedSpace
    simp at hside
  · -- The second half does not contain `0`.
    have hx₁ : (x : I) = 0 := hx₀
    have := x.property
    norm_num [hx₁] at this
