/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Dynamics.Billiard.Homeomorph

/-!
# The billiard ball map in the coordinates `(s, δ)` and `(s, cos δ)`

A convex table `γ` of perimeter `ℓ` is also a strictly convex billiard table
`T.toStrictConvexBilliardTable` (`TauCeti.StrictConvexBilliardTable`), whose billiard map
`β = T.toStrictConvexBilliardTable.billiardHomeomorph` acts on `AddCircle ℓ × (-1, 1)` in the
coordinate `v = cos δ`, the tangential component of the outgoing velocity. This file compares it
with the billiard ball map `T = T.billiardHomeomorph` of the phase cylinder
`A = AddCircle ℓ × (0, π)`:

* `TauCeti.cosPhaseHomeomorph`: the homeomorphism `Ψ(s, δ) = (s, cos δ)` of `A` onto
  `AddCircle ℓ × (-1, 1)`;
* `TauCeti.ConvexTable.cosPhaseHomeomorph_billiardHomeomorph`: `Ψ ∘ T = β ∘ Ψ`, and
  `TauCeti.ConvexTable.billiardHomeomorph_eq_trans`: `T = Ψ⁻¹ ∘ β ∘ Ψ`;
* `TauCeti.ConvexTable.isPeriodicPt_billiardHomeomorph_iff`: periodic points correspond;
* `TauCeti.ConvexTable.prodMap_cos_iterate_billiardLift`: on the open strip `ℝ × (0, π)`,
  `(s, δ) ↦ (s, cos δ)` carries the iterates of the billiard lift to those of the next-collision
  map of `T.toStrictConvexBilliardTable`.

The conjugacy holds for every table of class `C¹`. On the circle of radius `R`, where
`T(s, δ) = (s + 2Rδ, δ)` (`TauCeti.ConvexTable.billiardHomeomorph_circle_mk`) and the underlying
strictly convex table is `TauCeti.StrictConvexBilliardTable.circle`
(`TauCeti.ConvexTable.toStrictConvexBilliardTable_circle`), a state returns after `n` bounces
exactly when `nδ ∈ πℤ` (`TauCeti.ConvexTable.isPeriodicPt_billiardHomeomorph_circle_iff`), and it
is periodic exactly when `δ` is a rational multiple of `π`
(`TauCeti.ConvexTable.exists_isPeriodicPt_billiardHomeomorph_circle_iff`). These are the
`δ`-coordinate forms, under `Ψ`, of the criteria
`TauCeti.StrictConvexBilliardTable.isPeriodicPt_billiardMap_circle_iff` and
`TauCeti.StrictConvexBilliardTable.exists_isPeriodicPt_billiardMap_circle_iff` in the coordinate
`v = cos δ`.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set

namespace TauCeti

/-- The homeomorphism `Ψ(s, δ) = (s, cos δ)` from the phase cylinder `AddCircle ℓ × (0, π)` in the
angle coordinate onto `AddCircle ℓ × (-1, 1)`, in the coordinate `v = cos δ` of the tangential
component of the outgoing velocity. -/
def cosPhaseHomeomorph (ℓ : ℝ) :
    AddCircle ℓ × Ioo 0 Real.pi ≃ₜ AddCircle ℓ × Ioo (-1 : ℝ) 1 :=
  (Homeomorph.refl (AddCircle ℓ)).prodCongr Real.cosPartialHomeomorph.toHomeomorphSourceTarget

@[simp]
theorem cosPhaseHomeomorph_apply_fst (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    (cosPhaseHomeomorph ℓ x).1 = x.1 :=
  (rfl)

@[simp]
theorem coe_cosPhaseHomeomorph_apply_snd (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    ((cosPhaseHomeomorph ℓ x).2 : ℝ) = Real.cos x.2 :=
  (rfl)

@[simp]
theorem cosPhaseHomeomorph_symm_apply_fst (ℓ : ℝ) (x : AddCircle ℓ × Ioo (-1 : ℝ) 1) :
    ((cosPhaseHomeomorph ℓ).symm x).1 = x.1 :=
  (rfl)

@[simp]
theorem coe_cosPhaseHomeomorph_symm_apply_snd (ℓ : ℝ) (x : AddCircle ℓ × Ioo (-1 : ℝ) 1) :
    (((cosPhaseHomeomorph ℓ).symm x).2 : ℝ) = Real.arccos x.2 :=
  (rfl)

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- On the open strip `ℝ × (0, π)`, the map `(s, δ) ↦ (s, cos δ)` carries the billiard lift to the
next-collision map of the underlying strictly convex billiard table. -/
theorem prodMap_cos_billiardLift {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 Real.pi) :
    Prod.map id Real.cos (T.billiardLift p) =
      T.toStrictConvexBilliardTable.nextCollision (Prod.map id Real.cos p) := by
  obtain ⟨s, δ⟩ := p
  rw [StrictConvexBilliardTable.nextCollision_apply]
  exact Prod.ext ((T.billiardLift_fst hp).trans (T.exitParam_eq_nextParam hp))
    (T.cos_billiardLift_snd hp)

/-- On the open strip `ℝ × (0, π)`, the map `(s, δ) ↦ (s, cos δ)` carries the iterates of the
billiard lift to those of the next-collision map of the underlying strictly convex billiard
table. -/
theorem prodMap_cos_iterate_billiardLift {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 Real.pi) (n : ℕ) :
    Prod.map id Real.cos (T.billiardLift^[n] p) =
      T.toStrictConvexBilliardTable.nextCollision^[n] (Prod.map id Real.cos p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    exact T.prodMap_cos_billiardLift (T.mapsTo_billiardLift.iterate n ⟨mem_univ _, hp⟩).2

/-- **Comparison with the billiard map in the coordinate `cos δ`.** `Ψ ∘ T = β ∘ Ψ`, where `T`
is the billiard ball map of the table in the coordinates `(s, δ)`, `β` the billiard map of the
underlying strictly convex billiard table in the coordinates `(s, cos δ)`, and
`Ψ(s, δ) = (s, cos δ)`. -/
theorem cosPhaseHomeomorph_billiardHomeomorph (x : AddCircle ℓ × Ioo 0 Real.pi) :
    cosPhaseHomeomorph ℓ (T.billiardHomeomorph x) =
      T.toStrictConvexBilliardTable.billiardHomeomorph (cosPhaseHomeomorph ℓ x) := by
  obtain ⟨a, δ⟩ := x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [T.billiardHomeomorph_apply_mk, StrictConvexBilliardTable.coe_billiardHomeomorph]
  have h := StrictConvexBilliardTable.billiardMap_coe T.toStrictConvexBilliardTable s
    (cosPhaseHomeomorph ℓ ((s : AddCircle ℓ), δ)).2
  refine (Prod.ext ?_ (Subtype.ext ?_)).trans h.symm
  · simp only [cosPhaseHomeomorph_apply_fst, coe_cosPhaseHomeomorph_apply_snd]
    rw [T.billiardLift_fst δ.property, T.exitParam_eq_nextParam δ.property]
    -- The two sides are the same real number read in `AddCircle ℓ` and in
    -- `AddCircle T.toStrictConvexBilliardTable.period`; these types agree because the period of
    -- `T.toStrictConvexBilliardTable` is `ℓ` by definition (`toStrictConvexBilliardTable_period`).
    rfl
  · exact T.cos_billiardLift_snd δ.property

/-- The billiard ball map semiconjugates to the billiard map in the coordinate `cos δ`. -/
theorem semiconj_cosPhaseHomeomorph :
    Semiconj (cosPhaseHomeomorph ℓ) T.billiardHomeomorph
      T.toStrictConvexBilliardTable.billiardHomeomorph :=
  T.cosPhaseHomeomorph_billiardHomeomorph

/-- `T = Ψ⁻¹ ∘ β ∘ Ψ`: the billiard ball map in the coordinates `(s, δ)` is the billiard map of
the underlying strictly convex billiard table read through `Ψ(s, δ) = (s, cos δ)`. -/
theorem billiardHomeomorph_eq_trans :
    T.billiardHomeomorph = (cosPhaseHomeomorph ℓ).trans
      (T.toStrictConvexBilliardTable.billiardHomeomorph.trans (cosPhaseHomeomorph ℓ).symm) :=
  Homeomorph.ext fun x =>
    (cosPhaseHomeomorph ℓ).eq_symm_apply.2 (T.cosPhaseHomeomorph_billiardHomeomorph x)

/-- A state of the phase cylinder returns after `n` bounces exactly when its image under
`Ψ(s, δ) = (s, cos δ)` does for the billiard map of the underlying strictly convex table. -/
theorem isPeriodicPt_billiardHomeomorph_iff {n : ℕ} {x : AddCircle ℓ × Ioo 0 Real.pi} :
    IsPeriodicPt T.billiardHomeomorph n x ↔
      IsPeriodicPt T.toStrictConvexBilliardTable.billiardHomeomorph n (cosPhaseHomeomorph ℓ x) := by
  have h := T.semiconj_cosPhaseHomeomorph.iterate_right n x
  exact ⟨fun hx => h.symm.trans (congrArg _ hx),
    fun hx => (cosPhaseHomeomorph ℓ).injective (h.trans hx)⟩

/-! ### The circle -/

/-- A property of the states of `TauCeti.StrictConvexBilliardTable.circle` holds at the image under
`Ψ` of every state of the phase cylinder of `circle R`, read for its underlying strictly convex
table: transport along `toStrictConvexBilliardTable_circle`. -/
private theorem toStrictConvexBilliardTable_circle_cosPhaseHomeomorph (R : ℝ)
    [Fact (0 < 2 * Real.pi * R)]
    (P : ∀ χ : StrictConvexBilliardTable Complex.orientation,
      AddCircle χ.period × Ioo (-1 : ℝ) 1 → Prop)
    (h : ∀ y, P (StrictConvexBilliardTable.circle (Real.pos_of_fact_two_pi_mul_pos (R := R))) y)
    (x : AddCircle (2 * Real.pi * R) × Ioo 0 Real.pi) :
    P (circle R).toStrictConvexBilliardTable (cosPhaseHomeomorph (2 * Real.pi * R) x) := by
  -- The states of a table `χ` live in `AddCircle χ.period`, so generalize the table before
  -- substituting. The final step typechecks because the period of
  -- `(circle R).toStrictConvexBilliardTable` is `2πR` by definition
  -- (`toStrictConvexBilliardTable_period`).
  have key : ∀ χ, χ = StrictConvexBilliardTable.circle (Real.pos_of_fact_two_pi_mul_pos (R := R)) →
      ∀ y, P χ y := by
    rintro χ rfl
    exact h
  exact key _ (toStrictConvexBilliardTable_circle R) (cosPhaseHomeomorph (2 * Real.pi * R) x)

/-- **The periodicity criterion of the circle**, in the angle coordinate: a state `(θ, δ)`
returns after `n` bounces exactly when `nδ` is a multiple of `π`. This is
`TauCeti.StrictConvexBilliardTable.isPeriodicPt_billiardMap_circle_iff` read through `Ψ`. -/
theorem isPeriodicPt_billiardHomeomorph_circle_iff (R : ℝ) [Fact (0 < 2 * Real.pi * R)] {n : ℕ}
    {x : AddCircle (2 * Real.pi * R) × Ioo 0 Real.pi} :
    IsPeriodicPt (circle R).billiardHomeomorph n x ↔ ∃ m : ℤ, n * (x.2 : ℝ) = m * Real.pi := by
  rw [isPeriodicPt_billiardHomeomorph_iff, StrictConvexBilliardTable.coe_billiardHomeomorph]
  refine (toStrictConvexBilliardTable_circle_cosPhaseHomeomorph R
    (fun χ y => IsPeriodicPt χ.billiardMap n y ↔ ∃ m : ℤ, n * Real.arccos y.2 = m * Real.pi)
    (fun _ => StrictConvexBilliardTable.isPeriodicPt_billiardMap_circle_iff) x).trans ?_
  rw [coe_cosPhaseHomeomorph_apply_snd, Real.arccos_cos x.2.property.1.le x.2.property.2.le]

/-- **Rational rotation numbers on the circle**: a state `(θ, δ)` is periodic exactly when `δ` is
a rational multiple of `π`. This is
`TauCeti.StrictConvexBilliardTable.exists_isPeriodicPt_billiardMap_circle_iff` read through
`Ψ`. -/
theorem exists_isPeriodicPt_billiardHomeomorph_circle_iff (R : ℝ) [Fact (0 < 2 * Real.pi * R)]
    {x : AddCircle (2 * Real.pi * R) × Ioo 0 Real.pi} :
    (∃ n, 0 < n ∧ IsPeriodicPt (circle R).billiardHomeomorph n x) ↔
      ∃ q : ℚ, (x.2 : ℝ) = q * Real.pi := by
  simp only [isPeriodicPt_billiardHomeomorph_iff, StrictConvexBilliardTable.coe_billiardHomeomorph]
  refine (toStrictConvexBilliardTable_circle_cosPhaseHomeomorph R
    (fun χ y => (∃ n, 0 < n ∧ IsPeriodicPt χ.billiardMap n y) ↔
      ∃ q : ℚ, Real.arccos y.2 = q * Real.pi)
    (fun _ => StrictConvexBilliardTable.exists_isPeriodicPt_billiardMap_circle_iff) x).trans ?_
  rw [coe_cosPhaseHomeomorph_apply_snd, Real.arccos_cos x.2.property.1.le x.2.property.2.le]

end ConvexTable

end TauCeti
