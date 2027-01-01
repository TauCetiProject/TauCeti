/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Dynamics.FirstIntegral.Basic
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# First integrals of the billiard ball map and time reversal

Let `γ` be a convex table of perimeter `ℓ` with billiard ball map `T` in the phase cylinder
`A = AddCircle ℓ × (0, π)`, and let `I(s, δ) = (s, π - δ)`. Reversing the direction of a billiard
trajectory gives a billiard trajectory: `I ∘ T = T⁻¹ ∘ I`, that is, `T (I (T x)) = I x` on `A`
(`TauCeti.ConvexTable.billiardMap_reversal_billiardMap`). So if `F` is a first integral of `T` on a
set `U ⊆ A`, then `F ∘ I` is a first integral of `T` on `I(U)`
(`TauCeti.ConvexTable.isFirstIntegral_comp_reversal`). The set `U` need not be invariant.

The open sets between two invariant curves, which `T` maps onto themselves, are in
`TauCeti.Dynamics.Billiard.ConvexTable.InvariantRegion`.
-/

public section

open Function Set

namespace TauCeti.ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) {Y : Type*} {F : AddCircle ℓ × ℝ → Y}
  {U : Set (AddCircle ℓ × ℝ)}

/-- **Time reversal** for the billiard ball map in the coordinates `AddCircle ℓ × ℝ`: on the phase
cylinder, `T (I (T x)) = I x` with `I(s, δ) = (s, π - δ)`. -/
theorem billiardMap_reversal_billiardMap {x : AddCircle ℓ × ℝ} (hx : x.2 ∈ Ioo 0 Real.pi) :
    T.billiardMap ((T.billiardMap x).1, Real.pi - (T.billiardMap x).2) = (x.1, Real.pi - x.2) := by
  obtain ⟨θ, δ⟩ := x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have h := T.billiardMap_mk (T.billiardLift (s, δ)).1
    (T.pi_sub_billiardLift_snd_mem_Ioo (s := s) hx)
  rw [T.billiardLift_billiardLift_fst_pi_sub hx, AddCircle.coe_add_period] at h
  have h1 := T.billiardMap_mk s hx
  -- `QuotientAddGroup.mk s` is the coercion of `s` to `AddCircle ℓ` by definition.
  change T.billiardMap ((T.billiardMap ((s : AddCircle ℓ), δ)).1,
    Real.pi - (T.billiardMap ((s : AddCircle ℓ), δ)).2) = _
  rw [h1]
  exact h

/-- **Time reversal of first integrals.** If `F` is a first integral of the billiard ball map on a
subset `U` of the phase cylinder, then `F ∘ I`, with `I(s, δ) = (s, π - δ)`, is a first integral on
`I(U)`. -/
theorem isFirstIntegral_comp_reversal (hU : U ⊆ univ ×ˢ Ioo 0 Real.pi)
    (hF : IsFirstIntegral (mapRel T.billiardMap) U F) :
    IsFirstIntegral (mapRel T.billiardMap) ((fun x ↦ (x.1, Real.pi - x.2)) '' U)
      (F ∘ fun x ↦ (x.1, Real.pi - x.2)) := by
  rw [isFirstIntegral_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hx' := (hU hx).2
  have hyx : T.billiardMap y = x := by
    have h := T.billiardMap_reversal_billiardMap (x := (x.1, Real.pi - x.2))
      (sub_mem_Ioo_zero_iff_right.2 hx')
    rw [mapRel_iff.1 hxy] at h
    simpa using h
  simpa using (hF.apply_eq hy hx (mapRel_iff.2 hyx)).symm

end TauCeti.ConvexTable
