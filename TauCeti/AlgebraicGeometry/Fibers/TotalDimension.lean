/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Dimension
import Mathlib.Data.ENat.Lattice

/-!
# Total dimension from the fibers of a morphism

For a morphism of schemes locally of finite type over a field, the dimension of the source
is the supremum over target points of the dimension of their closures plus the dimension of
their scheme-theoretic fibers. A constant fiber dimension therefore gives an additive formula.
The dimension takes values in `WithBot ℕ∞`, with bottom for an empty scheme.

The argument takes suprema in the pointwise dimension formula
`TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber`.
-/

public section

open CategoryTheory Order AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

private theorem dimension_eq_iSup_height (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, (Order.height x : WithBot ℕ∞) := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight, ← Order.krullDim_eq_iSup_coheight,
    Order.krullDim_eq_iSup_height]

private theorem coe_add_iSup {ι : Type*} (a : ℕ∞) (h : ι → ℕ∞) :
    (a : WithBot ℕ∞) + (⨆ i, (h i : WithBot ℕ∞)) = ⨆ i, ((a + h i : ℕ∞) : WithBot ℕ∞) := by
  cases isEmpty_or_nonempty ι with
  | inl hi => simp
  | inr hi =>
    rw [← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithBot.coe_add, ENat.add_iSup,
      WithBot.coe_iSup (OrderTop.bddAbove _)]

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [hX : LocallyOfFiniteType (X ↘ Spec (.of k))] [hY : LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [hOver : f.IsOver (Spec (.of k))]

include hX hY hOver

/-- The source dimension is the supremum of the sums of the dimension of each point closure
in the target and the dimension of the fiber over that point. Empty fibers contribute bottom. -/
theorem topologicalKrullDim_eq_iSup_height_add_fiber :
    topologicalKrullDim X = ⨆ y : Y, (height y : WithBot ℕ∞) + topologicalKrullDim (f.fiber y) := by
  -- Group the source points by their image and take the supremum over each fiber.
  simp_rw [dimension_eq_iSup_height, coe_add_iSup]
  apply le_antisymm
  · refine iSup_le fun x ↦ le_iSup_of_le (f x) (le_iSup_of_le (f.asFiber x) ?_)
    rw [TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber k f x]
  · refine iSup_le fun y ↦ iSup_le fun z ↦ ?_
    obtain ⟨⟨x, hxy⟩, rfl⟩ := (f.fiberHomeo y).symm.surjective z
    obtain rfl : f x = y := hxy
    apply le_iSup_of_le x
    -- The inverse fiber homeomorphism sends this pair to the canonical point in the fiber.
    change ((height (f x) + height (f.asFiber x) : ℕ∞) : WithBot ℕ∞) ≤ (height x : WithBot ℕ∞)
    rw [TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber k f x]

/-- Over a field, a morphism between locally finite type schemes whose fibers all have
dimension `d` has source dimension equal to its target dimension plus `d`. -/
theorem topologicalKrullDim_eq_add_of_fiber (d : WithBot ℕ∞)
    (hf : ∀ y, topologicalKrullDim (f.fiber y) = d) :
    topologicalKrullDim X = topologicalKrullDim Y + d := by
  rw [f.topologicalKrullDim_eq_iSup_height_add_fiber k, dimension_eq_iSup_height Y]
  simp_rw [hf]
  cases d with
  | bot => simp
  | coe d =>
    rw [add_comm, coe_add_iSup]
    apply iSup_congr
    intro y
    rw [← WithBot.coe_add, add_comm]

end AlgebraicGeometry.Scheme.Hom
