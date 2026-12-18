/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Norm
public import TauCeti.Topology.Algebra.GroupAction.LocalBox.Measurable
public import TauCeti.Topology.Algebra.Group.SplitCoordinates.LocalBox
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Coordinates on a compact local box

The local inverse of the orbit map is measurable. Add one half to each
split coordinate of a lift. The result lies in the unit interval if
the coordinate vectors on the box have norm at most one half. Outside
the box, every shifted coordinate equals one half.

A point with discrete stabilizer admits a compact local box with small
coordinates. If all scalar differences are below `q⁻ᵏ`, the first `k`
iterates of the quotient of the lifts lie in `L.U`. This bounds the
cost of encoding an orbit segment.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  Proposition 9.3 and its remark, pp. 381–383.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  (L : LocalBox G X)

namespace SplitCoordinates

variable {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι]
  {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

/-- The `i`-th coordinate of `L.lift x`, shifted by one half. Outside the box the value is
one half. If the coordinate vectors on `L.K` have norm at most one half, the values lie
in the unit interval. -/
noncomputable def scalar (i : ι) (x : X) : ℝ := C.coord (L.lift x) i + 1 / 2

theorem scalar_apply (i : ι) (x : X) : C.scalar L i x = C.coord (L.lift x) i + 1 / 2 := (rfl)

theorem measurable_scalar [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] (i : ι) : Measurable (C.scalar L i) := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact ((measurable_pi_apply i).comp (C.continuous_coord.measurable.comp L.measurable_lift)).add
    measurable_const

theorem scalar_mem_Icc (hK : ∀ g ∈ L.K, ‖C.coord g‖ ≤ 1 / 2) (i : ι) (x : X) :
    C.scalar L i x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ L.domain
  · have h := (norm_le_pi_norm (C.coord (L.lift x)) i).trans
      (hK _ (L.lift_spec hx).1)
    rw [Real.norm_eq_abs, abs_le] at h
    rw [scalar, mem_Icc]
    constructor <;> linarith
  · norm_num [scalar, L.lift_eq_one_of_notMem hx]

theorem scalar_sub (i : ι) (x y : X) :
    C.scalar L i y - C.scalar L i x = C.coord (L.lift y) i - C.coord (L.lift x) i := by
  simp [scalar]

/-- The scalar coordinates control every displacement up to the mesh depth. -/
theorem exists_iterate_div_lift_mem_of_abs_scalar_sub_lt [ContinuousInv G] :
    ∃ q : ℕ, 1 < q ∧ ∀ x y : X, ∀ k : ℕ,
      (∀ i, |C.scalar L i y - C.scalar L i x| < ((q : ℝ) ^ k)⁻¹) →
      ∀ j < k, D^[j] (L.lift y / L.lift x) ∈ L.U := by
  obtain ⟨q, hq, h⟩ :=
    C.exists_iterate_div_mem_of_abs_coord_sub_lt (L.isCompact_K.insert 1) L.U_mem_nhds
  have hlift (x : X) : L.lift x ∈ insert 1 L.K := by
    by_cases hx : x ∈ L.domain
    · exact mem_insert_of_mem _ (L.lift_spec hx).1
    · rw [L.lift_eq_one_of_notMem hx]
      exact mem_insert _ _
  refine ⟨q, hq, fun x y k hxy ↦ h _ (hlift x) _ k ?_⟩
  simpa only [C.scalar_sub] using hxy

end SplitCoordinates

end TauCeti
