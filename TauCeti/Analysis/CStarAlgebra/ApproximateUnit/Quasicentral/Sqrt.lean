/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Normed.Ring.ApproximateUnit.Quasicentral
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commutator

/-!
# Square roots along a quasicentral approximate unit

Let `l` be a quasicentral approximate unit of a two-sided ideal of a (possibly nonunital)
C⋆-algebra `A`. Along `l`, the elements `e` lie between `0` and `1` in the unitization `A⁺¹`, and
`√e` and `√(1 - e)`, formed there, asymptotically commute with every element of `A`. These are the
two halves of the partition of unity `√e ^ 2 + √(1 - e) ^ 2 = 1` used to glue maps into `A`
which agree modulo the ideal.

## Main statements

* `TwoSidedIdeal.IsQuasicentralApproximateUnit.eventually_inr_nonneg_and_le_one`: eventually
  `0 ≤ e ≤ 1` in the unitization.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.tendsto_sqrt_commutator` and
  `TwoSidedIdeal.IsQuasicentralApproximateUnit.tendsto_sqrt_one_sub_commutator`: `√e` and
  `√(1 - e)` asymptotically commute with every element of `A`.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace TwoSidedIdeal.IsQuasicentralApproximateUnit

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {I : TwoSidedIdeal A} {l : Filter A}

/-- Along a quasicentral approximate unit, the elements eventually lie between `0` and `1` in the
unitization. -/
theorem eventually_inr_nonneg_and_le_one (hl : I.IsQuasicentralApproximateUnit l) :
    ∀ᶠ e : A in l, 0 ≤ (e : A⁺¹) ∧ (e : A⁺¹) ≤ 1 := by
  filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
  have h0 : 0 ≤ (e : A⁺¹) := (Unitization.inr_nonneg_iff ℂ).mpr he0
  exact ⟨h0, (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mp <| by rwa [Unitization.norm_inr]⟩

omit [StarOrderedRing A] in
private theorem tendsto_inr_commutator (hl : I.IsQuasicentralApproximateUnit l) (x : A) :
    Tendsto (fun e : A => (e : A⁺¹) * (x : A⁺¹) - x * (e : A⁺¹)) l (𝓝 0) := by
  simpa [Function.comp_def, Unitization.inr_sub] using
    ((Unitization.continuous_inr (𝕜 := ℂ) (A := A)).tendsto 0).comp (hl.tendsto_commutator x)

/-- The square roots of the elements of a quasicentral approximate unit asymptotically commute with
every element of the algebra. -/
theorem tendsto_sqrt_commutator (hl : I.IsQuasicentralApproximateUnit l) (x : A) :
    Tendsto (fun e : A => CFC.sqrt (e : A⁺¹) * (x : A⁺¹) - x * CFC.sqrt (e : A⁺¹)) l (𝓝 0) :=
  TauCeti.tendsto_sqrt_commutator (M := 1)
    (hl.eventually_inr_nonneg_and_le_one.mono fun _ h => h.1)
    (hl.eventually_inr_nonneg_and_le_one.mono fun _ h =>
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ h.1).mpr h.2)
    (hl.tendsto_inr_commutator x)

/-- The square roots of `1 - e`, for `e` along a quasicentral approximate unit, asymptotically
commute with every element of the algebra. -/
theorem tendsto_sqrt_one_sub_commutator (hl : I.IsQuasicentralApproximateUnit l) (x : A) :
    Tendsto (fun e : A => CFC.sqrt (1 - (e : A⁺¹)) * (x : A⁺¹) - x * CFC.sqrt (1 - (e : A⁺¹)))
      l (𝓝 0) := by
  have h := hl.eventually_inr_nonneg_and_le_one
  refine TauCeti.tendsto_sqrt_commutator (M := 1) (h.mono fun _ h => sub_nonneg.mpr h.2)
    (h.mono fun _ h => (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr h.2)).mpr
      (sub_le_self _ h.1)) ?_
  refine (by simpa using (hl.tendsto_inr_commutator x).neg :
    Tendsto _ l (𝓝 (0 : A⁺¹))).congr fun e => ?_
  noncomm_ring

end TwoSidedIdeal.IsQuasicentralApproximateUnit
