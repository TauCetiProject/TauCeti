/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Topology.Instances.AddCircle.PositiveArc
import Mathlib.Tactic.Abel
import TauCeti.GroupTheory.Perm.Basic

/-!
# The arcs between marked points of a circle add up to its circuit class

Let `s` be a finite nonempty set of points on the circle `ℝ / pℤ`, `p > 0`. The positive arcs from
the points of `s` to their cyclic successors (`AddCircle.positiveArc`, `Set.cyclicSucc`) run
together once around the circle, so the sum of their singular `1`-chains is a cycle in the circuit
class `AddCircle.fundamentalClass p` (`AddCircle.H₁AddEquivHomology_mk_sum_positiveArc`). This is
how the class of a closed curve that is cut at finitely many points is read off its pieces.

The proof does not order the points of `s`. Fix `φ ∈ s` and let `A θ` be the chain of the positive
arc from `θ` to `φ`. Modulo boundaries the arc from `θ` to its successor `θ'` is `A θ - A θ'`,
except that it is `A θ` when `θ' = φ`; since `θ ↦ θ'` permutes `s`, the sum over `s` is `A φ`, one
full turn starting at `φ`.

## Main results

* `AddCircle.H₁AddEquivHomology_loopClass_positiveArc_self`: one full turn, from any point,
  represents the circuit class.
* `AddCircle.H₁AddEquivHomology_mk_sum_positiveArc`: the arcs between consecutive marked points add
  up to the circuit class.
-/

public section

open CategoryTheory TauCeti TauCeti.HurewiczOne

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)]

/-- One full positive turn around the circle represents the circuit class, whatever its starting
point. -/
@[simp↓]
theorem H₁AddEquivHomology_loopClass_positiveArc_self (θ : AddCircle p) :
    H₁AddEquivHomology ℤ (TopCat.of (AddCircle p))
      (loopClass ℤ (X := TopCat.of (AddCircle p)) (positiveArc θ θ)) = fundamentalClass p := by
  rw [← singularHomologyMap_addRight ℤ 1 θ (fundamentalClass p), fundamentalClass_def,
    ContinuousMap.singularHomologyMap_loopClass]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  rw [Path.map_coe, Function.comp_apply, zsmulLoop_apply, positiveArc_apply]
  simp [add_comm]

variable {s : Set (AddCircle p)} [Finite s]

/-- The positive arc from a marked point `θ` to its successor, modulo boundaries: the arc from `θ`
to a marked point `φ` minus the arc from the successor to `φ`, with a full turn added when the
successor is `φ`. -/
private theorem mkQ_pathChain_positiveArc [DecidableEq s] (θ φ : s) :
    (boundaries₁ ℤ (TopCat.of (AddCircle p))).mkQ
        (pathChain ℤ (positiveArc (θ : AddCircle p) (s.cyclicSucc θ)).toContinuousMap) =
      (boundaries₁ ℤ (TopCat.of (AddCircle p))).mkQ
          (pathChain ℤ (positiveArc (θ : AddCircle p) φ).toContinuousMap) -
        (boundaries₁ ℤ (TopCat.of (AddCircle p))).mkQ
          (pathChain ℤ (positiveArc (s.cyclicSucc θ : AddCircle p) φ).toContinuousMap) +
        if s.cyclicSucc θ = φ then (boundaries₁ ℤ (TopCat.of (AddCircle p))).mkQ
          (pathChain ℤ (positiveArc (φ : AddCircle p) φ).toContinuousMap) else 0 := by
  split_ifs with h
  · subst h
    rw [sub_add_cancel]
  · have h₁ := pathChain_add_sub_trans_mem_boundaries₁ ℤ (X := TopCat.of (AddCircle p))
      (positiveArc (θ : AddCircle p) (s.cyclicSucc θ))
      (positiveArc (s.cyclicSucc θ : AddCircle p) φ)
    have h₂ := pathChain_sub_mem_boundaries₁_of_homotopy ℤ (X := TopCat.of (AddCircle p))
      (positiveArc_trans_homotopic (positiveArcLength_cyclicSucc_add h)).some
    rw [add_zero, ← map_sub, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    convert add_mem h₁ h₂ using 1
    abel

variable [Fintype s]

/-- The arcs from the points of a finite set to their cyclic successors form a cycle. -/
theorem sum_pathChain_positiveArc_mem_cycles₁ :
    ∑ θ : s, pathChain ℤ (X := TopCat.of (AddCircle p))
        (positiveArc (θ : AddCircle p) (s.cyclicSucc θ)).toContinuousMap ∈
      cycles₁ ℤ (TopCat.of (AddCircle p)) := by
  refine mem_cycles₁ ?_
  rw [map_sum]
  simpa only [singularChains_d_pathChain, Path.coe_toContinuousMap, Path.source, Path.target,
    Equiv.symm_symm] using Equiv.Perm.sum_comp_symm_sub_eq_zero s.cyclicSucc.symm fun θ : s ↦
      pointChain ℤ (X := TopCat.of (AddCircle p)) (θ : AddCircle p)

/-- **The arcs between consecutive marked points add up to the circuit class.** For a finite
nonempty set `s` of points of the circle `ℝ / pℤ`, `p > 0`, the sum of the chains of the positive
arcs from the points of `s` to their cyclic successors represents
`AddCircle.fundamentalClass p`. -/
theorem H₁AddEquivHomology_mk_sum_positiveArc (hs : s.Nonempty) :
    H₁AddEquivHomology ℤ (TopCat.of (AddCircle p))
      (H₁.mk ⟨_, sum_pathChain_positiveArc_mem_cycles₁ (s := s)⟩) = fundamentalClass p := by
  classical
  let φ : s := ⟨hs.some, hs.some_mem⟩
  rw [← H₁AddEquivHomology_loopClass_positiveArc_self (φ : AddCircle p), loopClass_def]
  refine congrArg _ ((H₁.mk_eq_mk_iff _ _).2 ?_)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
  -- The differences of the arcs to `φ` cancel, since the successor permutes `s`.
  have hcancel : ∑ θ : s, ((boundaries₁ ℤ (TopCat.of (AddCircle p))).mkQ
        (pathChain ℤ (positiveArc (θ : AddCircle p) φ).toContinuousMap) -
      (boundaries₁ ℤ (TopCat.of (AddCircle p))).mkQ
        (pathChain ℤ (positiveArc (s.cyclicSucc θ : AddCircle p) φ).toContinuousMap)) = 0 := by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    simpa only [neg_sub, Equiv.symm_symm] using
      Equiv.Perm.sum_comp_symm_sub_eq_zero s.cyclicSucc.symm fun θ : s ↦
        (boundaries₁ ℤ (TopCat.of (AddCircle p))).mkQ
          (pathChain ℤ (positiveArc (θ : AddCircle p) φ).toContinuousMap)
  simp only [mkQ_pathChain_positiveArc _ φ, Finset.sum_add_distrib]
  rw [hcancel, zero_add, Equiv.sum_comp s.cyclicSucc fun θ : s ↦ if θ = φ then
      (boundaries₁ ℤ (TopCat.of (AddCircle p))).mkQ
        (pathChain ℤ (positiveArc (φ : AddCircle p) φ).toContinuousMap) else 0]
  simp

end AddCircle
