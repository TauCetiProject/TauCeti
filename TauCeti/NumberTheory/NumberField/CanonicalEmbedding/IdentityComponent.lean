/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Normed.Algebra.Exponential.IdentityComponent

/-!
# The connected components of the units of the mixed space

The unit group of the mixed space `ℝ^r₁ × ℂ^r₂` of a number field is the product of `r₁` copies of
`ℝˣ` and `r₂` copies of `ℂˣ`, so its connected components are given by the signs at the real places.
A subgroup that contains all these signs therefore meets every connected component.

## Main results

* `TauCeti.NumberField.mixedEmbedding.connectedComponentOfOne_sup_eq_top_of_forall_sign_mem`: a
  subgroup of the units of the mixed space that contains the signs at the real places, such as the
  maximal compact subgroup, meets every connected component.
-/

public section

open NumberField NumberField.mixedEmbedding

namespace TauCeti.NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

/-- **The signs at the real places meet every component.** A subgroup of the unit group of the mixed
space `ℝ^r₁ × ℂ^r₂` that contains every element of square one with trivial complex components meets
every connected component. This applies to the maximal compact subgroup, and to the group of signs
at the real places. -/
theorem connectedComponentOfOne_sup_eq_top_of_forall_sign_mem
    {S : Subgroup (mixedSpace K)ˣ}
    (hS : ∀ u : (mixedSpace K)ˣ, u ^ 2 = 1 → u.val.2 = 1 → u ∈ S) :
    Subgroup.connectedComponentOfOne (mixedSpace K)ˣ ⊔ S = ⊤ := by
  classical
  refine eq_top_iff.2 fun u _ ↦ ?_
  have hu₁ (w) : u.val.1 w ≠ 0 :=
    left_ne_zero_of_mul_eq_one (congrFun (congrArg Prod.fst u.mul_inv) w)
  have hu₂ (w) : u.val.2 w ≠ 0 :=
    left_ne_zero_of_mul_eq_one (congrFun (congrArg Prod.snd u.mul_inv) w)
  -- The signs at the real places form a unit `s` of square `1`, and `u * s` is an exponential.
  let s₀ : mixedSpace K := (fun w ↦ SignType.sign (u.val.1 w), 1)
  have hs₀ : s₀ * s₀ = 1 := by
    ext w
    · obtain h | h := lt_or_gt_of_ne (hu₁ w) <;> simp [s₀, h]
    · simp [s₀]
  let s : (mixedSpace K)ˣ := ⟨s₀, s₀, hs₀, hs₀⟩
  let a : mixedSpace K :=
    (fun w ↦ Real.log |u.val.1 w|, fun w ↦ Complex.log (u.val.2 w))
  have ha : NormedSpace.exp a = ↑(u * s) := by
    ext w
    · simp [a, s, s₀, Prod.fst_exp, Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.exp_log_eq_abs (hu₁ w)]
    · simp [a, s, s₀, Prod.snd_exp, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_log (hu₂ w)]
  have hexp : u * s ∈ Subgroup.connectedComponentOfOne (mixedSpace K)ˣ :=
    mem_connectedComponentOfOne_iff_exists_prod_exp.2 ⟨[a], by simpa using ha⟩
  have h := Subgroup.mul_mem_sup hexp (hS s (Units.ext (by simpa [sq] using hs₀)) rfl)
  rwa [mul_assoc, show s * s = 1 from Units.ext hs₀, mul_one] at h

end TauCeti.NumberField.mixedEmbedding
