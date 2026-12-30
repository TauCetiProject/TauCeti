/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.NormForm
public import Mathlib.GroupTheory.Commutator.Basic
import TauCeti.Algebra.Quaternion.ReducedCharpoly

/-!
# The commutator subgroup of a quaternion division algebra

In a quaternion division algebra `D` over a field the commutator subgroup of `Dˣ` is the group of
the elements of reduced norm one: the group `SK₁(D)` is trivial. An element `u ≠ -1` of norm one is
`s (star s)⁻¹` for `s = 1 + u`, and `-1` is `s (star s)⁻¹` for `s = j`. The elements `s` and
`star s` have the same reduced trace and norm, so they are conjugate, and `u` is a commutator.

## Main results

* `QuaternionAlgebra.mem_commutator_units_iff`: a unit of a quaternion division algebra lies in
  the commutator subgroup exactly when its norm is one.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), Lemma 46.17.
-/

public section

open scoped Quaternion commutatorElement

namespace QuaternionAlgebra

variable {F : Type*} [Field F] {c₁ c₂ c₃ : F} [IsDomain ℍ[F,c₁,c₂,c₃]]

/-- A unit `u` with `u * star s = s` for some `s ≠ 0` lies in the commutator subgroup, since `s`
and `star s` are conjugate. -/
private theorem mem_commutator_of_mul_star_eq {u : ℍ[F,c₁,c₂,c₃]ˣ} {s : ℍ[F,c₁,c₂,c₃]}
    (hs : s ≠ 0) (h : u * star s = s) : u ∈ commutator ℍ[F,c₁,c₂,c₃]ˣ := by
  have hunit := (anisotropic_normForm_iff c₁ c₂ c₃).1
    ((isDomain_iff_anisotropic_normForm c₁ c₂ c₃).1 inferInstance)
  obtain ⟨t, rfl⟩ := hunit s hs
  obtain ⟨t', ht'⟩ := hunit (star (t : ℍ[F,c₁,c₂,c₃])) (star_ne_zero.2 hs)
  obtain ⟨c, hc⟩ := isConj_iff_reducedCharpoly_eq.2
    (reducedCharpoly_star (t : ℍ[F,c₁,c₂,c₃]))
  have hut : u * t' = t := Units.ext (by rw [Units.val_mul, ht', h])
  have hct : c * t' = t * c := Units.ext (by rw [Units.val_mul, Units.val_mul, ht', hc.eq])
  have hu : u = ⁅t, c⁻¹⁆ := by
    rw [eq_mul_inv_of_mul_eq hut, eq_inv_mul_of_mul_eq hct, commutatorElement_def]
    group
  exact hu ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top t) (Subgroup.mem_top c⁻¹)

/-- **The commutator subgroup of a quaternion division algebra** consists of the elements of
reduced norm one. -/
theorem mem_commutator_units_iff {u : ℍ[F,c₁,c₂,c₃]ˣ} :
    u ∈ commutator ℍ[F,c₁,c₂,c₃]ˣ ↔ normForm c₁ c₂ c₃ (u : ℍ[F,c₁,c₂,c₃]) = 1 := by
  constructor
  · intro hu
    have := Group.Abelianization.commutator_le_ker (Units.map (normFormMonoidHom c₁ c₂ c₃)) hu
    simpa [MonoidHom.mem_ker, Units.ext_iff] using this
  · intro hu
    have hu' : (u : ℍ[F,c₁,c₂,c₃]) * star (u : ℍ[F,c₁,c₂,c₃]) = 1 := by
      rw [self_mul_star, hu, coe_one]
    by_cases h : (1 + u : ℍ[F,c₁,c₂,c₃]) = 0
    · refine mem_commutator_of_mul_star_eq (s := ⟨0, 0, 1, 0⟩) (fun h0 ↦ ?_) ?_
      · simpa using congrArg imJ h0
      · rw [← neg_eq_of_add_eq_zero_right h]
        ext <;> simp
    · refine mem_commutator_of_mul_star_eq h ?_
      rw [star_add, star_one, mul_add, mul_one, hu', add_comm]

end QuaternionAlgebra
