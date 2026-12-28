/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Group.Units.Opposite

/-!
# Units fixed by endomorphisms and inverted by anti-endomorphisms

Let `A` be a semiring that is an algebra over a commutative semiring `k`, let `Φ` be a set of
algebra endomorphisms of `A` and let `Ψ` be a set of algebra anti-endomorphisms of `A`, written as
homomorphisms `A →ₐ[k] Aᵐᵒᵖ`. The units `u` of `A` with `φ u = u` for all `φ ∈ Φ` and `ψ u = u⁻¹`
for all `ψ ∈ Ψ` form a subgroup of `Aˣ`. For a matrix algebra over a commutative ring and the
adjoint anti-endomorphism `a ↦ J aᵀ J⁻¹` of a nondegenerate bilinear form this is the isometry group
of the form
(`TauCeti.ConstantForm.fixedInvertedUnits_transposeConjAlgHom_eq_pointsSubgroup`); adding the inner
automorphisms by a set of units to `Φ` gives the centralizer of that set in the isometry group.

If `A` is a ring, put `u_z = 1 + z (u - 1)` and `v_z = 1 + z (u⁻¹ - 1)` for `z : k`. An endomorphism
that fixes `u` fixes `u_z` and `v_z`, and an anti-endomorphism that inverts `u` exchanges them. So
`u_z v_z⁻¹` lies in the group whenever `u_z` and `v_z` are invertible.

## Main definitions

* `TauCeti.fixedInvertedUnits`: the group of units fixed by `Φ` and inverted by `Ψ`.

## Main results

* `TauCeti.one_add_smul_sub_one_mul_inv_mem_fixedInvertedUnits`: the element `u_z v_z⁻¹`
  lies in the group.
-/

public section

open MulOpposite

namespace TauCeti

section Semiring

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- The units `u` of an algebra with `φ u = u` for every endomorphism `φ ∈ Φ` and `ψ u = u⁻¹` for
every anti-endomorphism `ψ ∈ Ψ`. -/
def fixedInvertedUnits (Φ : Set (A →ₐ[k] A)) (Ψ : Set (A →ₐ[k] Aᵐᵒᵖ)) : Subgroup Aˣ where
  carrier := {u | (∀ φ ∈ Φ, φ u = u) ∧ ∀ ψ ∈ Ψ, ψ u = op (↑u⁻¹ : A)}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    refine ⟨fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩
    · rw [Units.val_mul, map_mul, hu.1 φ hφ, hv.1 φ hφ]
    · rw [Units.val_mul, map_mul, hu.2 ψ hψ, hv.2 ψ hψ, mul_inv_rev, Units.val_mul, op_mul]
  inv_mem' {u} hu := by
    refine ⟨fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩
    · have h : Units.map (φ : A →* A) u = u := Units.ext (hu.1 φ hφ)
      simpa using congrArg (fun v : Aˣ ↦ (↑v⁻¹ : A)) h
    · have h : Units.map (ψ : A →* Aᵐᵒᵖ) u = Units.opEquiv.symm (op u⁻¹) :=
        Units.ext (hu.2 ψ hψ)
      simpa using congrArg (fun v : Aᵐᵒᵖˣ ↦ (↑v⁻¹ : Aᵐᵒᵖ)) h

variable {Φ Φ' : Set (A →ₐ[k] A)} {Ψ Ψ' : Set (A →ₐ[k] Aᵐᵒᵖ)} {u : Aˣ}

@[simp]
theorem mem_fixedInvertedUnits :
    u ∈ fixedInvertedUnits Φ Ψ ↔ (∀ φ ∈ Φ, φ u = u) ∧ ∀ ψ ∈ Ψ, ψ u = op (↑u⁻¹ : A) :=
  Iff.rfl

/-- Imposing more equations gives a smaller group. -/
theorem fixedInvertedUnits_anti (hΦ : Φ ⊆ Φ') (hΨ : Ψ ⊆ Ψ') :
    fixedInvertedUnits Φ' Ψ' ≤ fixedInvertedUnits Φ Ψ :=
  fun _ hu ↦ ⟨fun φ hφ ↦ hu.1 φ (hΦ hφ), fun ψ hψ ↦ hu.2 ψ (hΨ hψ)⟩

end Semiring

/-- If `u` is fixed by `Φ` and inverted by `Ψ`, so is `p * q⁻¹`, where `p = 1 + z (u - 1)` and
`q = 1 + z (u⁻¹ - 1)` are assumed to be units. -/
theorem one_add_smul_sub_one_mul_inv_mem_fixedInvertedUnits {k A : Type*} [CommSemiring k]
    [Ring A] [Algebra k A] {Φ : Set (A →ₐ[k] A)} {Ψ : Set (A →ₐ[k] Aᵐᵒᵖ)} {u : Aˣ}
    (hu : u ∈ fixedInvertedUnits Φ Ψ) {z : k} {p q : Aˣ}
    (hp : (p : A) = 1 + z • ((u : A) - 1)) (hq : (q : A) = 1 + z • ((↑u⁻¹ : A) - 1)) :
    p * q⁻¹ ∈ fixedInvertedUnits Φ Ψ := by
  have hu' := inv_mem hu
  have hpq : Commute q p := Units.ext <| by
    rw [Units.val_mul, Units.val_mul, hp, hq]
    have h : Commute (↑u⁻¹ : A) (u : A) := (Commute.refl (u : A)).units_inv_left
    exact Commute.add_left (.one_left _) <| .add_right (.one_right _) <| .smul_left (.smul_right
      (.sub_left (.sub_right h (.one_right _)) (.one_left _)) z) z
  refine ⟨fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have hp' : Units.map (φ : A →* A) p = p := Units.ext <| by simp [hp, hu.1 φ hφ]
    have hq' : Units.map (φ : A →* A) q = q := Units.ext <| by simp [hq, hu'.1 φ hφ]
    have h : Units.map (φ : A →* A) (p * q⁻¹) = p * q⁻¹ := by rw [map_mul, map_inv, hp', hq']
    simpa using congrArg Units.val h
  · have hp' : Units.map (ψ : A →* Aᵐᵒᵖ) p = Units.opEquiv.symm (op q) := Units.ext <| by
      simp [hp, hq, hu.2 ψ hψ]
    have hq' : Units.map (ψ : A →* Aᵐᵒᵖ) q = Units.opEquiv.symm (op p) := Units.ext <| by
      simp [hp, hq, hu'.2 ψ hψ]
    have h : Units.map (ψ : A →* Aᵐᵒᵖ) (p * q⁻¹) = Units.opEquiv.symm (op (p * q⁻¹)⁻¹) := by
      rw [map_mul, map_inv, hp', hq']
      simp [← op_inv, ← map_inv, hpq.inv_right.eq]
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.coe_opEquiv_symm, unop_op] using
      congrArg Units.val h

end TauCeti
