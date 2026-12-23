/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Symmetrizers of a crystallographic root pairing

A **symmetrizer** of a crystallographic root pairing `P` over a ring of characteristic zero,
where the integer pairings `⟨αᵢ, αⱼ^∨⟩` are determined by `P`, is a family `d` of positive
integers, one for each root, with `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩` (`RootPairing.IsSymmetrizer`).
The root lengths of a root-positive form with integer values form a symmetrizer
(`RootPairing.RootPositiveForm.isSymmetrizer`), and so do the numbers `d_β = (β, β)/2` for an
invariant form taking even values on the roots, which is how the symmetrizer of a Cartan matrix is
usually normalized.

A symmetrizer is invariant under the reflections (`RootPairing.IsSymmetrizer.apply_reflectionPerm`):
reflections permute the roots of each length.

## Main definitions

* `RootPairing.IsSymmetrizer`: a positive symmetrizer of the pairings of a root pairing.

## Main results

* `RootPairing.isSymmetrizer_one_of_pairing_comm`: if the pairing of roots and coroots is symmetric,
  then the constant family `1` is a symmetrizer.
* `RootPairing.IsSymmetrizer.apply_reflectionPerm`: a symmetrizer is reflection invariant.
* `RootPairing.IsSymmetrizer.gcd_dvd_gcd_mul_pairingIn`: for every `ℓ`, `gcd(ℓ, dⱼ)` divides
  `gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`.
* `RootPairing.IsSymmetrizer.exists_linearMap`: for a finite reduced pairing over a field with a
  base, some linear map `ψ : M → N` sends every root `β` to `d_β β^∨`.
* `RootPairing.RootPositiveForm.isSymmetrizer`: the root lengths of an integral root-positive form
  are a symmetrizer.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- A **symmetrizer** of a crystallographic root pairing: positive integers `dᵢ`, one for each
root, with `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`. -/
structure IsSymmetrizer [CharZero R] (d : ι → ℕ) : Prop where
  pos (i : ι) : 0 < d i
  mul_pairingIn (i j : ι) : (d i : ℤ) * P.pairingIn ℤ j i = d j * P.pairingIn ℤ i j

/-- If the pairing of roots and coroots is symmetric, as in the simply laced types, then the
constant family `1` is a symmetrizer. -/
theorem isSymmetrizer_one_of_pairing_comm [CharZero R]
    (h : ∀ i j, P.pairing i j = P.pairing j i) : P.IsSymmetrizer fun _ ↦ 1 where
  pos _ := one_pos
  mul_pairingIn i j := congrArg _ <| (algebraMap ℤ R).injective_int <| by
    rw [P.algebraMap_pairingIn, P.algebraMap_pairingIn, h]

namespace IsSymmetrizer

variable [CharZero R] {P} {d : ι → ℕ} (hd : P.IsSymmetrizer d)
include hd

/-- **A symmetrizer is invariant under the reflections**: `d (sᵢ j) = d j`. -/
theorem apply_reflectionPerm (i j : ι) : d (P.reflectionPerm i j) = d j := by
  by_cases hp : P.pairingIn ℤ i j = 0
  · rw [P.reflectionPerm_eq_of_pairing_eq_zero' (by rw [← P.algebraMap_pairingIn ℤ, hp, map_zero])]
  · -- the symmetry condition for `sᵢ j` and `i` gives `d (sᵢ j) ⟨αᵢ, αⱼ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`
    have h := hd.mul_pairingIn (P.reflectionPerm i j) i
    have h₁ : P.pairingIn ℤ i (P.reflectionPerm i j) = -P.pairingIn ℤ i j := by
      rw [pairingIn_reflectionPerm, pairingIn_reflectionPerm_self_left]
    have h₂ : P.pairingIn ℤ (P.reflectionPerm i j) i = -P.pairingIn ℤ j i := by
      rw [← pairingIn_reflectionPerm, pairingIn_reflectionPerm_self_right]
    have h₃ : (d (P.reflectionPerm i j) : ℤ) * P.pairingIn ℤ i j = d j * P.pairingIn ℤ i j := by
      linear_combination -h + (d (P.reflectionPerm i j) : ℤ) * h₁ - (d i : ℤ) * h₂ +
        hd.mul_pairingIn i j
    exact_mod_cast mul_right_cancel₀ hp h₃

/-- `gcd(ℓ, dⱼ)` divides `gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`. -/
theorem gcd_dvd_gcd_mul_pairingIn (ℓ : ℕ) (i j : ι) :
    ((ℓ.gcd (d j) : ℕ) : ℤ) ∣ (ℓ.gcd (d i) : ℕ) * P.pairingIn ℤ j i := by
  -- it divides `ℓ ⟨αⱼ, αᵢ^∨⟩`, and it divides `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    ← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) ?_
  have h := congrArg Int.natAbs (hd.mul_pairingIn i j)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  rw [h]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _

end IsSymmetrizer

/-- **A symmetrizer is the scaling of a linear map from roots to coroots**: for a finite reduced
pairing over a field with a base, some linear map `ψ : M → N` satisfies `ψ β = d_β β^∨` for every
root `β`. -/
theorem IsSymmetrizer.exists_linearMap [Finite ι] {K : Type*} [Field K] [CharZero K] [Module K M]
    [Module K N] {Q : RootPairing ι K M N} [Q.IsCrystallographic] [Q.IsReduced] {d : ι → ℕ}
    (hd : Q.IsSymmetrizer d) (b : Q.Base) :
    ∃ ψ : M →ₗ[K] N, ∀ i, ψ (Q.root i) = (d i : K) • Q.coroot i := by
  -- define `ψ` on the span of the simple roots, extend it to `M`, and propagate the identity from
  -- the simple roots to all roots along simple reflections
  let B := Module.Basis.span b.linearIndepOn_root.linearIndependent
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (B.constr K fun i ↦ (d i : K) • Q.coroot i)
  refine ⟨ψ, fun i ↦ ?_⟩
  have hsymm : ∀ j k, Q.pairing j k * d k = d j * Q.pairing k j := fun j k ↦ by
    have h := congrArg (algebraMap ℤ K) (hd.mul_pairingIn j k)
    simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
    linear_combination -h
  have hrefl : ∀ j k, ψ (Q.root j) = (d j : K) • Q.coroot j →
      ψ (Q.root k) = (d k : K) • Q.coroot k →
      ψ (Q.root (Q.reflectionPerm k j)) = (d (Q.reflectionPerm k j) : K) •
        Q.coroot (Q.reflectionPerm k j) := fun j k hj hk ↦ by
    rw [root_reflectionPerm, reflection_apply_root, coroot_reflectionPerm,
      coreflection_apply_coroot, hd.apply_reflectionPerm, map_sub, map_smul, hj, hk]
    -- the `αₖ^∨` coefficients agree by the symmetrizer identity
    linear_combination (norm := module) -(hsymm j k) • Q.coroot k
  have hsimple : ∀ j ∈ b.support, ψ (Q.root j) = (d j : K) • Q.coroot j := fun j hj ↦ by
    have h := LinearMap.congr_fun hψ (B ⟨j, hj⟩)
    rwa [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis,
      Module.Basis.coe_span_apply] at h
  exact b.induction_reflect (p := fun j ↦ ψ (Q.root j) = (d j : K) • Q.coroot j) i
    (fun j hj ↦ hrefl j j hj hj) hsimple fun j k hj hk ↦ hrefl j k hj (hsimple k hk)

/-- **The root lengths of an integral root-positive form are a symmetrizer.** -/
theorem RootPositiveForm.isSymmetrizer [CharZero R] (B : P.RootPositiveForm ℤ) :
    P.IsSymmetrizer fun i ↦ (B.rootLength i).toNat where
  pos i := Int.lt_toNat.mpr (B.rootLength_pos i)
  mul_pairingIn i j := by
    rw [Int.toNat_of_nonneg (B.rootLength_pos i).le, Int.toNat_of_nonneg (B.rootLength_pos j).le]
    linear_combination B.pairingIn_mul_eq_pairingIn_mul_swap i j

end RootPairing
