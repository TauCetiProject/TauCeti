/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.InvariantSubmodule
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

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
reflections permute the roots of each length. If `P` is irreducible, then a symmetrizer is unique up
to a rational factor, it is proportional to the root lengths of every root-positive form, and it is
inversely proportional to every symmetrizer of the flip `P.flip`.

## Main definitions

* `RootPairing.IsSymmetrizer`: a positive symmetrizer of the pairings of a root pairing.

## Main results

* `RootPairing.isSymmetrizer_one_of_pairing_comm`: if the pairing of roots and coroots is symmetric,
  then the constant family `1` is a symmetrizer.
* `RootPairing.Base.exists_isSymmetrizer`: a symmetrizer of the simple roots of a base extends to a
  symmetrizer of a finite reduced root pairing.
* `RootPairing.IsSymmetrizer.apply_reflectionPerm`: a symmetrizer is reflection invariant.
* `RootPairing.IsSymmetrizer.gcd_dvd_gcd_mul_pairingIn`: for every `ℓ`, `gcd(ℓ, dⱼ)` divides
  `gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`.
* `RootPairing.IsSymmetrizer.mul_eq_mul`: `dᵢ eⱼ = dⱼ eᵢ` for two symmetrizers `d` and `e` of an
  irreducible root pairing.
* `RootPairing.IsSymmetrizer.mul_eq_mul_of_flip`: `dᵢ eᵢ = dⱼ eⱼ` for a symmetrizer `d` of an
  irreducible root pairing `P` and a symmetrizer `e` of `P.flip`.
* `RootPairing.IsSymmetrizer.mul_rootLength_eq_mul_rootLength`: `dᵢ |αⱼ|² = dⱼ |αᵢ|²` for a
  root-positive form on an irreducible root pairing.
* `RootPairing.IsSymmetrizer.apply_eq_or`: two values of a symmetrizer of a finite reduced
  irreducible root pairing over a domain have ratio `1`, `2` or `3`, in one order or the other.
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

/-- **A symmetrizer of the simple roots extends to all roots**: positive integers `dᵢ` for the
simple roots with `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩` are the values of a symmetrizer of the root
pairing. The pairing may be reducible, and the roots need not span `M`. -/
theorem Base.exists_isSymmetrizer [Finite ι] [CharZero R] [IsDomain R] {P : RootPairing ι R M N}
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {d : ι → ℕ} (hpos : ∀ i ∈ b.support, 0 < d i)
    (hsymm : ∀ i ∈ b.support, ∀ j ∈ b.support,
      (d i : ℤ) * P.pairingIn ℤ j i = d j * P.pairingIn ℤ i j) :
    ∃ e : ι → ℕ, P.IsSymmetrizer e ∧ ∀ i ∈ b.support, e i = d i := by
  -- `ψ αᵢ = dᵢ αᵢ^∨` defines `ψ` on the span of the roots, `⟨x, ψ y⟩` is symmetric there, and
  -- along simple reflections every root `β` has an integer `e > 0` with `ψ β = e β^∨`
  let S := Submodule.span R (Set.range fun i : b.support ↦ P.root i)
  let B : Module.Basis b.support R S := Module.Basis.span b.linearIndepOn_root.linearIndependent
  let ψ := B.constr R fun i ↦ (d i : R) • P.coroot i
  have hB (i : b.support) : (B i : M) = P.root i := Module.Basis.coe_span_apply _ i
  have hψ (i : b.support) : ψ (B i) = (d i : R) • P.coroot i := B.constr_basis R _ i
  have hF : (P.toLinearMap.compl₂ ψ).comp (Submodule.subtype _) =
      ((P.toLinearMap.compl₂ ψ).comp (Submodule.subtype _)).flip :=
    LinearMap.ext_basis B B fun i j ↦ by
      have h := congrArg (algebraMap ℤ R) (hsymm i i.property j j.property)
      simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
      simp [hB, hψ, h]
  have hs (x y : S) : P.toLinearMap x (ψ y) = P.toLinearMap y (ψ x) := LinearMap.congr_fun₂ hF x y
  have hroot (i : ι) : ∃ e : ℕ, 0 < e ∧
      ∃ x : S, (x : M) = P.root i ∧ ψ x = (e : R) • P.coroot i := by
    induction i using b.induction_reflect with
    | h₀ i ih =>
      obtain ⟨e, he, x, hx, h⟩ := ih
      exact ⟨e, he, -x, by simp [hx], by simp [h]⟩
    | h₁ i hi => exact ⟨d i, hpos i hi, B ⟨i, hi⟩, hB _, hψ _⟩
    | h₂ i j ih hj =>
      obtain ⟨e, he, x, hx, h⟩ := ih
      have hxj : (d j : R) * P.pairing i j = e * P.pairing j i := by
        simpa [hB, hψ, hx, h] using hs x (B ⟨j, hj⟩)
      refine ⟨e, he, x - P.pairing i j • B ⟨j, hj⟩, by simp [hB, hx, reflection_apply_root], ?_⟩
      rw [map_sub, map_smul, h, hψ, coroot_reflectionPerm, coreflection_apply_coroot]
      linear_combination (norm := module) -hxj • P.coroot j
  choose e he x hx h using hroot
  refine ⟨e, ⟨he, fun i j ↦ (algebraMap ℤ R).injective_int ?_⟩, fun i hi ↦ ?_⟩
  · simpa [hx, h, ← P.algebraMap_pairingIn ℤ] using hs (x j) (x i)
  · have hxi : x i = B ⟨i, hi⟩ := Subtype.ext ((hx i).trans (hB ⟨i, hi⟩).symm)
    have h2 := congrArg (P.toLinearMap (P.root i)) ((h i).symm.trans (hxi ▸ hψ ⟨i, hi⟩))
    simpa using h2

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

namespace IsSymmetrizer

variable [CharZero R] {P} [P.IsIrreducible] {d e : ι → ℕ}

/-- **A symmetrizer of an irreducible root pairing is unique up to a rational factor.** -/
theorem mul_eq_mul (hd : P.IsSymmetrizer d) (he : P.IsSymmetrizer e) (i j : ι) :
    d i * e j = d j * e i := by
  obtain ⟨k, hk, h⟩ := exists_apply_eq_and_pairingIn_ne_zero (P := P) (f := fun k ↦ (d k, e k))
    (fun i j ↦ by rw [hd.apply_reflectionPerm, he.apply_reflectionPerm]) i j
  obtain ⟨hdk, hek⟩ := Prod.mk.inj hk
  rw [← hdk, ← hek]
  have : (d i : ℤ) * e k = d k * e i := mul_right_cancel₀ h <| by
    linear_combination (e k : ℤ) * hd.mul_pairingIn i k - (d k : ℤ) * he.mul_pairingIn i k
  exact_mod_cast this

/-- **The symmetrizers of an irreducible root pairing and of its flip are inversely
proportional.** -/
theorem mul_eq_mul_of_flip (hd : P.IsSymmetrizer d) (he : P.flip.IsSymmetrizer e) (i j : ι) :
    d i * e i = d j * e j := by
  obtain ⟨k, hk, h⟩ := exists_apply_eq_and_pairingIn_ne_zero (P := P) (f := fun k ↦ (d k, e k))
    (fun i j ↦ Prod.ext (hd.apply_reflectionPerm i j) (he.apply_reflectionPerm i j)) i j
  obtain ⟨hdk, hek⟩ := Prod.mk.inj hk
  rw [← hdk, ← hek]
  have h' := he.mul_pairingIn i k
  rw [pairingIn_flip, pairingIn_flip] at h'
  have : (d i : ℤ) * e i = d k * e k := mul_right_cancel₀ h <| by
    linear_combination (e i : ℤ) * hd.mul_pairingIn i k + (d k : ℤ) * h'
  exact_mod_cast this

/-- **A symmetrizer of an irreducible root pairing is proportional to the root lengths of every
root-positive form.** -/
theorem mul_rootLength_eq_mul_rootLength {S : Type*} [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] [Algebra S R] [FaithfulSMul S R] [Module S M] [IsScalarTower S R M]
    [P.IsValuedIn S] (hd : P.IsSymmetrizer d) (B : P.RootPositiveForm S) (i j : ι) :
    (d i : S) * B.rootLength j = d j * B.rootLength i := by
  obtain ⟨k, hk, h⟩ := exists_apply_eq_and_pairing_ne_zero (P := P)
    (f := fun k ↦ (d k, B.rootLength k))
    (fun i j ↦ by rw [hd.apply_reflectionPerm, B.rootLength_reflectionPerm]) i j
  obtain ⟨hdk, hBk⟩ := Prod.mk.inj hk
  rw [← hdk, ← hBk]
  have h₀ : P.pairingIn S k i ≠ 0 := fun h0 ↦
    h (by rw [← P.algebraMap_pairingIn S, h0, map_zero])
  have h₁ : (d i : S) * P.pairingIn S k i = d k * P.pairingIn S i k := by
    rw [← P.algebraMap_pairingIn' S ℤ, ← P.algebraMap_pairingIn' S ℤ, algebraMap_int_eq, eq_intCast,
      eq_intCast]
    exact_mod_cast hd.mul_pairingIn i k
  refine mul_right_cancel₀ h₀ ?_
  linear_combination B.rootLength k * h₁ - (d k : S) * B.pairingIn_mul_eq_pairingIn_mul_swap i k

/-- Two values of a symmetrizer of a finite reduced irreducible root pairing over a domain have
ratio `1`, `2` or `3`, in one order or the other. This is Mathlib's
`RootPairing.InvariantForm.apply_eq_or` for symmetrizers. -/
theorem apply_eq_or [IsDomain R] [Finite ι] [P.IsReduced] (hd : P.IsSymmetrizer d) (i j : ι) :
    d i = d j ∨ d i = 2 * d j ∨ d i = 3 * d j ∨ d j = 2 * d i ∨ d j = 3 * d i := by
  have := Fintype.ofFinite ι
  let B := P.posRootForm ℤ
  -- the root lengths of `B` have these ratios, and `d` is proportional to them
  have hB : B.rootLength i = B.rootLength j ∨ B.rootLength i = 2 * B.rootLength j ∨
      B.rootLength i = 3 * B.rootLength j ∨ B.rootLength j = 2 * B.rootLength i ∨
        B.rootLength j = 3 * B.rootLength i := by
    simpa only [B.toInvariantForm_form, ← B.algebraMap_rootLength, ← map_mul,
      ← map_ofNat (algebraMap ℤ R), (FaithfulSMul.algebraMap_injective ℤ R).eq_iff]
      using B.toInvariantForm.apply_eq_or i j
  have h := hd.mul_rootLength_eq_mul_rootLength B i j
  have hi := (B.rootLength_pos i).ne'
  have hj := (B.rootLength_pos j).ne'
  zify
  refine hB.imp (fun h' ↦ ?_) (.imp (fun h' ↦ ?_) (.imp (fun h' ↦ ?_)
    (.imp (fun h' ↦ ?_) fun h' ↦ ?_)))
  · exact mul_right_cancel₀ hj (by linear_combination h + (d j : ℤ) * h')
  · exact mul_right_cancel₀ hj (by linear_combination h + (d j : ℤ) * h')
  · exact mul_right_cancel₀ hj (by linear_combination h + (d j : ℤ) * h')
  · exact mul_right_cancel₀ hi (by linear_combination (d i : ℤ) * h' - h)
  · exact mul_right_cancel₀ hi (by linear_combination (d i : ℤ) * h' - h)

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
