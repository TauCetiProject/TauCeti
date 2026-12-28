/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Basic
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Basic
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.InvariantSubmodule
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.RootWeight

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
* `RootPairing.IsSymmetrizer.weightEquivCoweight`: for a root system over a field, the isomorphism
  `M ≃ N` with `β ↦ d_β β^∨`.

## Main results

* `RootPairing.isSymmetrizer_one_of_pairing_comm`: if the pairing of roots and coroots is symmetric,
  then the constant family `1` is a symmetrizer.
* `RootPairing.Base.exists_isSymmetrizer`: a symmetrizer of the simple roots of a base extends to a
  symmetrizer of a finite reduced root pairing.
* `RootPairing.IsSymmetrizer.apply_reflectionPerm`: a symmetrizer is reflection invariant.
* `RootPairing.IsSymmetrizer.gcd_dvd_gcd_mul_pairingIn`: for every `ℓ`, `gcd(ℓ, dⱼ)` divides
  `gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`.
* `RootPairing.IsSymmetrizer.nsmul_coroot_sub_mem_closure`: if `α - β` is a sum of roots `αₖ`
  with `k ∈ s`, then `d_α α^∨ - d_β β^∨` is a sum of the scaled coroots `dₖ αₖ^∨` with `k ∈ s`.
* `RootPairing.IsSymmetrizer.mul_eq_mul`: `dᵢ eⱼ = dⱼ eᵢ` for two symmetrizers `d` and `e` of an
  irreducible root pairing.
* `RootPairing.IsSymmetrizer.mul_eq_mul_of_flip`: `dᵢ eᵢ = dⱼ eⱼ` for a symmetrizer `d` of an
  irreducible root pairing `P` and a symmetrizer `e` of `P.flip`.
* `RootPairing.IsSymmetrizer.mul_rootLength_eq_mul_rootLength`: `dᵢ |αⱼ|² = dⱼ |αᵢ|²` for a
  root-positive form on an irreducible root pairing.
* `RootPairing.IsSymmetrizer.apply_eq_or`: two values of a symmetrizer of a finite reduced
  irreducible root pairing over a domain have ratio `1`, `2` or `3`, in one order or the other.
* `RootPairing.IsSymmetrizer.restrictScalars'`: a symmetrizer of `P` is a symmetrizer of the root
  system `P.restrictScalars' K` on the spans of the roots and of the coroots over a subfield `K`.
* `RootPairing.IsSymmetrizer.root'_weightEquivCoweight`: the isomorphism `ψ = weightEquivCoweight`
  satisfies `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every weight `x`.
* `RootPairing.IsSymmetrizer.eq_weightEquivCoweight`: `weightEquivCoweight` is the only linear map
  with `β ↦ d_β β^∨`.
* `RootPairing.IsSymmetrizer.exists_linearEquiv`: for a balanced pairing over a field, whose roots
  need not span, some isomorphism `ψ : M ≃ N` sends every root `β` to `d_β β^∨` and satisfies
  `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every weight `x`.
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
  -- along simple reflections, every root `i` has an integer `n > 0` which satisfies the symmetry
  -- condition against each pair `(j, m)` that satisfies it against the simple roots
  have hroot (i : ι) : ∃ n : ℕ, 0 < n ∧ ∀ (j : ι) (m : ℕ),
      (∀ k ∈ b.support, (m : ℤ) * P.pairingIn ℤ k j = d k * P.pairingIn ℤ j k) →
        (m : ℤ) * P.pairingIn ℤ i j = n * P.pairingIn ℤ j i := by
    induction i using b.induction_simple_reflect with
    | h₁ i hi => exact ⟨d i, hpos i hi, fun j m h ↦ h i hi⟩
    | h₂ i k ih hk =>
      obtain ⟨n, hn, ih⟩ := ih
      refine ⟨n, hn, fun j m h ↦ ?_⟩
      rw [pairingIn_reflectionPerm_left_eq_sub, pairingIn_reflectionPerm,
        pairingIn_reflectionPerm_left_eq_sub]
      linear_combination ih j m h - P.pairingIn ℤ i k * h k hk -
        P.pairingIn ℤ j k * ih k (d k) fun l hl ↦ hsymm k hk l hl
  choose e he h using hroot
  -- the integer `e i` satisfies the condition against the simple roots
  have hs (i k : ι) (hk : k ∈ b.support) :
      (e i : ℤ) * P.pairingIn ℤ k i = d k * P.pairingIn ℤ i k :=
    (h i k (d k) fun l hl ↦ hsymm k hk l hl).symm
  refine ⟨e, ⟨he, fun i j ↦ h j i (e i) (hs i)⟩, fun i hi ↦ ?_⟩
  simpa using hs i i hi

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

/-- For a symmetrizer `d`, if `α - β` is a sum of roots `αₖ` with `k ∈ s`, then `d_α α^∨ - d_β β^∨`
is a sum of the scaled coroots `dₖ αₖ^∨` with `k ∈ s`. -/
theorem nsmul_coroot_sub_mem_closure [Finite ι] [IsDomain R] {s : Set ι} {i j : ι}
    (h : P.root i - P.root j ∈ AddSubmonoid.closure (P.root '' s)) :
    d i • P.coroot i - d j • P.coroot j ∈
      AddSubmonoid.closure ((fun k ↦ d k • P.coroot k) '' s) := by
  have hsymm (k l : ι) : P.root' l (d k • P.coroot k) = d l * P.coroot' l (P.root k) := by
    have h := congrArg (algebraMap ℤ R) (hd.mul_pairingIn k l)
    simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
    simpa using h
  have hspan (k : ι) : d k • P.coroot k ∈ P.flip.rootSpan ℤ := by
    rw [← P.flip_root]
    exact nsmul_mem (Submodule.subset_span (Set.mem_range_self k)) _
  -- a sum of roots and the corresponding sum of scaled coroots have proportional pairings
  obtain ⟨y, hy, hyspan, hyx⟩ : ∃ y ∈ AddSubmonoid.closure ((fun k ↦ d k • P.coroot k) '' s),
      y ∈ P.flip.rootSpan ℤ ∧ ∀ l, P.root' l y = d l * P.coroot' l (P.root i - P.root j) := by
    generalize P.root i - P.root j = x at h ⊢
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact ⟨_, AddSubmonoid.subset_closure ⟨k, hk, rfl⟩, hspan k, hsymm k⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨y, hy, hys, hyx⟩ := hx
      obtain ⟨y', hy', hys', hyx'⟩ := hx'
      exact ⟨y + y', add_mem hy hy', add_mem hys hys', fun l ↦ by
        rw [map_add, hyx, hyx', map_add, mul_add]⟩
  -- so they agree, an element of the coroot lattice being determined by its pairings with the roots
  rwa [sub_eq_zero.mp (P.flip.eq_zero_of_mem_rootSpan_of_forall_coroot'_eq_zero
    (sub_mem (sub_mem (hspan i) (hspan j)) hyspan) fun l ↦ ?_)]
  rw [← P.flip.flip_root', flip_flip, map_sub, map_sub, hsymm, hsymm, hyx, map_sub,
    mul_sub, sub_self]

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

/-- **The symmetry of a linear map `ψ` with `ψ β = d_β β^∨` for every root `β`**: on the span of the
roots, `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩`. -/
theorem root'_apply_of_mem_rootSpan {ψ : M →ₗ[R] N}
    (hψ : ∀ i, ψ (P.root i) = (d i : R) • P.coroot i) (i : ι) {x : M} (hx : x ∈ P.rootSpan R) :
    P.root' i (ψ x) = d i * P.coroot' i x := by
  let g : M →ₗ[R] R := (d i : R) • P.coroot' i
  suffices H : Set.EqOn (P.root' i ∘ₗ ψ) g (Set.range P.root) from
    LinearMap.eqOn_span (f := P.root' i ∘ₗ ψ) H hx
  rintro _ ⟨j, rfl⟩
  have h := congrArg (algebraMap ℤ R) (hd.mul_pairingIn i j)
  simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
  simpa [g, hψ] using h.symm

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

/-- **A symmetrizer of a root pairing is a symmetrizer of its restriction to the spans** of the
roots and of the coroots over a subfield `K` in which the pairings take values. -/
theorem IsSymmetrizer.restrictScalars' {ι L M N : Type*} [Field L] [CharZero L] [AddCommGroup M]
    [Module L M] [AddCommGroup N] [Module L N] {P : RootPairing ι L M N} [P.IsCrystallographic]
    {d : ι → ℕ} (hd : P.IsSymmetrizer d) (K : Type*) [Field K] [CharZero K] [Algebra K L]
    [Module K M] [Module K N] [IsScalarTower K L M] [IsScalarTower K L N] [P.IsBalanced]
    [P.IsValuedIn K] : (P.restrictScalars' K).IsSymmetrizer d where
  pos := hd.pos
  mul_pairingIn i j := by simpa using hd.mul_pairingIn i j

section WeightEquivCoweight

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsCrystallographic] {d : ι → ℕ}

/-- The values `d_β ⟨x, β^∨⟩` of a weight `x` at all coroots, scaled by `d`. -/
private def scaledCorootValues (P : RootPairing ι K M N) (d : ι → ℕ) : M →ₗ[K] ι → K :=
  LinearMap.pi fun i ↦ (d i : K) • P.coroot' i

/-- The values `⟨β, y⟩` of a coweight `y` at all roots. -/
private def rootValues (P : RootPairing ι K M N) : N →ₗ[K] ι → K :=
  LinearMap.pi P.root'

omit [CharZero K] [P.IsCrystallographic] in
private theorem scaledCorootValues_apply (x : M) (i : ι) :
    scaledCorootValues P d x i = d i * P.coroot' i x := by
  simp [scaledCorootValues]

omit [CharZero K] [P.IsCrystallographic] in
private theorem rootValues_apply (y : N) (i : ι) : rootValues P y i = P.root' i y := by
  simp [rootValues]

variable (hd : P.IsSymmetrizer d)

include hd in
private theorem IsSymmetrizer.scaledCorootValues_root (j : ι) :
    scaledCorootValues P d (P.root j) = (d j : K) • rootValues P (P.coroot j) := by
  ext i
  have h := congrArg (algebraMap ℤ K) (hd.mul_pairingIn i j)
  simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
  simpa [scaledCorootValues_apply, rootValues_apply] using h

include hd in
private theorem IsSymmetrizer.range_scaledCorootValues [P.IsRootSystem] :
    LinearMap.range (scaledCorootValues P d) = LinearMap.range (rootValues P) := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← IsRootSystem.span_root_eq_top (P := P), Submodule.map_span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨(d j : K) • P.coroot j, by rw [map_smul, hd.scaledCorootValues_root]⟩
  · rw [LinearMap.range_eq_map, ← IsRootSystem.span_coroot_eq_top (P := P), Submodule.map_span_le]
    rintro _ ⟨j, rfl⟩
    have hj : (d j : K) ≠ 0 := by exact_mod_cast (hd.pos j).ne'
    exact ⟨(d j : K)⁻¹ • P.root j, by rw [map_smul, hd.scaledCorootValues_root, inv_smul_smul₀ hj]⟩

include hd in
private theorem IsSymmetrizer.injective_scaledCorootValues [P.IsRootSystem] :
    Function.Injective (scaledCorootValues P d) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦
    P.eq_zero_iff_forall_coroot'_eq_zero.mpr fun i ↦ ?_
  have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  have hxi := congrFun hx i
  rw [scaledCorootValues_apply, Pi.zero_apply] at hxi
  exact (mul_eq_zero.mp hxi).resolve_left hi

omit [CharZero K] [P.IsCrystallographic] in
private theorem injective_rootValues [P.IsRootSystem] : Function.Injective (rootValues P) :=
  (injective_iff_map_eq_zero _).mpr fun y hy ↦
    P.flip.eq_zero_iff_forall_coroot'_eq_zero.mpr fun i ↦ by
      simpa [rootValues_apply] using congrFun hy i

/-- **The isomorphism of weights and coweights given by a symmetrizer** `d` of a root system: the
linear map with `β ↦ d_β β^∨` for every root `β`. -/
noncomputable def IsSymmetrizer.weightEquivCoweight [P.IsRootSystem] : M ≃ₗ[K] N :=
  -- a weight `x` and a coweight `y` correspond if `d_β ⟨x, β^∨⟩ = ⟨β, y⟩` for every root `β`
  .ofInjective _ hd.injective_scaledCorootValues ≪≫ₗ .ofEq _ _ hd.range_scaledCorootValues ≪≫ₗ
    (LinearEquiv.ofInjective _ injective_rootValues).symm

private theorem IsSymmetrizer.rootValues_weightEquivCoweight [P.IsRootSystem] (x : M) :
    rootValues P (hd.weightEquivCoweight x) = scaledCorootValues P d x := by
  simp [weightEquivCoweight]

/-- **The isomorphism of weights and coweights is symmetric**: `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every
root `β` and every weight `x`. -/
@[simp]
theorem IsSymmetrizer.root'_weightEquivCoweight [P.IsRootSystem] (i : ι) (x : M) :
    P.root' i (hd.weightEquivCoweight x) = d i * P.coroot' i x := by
  rw [← rootValues_apply, hd.rootValues_weightEquivCoweight, scaledCorootValues_apply]

@[simp]
theorem IsSymmetrizer.weightEquivCoweight_root [P.IsRootSystem] (i : ι) :
    hd.weightEquivCoweight (P.root i) = (d i : K) • P.coroot i :=
  injective_rootValues <| by
    rw [hd.rootValues_weightEquivCoweight, hd.scaledCorootValues_root, map_smul]

@[simp]
theorem IsSymmetrizer.weightEquivCoweight_symm_coroot [P.IsRootSystem] (i : ι) :
    hd.weightEquivCoweight.symm (P.coroot i) = (d i : K)⁻¹ • P.root i := by
  have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  rw [LinearEquiv.symm_apply_eq, map_smul, weightEquivCoweight_root, inv_smul_smul₀ hi]

/-- The isomorphism of weights and coweights is the only linear map with `β ↦ d_β β^∨` for every
root `β`. -/
theorem IsSymmetrizer.eq_weightEquivCoweight [P.IsRootSystem] {ψ : M →ₗ[K] N}
    (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i) : ψ = hd.weightEquivCoweight :=
  LinearMap.ext_on_range IsRootSystem.span_root_eq_top fun i ↦
    (hψ i).trans (hd.weightEquivCoweight_root i).symm

include hd in
/-- **A symmetrizer is the scaling of a linear isomorphism of weights with coweights**: for a
balanced pairing over a field, some linear isomorphism `ψ : M ≃ N` satisfies `ψ β = d_β β^∨` for
every root `β` and `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every root `β` and every weight `x`. The roots need
not span `M`; if they do, `ψ` is unique (`RootPairing.IsSymmetrizer.eq_weightEquivCoweight`). -/
theorem IsSymmetrizer.exists_linearEquiv [P.IsBalanced] :
    ∃ ψ : M ≃ₗ[K] N, (∀ i, ψ (P.root i) = (d i : K) • P.coroot i) ∧
      ∀ i x, P.root' i (ψ x) = d i * P.coroot' i x := by
  -- on the span of the roots, `ψ` is the isomorphism `e₁` for the root system there, so the
  -- complements `P.corootKer` and `P.flip.corootKer` of the spans have the same dimension
  have : Module.IsReflexive K M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive K N := .of_isPerfPair P.flip.toLinearMap
  have hM := P.isCompl_rootSpan_corootKer
  have hN : IsCompl (P.corootSpan K) P.flip.corootKer := P.flip.isCompl_rootSpan_corootKer
  let e₁ : P.rootSpan K ≃ₗ[K] P.corootSpan K := (hd.restrictScalars' K).weightEquivCoweight
  have hrank : Module.finrank K P.corootKer = Module.finrank K P.flip.corootKer := by
    have h₁ := Submodule.finrank_add_eq_of_isCompl hM
    have h₂ := Submodule.finrank_add_eq_of_isCompl hN
    have h₃ := Module.finrank_of_isPerfPair P.toLinearMap
    have h₄ := e₁.finrank_eq
    lia
  let e₂ : P.corootKer ≃ₗ[K] P.flip.corootKer := .ofFinrankEq _ _ hrank
  let ψ : M ≃ₗ[K] N := (Submodule.prodEquivOfIsCompl _ _ hM).symm ≪≫ₗ
    (e₁.prodCongr e₂) ≪≫ₗ Submodule.prodEquivOfIsCompl _ _ hN
  have hψ₁ (x : P.rootSpan K) : ψ x = e₁ x := by
    simp [ψ]
  have hψ₂ (x : P.corootKer) : ψ x = e₂ x := by
    simp [ψ]
  have he₁ (i : ι) :
      e₁ ((P.restrictScalars' K).root i) = (d i : K) • (P.restrictScalars' K).coroot i :=
    (hd.restrictScalars' K).weightEquivCoweight_root i
  have hroot (i : ι) : ψ (P.root i) = (d i : K) • P.coroot i := by
    rw [← P.restrictScalars_coe_root K, hψ₁, he₁, Submodule.coe_smul,
      P.restrictScalars_coe_coroot K]
  refine ⟨ψ, hroot, fun i x ↦ ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hM.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hz₁ : P.coroot' i z = 0 := P.mem_corootKer.mp hz i
  have hz₂ : P.root' i (ψ z) = 0 := by
    rw [hψ₂ ⟨z, hz⟩]
    exact P.flip.mem_corootKer.mp (e₂ ⟨z, hz⟩).property i
  rw [map_add, map_add, map_add, hz₁, hz₂, add_zero, add_zero]
  exact hd.root'_apply_of_mem_rootSpan (ψ := ψ.toLinearMap) hroot i hy

end WeightEquivCoweight

/-- **The root lengths of an integral root-positive form are a symmetrizer.** -/
theorem RootPositiveForm.isSymmetrizer [CharZero R] (B : P.RootPositiveForm ℤ) :
    P.IsSymmetrizer fun i ↦ (B.rootLength i).toNat where
  pos i := Int.lt_toNat.mpr (B.rootLength_pos i)
  mul_pairingIn i j := by
    rw [Int.toNat_of_nonneg (B.rootLength_pos i).le, Int.toNat_of_nonneg (B.rootLength_pos j).le]
    linear_combination B.pairingIn_mul_eq_pairingIn_mul_swap i j

end RootPairing
