/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.System.Classes
import TauCeti.RingTheory.Ideal.Operations.LinearMap

/-!
# The depth of a class for the raising operators on the right

Let `S` be a `TauCeti.BosonSystem` and let `A` be a local ring with maximal ideal `𝔪` such that
every parameter of `S` is the image of an element of `𝔪`. For a class `x` and an index `i`, the
largest `n` such that `Eᵢ'ⁿ x` is not zero modulo `𝔪` is Kashiwara's `εᵢ*(x)`. This file studies the
condition `εᵢ*(x) ≥ n`, written as `(S.flipE i ^ n) x ∉ 𝔪 L`, where `L` is the lattice of all words.

For the half algebra and a dominant weight `λ`, Kashiwara's theorem, which is not proved here, says
that the classes sent to zero in the crystal of `V(λ)` are those with `εᵢ*(x) > ⟨λ, αᵢ^∨⟩` for
some `i`.

## Main results

* `TauCeti.BosonSystem.E_pow_mem_smul_wordLattice_or`,
  `TauCeti.BosonSystem.flipE_pow_mem_smul_wordLattice_or`: a power of a raising operator sends a
  class to zero or to a class, from which the same power of the lowering operator recovers the first
  class.
* `TauCeti.BosonSystem.flipE_pow_mem_of_flipE_pow_F_mem`,
  `TauCeti.BosonSystem.flipE_pow_E_mem`: the operators `Fⱼ` do not lower `εᵢ*`, and the operators
  `Eⱼ` do not raise it.
* `TauCeti.BosonSystem.flipE_pow_mem_iff_of_sub_stringVec_mem`: the value of `εᵢ*` on the members of
  a string on the left, `εᵢ*(l^(n-s) κ_s) = s + max (n - m) 0` for a string of weight `m`.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for `εᵢ*`.
-/

public section

namespace TauCeti

namespace BosonSystem

open Finsupp _root_.IsLocalRing TwoSidedBoson

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V] {S : BosonSystem I K V}

private theorem flipE_pow_flipF_pow (i : I) (n : ℕ) (x : V) :
    (S.flipE i ^ n) ((S.flipF i ^ n) x) = x := by
  simpa only [pow_apply_eq_iterate] using
    Function.LeftInverse.iterate (S.flipE_flipF_eq_self i) n x

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
  (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
  {β : I →₀ ℕ} {x : V}

omit [IsLocalRing A] in
private theorem F_pow_mem_smul_lattice {J : Ideal A} (i : I) (hx : x ∈ J • S.lattice A β) (n : ℕ) :
    (S.F i ^ n) x ∈ J • S.lattice A (β + single i n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, single_add, ← add_assoc]
    exact apply_mem_smul_contentWordLattice i ih

include hpA

/-! ### Powers of the operators on the classes -/

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`, which
acts on `V` through `K`. Then the powers of `Fᵢ'` map classes to classes. -/
theorem flipF_pow_mem_classes (i : I) (hx : x ∈ S.classes A β) (n : ℕ) :
    (S.flipF i ^ n) x ∈ S.classes A (β + single i n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, single_add, ← add_assoc]
    exact flipF_mem_classes hpA i ih

private theorem E_pow_mem_smul_wordLattice (i : I)
    (hx : x ∈ maximalIdeal A • wordLattice A S.F S.u) (n : ℕ) :
    (S.E i ^ n) x ∈ maximalIdeal A • wordLattice A S.F S.u := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact Submodule.map_mem_smul (fun _ => E_mem_wordLattice hpA i) ih

private theorem flipE_pow_mem_smul_wordLattice (i : I)
    (hx : x ∈ maximalIdeal A • wordLattice A S.F S.u) (n : ℕ) :
    (S.flipE i ^ n) x ∈ maximalIdeal A • wordLattice A S.F S.u := by
  rw [← wordLattice_flip hpA] at hx ⊢
  rw [← flip_E]
  exact E_pow_mem_smul_wordLattice (S := S.flip) (by simpa only [flip_param] using hpA) i hx n

private theorem flipF_pow_mem_smul_wordLattice (i : I)
    (hx : x ∈ maximalIdeal A • wordLattice A S.F S.u) (n : ℕ) :
    (S.flipF i ^ n) x ∈ maximalIdeal A • wordLattice A S.F S.u := by
  rw [← wordLattice_flip hpA] at hx ⊢
  rw [← flip_F]
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact Submodule.map_mem_smul (fun _ => apply_mem_wordLattice i) ih

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`, and let `x` be a class of degree `β`. Then, modulo `𝔪`, **the
operator `Eᵢⁿ` sends `x` to zero or to a class**, and in the second case `β ≥ n αᵢ` and `Fᵢⁿ`
recovers the class of `x`. -/
theorem E_pow_mem_smul_wordLattice_or (i : I) (hx : x ∈ S.classes A β) (n : ℕ) :
    (S.E i ^ n) x ∈ maximalIdeal A • wordLattice A S.F S.u ∨
      ∃ γ, β = γ + single i n ∧ (S.E i ^ n) x ∈ S.classes A γ ∧
        (S.F i ^ n) ((S.E i ^ n) x) - x ∈ maximalIdeal A • S.lattice A β := by
  induction n generalizing x β with
  | zero => exact .inr ⟨β, by simp, by simpa, by simp⟩
  | succ n ih =>
    rcases ih hx with h | ⟨γ, rfl, hy, hFE⟩
    · left
      rw [pow_succ', mul_apply_eq_comp]
      exact Submodule.map_mem_smul (fun _ => E_mem_wordLattice hpA i) h
    rw [pow_succ' (S.E i), mul_apply_eq_comp]
    by_cases hi : γ i = 0
    · left
      rw [E_eq_zero_of_apply_eq_zero hi (mem_piece_of_mem_classes hy)]
      exact zero_mem _
    obtain ⟨δ, rfl⟩ : ∃ δ, γ = δ + single i 1 :=
      ⟨_, (Finsupp.sub_add_single_one_cancel hi).symm⟩
    refine (E_mem_smul_lattice_or hpA i hy).imp
      (fun h => Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice δ) h)
      fun ⟨h, h1⟩ => ⟨δ, by rw [add_assoc, ← single_add, add_comm 1], h, ?_⟩
    have h2 := F_pow_mem_smul_lattice i h1 n
    rw [map_sub] at h2
    rw [pow_succ, mul_apply_eq_comp]
    simpa using add_mem h2 hFE

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`, and let `x` be a class of degree `β`. Then, modulo `𝔪`, the operator
`Eᵢ'ⁿ` sends `x` to zero or to a class, and in the second case `β ≥ n αᵢ` and `Fᵢ'ⁿ` recovers the
class of `x`. -/
theorem flipE_pow_mem_smul_wordLattice_or (i : I) (hx : x ∈ S.classes A β) (n : ℕ) :
    (S.flipE i ^ n) x ∈ maximalIdeal A • wordLattice A S.F S.u ∨
      ∃ γ, β = γ + single i n ∧ (S.flipE i ^ n) x ∈ S.classes A γ ∧
        (S.flipF i ^ n) ((S.flipE i ^ n) x) - x ∈ maximalIdeal A • S.lattice A β := by
  rw [← classes_flip hpA] at hx
  have h := E_pow_mem_smul_wordLattice_or (S := S.flip) (by simpa only [flip_param] using hpA) i
    hx n
  simpa only [flip_E, flip_F, wordLattice_flip hpA, lattice_flip hpA, classes_flip hpA] using h

/-! ### The operators on the left -/

/-- The case `x = Fᵢ'ⁿ y` and `j = i` of `flipE_pow_mem_of_flipE_pow_F_mem`. -/
private theorem flipE_pow_F_flipF_pow_notMem (hu : S.u ≠ 0) (i : I) (hx : x ∈ S.classes A β)
    (n : ℕ) : (S.flipE i ^ n) (S.F i ((S.flipF i ^ n) x)) ∉
      maximalIdeal A • wordLattice A S.F S.u := by
  induction n with
  | zero =>
    simpa using notMem_smul_wordLattice_of_mem_classes hpA hu (apply_mem_contentWordClasses i hx)
  | succ n ih =>
    intro h
    rw [pow_succ' (S.flipF i), mul_apply_eq_comp] at h
    have key {y : V} (hy : S.F i (S.flipF i ((S.flipF i ^ n) x)) - S.flipF i y ∈
        maximalIdeal A • wordLattice A S.F S.u) :
        (S.flipE i ^ n) y ∈ maximalIdeal A • wordLattice A S.F S.u := by
      have h1 := sub_mem h (flipE_pow_mem_smul_wordLattice hpA i hy (n + 1))
      rwa [map_sub, sub_sub_cancel, pow_succ, mul_apply_eq_comp, flipE_flipF_eq_self] at h1
    have hle := Submodule.smul_mono (le_refl (maximalIdeal A))
      (contentWordLattice_le_wordLattice (A := A) (F := S.F) (u := S.u)
        (β + single i n + single i 1 + single i 1))
    rcases F_flipF_sub_mem_or hpA i (flipF_pow_mem_classes hpA i hx n) with h1 | h1
    · exact ih (key (hle h1))
    · have h2 := key (hle h1)
      rw [← mul_apply_eq_comp (S.flipF i), ← pow_succ', pow_succ, mul_apply_eq_comp,
        flipE_pow_flipF_pow] at h2
      exact notMem_smul_wordLattice_of_mem_classes hpA hu (flipF_mem_classes hpA i hx) h2

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`, and let `x` be a class. If `Eᵢ'ⁿ` sends `Fⱼ x` to zero modulo `𝔪`,
then it sends `x` to zero modulo `𝔪`. So **the operators `Fⱼ` do not lower `εᵢ*`**, for every `j`,
also for `j = i`. -/
theorem flipE_pow_mem_of_flipE_pow_F_mem {i : I} (j : I) {n : ℕ} (hx : x ∈ S.classes A β)
    (h : (S.flipE i ^ n) (S.F j x) ∈ maximalIdeal A • wordLattice A S.F S.u) :
    (S.flipE i ^ n) x ∈ maximalIdeal A • wordLattice A S.F S.u := by
  rcases flipE_pow_mem_smul_wordLattice_or hpA i hx n with h1 | ⟨γ, rfl, hy, h1⟩
  · exact h1
  rcases eq_or_ne S.u 0 with hu | hu
  · have h0 := mem_contentWordLattice_of_mem_contentWordClasses hy
    simp only [hu, contentWordLattice_zero_vector, Submodule.mem_bot] at h0
    rw [h0]
    exact zero_mem _
  exfalso
  -- `x` can be replaced by `Fᵢ'ⁿ y` with the class `y = Eᵢ'ⁿ x`
  have h2 : (S.flipE i ^ n) (S.F j ((S.flipF i ^ n) ((S.flipE i ^ n) x))) ∈
      maximalIdeal A • wordLattice A S.F S.u := by
    have h3 := flipE_pow_mem_smul_wordLattice hpA i (Submodule.smul_mono le_rfl
      (contentWordLattice_le_wordLattice _) (apply_mem_smul_contentWordLattice j h1)) n
    rw [map_sub, map_sub] at h3
    simpa using add_mem h3 h
  rcases eq_or_ne j i with rfl | hij
  · exact flipE_pow_F_flipF_pow_notMem hpA hu j hy n h2
  · have hc : Commute (S.F j) (S.flipF i) := LinearMap.ext fun x => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, S.F_flipF hij]
    rw [← mul_apply_eq_comp (S.F j), (hc.pow_right n).eq, mul_apply_eq_comp,
      flipE_pow_flipF_pow] at h2
    exact notMem_smul_wordLattice_of_mem_classes hpA hu (apply_mem_contentWordClasses j hy) h2

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`, and let `x` be a class. If `Eᵢ'ⁿ` sends `x` to zero modulo `𝔪`, then
it sends `Eⱼ x` to zero modulo `𝔪`. So the operators `Eⱼ` do not raise `εᵢ*`, for every `j`, also
for `j = i`. -/
theorem flipE_pow_E_mem {i : I} (j : I) {n : ℕ} (hx : x ∈ S.classes A β)
    (h : (S.flipE i ^ n) x ∈ maximalIdeal A • wordLattice A S.F S.u) :
    (S.flipE i ^ n) (S.E j x) ∈ maximalIdeal A • wordLattice A S.F S.u := by
  have h1 := E_pow_mem_smul_wordLattice_or hpA j hx 1
  simp only [pow_one] at h1
  rcases h1 with h1 | ⟨γ, rfl, hy, h1⟩
  · exact flipE_pow_mem_smul_wordLattice hpA i h1 n
  · refine flipE_pow_mem_of_flipE_pow_F_mem hpA j hy ?_
    have h2 := flipE_pow_mem_smul_wordLattice hpA i
      (Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice _) h1) n
    rw [map_sub] at h2
    simpa using add_mem h2 h

/-! ### The members of a string -/

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`, and let `u ≠ 0`. Let `c` be a primitive vector of weight `m ≥ 0` at
`i` in the lattice of degree `γ`, and let `x` be a class congruent modulo `𝔪` to the member
`l^(n-s) κ_s` of the string of `c` on the left. Then **`εᵢ*(x) = s + (n - m)`**, with the truncated
subtraction: `Eᵢ'ᵏ` sends `x` to zero modulo `𝔪` if and only if `k > s + (n - m)`. Here `s ≤ m` and
`s ≤ n`, since the other members of the string are zero. -/
theorem flipE_pow_mem_iff_of_sub_stringVec_mem (hu : S.u ≠ 0) {i : I} {n s m k : ℕ}
    {γ : I →₀ ℕ} {c : V} (hx : x ∈ S.classes A (γ + single i n)) (hc : c ∈ S.lattice A γ)
    (hprim : (S.boson i).IsPrimitive m c)
    (hxs : x - (S.boson i).stringVec c n s ∈ maximalIdeal A • S.lattice A (γ + single i n)) :
    (S.flipE i ^ k) x ∈ maximalIdeal A • wordLattice A S.F S.u ↔ s + (n - m) < k := by
  have hv : (S.boson i).stringVec c n s ≠ 0 := fun h =>
    notMem_smul_lattice_of_mem_classes hpA hu hx (by simpa only [h, sub_zero] using hxs)
  have hsn : s ≤ n := not_lt.1 fun h => hv (stringVec_of_lt h)
  have hsm : s ≤ m := not_lt.1 fun h => hv (stringVec_eq_zero_of_le (adString_eq_zero hprim) h)
  -- `x` is congruent to a member `Fᵢ'^(n-t) w` of the string on the right, with `Eᵢ' w = 0`
  obtain ⟨t, r, rfl, htm, hr, hs⟩ : ∃ t r, n = r + t ∧ t ≤ m ∧ s + (n - m) = r ∧
      min (n - t) (m - t) = s := ⟨min n m - s, n - (min n m - s), by omega, by omega, by omega,
        by omega⟩
  have hR := S.flip_isStringOperators i
  have hL : (S.boson i).flip.removeLeft ((S.boson i).flip.adString c t) = 0 :=
    removeLeft_adString hprim.flip.removeLeft_eq_zero t
  have h1 : x - (S.flipF i ^ r) ((S.boson i).flip.adString c t) ∈
      maximalIdeal A • wordLattice A S.F S.u := by
    have h := smul_mono_right (maximalIdeal A)
      (stringLattice_le_lattice (hpA i) (fun κ _ => isStable hpA κ) hc hprim)
      (flip_stringVec_sub_mem (hpA i) hprim (adString_eq_zero hprim) htm (Nat.le_add_left t r))
    rw [hs, stringVec_add_self, ← hR.F_pow_apply hL] at h
    exact Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice _)
      (by simpa using sub_mem hxs h)
  have h2 (k : ℕ) := flipE_pow_mem_smul_wordLattice hpA i h1 k
  simp only [map_sub] at h2
  rw [hr]
  constructor
  · intro h
    by_contra! hk
    -- then `w`, and with it `x`, is zero modulo `𝔪`
    have h3 := flipE_pow_mem_smul_wordLattice hpA i h (r - k)
    rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hk] at h3
    have h4 := sub_mem h3 (h2 r)
    rw [sub_sub_cancel, flipE_pow_flipF_pow] at h4
    exact notMem_smul_wordLattice_of_mem_classes hpA hu hx
      (by simpa using add_mem h1 (flipF_pow_mem_smul_wordLattice hpA i h4 r))
  · intro hk
    have h3 := h2 k
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show r + a + 1 = a + 1 + r by omega, pow_add, mul_apply_eq_comp, mul_apply_eq_comp,
      flipE_pow_flipF_pow, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hR.E_eq_zero _ hL,
      map_zero, sub_zero, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_add] at h3
    rwa [show r + a + 1 = a + 1 + r by omega]

end BosonSystem

end TauCeti
