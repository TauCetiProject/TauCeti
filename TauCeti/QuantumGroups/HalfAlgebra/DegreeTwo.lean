/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre

import Mathlib.Tactic
import TauCeti.Algebra.FreeAlgebra

/-!
# Products of two generators in the half quantum algebra

Let `χ : I → I → R` and let `f` be the half quantum algebra `TauCeti.Half χ`, the free algebra on
`θᵢ`, `i ∈ I`, modulo the radical of Lusztig's form. This file computes the form on products of two
generators. For `i ≠ j` its Gram matrix on `θᵢθⱼ, θⱼθᵢ` is `[[1, χᵢⱼ], [χⱼᵢ, 1]]`, and for symmetric
`χ` this determines all linear relations between the two products in `f`.

For the bicharacter `χᵢⱼ = q^(dᵢaᵢⱼ)` of a Cartan datum and `q` nonzero and not a root of unity, the
products `θᵢθⱼ` and `θⱼθᵢ`, `i ≠ j`, are equal in `f` if `aᵢⱼ = 0`, and linearly independent
otherwise.

The file also decides when `f` is the coefficient ring: exactly when `I` is empty.

## Main results

* `TauCeti.freePairing_ι_mul_ι_ι_mul_ι`: the form on products of two generators.
* `TauCeti.smul_ι_mul_ι_add_smul_mem_halfRadical_iff`: the linear relations between `θᵢθⱼ` and
  `θⱼθᵢ`, for `i ≠ j` and symmetric `χ`.
* `TauCeti.halfGenerator_mul_eq_smul_iff`: for `i ≠ j` and symmetric `χ`, `θᵢθⱼ = χᵢⱼ θⱼθᵢ` in `f`
  if and only if `χᵢⱼ² = 1`.
* `TauCeti.commute_halfGenerator_iff`: for `i ≠ j` and symmetric `χ`, `θᵢ` and `θⱼ` commute in `f`
  if and only if `χᵢⱼ = 1`.
* `TauCeti.linearIndependent_halfGenerator_mul_iff`: over a domain, for `i ≠ j` and symmetric `χ`,
  `θᵢθⱼ` and `θⱼθᵢ` are linearly independent in `f` if and only if `χᵢⱼ² ≠ 1`.
* `TauCeti.bijective_algebraMap_half_iff`: over a nontrivial ring, `R → f` is bijective if and only
  if `I` is empty.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

namespace TauCeti

open FreeAlgebra

section Free

variable {R I : Type*} [CommSemiring R] [DecidableEq I] (χ : I → I → R)

/-- The free half pairing on products of two generators: `B(θₐθ_b, θ_cθ_d)` is the sum of `1` if
`(a, b) = (c, d)` and `χ a b` if `(a, b) = (d, c)`. -/
theorem freePairing_ι_mul_ι_ι_mul_ι (a b c d : I) :
    freePairing χ (ι R a * ι R b) (ι R c * ι R d) =
      (if a = c ∧ b = d then 1 else 0) + if a = d ∧ b = c then χ a b else 0 := by
  rw [freePairing_ι_mul_left, freeRemove_ι_mul, freeRemove_ι]
  by_cases hac : a = c <;> by_cases had : a = d <;> by_cases hbd : b = d <;>
    by_cases hbc : b = c <;> simp_all

/-- For `i ≠ j`, the Gram matrix of the free half pairing on `θᵢθⱼ, θⱼθᵢ` is
`[[1, χᵢⱼ], [χⱼᵢ, 1]]`. -/
theorem freePairing_gram_ι_mul_ι {i j : I} (hij : i ≠ j) :
    (Matrix.of fun a b : Fin 2 ↦ freePairing χ
      (![ι R i * ι R j, ι R j * ι R i] a) (![ι R i * ι R j, ι R j * ι R i] b)) =
      !![1, χ i j; χ j i, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [freePairing_ι_mul_ι_ι_mul_ι, hij, hij.symm, -map_mul,
    -freePairing_ι_mul_left]

end Free

section Radical

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ : I → I → R}

/-- For `i ≠ j` and symmetric `χ`, the combination `a θᵢθⱼ + b θⱼθᵢ` lies in the radical of the free
half pairing if and only if `(a, b)` lies in the kernel of the Gram matrix of `θᵢθⱼ, θⱼθᵢ`. -/
theorem smul_ι_mul_ι_add_smul_mem_halfRadical_iff (hχ : ∀ i j, χ i j = χ j i) {i j : I}
    (hij : i ≠ j) (a b : R) :
    a • (ι R i * ι R j) + b • (ι R j * ι R i) ∈ halfRadical χ ↔
      a + b * χ i j = 0 ∧ a * χ i j + b = 0 := by
  constructor
  · intro h
    have h₁ := mem_halfRadical.1 h (ι R i * ι R j)
    have h₂ := mem_halfRadical.1 h (ι R j * ι R i)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      freePairing_ι_mul_ι_ι_mul_ι] at h₁ h₂
    simp only [hij, hij.symm, hχ j i] at h₁ h₂
    simp_all
  · rintro ⟨h₁, h₂⟩
    have h := (forall_freeRemove_mem_halfRadical_iff hχ
      (x := a • (ι R i * ι R j) + b • (ι R j * ι R i))).1 fun k ↦ by
        have hk : freeRemove χ k (a • (ι R i * ι R j) + b • (ι R j * ι R i)) = 0 := by
          simp only [map_add, map_smul, freeRemove_ι_mul, freeRemove_ι]
          by_cases hki : k = i
          · subst hki
            simp [hij, smul_smul, ← add_smul, h₁]
          · by_cases hkj : k = j
            · subst hkj
              simp [hij.symm, smul_smul, ← add_smul, hχ k i, h₂]
            · simp [hki, hkj]
        rw [hk]
        exact zero_mem _
    simpa [algebraMapInv_ι] using h

variable (χ) (hχ : ∀ i j, χ i j = χ j i)

/-- For `i ≠ j` and symmetric `χ`, a combination `a θᵢθⱼ + b θⱼθᵢ` vanishes in the half algebra if
and only if `(a, b)` lies in the kernel of the Gram matrix of `θᵢθⱼ, θⱼθᵢ`. -/
theorem smul_halfGenerator_mul_add_smul_eq_zero_iff {i j : I} (hij : i ≠ j) (a b : R) :
    a • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
        b • (halfGenerator χ hχ j * halfGenerator χ hχ i) = 0 ↔
      a + b * χ i j = 0 ∧ a * χ i j + b = 0 := by
  rw [← smul_ι_mul_ι_add_smul_mem_halfRadical_iff hχ hij, ← halfMk_eq_zero_iff χ hχ]
  simp only [map_add, map_smul, map_mul, halfMk_ι]

/-- For `i ≠ j` and symmetric `χ`, the relation `θᵢθⱼ = χᵢⱼ θⱼθᵢ` holds in the half algebra if and
only if `χᵢⱼ² = 1`. -/
theorem halfGenerator_mul_eq_smul_iff {i j : I} (hij : i ≠ j) :
    halfGenerator χ hχ i * halfGenerator χ hχ j =
        χ i j • (halfGenerator χ hχ j * halfGenerator χ hχ i) ↔ χ i j ^ 2 = 1 := by
  have h := smul_halfGenerator_mul_add_smul_eq_zero_iff χ hχ hij 1 (-χ i j)
  rw [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [h]
  constructor
  · rintro ⟨h, -⟩
    linear_combination -h
  · intro h
    exact ⟨by linear_combination -h, by ring⟩

/-- For `i ≠ j` and symmetric `χ`, the generators `θᵢ` and `θⱼ` commute in the half algebra if and
only if `χᵢⱼ = 1`. -/
theorem commute_halfGenerator_iff {i j : I} (hij : i ≠ j) :
    Commute (halfGenerator χ hχ i) (halfGenerator χ hχ j) ↔ χ i j = 1 := by
  have h := smul_halfGenerator_mul_add_smul_eq_zero_iff χ hχ hij 1 (-1)
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [commute_iff_eq, h]
  constructor
  · rintro ⟨h, -⟩
    linear_combination -h
  · intro h
    simp [h]

/-- Over a domain, for `i ≠ j` and symmetric `χ`, the products `θᵢθⱼ` and `θⱼθᵢ` are linearly
independent in the half algebra if and only if `χᵢⱼ² ≠ 1`. -/
theorem linearIndependent_halfGenerator_mul_iff [IsDomain R] {i j : I} (hij : i ≠ j) :
    LinearIndependent R ![halfGenerator χ hχ i * halfGenerator χ hχ j,
        halfGenerator χ hχ j * halfGenerator χ hχ i] ↔ χ i j ^ 2 ≠ 1 := by
  rw [LinearIndependent.pair_iff]
  simp only [smul_halfGenerator_mul_add_smul_eq_zero_iff χ hχ hij]
  constructor
  · intro h hsq
    exact one_ne_zero (h 1 (-χ i j) ⟨by linear_combination -hsq, by ring⟩).1
  · rintro hsq a b ⟨h₁, h₂⟩
    have hb : b * (χ i j ^ 2 - 1) = 0 := by linear_combination χ i j * h₁ - h₂
    have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right (sub_ne_zero.2 hsq)
    exact ⟨by simpa [hb0] using h₁, hb0⟩

/-- Over a nontrivial ring, the structure map from the coefficient ring to the half algebra is
bijective if and only if there are no generators. -/
theorem bijective_algebraMap_half_iff [Nontrivial R] :
    Function.Bijective (algebraMap R (Half χ hχ)) ↔ IsEmpty I := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun i ↦ one_ne_zero (α := R) ?_⟩
    obtain ⟨r, hr⟩ := h (halfGenerator χ hχ i)
    have hr0 : r = 0 := by simpa using congrArg (halfAugmentation χ hχ) hr
    have hp := halfPairing_generator_generator χ hχ i i
    rw [← hr, hr0] at hp
    simpa using hp.symm
  · intro
    refine ⟨half_algebraMap_injective χ hχ, fun x ↦ ⟨halfAugmentation χ hχ x, ?_⟩⟩
    exact ((forall_halfRemove_eq_zero_iff χ hχ x).1 isEmptyElim).symm

end Radical

section Cartan

open QuantizedEnvelopingAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
  (D : CartanDatum I X Y) {q : K}

/-- For `q` nonzero and not a root of unity and `i ≠ j`, the generators `θᵢ` and `θⱼ` commute in the
half algebra of a Cartan datum if and only if `aᵢⱼ = 0`. -/
theorem commute_halfGenerator_cartanBraiding_iff (hq : IsGenericQuantumParameter q) {i j : I}
    (hij : i ≠ j) :
    Commute (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
      (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) j) ↔ D.cartan i j = 0 := by
  rw [commute_halfGenerator_iff _ _ hij, cartanBraiding_apply]
  exact (hq.pow (D.symmetrizer_pos i)).zpow_injective.eq_iff' (zpow_zero _)

/-- For `q` nonzero and not a root of unity and `i ≠ j`, the products `θᵢθⱼ` and `θⱼθᵢ` are linearly
independent in the half algebra of a Cartan datum if and only if `aᵢⱼ ≠ 0`. -/
theorem linearIndependent_halfGenerator_mul_cartanBraiding_iff (hq : IsGenericQuantumParameter q)
    {i j : I} (hij : i ≠ j) :
    LinearIndependent K
      ![halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i *
          halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) j,
        halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) j *
          halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i] ↔ D.cartan i j ≠ 0 := by
  rw [linearIndependent_halfGenerator_mul_iff _ _ hij, cartanBraiding_apply, ← zpow_natCast,
    ← zpow_mul, ne_eq, (hq.pow (D.symmetrizer_pos i)).zpow_injective.eq_iff' (zpow_zero _)]
  simp

end Cartan

end TauCeti
