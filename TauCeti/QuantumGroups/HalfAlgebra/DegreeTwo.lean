/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
public import TauCeti.QuantumGroups.QuantumInteger.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.FreeAlgebra

/-!
# Products of two generators in the half quantum algebra

Let `χ : I → I → R`. This file computes Lusztig's form `TauCeti.freePairing χ` on products of two
generators of the free algebra on `θᵢ`, `i ∈ I`. For `i ≠ j` its Gram matrix on `θᵢθⱼ, θⱼθᵢ` is
`[[1, χᵢⱼ], [χⱼᵢ, 1]]`, and this determines the combinations of the two products which lie in the
radical of the form. None of this needs symmetry of `χ`.

If `χ` is symmetric, let `f` be the half quantum algebra `TauCeti.Half χ hχ`, the quotient of the
free algebra by the radical. Then the Gram matrix determines all linear relations between `θᵢθⱼ` and
`θⱼθᵢ` in `f`. For the bicharacter `χᵢⱼ = q^(dᵢaᵢⱼ)` of a Cartan datum and `q` nonzero and not a
root of unity, the products `θᵢθⱼ` and `θⱼθᵢ`, `i ≠ j`, are equal in `f` if `aᵢⱼ = 0`, and linearly
independent otherwise.

## Main results

* `TauCeti.freePairing_ι_mul_ι_ι_mul_ι`: the form on products of two generators.
* `TauCeti.smul_ι_mul_ι_add_smul_mem_halfRadical_iff`: for `i ≠ j`, the combinations of
  `θᵢθⱼ` and `θⱼθᵢ` in the radical of the form.
* `TauCeti.smul_halfGenerator_mul_add_smul_eq_zero_iff`: for `i ≠ j` and symmetric `χ`, the linear
  relations between `θᵢθⱼ` and `θⱼθᵢ` in `f`.
* `TauCeti.halfGenerator_mul_eq_smul_iff`: for `i ≠ j` and symmetric `χ`, `θᵢθⱼ = χᵢⱼ θⱼθᵢ` in `f`
  if and only if `χᵢⱼ² = 1`.
* `TauCeti.commute_halfGenerator_iff`: for `i ≠ j` and symmetric `χ`, `θᵢ` and `θⱼ` commute in `f`
  if and only if `χᵢⱼ = 1`.
* `TauCeti.linearIndependent_halfGenerator_mul_iff`: over a domain, for `i ≠ j` and symmetric `χ`,
  `θᵢθⱼ` and `θⱼθᵢ` are linearly independent in `f` if and only if `χᵢⱼ² ≠ 1`.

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

variable {χ}

/-- For `i ≠ j`, the combination `a θᵢθⱼ + b θⱼθᵢ` lies in the radical of the free half pairing if
and only if the row vector `(a, b)` is annihilated by the Gram matrix `[[1, χᵢⱼ], [χⱼᵢ, 1]]` of
`θᵢθⱼ, θⱼθᵢ`. No symmetry of `χ` is needed. -/
theorem smul_ι_mul_ι_add_smul_mem_halfRadical_iff {i j : I} (hij : i ≠ j) (a b : R) :
    a • (ι R i * ι R j) + b • (ι R j * ι R i) ∈ halfRadical χ ↔
      a + b * χ j i = 0 ∧ a * χ i j + b = 0 := by
  rw [mem_halfRadical]
  constructor
  · intro h
    have h₁ := h (ι R i * ι R j)
    have h₂ := h (ι R j * ι R i)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      freePairing_ι_mul_ι_ι_mul_ι] at h₁ h₂
    simp only [hij, hij.symm] at h₁ h₂
    simp_all
  · rintro ⟨h₁, h₂⟩ z
    induction z using FreeAlgebra.induction_ι_mul with
    | one => simp
    | smul r x hx => rw [map_smul, hx, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | ι_mul k x _ =>
      -- Removing the first letter `θₖ` leaves a multiple of one of the two equations.
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        freePairing_ι_mul_left, freeRemove_ι_mul, freePairing_ι_ι_mul]
      by_cases hki : i = k
      · subst hki
        simp [hij.symm, ← mul_assoc, ← add_mul, h₁]
      · by_cases hkj : j = k
        · subst hkj
          simp [hij, ← mul_assoc, ← add_mul, h₂]
        · simp [hki, hkj]

end Free

section Radical

variable {R I : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R)
  (hχ : ∀ i j, χ i j = χ j i)

/-- For `i ≠ j` and symmetric `χ`, a combination `a θᵢθⱼ + b θⱼθᵢ` vanishes in the half algebra if
and only if `(a, b)` lies in the kernel of the Gram matrix of `θᵢθⱼ, θⱼθᵢ`. -/
theorem smul_halfGenerator_mul_add_smul_eq_zero_iff {i j : I} (hij : i ≠ j) (a b : R) :
    a • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
        b • (halfGenerator χ hχ j * halfGenerator χ hχ i) = 0 ↔
      a + b * χ i j = 0 ∧ a * χ i j + b = 0 := by
  have h := smul_ι_mul_ι_add_smul_mem_halfRadical_iff (χ := χ) hij a b
  rw [hχ j i] at h
  rw [← h, ← halfMk_eq_zero_iff χ hχ]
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
