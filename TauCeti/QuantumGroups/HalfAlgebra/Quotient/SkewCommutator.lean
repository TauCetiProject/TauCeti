/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Quotient

import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.Ring.GeomSum

/-!
# Powers of a generator over the kernel of a skew derivative

Let `T / 𝔍` be a quotient of the free algebra `T = R⟨θᵢ : i ∈ I⟩` by a two-sided ideal. This file
gives the parts of the decomposition of `T / 𝔍` along a generator `θᵢ` that hold for every such
quotient whose ideal is stable under the diagonal scalings, respectively under the right skew
derivative `Rᵢ` of a parameter matrix `χ`. They apply to the half quantum algebra
(`TauCeti.Half`) and to the Serre half algebra (`TauCeti.HalfSerre`).

## Main definitions and results

* `TauCeti.HalfQuotient.ad`: the skew commutator `x ↦ θᵢ x - σ(x) θᵢ` with a generator, a skew
  derivation for the diagonal scaling `σ`.
* `TauCeti.HalfQuotient.scale_ad`: every diagonal scaling commutes with the skew commutator up to a
  scalar.
* `TauCeti.HalfQuotient.removeRight_mul_ι_pow_succ`:
  `Rᵢ (x θᵢⁿ⁺¹) = (1 + χᵢᵢ + ⋯ + χᵢᵢⁿ) x θᵢⁿ` if `Rᵢ x = 0`.
* `TauCeti.HalfQuotient.eq_zero_of_sum_mul_ι_pow_eq_zero`: the powers of `θᵢ` are left linearly
  independent over the kernel of `Rᵢ`, if no nonzero element of `T / 𝔍` is killed by one of these
  geometric sums.
* `TauCeti.HalfQuotient.removeRight_ad`: the right skew derivatives of a skew commutator with `θᵢ`
  for the scaling `θⱼ ↦ χᵢⱼ θⱼ`.
* `TauCeti.HalfQuotient.removeRight_ad_eq_zero`: the skew commutator with `θᵢ` for the scaling
  `θⱼ ↦ χᵢⱼ θⱼ` preserves the kernel of `Rᵢ`.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Lemmas 4.30 and 4.31.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §38.1.
-/

public section

noncomputable section

namespace TauCeti

namespace HalfQuotient

open FreeAlgebra Finset

variable {R I : Type*} [CommRing R]
variable (𝔍 : Ideal (FreeAlgebra R I)) [𝔍.IsTwoSided]

/-- The skew commutator `x ↦ θᵢ x - σ(x) θᵢ` with the generator `θᵢ` of a quotient `T / 𝔍`, where
`σ` is the diagonal scaling `θⱼ ↦ cⱼ θⱼ` and `𝔍` is stable under all diagonal scalings. It is a skew
derivation for `σ`. -/
def ad (hσ : ∀ (c : I → R) x, x ∈ 𝔍 → diagScale c x ∈ 𝔍) (c : I → R) (i : I) :
    SigmaDerivation (scale 𝔍 hσ c) where
  toLinearMap := LinearMap.mulLeft R (Ideal.Quotient.mk 𝔍 (ι R i)) -
    LinearMap.mulRight R (Ideal.Quotient.mk 𝔍 (ι R i)) ∘ₗ (scale 𝔍 hσ c).toLinearMap
  leibniz' x y := by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul, mul_sub, sub_mul, mul_assoc]
    abel
  map_one' := by simp

theorem ad_apply (hσ : ∀ (c : I → R) x, x ∈ 𝔍 → diagScale c x ∈ 𝔍) (c : I → R) (i : I)
    (x : FreeAlgebra R I ⧸ 𝔍) :
    ad 𝔍 hσ c i x = Ideal.Quotient.mk 𝔍 (ι R i) * x -
      scale 𝔍 hσ c x * Ideal.Quotient.mk 𝔍 (ι R i) := by rfl

/-- The diagonal scaling `θⱼ ↦ cⱼ θⱼ` commutes with the skew commutator with `θᵢ` for the scaling
`θⱼ ↦ dⱼ θⱼ` up to the factor `cᵢ`. -/
theorem scale_ad (hσ : ∀ (c : I → R) x, x ∈ 𝔍 → diagScale c x ∈ 𝔍) (c d : I → R) (i : I)
    (x : FreeAlgebra R I ⧸ 𝔍) :
    scale 𝔍 hσ c (ad 𝔍 hσ d i x) = c i • ad 𝔍 hσ d i (scale 𝔍 hσ c x) := by
  simp only [ad_apply, map_sub, map_mul, scale_ι, smul_mul_assoc, mul_smul_comm, smul_sub,
    ← AlgHom.comp_apply, scale_comp_scale, mul_comm]

variable [DecidableEq I] {χ : I → I → R} {i : I}
variable (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ i x ∈ 𝔍)

/-- The right skew derivative of a product with its own generator on the right:
`Rᵢ (x θᵢ) = x + χᵢᵢ Rᵢ(x) θᵢ`. The ideal `𝔍` need not be stable under diagonal scalings. -/
theorem removeRight_mul_ι_self (x : FreeAlgebra R I ⧸ 𝔍) :
    removeRight 𝔍 χ i hR (x * Ideal.Quotient.mk 𝔍 (ι R i)) =
      x + χ i i • (removeRight 𝔍 χ i hR x * Ideal.Quotient.mk 𝔍 (ι R i)) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, removeRight_mk, freeRemoveRight_mul, freeRemoveRight_ι, diagScale_ι,
    ite_eq_left rfl, mul_one, map_add, mul_smul_comm, removeRight_mk, ← map_mul]
  exact congrArg _ (map_smul (Ideal.Quotient.mkₐ R 𝔍) _ _)

/-- If `Rᵢ x = 0`, then `Rᵢ (x θᵢⁿ⁺¹) = (1 + χᵢᵢ + ⋯ + χᵢᵢⁿ) x θᵢⁿ`. -/
theorem removeRight_mul_ι_pow_succ {x : FreeAlgebra R I ⧸ 𝔍} (hx : removeRight 𝔍 χ i hR x = 0)
    (n : ℕ) :
    removeRight 𝔍 χ i hR (x * Ideal.Quotient.mk 𝔍 (ι R i) ^ (n + 1)) =
      (∑ m ∈ range (n + 1), χ i i ^ m) • (x * Ideal.Quotient.mk 𝔍 (ι R i) ^ n) := by
  induction n with
  | zero => simpa [hx] using removeRight_mul_ι_self 𝔍 hR x
  | succ n ih =>
    rw [pow_succ _ (n + 1), ← mul_assoc, removeRight_mul_ι_self, ih, geom_sum_succ (n := n + 1),
      smul_mul_assoc, mul_assoc x, ← pow_succ, smul_smul, add_smul, one_smul, add_comm]

/-- If multiplication by each geometric sum `1 + χᵢᵢ + ⋯ + χᵢᵢⁿ` is injective on `T / 𝔍`, the powers
of `θᵢ` are left linearly independent over the kernel of `Rᵢ`: if `Rᵢ aₙ = 0` for all `n` and
`∑_(n < N) aₙ θᵢⁿ = 0`, then `aₙ = 0` for all `n < N`. -/
theorem eq_zero_of_sum_mul_ι_pow_eq_zero
    (hc : ∀ n, IsSMulRegular (FreeAlgebra R I ⧸ 𝔍) (∑ m ∈ range (n + 1), χ i i ^ m)) {N : ℕ}
    {a : ℕ → FreeAlgebra R I ⧸ 𝔍}
    (ha : ∀ n, removeRight 𝔍 χ i hR (a n) = 0)
    (hsum : ∑ n ∈ range N, a n * Ideal.Quotient.mk 𝔍 (ι R i) ^ n = 0) {n : ℕ} (hn : n < N) :
    a n = 0 := by
  induction N generalizing a n with
  | zero => omega
  | succ N ih =>
    have hsum' := congrArg (removeRight 𝔍 χ i hR) hsum
    rw [sum_range_succ', map_add, map_sum, pow_zero, mul_one, ha 0, add_zero, map_zero] at hsum'
    simp only [removeRight_mul_ι_pow_succ 𝔍 hR (ha _), ← smul_mul_assoc] at hsum'
    have hpos : ∀ m < N, a (m + 1) = 0 := fun m hm =>
      (hc m).right_eq_zero_of_smul (ih (fun k => by rw [map_smul, ha, smul_zero]) hsum' hm)
    rcases n with _ | n
    · rw [sum_range_succ', sum_eq_zero fun m hm => by
        rw [hpos m (mem_range.1 hm), zero_mul]] at hsum
      simpa using hsum
    · exact hpos n (by omega)

/-- The right skew derivative `Rₖ` of the skew commutator with `θᵢ` for the scaling `σ` given by
`θⱼ ↦ χᵢⱼ θⱼ`: `Rₖ (θᵢ x - σ(x) θᵢ) = θᵢ Rₖ x - χᵢₖ χₖᵢ σ(Rₖ x) θᵢ`. -/
theorem removeRight_ad (hσ : ∀ (c : I → R) x, x ∈ 𝔍 → diagScale c x ∈ 𝔍) {k : I}
    (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ k x ∈ 𝔍) (x : FreeAlgebra R I ⧸ 𝔍) :
    removeRight 𝔍 χ k hR (ad 𝔍 hσ (χ i) i x) =
      Ideal.Quotient.mk 𝔍 (ι R i) * removeRight 𝔍 χ k hR x - (χ i k * χ k i) •
        (scale 𝔍 hσ (χ i) (removeRight 𝔍 χ k hR x) * Ideal.Quotient.mk 𝔍 (ι R i)) := by
  rw [ad_apply, map_sub, removeRight_mul 𝔍 hσ, removeRight_mul 𝔍 hσ, removeRight_scale,
    removeRight_ι, scale_ι, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (χ k i)]
  split_ifs with h
  · subst h
    rw [one_mul, mul_one]
    abel
  · simp

/-- The skew commutator with `θᵢ` for the scaling `θⱼ ↦ χᵢⱼ θⱼ` preserves the kernel of `Rᵢ`. -/
theorem removeRight_ad_eq_zero (hσ : ∀ (c : I → R) x, x ∈ 𝔍 → diagScale c x ∈ 𝔍)
    {x : FreeAlgebra R I ⧸ 𝔍} (hx : removeRight 𝔍 χ i hR x = 0) :
    removeRight 𝔍 χ i hR (ad 𝔍 hσ (χ i) i x) = 0 := by
  simp [removeRight_ad, hx]

end HalfQuotient

end TauCeti
