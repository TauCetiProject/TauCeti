/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.ConjugateSection

/-!
# Galois conjugates of CM lattices

Let `(L, t, a₁)` be a CM lattice for `ω = (1 + √-d) / 2`, `d ≡ 7 mod 8`
(`PeriodPair.IsCMLattice`), and let `σ` be a field automorphism of `ℂ`. Every lattice `L'` with
`g₂(L') = σ(g₂(L))` and `g₃(L') = σ(g₃(L))` is the lattice of a CM lattice `(L', t', σ a₁)`.
The roadmap states this for `σ` fixing `K = ℚ(√-d)`; no such assumption is needed, as `σ` maps
`K` to itself.

## Main results

* `PeriodPair.IsCMLattice.exists_of_g₂_g₃`: the statement above.
* `PeriodPair.IsCMLattice.exists_galConjugate`: such a CM lattice `(L', t', σ a₁)` exists.

## Proof

A normalised pointed lattice `(L', t', σ a₁)` exists by
`PeriodPair.IsNormalizedPointed.exists_of_g₂_g₃`. Multiplication by `b = ω` and by
`b = conj(ω) = 1 - ω` maps `Λ` into itself, so it is an isogeny from `L` to `L`; and `σ` either
fixes both values of `b` or swaps them, as they are the roots of `X² - X + (d + 1) / 4`.
Transporting the isogeny to `L'` (`PeriodPair.IsCMLattice.conjugate_mul_mem`) shows that
`σ b Λ' ⊆ Λ'`. If `σ b t' ∈ Λ'`, then `b t ∈ Λ`
(`PeriodPair.IsCMLattice.mul_mem_of_conjugate_mul_mem`), which is false since `t` is a CM point.
So `t'` is a CM point of `L'`.

## References

* The statements and proofs follow `New.CMLattice.exists_galConjugate_of_g₂_g₃` and
  `New.CMLattice.exists_galConjugate` in `Lib/CM/ConjugateCurve.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open TauCeti

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d : ℕ} {t a₁ : ℂ}

/-- A field automorphism of `ℂ` maps `ω` to a root of `X² - X + (d + 1) / 4`, so it either fixes
`ω` and `conj(ω) = 1 - ω` or swaps them. -/
private theorem map_cmOmega (σ : ℂ ≃+* ℂ) :
    (σ (cmOmega d) = cmOmega d ∧ σ ((starRingEnd ℂ) (cmOmega d)) = (starRingEnd ℂ) (cmOmega d)) ∨
      (σ (cmOmega d) = (starRingEnd ℂ) (cmOmega d) ∧
        σ ((starRingEnd ℂ) (cmOmega d)) = cmOmega d) := by
  have h₁ := cmOmega_add_conj (d := d)
  have h₂ := cmOmega_mul_conj (d := d)
  have hc : σ ((starRingEnd ℂ) (cmOmega d)) = 1 - σ (cmOmega d) := by
    rw [eq_sub_of_add_eq' h₁, map_sub, map_one]
  have hq := congrArg σ (show cmOmega d ^ 2 - cmOmega d + ((d : ℂ) + 1) / 4 = 0 by
    linear_combination cmOmega d * h₁ - h₂)
  simp only [map_add, map_sub, map_pow, map_div₀, map_natCast, map_one, map_ofNat,
    map_zero] at hq
  have h : (σ (cmOmega d) - cmOmega d) * (σ (cmOmega d) - (starRingEnd ℂ) (cmOmega d)) = 0 := by
    linear_combination hq - σ (cmOmega d) * h₁ + h₂
  rcases mul_eq_zero.1 h with h | h <;> rw [sub_eq_zero] at h <;> rw [hc, h]
  · exact .inl ⟨rfl, by linear_combination -h₁⟩
  · exact .inr ⟨rfl, by linear_combination -h₁⟩

/-- **Galois conjugates of CM lattices.** Let `(L, t, a₁)` be a CM lattice for `d ≡ 7 mod 8` and
let `σ` be a field automorphism of `ℂ`. Every lattice `L'` with `g₂(L') = σ(g₂(L))` and
`g₃(L') = σ(g₃(L))` is the lattice of a CM lattice `(L', t', σ a₁)`. -/
theorem exists_of_g₂_g₃ (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ)
    (hg₂ : L'.g₂ = σ L.g₂) (hg₃ : L'.g₃ = σ L.g₃) : ∃ t', L'.IsCMLattice d t' (σ a₁) := by
  obtain ⟨t', h'⟩ := hC.isNormalizedPointed.exists_of_g₂_g₃ (σ : ℂ →+* ℂ) hg₂ hg₃
  -- Multiplication by `b` with `b Λ ⊆ Λ` transports to multiplication by `σ b` on `L'`.
  have key {b : ℂ} (hbL : ∀ {l}, l ∈ L.lattice → b * l ∈ L.lattice) :
      (∀ {l}, l ∈ L'.lattice → σ b * l ∈ L'.lattice) ∧
        (σ b * t' ∈ L'.lattice → b * t ∈ L.lattice) := by
    obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice (a := b) fun x hx ↦ by
      obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      exact hbL hl
    exact ⟨hC.conjugate_mul_mem hC hd hN σ h' h', hC.mul_mem_of_conjugate_mul_mem hC hd hN σ h' h'⟩
  have hP := hC.isCMPoint
  have A := key hP.cmOmega_mul_mem
  have B := key hP.conj_cmOmega_mul_mem
  rcases map_cmOmega (d := d) σ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at A <;> rw [e₂] at B
  · exact ⟨t', h', A.1, h'.two_mul_mem, fun h ↦ hP.cmOmega_mul_notMem (A.2 h),
      fun h ↦ hP.conj_cmOmega_mul_notMem (B.2 h)⟩
  · exact ⟨t', h', B.1, h'.two_mul_mem, fun h ↦ hP.conj_cmOmega_mul_notMem (B.2 h),
      fun h ↦ hP.cmOmega_mul_notMem (A.2 h)⟩

/-- **Existence of Galois conjugate CM lattices.** For a CM lattice `(L, t, a₁)` with
`d ≡ 7 mod 8` and a field automorphism `σ` of `ℂ`, there is a CM lattice `(L', t', σ a₁)` with
`g₂(L') = σ(g₂(L))` and `g₃(L') = σ(g₃(L))`. -/
theorem exists_galConjugate (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) :
    ∃ (L' : PeriodPair) (t' : ℂ), L'.IsCMLattice d t' (σ a₁) ∧
      L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  obtain ⟨L', -, -, hg₂, hg₃⟩ := hC.isNormalizedPointed.exists_galConjugate (σ : ℂ →+* ℂ)
  obtain ⟨t', h'⟩ := hC.exists_of_g₂_g₃ hd σ hg₂ hg₃
  exact ⟨L', t', h', hg₂, hg₃⟩

end PeriodPair.IsCMLattice
