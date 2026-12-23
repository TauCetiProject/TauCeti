/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Section

/-!
# Galois conjugates of CM lattices

Let `(L, t, a₁)` be a CM lattice for `ω = (1 + √-d) / 2`, `d ≡ 7 mod 8`
(`PeriodPair.IsCMLattice`), and let `σ` be a field automorphism of `ℂ`. Every lattice `L'` with
`g₂(L') = σ(g₂(L))` and `g₃(L') = σ(g₃(L))` is the lattice of a CM lattice `(L', t', σ a₁)`.
No condition on the restriction of `σ` to `K = ℚ(√-d)` is needed.

## Main results

* `PeriodPair.IsCMLattice.of_isNormalizedPointed_map`: every normalised pointed lattice
  `(L', t', σ a₁)` is a CM lattice.
* `PeriodPair.IsCMLattice.exists_of_g₂_g₃`: the statement above.
* `PeriodPair.IsCMLattice.exists_galConjugate`: such a CM lattice `(L', t', σ a₁)` exists.
* `PeriodPair.IsCMLattice.leftOrder_eq_of_galConjugate`: Galois-conjugate CM lattices have the
  same multiplier ring `leftOrder`.

## Proof

A normalised pointed lattice `(L', t', σ a₁)` exists by
`PeriodPair.IsNormalizedPointed.exists_of_g₂_g₃`. Ring endomorphisms of `ℂ` map `ω` and
`conj(ω) = 1 - ω`, the roots of `X² - X + (d + 1) / 4`, into `{ω, conj(ω)}`
(`PeriodPair.map_eq_cmOmega_or_eq_conj`). For `b` in this set, multiplication by `b` maps `Λ` into
itself, so it is an isogeny from `L` to `L`.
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

/-- **Galois conjugates of CM lattices.** Let `(L, t, a₁)` be a CM lattice for `d ≡ 7 mod 8` and
let `σ` be a field automorphism of `ℂ`. Every normalised pointed lattice `(L', t', σ a₁)` is a CM
lattice. -/
theorem of_isNormalizedPointed_map {t' : ℂ} (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (h' : L'.IsNormalizedPointed t' (σ a₁)) : L'.IsCMLattice d t' (σ a₁) := by
  -- For `c ∈ {ω, conj(ω)}`, transport the isogeny `z ↦ σ⁻¹(c) z` of `L` to `L'`.
  have key {c : ℂ} (hc : c = cmOmega d ∨ c = (starRingEnd ℂ) (cmOmega d)) :
      (∀ {l}, l ∈ L'.lattice → c * l ∈ L'.lattice) ∧ c * t' ∉ L'.lattice := by
    have hb := map_eq_cmOmega_or_eq_conj (σ.symm : ℂ →+* ℂ) hc
    obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice (a := σ.symm c) fun x hx ↦ by
      obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      exact hC.isCMPoint.mul_mem hb hl
    refine ⟨fun hl ↦ ?_, fun h ↦ hC.isCMPoint.mul_notMem hb
      (hC.mul_mem_of_conjugate_mul_mem hC hd hN σ h' h' (by simpa using h))⟩
    simpa using hC.conjugate_mul_mem hC hd hN σ h' h' hl
  exact ⟨h', (key (.inl rfl)).1, h'.two_mul_mem, (key (.inl rfl)).2, (key (.inr rfl)).2⟩

/-- Let `(L, t, a₁)` be a CM lattice for `d ≡ 7 mod 8` and let `σ` be a field automorphism of
`ℂ`. Every lattice `L'` with `g₂(L') = σ(g₂(L))` and `g₃(L') = σ(g₃(L))` is the lattice of a CM
lattice `(L', t', σ a₁)`. -/
theorem exists_of_g₂_g₃ (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ)
    (hg₂ : L'.g₂ = σ L.g₂) (hg₃ : L'.g₃ = σ L.g₃) : ∃ t', L'.IsCMLattice d t' (σ a₁) :=
  (hC.isNormalizedPointed.exists_of_g₂_g₃ (σ : ℂ →+* ℂ) hg₂ hg₃).imp fun _ h' ↦
    hC.of_isNormalizedPointed_map hd σ h'

/-- **Existence of Galois conjugate CM lattices.** For a CM lattice `(L, t, a₁)` with
`d ≡ 7 mod 8` and a field automorphism `σ` of `ℂ`, there is a CM lattice `(L', t', σ a₁)` with
`g₂(L') = σ(g₂(L))` and `g₃(L') = σ(g₃(L))`. -/
theorem exists_galConjugate (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) :
    ∃ (L' : PeriodPair) (t' : ℂ), L'.IsCMLattice d t' (σ a₁) ∧
      L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  obtain ⟨L', -, -, hg₂, hg₃⟩ := hC.isNormalizedPointed.exists_galConjugate (σ : ℂ →+* ℂ)
  obtain ⟨t', h'⟩ := hC.exists_of_g₂_g₃ hd σ hg₂ hg₃
  exact ⟨L', t', h', hg₂, hg₃⟩

/-- For a CM lattice `(L, t, a₁)` with `d ≡ 7 mod 8` and a normalised pointed lattice
`(L', t', σ a₁)` for a field automorphism `σ` of `ℂ`, every multiplier of `L.lattice` is a
multiplier of `L'.lattice`. -/
private theorem leftOrder_le_of_galConjugate {t' : ℂ} (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (h' : L'.IsNormalizedPointed t' (σ a₁)) :
    L.lattice.leftOrder ≤ L'.lattice.leftOrder := by
  intro a ha
  have hmem : σ.symm a ∈ L.lattice.leftOrder :=
    L.map_mem_leftOrder_lattice (σ := (σ.symm : ℂ →+* ℂ)) ha
  refine Submodule.mem_leftOrder_iff.mpr fun l hl ↦ ?_
  obtain ⟨deg, hdeg⟩ := ZLattice.exists_isIsogeny L.lattice (a := σ.symm a)
    (Set.smul_set_subset_iff.mpr fun _ hl ↦ Submodule.mem_leftOrder_iff.mp hmem _ hl)
  simpa only [RingEquiv.apply_symm_apply] using
    hC.conjugate_mul_mem hC hd hdeg σ h' h' hl

/-- For a CM lattice `(L, t, a₁)` with `d ≡ 7 mod 8` and a normalised pointed lattice
`(L', t', σ a₁)` for a field automorphism `σ` of `ℂ`, the two lattices have the same multiplier
ring `leftOrder`. -/
theorem leftOrder_eq_of_galConjugate {t' : ℂ} (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (h' : L'.IsNormalizedPointed t' (σ a₁)) :
    L.lattice.leftOrder = L'.lattice.leftOrder := by
  have hC' : L'.IsCMLattice d t' (σ a₁) := hC.of_isNormalizedPointed_map hd σ h'
  have hnp : L.IsNormalizedPointed t (σ.symm (σ a₁)) := by simpa using hC.isNormalizedPointed
  exact le_antisymm (hC.leftOrder_le_of_galConjugate hd σ h')
    (hC'.leftOrder_le_of_galConjugate hd σ.symm hnp)

end PeriodPair.IsCMLattice
