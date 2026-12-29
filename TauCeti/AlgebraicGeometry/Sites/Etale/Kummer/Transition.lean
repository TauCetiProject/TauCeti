/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Kummer.Brauer
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# Transition maps between the étale Kummer sequences

For a scheme `S` and natural numbers `k`, `m`, `n`, the maps of sheaves of roots of unity on the
small étale site `AlgebraicGeometry.Scheme.muPowEtale` (for `k ∣ m * n`, `μ_k ⟶ μ_n`,
`ζ ↦ ζ ^ m`) and `AlgebraicGeometry.Scheme.muInclEtale` (for `n ∣ k`, the inclusion `μ_n ⟶ μ_k`)
connect the Kummer sequences `0 → μ_n → 𝔾_m → 𝔾_m → 0` of different exponents. This file
records their effect on cohomology.

For `k = m * n` they are the first components of two morphisms of short complexes:
`ζ ↦ ζ ^ m`, `u ↦ u ^ m` and the identity of `𝔾_m` map the Kummer sequence of exponent `m * n`
to that of exponent `n`, and the inclusion, the identity of `𝔾_m` and `u ↦ u ^ m` map it back
(`AlgebraicGeometry.Scheme.powHomEtale_mul`). By the naturality of connecting maps, when `k` is
invertible on `S`:

* `ζ ↦ ζ ^ m` sends the Chern class `c₁(L) ∈ H²(S_ét, μ_k)` to `c₁(L) ∈ H²(S_ét, μ_n)`
  (`AlgebraicGeometry.Scheme.map_muPowEtale_etaleFirstChernClass`), so it induces the projection
  `Pic(S)/k → Pic(S)/n` on the second Kummer sequence;
* the inclusion sends `c₁(L) ∈ H²(S_ét, μ_n)` to `m • c₁(L) ∈ H²(S_ét, μ_k)`
  (`AlgebraicGeometry.Scheme.map_muInclEtale_etaleFirstChernClass`).

On the Brauer side, in every degree, `ζ ↦ ζ ^ m` induces multiplication by `m` from the classes
coming from `μ_k` to those coming from `μ_n`
(`AlgebraicGeometry.Scheme.map_muToGmEtale_map_muPowEtale`), and the inclusion induces the
inclusion (`AlgebraicGeometry.Scheme.map_muToGmEtale_map_muInclEtale`). With `m = ℓ` and
`n = ℓ ^ i` the maps `ζ ↦ ζ ^ ℓ` are the transition maps of the `ℓ`-adic Kummer tower, along which
the Chern classes at the levels `ℓ ^ i` are compatible.

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK).
-/

public noncomputable section

open CategoryTheory Sheaf TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (S : Scheme.{u})

/-- The `m`-th power map of `𝔾_m` acts on cohomology in every degree as multiplication by `m`. -/
@[simp]
lemma map_powHomEtale_apply (m q : ℕ) (x : (GmEtale S).H q) :
    H.map (powHomEtale S m) q x = m • x := by
  rw [powHomEtale_eq_nsmul_id, H.map_nsmul_apply, H.map_id_apply]

section Maps

variable {k n : ℕ}

/-- In every degree, `ζ ↦ ζ ^ m` from `μ_k` to `μ_n` followed by `μ_n ⊂ 𝔾_m` is `m` times the map
induced by `μ_k ⊂ 𝔾_m`. On the second Kummer sequence it induces multiplication by `m` from
`H²(S_ét, 𝔾_m)[k]` to `H²(S_ét, 𝔾_m)[n]`. -/
theorem map_muToGmEtale_map_muPowEtale (m : ℕ) (h : k ∣ m * n) (q : ℕ) (y : (muEtale S k).H q) :
    H.map (muToGmEtale S n) q (H.map (muPowEtale S m h) q y) =
      m • H.map (muToGmEtale S k) q y := by
  rw [← H.map_comp_apply, muPowEtale_comp_muToGmEtale, H.map_comp_apply, map_powHomEtale_apply]

/-- In every degree, the inclusion `μ_n ⟶ μ_k` is compatible with the maps induced by the
inclusions into `𝔾_m`. -/
theorem map_muToGmEtale_map_muInclEtale (h : n ∣ k) (q : ℕ) (y : (muEtale S n).H q) :
    H.map (muToGmEtale S k) q (H.map (muInclEtale S h) q y) = H.map (muToGmEtale S n) q y := by
  rw [← H.map_comp_apply, muInclEtale_comp_muToGmEtale]

end Maps

section ChernClass

variable {k m n : ℕ}

/-- **Kummer transition for Chern classes.** For `k = m * n` invertible on `S`, the map
`ζ ↦ ζ ^ m` from `μ_k` to `μ_n` sends the Chern class of `L` in `H²(S_ét, μ_k)` to its Chern class
in `H²(S_ét, μ_n)`. -/
theorem map_muPowEtale_etaleFirstChernClass (hk : k = m * n) (hku : IsUnit (k : Γ(S, ⊤)))
    (L : LineBundleClass S) :
    H.map (muPowEtale S m (dvd_of_eq hk)) 2 (etaleFirstChernClass S hku L).toAdd =
      (etaleFirstChernClass S
        (isUnit_of_dvd_unit (Nat.cast_dvd_cast ⟨m, hk.trans (mul_comm m n)⟩) hku) L).toAdd := by
  subst hk
  have hn : IsUnit (n : Γ(S, ⊤)) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (dvd_mul_left n m)) hku
  -- `ζ ↦ ζ ^ m`, `u ↦ u ^ m` and the identity of `𝔾_m` map the Kummer sequence of exponent
  -- `m * n` to that of exponent `n`.
  have h := H.δ_naturality 1 2 rfl (shortExact_muToGmEtale_powHomEtale S hku)
    (shortExact_muToGmEtale_powHomEtale S hn)
    { τ₁ := muPowEtale S m dvd_rfl
      τ₂ := powHomEtale S m
      τ₃ := 𝟙 _
      comm₁₂ := muPowEtale_comp_muToGmEtale S m dvd_rfl
      comm₂₃ := by
        dsimp
        rw [Category.comp_id, powHomEtale_mul] } (S.hilbert90 L).toAdd
  dsimp only at h
  rw [H.map_id_apply] at h
  rw [etaleFirstChernClass_apply, etaleFirstChernClass_apply, toAdd_ofAdd, toAdd_ofAdd, h]

/-- **Kummer transition for Chern classes along the inclusion.** For `k = m * n` invertible on
`S`, the inclusion `μ_n ⊂ μ_k` sends the Chern class of `L` in `H²(S_ét, μ_n)` to `m` times its
Chern class in `H²(S_ét, μ_k)`. -/
theorem map_muInclEtale_etaleFirstChernClass (hk : k = m * n) (hku : IsUnit (k : Γ(S, ⊤)))
    (L : LineBundleClass S) :
    H.map (muInclEtale S ⟨m, hk.trans (mul_comm m n)⟩) 2
        (etaleFirstChernClass S
          (isUnit_of_dvd_unit (Nat.cast_dvd_cast ⟨m, hk.trans (mul_comm m n)⟩) hku) L).toAdd =
      m • (etaleFirstChernClass S hku L).toAdd := by
  subst hk
  have hn : IsUnit (n : Γ(S, ⊤)) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (dvd_mul_left n m)) hku
  -- The inclusion `μ_n ⊂ μ_(m * n)`, the identity of `𝔾_m` and `u ↦ u ^ m` map the Kummer
  -- sequence of exponent `n` to that of exponent `m * n`.
  have h := H.δ_naturality 1 2 rfl (shortExact_muToGmEtale_powHomEtale S hn)
    (shortExact_muToGmEtale_powHomEtale S hku)
    { τ₁ := muInclEtale S (dvd_mul_left n m)
      τ₂ := 𝟙 _
      τ₃ := powHomEtale S m
      comm₁₂ := by
        dsimp
        rw [Category.comp_id, muInclEtale_comp_muToGmEtale]
      comm₂₃ := by
        dsimp
        rw [Category.id_comp, mul_comm, powHomEtale_mul] } (S.hilbert90 L).toAdd
  dsimp only at h
  rw [map_powHomEtale_apply, map_nsmul] at h
  rw [etaleFirstChernClass_apply, etaleFirstChernClass_apply, toAdd_ofAdd, toAdd_ofAdd, ← h]

end ChernClass

end AlgebraicGeometry.Scheme
