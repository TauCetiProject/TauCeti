/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Kummer.Brauer

/-!
# Transition maps between the étale Kummer sequences

For a scheme `S` and natural numbers `k`, `m`, `n`, the maps of sheaves of roots of unity on the
small étale site `AlgebraicGeometry.Scheme.muPowEtale` (for `k ∣ m * n`, `μ_k ⟶ μ_n`,
`ζ ↦ ζ ^ m`) and `AlgebraicGeometry.Scheme.muInclEtale` (for `n ∣ k`, the inclusion `μ_n ⟶ μ_k`)
connect the Kummer sequences `0 → μ_n → 𝔾_m → 𝔾_m → 0` of different exponents. This file
records their effect on cohomology.

When `m * n = k * c`, the maps `ζ ↦ ζ ^ m`, `u ↦ u ^ m` and `u ↦ u ^ c` form a morphism from
the Kummer sequence of exponent `k` to that of exponent `n`
(`AlgebraicGeometry.Scheme.powHomEtale_mul`).
By the naturality of connecting maps, when `k` and `n` are invertible on `S`, in every degree
`ζ ↦ ζ ^ m` carries the Kummer connecting map of exponent `k` to `c` times that of exponent `n`
(`AlgebraicGeometry.Scheme.map_muPowEtale_δ`). In degree one, it sends the Chern class
`c₁(L) ∈ H²(S_ét, μ_k)` to `c • c₁(L) ∈ H²(S_ét, μ_n)`
(`AlgebraicGeometry.Scheme.map_muPowEtale_etaleFirstChernClass_eq_nsmul`). For `k = m * n`:

* `ζ ↦ ζ ^ m` sends the Chern class `c₁(L) ∈ H²(S_ét, μ_k)` to `c₁(L) ∈ H²(S_ét, μ_n)`
  (`AlgebraicGeometry.Scheme.map_muPowEtale_etaleFirstChernClass`), so it induces the projection
  `Pic(S)/k → Pic(S)/n` on the second Kummer sequence;
* the inclusion, which is `ζ ↦ ζ ^ 1` from `μ_n` to `μ_k`, sends `c₁(L) ∈ H²(S_ét, μ_n)` to
  `m • c₁(L) ∈ H²(S_ét, μ_k)`
  (`AlgebraicGeometry.Scheme.map_muInclEtale_etaleFirstChernClass_eq_nsmul`).

On the Brauer side, in every degree, `ζ ↦ ζ ^ m` induces multiplication by `m` from the classes
coming from `μ_k` to those coming from `μ_n`
(`AlgebraicGeometry.Scheme.map_muToGmEtale_map_muPowEtale`), and the inclusion induces the
inclusion (`AlgebraicGeometry.Scheme.map_muToGmEtale_map_muInclEtale`). In degree two these are
the maps `H²(S_ét, 𝔾_m)[k] → H²(S_ét, 𝔾_m)[n]` on the last terms of the second Kummer sequences
(`AlgebraicGeometry.Scheme.coe_etaleBrauerKummerProj_map_muPowEtale`,
`AlgebraicGeometry.Scheme.coe_etaleBrauerKummerProj_map_muInclEtale`). With `m = ℓ` and
`n = ℓ ^ i` the maps `ζ ↦ ζ ^ ℓ` are the transition maps of the `ℓ`-adic Kummer tower, along which
the Chern classes at the levels `ℓ ^ i` are compatible.

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK).
-/

public noncomputable section

open CategoryTheory Sheaf TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u w

variable (S : Scheme.{u})

section Maps

variable [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})] {k n : ℕ}

/-- In every degree, `ζ ↦ ζ ^ m` from `μ_k` to `μ_n` followed by `μ_n ⊂ 𝔾_m` is `m` times the map
induced by `μ_k ⊂ 𝔾_m`. On the second Kummer sequence it induces multiplication by `m` from
`H²(S_ét, 𝔾_m)[k]` to `H²(S_ét, 𝔾_m)[n]`. -/
@[simp]
theorem map_muToGmEtale_map_muPowEtale (m : ℕ) (h : k ∣ m * n) (q : ℕ) (y : (muEtale S k).H q) :
    H.map (muToGmEtale S n) q (H.map (muPowEtale S m h) q y) =
      m • H.map (muToGmEtale S k) q y := by
  rw [← H.map_comp_apply, muPowEtale_comp_muToGmEtale, H.map_comp_apply, map_powHomEtale_apply]

/-- In every degree, the inclusion `μ_n ⟶ μ_k` is compatible with the maps induced by the
inclusions into `𝔾_m`. -/
@[simp]
theorem map_muToGmEtale_map_muInclEtale (h : n ∣ k) (q : ℕ) (y : (muEtale S n).H q) :
    H.map (muToGmEtale S k) q (H.map (muInclEtale S h) q y) = H.map (muToGmEtale S n) q y := by
  rw [← H.map_comp_apply, muInclEtale_comp_muToGmEtale]

/-- On the second Kummer sequence, `ζ ↦ ζ ^ m` from `μ_k` to `μ_n` induces the `m`-th power map
from `H²(S_ét, 𝔾_m)[k]` to `H²(S_ét, 𝔾_m)[n]`. -/
theorem coe_etaleBrauerKummerProj_map_muPowEtale (m : ℕ) (h : k ∣ m * n)
    (y : (muEtale S k).H 2) :
    (etaleBrauerKummerProj S n (.ofAdd (H.map (muPowEtale S m h) 2 y)) :
        Multiplicative ((GmEtale S).H 2)) =
      (etaleBrauerKummerProj S k (.ofAdd y) : Multiplicative ((GmEtale S).H 2)) ^ m := by
  rw [coe_etaleBrauerKummerProj, coe_etaleBrauerKummerProj, toAdd_ofAdd, toAdd_ofAdd,
    map_muToGmEtale_map_muPowEtale, ofAdd_nsmul]

/-- On the second Kummer sequence, the inclusion `μ_n ⟶ μ_k` induces the inclusion
`H²(S_ét, 𝔾_m)[n] ⊂ H²(S_ét, 𝔾_m)[k]`. -/
theorem coe_etaleBrauerKummerProj_map_muInclEtale (h : n ∣ k) (y : (muEtale S n).H 2) :
    (etaleBrauerKummerProj S k (.ofAdd (H.map (muInclEtale S h) 2 y)) :
        Multiplicative ((GmEtale S).H 2)) =
      etaleBrauerKummerProj S n (.ofAdd y) := by
  rw [coe_etaleBrauerKummerProj, coe_etaleBrauerKummerProj, toAdd_ofAdd, toAdd_ofAdd,
    map_muToGmEtale_map_muInclEtale]

/-- **Kummer transition for connecting maps.** Let `k` and `n` be invertible on `S` and
`m * n = k * c`. Then `ζ ↦ ζ ^ m`, `u ↦ u ^ m` and `u ↦ u ^ c` map the Kummer sequence of exponent
`k` to that of exponent `n`, so in every degree `ζ ↦ ζ ^ m` carries the Kummer connecting map of
exponent `k` to `c` times that of exponent `n`. -/
theorem map_muPowEtale_δ {m c : ℕ} (hc : m * n = k * c) (hk : IsUnit (k : Γ(S, ⊤)))
    (hn : IsUnit (n : Γ(S, ⊤))) (q : ℕ) (x : (GmEtale S).H q) :
    H.map (muPowEtale S m (Dvd.intro c hc.symm)) (q + 1)
        (H.δ (shortExact_muToGmEtale_powHomEtale S hk) q (q + 1) rfl x) =
      c • H.δ (shortExact_muToGmEtale_powHomEtale S hn) q (q + 1) rfl x := by
  have h := H.δ_naturality q (q + 1) rfl (shortExact_muToGmEtale_powHomEtale S hk)
    (shortExact_muToGmEtale_powHomEtale S hn)
    { τ₁ := muPowEtale S m (Dvd.intro c hc.symm)
      τ₂ := powHomEtale S m
      τ₃ := powHomEtale S c
      comm₁₂ := muPowEtale_comp_muToGmEtale S m _
      comm₂₃ := by
        dsimp
        rw [← powHomEtale_mul, ← powHomEtale_mul, hc] } x
  dsimp only at h
  rw [← h, map_powHomEtale_apply, map_nsmul]

end Maps

section ChernClass

variable {k m n : ℕ}

/-- **Kummer transition for Chern classes.** For `k` and `n` invertible on `S` and
`m * n = k * c`, the map `ζ ↦ ζ ^ m` from `μ_k` to `μ_n` sends the Chern class of `L` in
`H²(S_ét, μ_k)` to `c` times its Chern class in `H²(S_ét, μ_n)`. -/
theorem map_muPowEtale_etaleFirstChernClass_eq_nsmul {c : ℕ} (hc : m * n = k * c)
    (hk : IsUnit (k : Γ(S, ⊤))) (hn : IsUnit (n : Γ(S, ⊤))) (L : LineBundleClass S) :
    H.map (muPowEtale S m (Dvd.intro c hc.symm)) 2 (etaleFirstChernClass S hk L).toAdd =
      c • (etaleFirstChernClass S hn L).toAdd := by
  rw [etaleFirstChernClass_apply, etaleFirstChernClass_apply, toAdd_ofAdd, toAdd_ofAdd]
  exact map_muPowEtale_δ S hc hk hn 1 _

/-- **Kummer transition for Chern classes along the power map.** For `k = m * n` invertible on
`S`, the map `ζ ↦ ζ ^ m` from `μ_k` to `μ_n` sends the Chern class of `L` in `H²(S_ét, μ_k)` to its
Chern class in `H²(S_ét, μ_n)`. -/
theorem map_muPowEtale_etaleFirstChernClass (hk : k = m * n) (hku : IsUnit (k : Γ(S, ⊤)))
    (L : LineBundleClass S) :
    H.map (muPowEtale S m (dvd_of_eq hk)) 2 (etaleFirstChernClass S hku L).toAdd =
      (etaleFirstChernClass S
        (isUnit_of_dvd_unit (Nat.cast_dvd_cast ⟨m, hk.trans (mul_comm m n)⟩) hku) L).toAdd := by
  subst hk
  exact (map_muPowEtale_etaleFirstChernClass_eq_nsmul S (mul_one _).symm hku _ L).trans
    (one_smul _ _)

/-- **Kummer transition for Chern classes along the inclusion.** For `k = m * n` invertible on
`S`, the inclusion `μ_n ⊂ μ_k` sends the Chern class of `L` in `H²(S_ét, μ_n)` to `m` times its
Chern class in `H²(S_ét, μ_k)`. -/
theorem map_muInclEtale_etaleFirstChernClass_eq_nsmul (hk : k = m * n)
    (hku : IsUnit (k : Γ(S, ⊤))) (L : LineBundleClass S) :
    H.map (muInclEtale S ⟨m, hk.trans (mul_comm m n)⟩) 2
        (etaleFirstChernClass S
          (isUnit_of_dvd_unit (Nat.cast_dvd_cast ⟨m, hk.trans (mul_comm m n)⟩) hku) L).toAdd =
      m • (etaleFirstChernClass S hku L).toAdd := by
  subst hk
  -- The inclusion is the map `ζ ↦ ζ ^ 1` from `μ_n` to `μ_(m * n)`.
  have h := map_muPowEtale_etaleFirstChernClass_eq_nsmul S (m := 1) (c := m)
    (by rw [one_mul, mul_comm])
    (isUnit_of_dvd_unit (Nat.cast_dvd_cast (dvd_mul_left n m)) hku) hku L
  rwa [muPowEtale_one] at h

end ChernClass

end AlgebraicGeometry.Scheme
