/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Ratios of ring-endomorphism eigenvectors and subring divisibility

Let `φ : B →+* B` be an endomorphism of a commutative ring `B`, and let `t₁ : B` and `t₂ : Bˣ`
satisfy `φ t₁ = c * t₁` and `φ t₂ = c * t₂` for a common multiplier `c : B` (for example,
Fontaine's period `log[ε]` and Colmez's period `t` in `B_max`, both multiplied by `p` under
Frobenius). Because `φ (t₂ : B)` is automatically a unit of `B`, cancelling `φ t₂` shows that the
ratio `t₁ * ↑t₂⁻¹` is fixed by `φ` (`RingHom.mul_inv_mem_eqLocus_id`), with no invertibility or
regularity hypothesis on `c`.

When `j : B →+* D` maps `t₁` and `t₂` to elements `d₁, d₂` of a subring `D₀ : Subring D` (such as
`B_dR⁺ ⊆ B_dR`) with `d₂ ∣ d₁` in `D₀` (for instance, when both are uniformisers of a discrete
valuation ring), `j (t₁ * ↑t₂⁻¹)` lies in `D₀` (`RingHom.mul_inv_mem_of_dvd`). Combining these
with an identification of `φ`-fixed elements landing in `D₀` with the image of a base map
`f : F → B` (such as `B_max^{φ=1} ∩ B_dR⁺ ⊆ ℚ_p`) expresses `t₁` as `f a * t₂`
(`RingHom.exists_eq_mul_of_map_eq_mul`), with `IsUnit a` when `F` is a field, `f` is a ring
homomorphism, and `t₁ ≠ 0` (`RingHom.exists_isUnit_eq_mul_of_map_eq_mul`).

## Main results

* `RingHom.map_mul_inv_eq_of_map_eq_mul`, `RingHom.mul_inv_mem_eqLocus_id`: the ratio
  `t₁ * ↑t₂⁻¹` of two `c`-eigenvectors of `φ` lies in `RingHom.eqLocus φ (.id B)`.
* `RingHom.mul_inv_mem_of_dvd`: if `j t₁` and `j t₂` lift to `d₁, d₂ : D₀` with `d₂ ∣ d₁` in `D₀`,
  then `j (t₁ * ↑t₂⁻¹) ∈ D₀`.
* `RingHom.exists_eq_mul_of_map_eq_mul`, `RingHom.exists_isUnit_eq_mul_of_map_eq_mul`: under
  `RingHom.eqLocus φ (.id B) ∩ j⁻¹(D₀) ⊆ Set.range f`, `t₁ = f a * t₂` for some `a : F` (with
  `IsUnit a` when `F` is a field, `f : F →+* B`, and `t₁ ≠ 0`).

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994).
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

namespace RingHom

variable {B D : Type*} [CommRing B]

/-- If `φ : B →+* B` scales both `t₁ : B` and `t₂ : Bˣ` by the same factor `c : B`, then `φ` fixes
the ratio `t₁ * ↑t₂⁻¹`. -/
theorem map_mul_inv_eq_of_map_eq_mul (φ : B →+* B) {t₁ c : B} {t₂ : Bˣ}
    (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂) :
    φ (t₁ * ↑t₂⁻¹) = t₁ * ↑t₂⁻¹ := by
  have hunit : IsUnit (φ t₂) := t₂.isUnit.map φ
  refine hunit.mul_right_cancel ?_
  calc
    φ (t₁ * ↑t₂⁻¹) * φ t₂ = φ (t₁ * (↑t₂⁻¹ * t₂)) := by rw [← map_mul, mul_assoc]
    _ = c * t₁ := by rw [Units.inv_mul, mul_one, h₁]
    _ = (t₁ * ↑t₂⁻¹) * (c * t₂) := by rw [mul_left_comm, mul_assoc, Units.inv_mul, mul_one,
      mul_comm]
    _ = (t₁ * ↑t₂⁻¹) * φ t₂ := by rw [h₂]

/-- If `φ : B →+* B` scales both `t₁ : B` and `t₂ : Bˣ` by the same factor `c : B`, then
`t₁ * ↑t₂⁻¹` lies in `RingHom.eqLocus φ (.id B)`. -/
theorem mul_inv_mem_eqLocus_id (φ : B →+* B) {t₁ c : B} {t₂ : Bˣ}
    (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂) :
    t₁ * ↑t₂⁻¹ ∈ RingHom.eqLocus φ (.id B) :=
  φ.map_mul_inv_eq_of_map_eq_mul h₁ h₂

/-- If `j : B →+* D` maps `t₁ : B` and `t₂ : Bˣ` to elements `d₁, d₂` of a subring `D₀ : Subring D`
with `d₂ ∣ d₁` in `D₀`, then `j (t₁ * ↑t₂⁻¹)` lies in `D₀`. -/
theorem mul_inv_mem_of_dvd [CommRing D] (j : B →+* D) (D₀ : Subring D) {t₁ : B} {t₂ : Bˣ}
    {d₁ d₂ : D₀} (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁) :
    j (t₁ * ↑t₂⁻¹) ∈ D₀ := by
  obtain ⟨u, hu⟩ := hdvd
  have hD : j t₁ = j t₂ * (u : D) := by rw [← hd₁, ← hd₂, hu, Subring.coe_mul]
  have hq : j (t₁ * ↑t₂⁻¹) = (u : D) := by
    rw [map_mul, hD, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  exact hq ▸ u.property

/-- If `φ : B →+* B` scales `t₁ : B` and `t₂ : Bˣ` by a common factor `c`, `j : B →+* D` maps them
to `d₁, d₂ : D₀` with `d₂ ∣ d₁`, and every `φ`-fixed element of `B` landing in `D₀` lies in
`Set.range f`, then `t₁ = f a * t₂` for some `a : F`. -/
theorem exists_eq_mul_of_map_eq_mul [CommRing D] (φ : B →+* B) (j : B →+* D) (D₀ : Subring D)
    {F : Type*} (f : F → B) {t₁ c : B} {t₂ : Bˣ}
    (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂)
    {d₁ d₂ : D₀} (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁)
    (hfix : ∀ q ∈ RingHom.eqLocus φ (.id B), j q ∈ D₀ → q ∈ Set.range f) :
    ∃ a : F, t₁ = f a * t₂ := by
  obtain ⟨a, ha⟩ := hfix _ (φ.mul_inv_mem_eqLocus_id h₁ h₂) (j.mul_inv_mem_of_dvd D₀ hd₁ hd₂ hdvd)
  exact ⟨a, by rw [ha, mul_assoc, Units.inv_mul, mul_one]⟩

/-- Normalization comparison for nonzero eigenperiods: under the hypotheses of
`RingHom.exists_eq_mul_of_map_eq_mul` with a field `F`, a ring homomorphism `f : F →+* B`, and
`t₁ ≠ 0`, there is a unit `a : F` with `t₁ = f a * t₂`. -/
theorem exists_isUnit_eq_mul_of_map_eq_mul [CommRing D] (φ : B →+* B) (j : B →+* D) (D₀ : Subring D)
    {F : Type*} [Field F] (f : F →+* B) {t₁ c : B} {t₂ : Bˣ} (ht₁ : t₁ ≠ 0)
    (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂)
    {d₁ d₂ : D₀} (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁)
    (hfix : ∀ q ∈ RingHom.eqLocus φ (.id B), j q ∈ D₀ → q ∈ Set.range f) :
    ∃ a : F, IsUnit a ∧ t₁ = f a * t₂ := by
  obtain ⟨a, ha⟩ := φ.exists_eq_mul_of_map_eq_mul j D₀ f h₁ h₂ hd₁ hd₂ hdvd hfix
  refine ⟨a, isUnit_iff_ne_zero.mpr fun ha0 ↦ ht₁ ?_, ha⟩
  simp [ha, ha0]

end RingHom
