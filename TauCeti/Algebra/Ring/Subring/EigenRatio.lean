/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Ratios of ring-endomorphism eigenvectors and subsemiring divisibility

Let `φ : B →+* B` be an endomorphism of a commutative semiring `B`, and let `t₁ : B` and `t₂ : Bˣ`
satisfy `φ t₁ = c * t₁` and `φ t₂ = c * t₂` for a common multiplier `c : B` (for example,
Fontaine's period `log[ε]` and Colmez's period `t` in `B_max`, both multiplied by `p` under
Frobenius). Because `φ (t₂ : B)` is automatically a unit of `B`, cancelling `φ t₂` shows that the
ratio `t₁ * ↑t₂⁻¹` is fixed by `φ` (`RingHom.map_mul_inv_eq_of_map_eq_mul`), with no invertibility
or regularity hypothesis on `c`.

When `j : B →+* D` maps `t₁` and `t₂` to elements `d₁, d₂` of a subsemiring `D₀ : Subsemiring D`
(such as `B_dR⁺ ⊆ B_dR`) with `d₂ ∣ d₁` in `D₀` (for instance, when both are uniformisers of a
discrete valuation ring), `j (t₁ * ↑t₂⁻¹)` lies in `D₀` (`RingHom.map_mul_inv_mem_of_dvd`).
Combining these over a commutative ring `B` with an identification of `φ`-fixed elements landing in
`D₀` with the image of a base map `f : F → B` (such as `B_max^{φ=1} ∩ B_dR⁺ ⊆ ℚ_p`) expresses `t₁`
as `f a * t₂` (`RingHom.exists_eq_mul_of_map_eq_mul`), with `IsUnit a` when `F` is a group with
zero, `f : F →*₀ B`, and `t₁ ≠ 0` (`RingHom.exists_isUnit_eq_mul_of_map_eq_mul`).

## Main results

* `RingHom.map_mul_inv_eq_of_map_eq_mul`: the ratio `t₁ * ↑t₂⁻¹` of two `c`-eigenvectors of `φ` is
  fixed by `φ`.
* `RingHom.map_mul_inv_mem_of_dvd`: if `j t₁` and `j t₂` lift to `d₁, d₂ : D₀` with `d₂ ∣ d₁` in
  `D₀`, then `j (t₁ * ↑t₂⁻¹) ∈ D₀`.
* `RingHom.exists_eq_mul_of_map_eq_mul`, `RingHom.exists_isUnit_eq_mul_of_map_eq_mul`: under
  `RingHom.eqLocus φ (.id B) ∩ j⁻¹(D₀) ⊆ Set.range f`, `t₁ = f a * t₂` for some `a : F` (with
  `IsUnit a` when `[GroupWithZero F]`, `f : F →*₀ B`, and `t₁ ≠ 0`).

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994).
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

namespace RingHom

section CommSemiring

variable {B D : Type*} [CommSemiring B]

/-- If `φ : B →+* B` scales both `t₁ : B` and `t₂ : Bˣ` by the same factor `c : B`, then `φ` fixes
the ratio `t₁ * ↑t₂⁻¹`. -/
theorem map_mul_inv_eq_of_map_eq_mul (φ : B →+* B) {t₁ c : B} {t₂ : Bˣ}
    (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂) :
    φ (t₁ * ↑t₂⁻¹) = t₁ * ↑t₂⁻¹ := by
  refine (t₂.isUnit.map φ).mul_right_cancel ?_
  rw [← map_mul, Units.inv_mul_cancel_right, h₁, h₂]
  simp [mul_left_comm, mul_comm]

/-- If `j : B →+* D` maps `t₁ : B` and `t₂ : Bˣ` to elements `d₁, d₂` of a subsemiring
`D₀ : Subsemiring D` with `d₂ ∣ d₁` in `D₀`, then `j (t₁ * ↑t₂⁻¹)` lies in `D₀`. -/
theorem map_mul_inv_mem_of_dvd [CommSemiring D] (j : B →+* D) (D₀ : Subsemiring D) {t₁ : B}
    {t₂ : Bˣ} {d₁ d₂ : D₀} (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁) :
    j (t₁ * ↑t₂⁻¹) ∈ D₀ := by
  obtain ⟨u, hu⟩ := hdvd
  have hD : j t₁ = j t₂ * (u : D) := by rw [← hd₁, ← hd₂, hu, Subsemiring.coe_mul]
  have hq : j (t₁ * ↑t₂⁻¹) = (u : D) := by rw [map_mul, hD, mul_right_comm, ← map_mul]; simp
  exact hq ▸ u.property

end CommSemiring

section CommRing

variable {B D : Type*} [CommRing B] [CommSemiring D]

/-- If `φ : B →+* B` scales `t₁ : B` and `t₂ : Bˣ` by a common factor `c`, `j : B →+* D` maps them
to `d₁, d₂ : D₀` with `d₂ ∣ d₁`, and every `φ`-fixed element of `B` landing in `D₀` lies in
`Set.range f`, then `t₁ = f a * t₂` for some `a : F`. -/
theorem exists_eq_mul_of_map_eq_mul (φ : B →+* B) (j : B →+* D) (D₀ : Subsemiring D)
    {F : Type*} (f : F → B) {t₁ c : B} {t₂ : Bˣ}
    (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂)
    {d₁ d₂ : D₀} (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁)
    (hfix : ∀ q ∈ RingHom.eqLocus φ (.id B), j q ∈ D₀ → q ∈ Set.range f) :
    ∃ a : F, t₁ = f a * t₂ := by
  obtain ⟨a, ha⟩ := hfix _
    (RingHom.mem_eqLocus.mpr (by simpa using φ.map_mul_inv_eq_of_map_eq_mul h₁ h₂))
    (j.map_mul_inv_mem_of_dvd D₀ hd₁ hd₂ hdvd)
  exact ⟨a, by simp [ha]⟩

/-- Normalization comparison for nonzero eigenperiods: under the hypotheses of
`RingHom.exists_eq_mul_of_map_eq_mul` with a group with zero `F`, a `MonoidWithZeroHom`
`f : F →*₀ B`, and `t₁ ≠ 0`, there is a unit `a : F` with `t₁ = f a * t₂`. -/
theorem exists_isUnit_eq_mul_of_map_eq_mul (φ : B →+* B) (j : B →+* D) (D₀ : Subsemiring D)
    {F : Type*} [GroupWithZero F] (f : F →*₀ B) {t₁ c : B} {t₂ : Bˣ} (ht₁ : t₁ ≠ 0)
    (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂)
    {d₁ d₂ : D₀} (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁)
    (hfix : ∀ q ∈ RingHom.eqLocus φ (.id B), j q ∈ D₀ → q ∈ Set.range f) :
    ∃ a : F, IsUnit a ∧ t₁ = f a * t₂ := by
  obtain ⟨a, ha⟩ := φ.exists_eq_mul_of_map_eq_mul j D₀ f h₁ h₂ hd₁ hd₂ hdvd hfix
  refine ⟨a, isUnit_iff_ne_zero.mpr fun ha0 ↦ ht₁ ?_, ha⟩
  simp [ha, ha0]

end CommRing

end RingHom
