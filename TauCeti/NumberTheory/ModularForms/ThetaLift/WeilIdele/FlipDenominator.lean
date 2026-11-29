/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding

/-!
# Denominators of the flip scalar of a Weil idele

For an integral modulus generator `t` and a finite Weil idele `α`, the flip scalar is
`star (t * α) / (t * α)`. Its two signed powers enter the branching pairing on the last path
of the theta-lift comparison. A common denominator comes from the generator and the Weil
idele; the factor from the twisting norm can be dropped at primes coprime to that norm.

The calculation concerns `New.generator_inv_mul_normQ_mul_star_mem` and
`New.norm_mul_det_flipScalar_zpow_le_one` in
`New/Determinant/AuxiliaryForms/SpanningForms.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean
-/

public section

open IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing FiniteAdeleRing

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The denominator `a * q` clears the flip scalar of `t * α` when `a` clears the inverse
of the integral generator `t` and `q` is a multiple of the integer inverted in the Weil
idele `α`. The same denominator clears the inverse flip scalar, by conjugation. -/
theorem natCast_mul_finiteWeilIdele_flip_mem_integralAdeles
    {t : 𝔸ᶠ[E]ˣ} {a q : ℕ} {β c : 𝓞 E} (hc : c ≠ 0) (hq : c ∣ (q : 𝓞 E))
    (ht : (t : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E)
    (ha : (a : 𝔸ᶠ[E]) * (↑t⁻¹ : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E) :
    (a : 𝔸ᶠ[E]) * q *
        (↑(star (t * finiteWeilIdele E β hc) / (t * finiteWeilIdele E β hc)) : 𝔸ᶠ[E]) ∈
      integralAdeles (𝓞 E) E := by
  let α := finiteWeilIdele E β hc
  have hα : (q : 𝔸ᶠ[E]) * (α : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E := by
    simpa only [map_natCast] using
      algebraMap_mul_finiteWeilIdele_mem_integralAdeles_of_dvd E β hc hq
  have hαi : (↑α⁻¹ : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E :=
    inv_finiteWeilIdele_mem_integralAdeles E β hc
  have hstar : star ((q : 𝔸ᶠ[E]) * (α : 𝔸ᶠ[E])) ∈ integralAdeles (𝓞 E) E :=
    star_mem_integralAdeles_iff.mpr hα
  simp only [star_mul', star_natCast] at hstar
  simp only [div_eq_mul_inv, mul_inv, Units.val_mul, Units.coe_star, star_mul']
  convert mul_mem (mul_mem ha hstar) (mul_mem (star_mem_integralAdeles_iff.mpr ht) hαi) using 1
  dsimp only [α]
  simp only [mul_assoc, mul_comm, mul_left_comm]

end TauCeti.GlobalNumberFields

namespace RingHom

open TauCeti.GlobalNumberFields

/-- At a prime `p` coprime to the twisting norm `N`, the integer `(A * q)^|k|` clears the
`k`-th power of the flip scalar of `t * α`. Here `A * N` clears the inverse of the integral
modulus generator `t`, and `q` clears the finite Weil idele `α`. The same bound holds for
positive and negative powers, since conjugation inverts the flip scalar. -/
theorem norm_natCast_mul_finiteWeilIdele_flip_zpow_le_one
    {E F : Type*} [Field E] [NumberField E] [IsCMField E] [NormedDivisionRing F] (σ : E →+* F)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {t : 𝔸ᶠ[E]ˣ} {A N q : ℕ}
    {β c : 𝓞 E} (hc : c ≠ 0) (hq : c ∣ (q : 𝓞 E)) (hp : p.Coprime N)
    (ht : (t : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E)
    (hA : (A : 𝔸ᶠ[E]) * N * (↑t⁻¹ : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E) (k : ℤ) :
    ‖((A * q : ℕ) : F) ^ k.natAbs * σ.finiteAdeleRingExtension p
      (↑((star (t * finiteWeilIdele E β hc) / (t * finiteWeilIdele E β hc)) ^ k) : 𝔸ᶠ[E])‖ ≤ 1 := by
  let e := σ.finiteAdeleRingExtension p
  let u := t * finiteWeilIdele E β hc
  let v := star u / u
  let D : 𝔸ᶠ[E] := (↑(A * N * q : ℕ) : 𝔸ᶠ[E])
  have h : (↑(A * N * q : ℕ) : 𝔸ᶠ[E]) * (v : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E := by
    simpa only [Nat.cast_mul, v, u] using
      natCast_mul_finiteWeilIdele_flip_mem_integralAdeles (a := A * N) hc hq ht
        (by simpa only [Nat.cast_mul] using hA)
  have hi : (↑(A * N * q : ℕ) : 𝔸ᶠ[E]) * (↑v⁻¹ : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E := by
    simpa only [star_mul', star_natCast, ← Units.coe_star, v, star_div, star_star, inv_div] using
      star_mem_integralAdeles_iff.mpr h
  have hN : ‖(N : F)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr hp
  have clear (w : 𝔸ᶠ[E]ˣ) (hw : D * (w : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E) (n : ℕ) :
      ‖((A * q : ℕ) : F) ^ n * e (↑(w ^ n) : 𝔸ᶠ[E])‖ ≤ 1 := by
    -- The twisting norm is a local unit, so removing it does not change the norm.
    have hle := σ.norm_finiteAdeleRingExtension_le_one_of_mem_integralAdeles p hw
    have hbase : ‖((A * q : ℕ) : F) * e (w : 𝔸ᶠ[E])‖ ≤ 1 := by
      simpa only [D, e, map_mul, map_natCast, Nat.cast_mul, norm_mul, hN, mul_one] using hle
    rw [Units.val_pow_eq_pow_val, map_pow, norm_mul, norm_pow, norm_pow, ← mul_pow, ← norm_mul]
    exact pow_le_one₀ (norm_nonneg _) hbase
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa only [Int.natAbs_natCast, zpow_natCast, u, v, e] using clear v h n
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, inv_pow, u, v, e]
      using clear v⁻¹ hi n

end RingHom
