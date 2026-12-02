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

/-- The denominator `a * q` clears `star (t * α) / (t * α)`, where `t` is integral and
`a` clears `t⁻¹`. Here `α` is the finite Weil idele and the algebraic integer `c` inverted at
its selected places divides the image of `q` in `𝓞 E`. -/
theorem natCast_mul_star_div_finiteWeilIdele_mem_integralAdeles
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
  apply (t * α).natCast_mul_star_div_mem_integralAdeles
  · simpa only [Units.val_mul, mul_assoc, mul_comm, mul_left_comm] using mul_mem ht hα
  · simpa only [mul_inv, Units.val_mul, mul_assoc] using
      mul_mem ha (inv_finiteWeilIdele_mem_integralAdeles E β hc)

end TauCeti.GlobalNumberFields

namespace RingHom

open TauCeti.GlobalNumberFields

/-- At a prime `p` coprime to the twisting norm `N`, multiplying the image of the `k`-th
power of `star (t * α) / (t * α)` under `σ.finiteAdeleRingExtension p` by `(A * q)^|k|`
gives norm at most one. Here `t` is integral, `A * N` clears `t⁻¹`, and the element `c`
inverted at the selected places of the finite Weil idele `α` divides `q` in `𝓞 E`. -/
theorem norm_pow_mul_finiteAdeleRingExtension_star_div_zpow_le_one
    {E F : Type*} [Field E] [NumberField E] [IsCMField E] [NormedDivisionRing F] (σ : E →+* F)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {t : 𝔸ᶠ[E]ˣ} {A N q : ℕ}
    {β c : 𝓞 E} (hc : c ≠ 0) (hq : c ∣ (q : 𝓞 E)) (hp : p.Coprime N)
    (ht : (t : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E)
    (hA : (A : 𝔸ᶠ[E]) * N * (↑t⁻¹ : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E) (k : ℤ) :
    ‖((A * q : ℕ) : F) ^ k.natAbs * σ.finiteAdeleRingExtension p
      (↑((star (t * finiteWeilIdele E β hc) / (t * finiteWeilIdele E β hc)) ^ k) : 𝔸ᶠ[E])‖ ≤ 1 := by
  let u := t * finiteWeilIdele E β hc
  let v := star u / u
  have hv : (↑(A * q : ℕ) : 𝔸ᶠ[E]) * N * (v : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E := by
    simpa only [Nat.cast_mul, v, u, mul_assoc, mul_comm, mul_left_comm] using
      natCast_mul_star_div_finiteWeilIdele_mem_integralAdeles (a := A * N) hc hq ht
        (by simpa only [Nat.cast_mul] using hA)
  have hstar : star v = v⁻¹ := by
    simp only [v, star_div, star_star, inv_div]
  have hi : (↑(A * q : ℕ) : 𝔸ᶠ[E]) * N * (↑v⁻¹ : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E := by
    simpa only [star_mul', star_natCast, ← Units.coe_star, hstar] using
      star_mem_integralAdeles_iff.mpr hv
  exact σ.norm_pow_mul_finiteAdeleRingExtension_zpow_le_one p hp hv hi k

end RingHom
