/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# The Galois ratio of the finite multiplier

Let `E` be a CM field with Weil data `W`, splitting character `υ`, and finite multiplier `Δ_f`
(`TauCeti.WeilData.finMultiplier`) on `GL_n(𝔸_f)`. For a ring endomorphism `σ` of `ℂ`, the
**Galois ratio** of `g ∈ GL_n(𝔸_f)` is `r_σ(g) = σ(Δ_f(g)) / Δ_f(g)`. It is the factor by which a
`σ`-semilinear map of the space of data that scales the finite Heisenberg translations moves the
finite Weil operator of `g` in the Galois law of the finite Weil representation.

Since `|Δ_f(g)|² = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]` is a natural number, `σ` fixes `Δ_f(g) conj Δ_f(g)` and
`Δ_f(g) / |Δ_f(g)|²`, the latter up to the factor `r_σ(g)`. On the finite unitary group `G_f`,
where `υ(det g) Δ_f(g) = conj Δ_f(g)`, this gives `r_σ(g)² = υ(det g) / σ(υ(det g))`.

The second part concerns the scale `b` of such a map. If `b conj b` is a unit at every finite
place, and `E` contains a primitive fourth and a primitive seventh root of unity, then for every
set `S` of finite places disjoint from its conjugate, `b = u a` with `u conj u = 1` and `a` a unit
of the integral finite adeles `Ô` equal to `1` at the places of `S`. Indeed `b conj b = conj x x`
for a unit `x` of `Ô` (`NumberField.IsCMField.exists_star_mul_self_eq_of_isPrimitiveRoot`), and
`x` is replaced by `cut x = x + e (1 - x) - conj (e (1 - x)) x`, for `e` the indicator of `S`: it
is `1` on `S`, `x conj x` on `conj S` and `x` elsewhere, multiplicative, of the norm of `x`.

## Main definitions

* `TauCeti.WeilData.multiplierRatio`: the ratio `r_σ(g) = σ(Δ_f(g)) / Δ_f(g)`.

## Main results

* `TauCeti.WeilData.map_finMultiplier_mul_conj`: `σ` fixes `Δ_f(g) conj Δ_f(g)`.
* `TauCeti.WeilData.map_finMultiplier_div_norm_sq`:
  `σ(Δ_f(g) / |Δ_f(g)|²) = r_σ(g) Δ_f(g) / |Δ_f(g)|²`.
* `TauCeti.WeilData.multiplierRatio_sq`: `r_σ(g)² = υ(det g) / σ(υ(det g))` for `g ∈ G_f`.
* `NumberField.IsCMField.exists_unitary_mul_unit`: `b = u a` with `u` unitary and `a` a unit of
  `Ô` that is `1` on a given set of places disjoint from its conjugate.

## Attribution

Adapts `New.multiplierRatio`, `New.map_finMultiplier_mul_conj`, `New.multiplierRatio_sq`,
`New.map_finMultiplier_div_norm_sq` and `New.exists_unitary_mul_unit` in
`grh/src/Lib/Weil/DualPair/GaloisLaw.lean` of grh-lean (revision
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
fourth and seventh roots of unity are part of the Weil data; here they are hypotheses, and the
hypothesis on `b` is that `b conj b` is an everywhere-integral unit, read for `b` a finite idele.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Matrix.GeneralLinearGroup
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] (σ : ℂ →+* ℂ)

/-- The **Galois ratio** `r_σ(g) = σ(Δ_f(g)) / Δ_f(g)` of the finite multiplier `Δ_f` at
`g ∈ GL_n(𝔸_f)`, for a ring endomorphism `σ` of `ℂ`. -/
def multiplierRatio (g : GL n 𝔸ᶠ[E]) : ℂ :=
  σ (W.finMultiplier g) / W.finMultiplier g

theorem multiplierRatio_def (g : GL n 𝔸ᶠ[E]) :
    W.multiplierRatio σ g = σ (W.finMultiplier g) / W.finMultiplier g := by
  rw [multiplierRatio]

/-- `σ(Δ_f(g)) = r_σ(g) Δ_f(g)`. -/
theorem multiplierRatio_mul_finMultiplier (g : GL n 𝔸ᶠ[E]) :
    W.multiplierRatio σ g * W.finMultiplier g = σ (W.finMultiplier g) :=
  div_mul_cancel₀ _ (W.finMultiplier_ne_zero g)

theorem multiplierRatio_ne_zero (g : GL n 𝔸ᶠ[E]) : W.multiplierRatio σ g ≠ 0 :=
  div_ne_zero (map_ne_zero σ |>.mpr (W.finMultiplier_ne_zero g)) (W.finMultiplier_ne_zero g)

@[simp]
theorem multiplierRatio_one : W.multiplierRatio σ (1 : GL n 𝔸ᶠ[E]) = 1 := by
  simp [multiplierRatio]

@[simp]
theorem multiplierRatio_id (g : GL n 𝔸ᶠ[E]) : W.multiplierRatio (RingHom.id ℂ) g = 1 :=
  div_self (W.finMultiplier_ne_zero g)

/-- `r_σ(k g k') = r_σ(g)` for `k`, `k' ∈ GL_n(Ô)`. -/
theorem multiplierRatio_integralGL_mul_mul_integralGL (k k' : GL n (integralAdeles (𝓞 E) E))
    (g : GL n 𝔸ᶠ[E]) :
    W.multiplierRatio σ (integralGL E n k * g * integralGL E n k') = W.multiplierRatio σ g := by
  rw [multiplierRatio, finMultiplier_integralGL_mul_mul_integralGL, multiplierRatio]

/-- `r_σ(g) = 1` for `g` in the integral subgroup `K₀` of `G_f`. -/
theorem multiplierRatio_eq_one_of_mem {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n) : W.multiplierRatio σ (g : GL n 𝔸ᶠ[E]) = 1 := by
  rw [multiplierRatio, W.finMultiplier_eq_one_of_mem hg, map_one, div_one]

/-- `σ` fixes the natural number `|Δ_f(g)|² = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]`. -/
theorem map_norm_finMultiplier_sq (g : GL n 𝔸ᶠ[E]) :
    σ ((‖W.finMultiplier g‖ : ℂ) ^ 2) = (‖W.finMultiplier g‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast, map_natCast]

/-- `σ` fixes `Δ_f(g) conj Δ_f(g) = |Δ_f(g)|²`. -/
theorem map_finMultiplier_mul_conj (g : GL n 𝔸ᶠ[E]) :
    σ (W.finMultiplier g * conj (W.finMultiplier g)) =
      W.finMultiplier g * conj (W.finMultiplier g) := by
  rw [Complex.mul_conj', map_norm_finMultiplier_sq]

/-- `σ(Δ_f(g) / |Δ_f(g)|²) = r_σ(g) Δ_f(g) / |Δ_f(g)|²`. -/
theorem map_finMultiplier_div_norm_sq (g : GL n 𝔸ᶠ[E]) :
    σ (W.finMultiplier g / (‖W.finMultiplier g‖ : ℂ) ^ 2) =
      W.multiplierRatio σ g * (W.finMultiplier g / (‖W.finMultiplier g‖ : ℂ) ^ 2) := by
  rw [map_div₀, map_norm_finMultiplier_sq, mul_div_assoc', multiplierRatio_mul_finMultiplier]

/-- **The square of the Galois ratio.** For `g ∈ G_f`,
`r_σ(g)² = υ(det g) / σ(υ(det g))`, where `det g` is read as the idele with infinite part `1`. -/
theorem multiplierRatio_sq {g : GL n 𝔸ᶠ[E]} (hg : g ∈ finiteAdelicUnitaryGroup E n) :
    W.multiplierRatio σ g ^ 2 =
      (W.υ.finitePart (det g) : ℂ) / σ (W.υ.finitePart (det g) : ℂ) := by
  set Δ := W.finMultiplier g
  set υ : ℂ := (W.υ.finitePart (det g) : ℂ)
  have hΔ : Δ ≠ 0 := W.finMultiplier_ne_zero g
  have hυ : σ υ ≠ 0 := map_ne_zero σ |>.mpr (Units.ne_zero _)
  -- `σ` fixes `Δ conj Δ = υ Δ²`.
  have h := W.map_finMultiplier_mul_conj σ g
  rw [← W.finitePart_upsilon_det_mul_finMultiplier hg, map_mul, map_mul] at h
  rw [multiplierRatio, div_pow, div_eq_div_iff (pow_ne_zero 2 hΔ) hυ]
  linear_combination h

end TauCeti.WeilData

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **A scale with integral unit norm is a unitary adele times an integral unit.** Let `E` contain
a primitive fourth and a primitive seventh root of unity, `S` a set of finite places disjoint from
its conjugate, and `b` a finite idele with `b conj b` a unit at every finite place. Then
`b = u a` with `u conj u = 1` and `a` a unit of `Ô` that is `1` at the places of `S`. -/
theorem exists_unitary_mul_unit {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (HeightOneSpectrum.conjPlace ⁻¹' S)) {b : 𝔸ᶠ[E]ˣ}
    (hb : ∀ w, Valued.v (((b * star b : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) w) = 1) :
    ∃ (u : unitary 𝔸ᶠ[E]) (a : (integralAdeles (𝓞 E) E)ˣ),
      (b : 𝔸ᶠ[E]) = u * (a : 𝔸ᶠ[E]) ∧ indicatorOne S * (a : 𝔸ᶠ[E]) = indicatorOne S := by
  -- `b conj b` is a conjugation-fixed unit `c` of `Ô`, hence `conj x * x` for a unit `x` of `Ô`.
  obtain ⟨c, hc⟩ := (range_units_map_val_eq_integralUnits (𝓞 E) E).ge
    (show b * star b ∈ integralUnits (𝓞 E) E from mem_integralUnits_iff.mpr hb)
  replace hc : ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = b * star (b : 𝔸ᶠ[E]) := by
    simpa [Units.coe_map, Units.coe_star] using congrArg Units.val hc
  have hc_star : star c = c := Units.ext <| Subtype.ext <| by
    rw [Units.coe_star, coe_star_integralAdeles, hc, star_mul', star_star, mul_comm]
  obtain ⟨x, hx⟩ := exists_star_mul_self_eq_of_isPrimitiveRoot h₄ h₇ c hc_star
  replace hx : star ((x : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * x = b * star (b : 𝔸ᶠ[E]) := by
    rw [← hc, ← hx, Units.val_mul, Units.coe_star, Subalgebra.coe_mul, coe_star_integralAdeles]
  -- `cut y` is `1` on `S`, `y conj y` on `conj S` and `y` elsewhere.
  set e : 𝔸ᶠ[E] := indicatorOne S
  have h_idem : e * e = e := (isIdempotentElem_indicatorOne S).eq
  have h_idem_star : star e * star e = star e := by rw [← star_mul', h_idem]
  have h_disj : e * star e = 0 := by
    rw [star_indicatorOne, indicatorOne_mul_indicatorOne_of_disjoint hS]
  let cut (y : 𝔸ᶠ[E]) : 𝔸ᶠ[E] := y + e * (1 - y) - star (e * (1 - y)) * y
  have h_mem {y : 𝔸ᶠ[E]} (hy : y ∈ integralAdeles (𝓞 E) E) : cut y ∈ integralAdeles (𝓞 E) E :=
    have h_part := mul_mem (indicatorOne_mem_integralAdeles (K := E) S) (sub_mem (one_mem _) hy)
    sub_mem (add_mem hy h_part) (mul_mem (star_mem_integralAdeles_iff.mpr h_part) hy)
  have h_norm (y : 𝔸ᶠ[E]) : cut y * star (cut y) = y * star y := by
    simp only [cut, star_sub, star_add, star_mul', star_star, star_one]
    grind -- `e` and `star e` are orthogonal idempotents
  have h_mul (y z : 𝔸ᶠ[E]) : cut y * cut z = cut (y * z) := by
    simp only [cut, star_sub, star_mul', star_one]
    grind
  have h_cut_on (y : 𝔸ᶠ[E]) : e * cut y = e := by
    simp only [cut, star_mul']
    grind
  have h_inv : cut (x : integralAdeles (𝓞 E) E) * cut (x⁻¹ : (integralAdeles (𝓞 E) E)ˣ) = 1 := by
    rw [h_mul, ← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      OneMemClass.coe_one]
    simp [cut]
  let a : (integralAdeles (𝓞 E) E)ˣ :=
    .mkOfMulEqOne ⟨_, h_mem (x : integralAdeles (𝓞 E) E).property⟩
      ⟨_, h_mem (x⁻¹ : (integralAdeles (𝓞 E) E)ˣ).val.property⟩ (Subtype.ext h_inv)
  set y := cut ((x⁻¹ : (integralAdeles (𝓞 E) E)ˣ) : integralAdeles (𝓞 E) E)
  -- `a` has the norm of `x`, that of `b`, so `b / a = b * y` is unitary.
  have h_norm_x : cut (x : integralAdeles (𝓞 E) E) * star (cut x) = b * star (b : 𝔸ᶠ[E]) := by
    rw [h_norm, mul_comm, hx]
  have h_unitary : (b : 𝔸ᶠ[E]) * y * star ((b : 𝔸ᶠ[E]) * y) = 1 := by
    rw [star_mul', mul_mul_mul_comm, ← h_norm_x, mul_mul_mul_comm, ← star_mul', h_inv, star_one,
      one_mul]
  have h_eq : (b : 𝔸ᶠ[E]) = b * y * cut (x : integralAdeles (𝓞 E) E) := by
    rw [mul_assoc, mul_comm y, h_inv, mul_one]
  exact ⟨⟨_, Unitary.mem_iff.mpr ⟨(mul_comm _ _).trans h_unitary, h_unitary⟩⟩, a, h_eq,
    h_cut_on _⟩

end NumberField.IsCMField
