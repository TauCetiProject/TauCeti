/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.PrincipalCharacterRadius
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.ProP
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow

/-!
# Eventual analyticity of weights along principal units

Let `O_p = ℤ_p ⊗[ℤ] 𝓞 K` be the integral `p`-adic algebra of a number field `K`, and let
`κ : O_pˣ → Rˣ` be a continuous character, a `p`-adic weight. The principal unit group
`H_1 = 1 + p O_p` is pro-`p`, so each `u ∈ H_1` has `p`-adic powers `u ^ z`, `z ∈ ℤ_p`. The
**orbit character** of `κ` at `u` is the continuous additive character

```text
z ↦ κ(u ^ z),   ℤ_p → R
```

(`TauCeti.NumberField.PadicIntegralAlgebra.orbitChar`). It is the restriction of `κ` to the
one-parameter subgroup through `u`, and is determined by its value `κ(u)` at `z = 1`.

When `R` is a complete ultrametric normed ring over `ℤ_p`, the orbit character is the Mahler
series `z ↦ ∑ₙ (z choose n) tⁿ = (1 + t) ^ z` with `t = κ(u) - 1`
(`TauCeti.NumberField.PadicIntegralAlgebra.orbitChar_eq_addChar_of_value_at_one`); in particular
`t` is topologically nilpotent. When moreover `R` is a normed `ℚ_p`-module and
`‖κ(u) - 1‖ < r_h = p ^ (-1 / ((p - 1) pʰ))`, Amice's expansion of `(1 + t) ^ z` shows that the
orbit character is analytic on every disc `a + pʰ ℤ_p`: it is the evaluation of a coefficient
vector of norm one in the analytic stage `LA_h(R)`.

This gives two forms of the eventual analyticity of continuous weights.

* For any complete ultrametric normed `ℚ_p`-algebra `R`, a continuous weight is analytic on a
  sufficiently small neighbourhood of `1`: for every `u` close enough to `1`, hence for every
  `u ∈ H_s` for some depth `s`, the orbit character is analytic on the whole of `ℤ_p`, at every
  level. The depth depends on `κ`,
  and is not bounded in terms of any numerical invariant fixed in advance.
* If the norm of `R` is moreover power-multiplicative, as on a uniform Banach `ℚ_p`-algebra, the
  principal character radius `T(κ) = sup { ‖κ(u) - 1‖ : u ∈ H_depth }` is less than one, and any
  level `h` with `T(κ) < r_h` serves for all `u ∈ H_depth` at once. Such a level exists because
  `r_h → 1`, and every larger level works as well. The level is only an upper bound: nothing is
  claimed about the least level at which a given weight is analytic.

## Main definitions

All declarations are in the namespace `TauCeti.NumberField.PadicIntegralAlgebra`.

* `orbitChar κ u`: the orbit character `z ↦ κ(u ^ z)`.

## Main results

* `orbitChar_natCast`: `κ(u ^ n) = κ(u) ^ n`.
* `continuous_orbitChar`: the orbit character is continuous.
* `tendsto_apply_sub_one_pow`: `(κ(u) - 1) ^ n → 0` for `u ∈ H_1`.
* `orbitChar_eq_addChar_of_value_at_one`: the orbit character is the Mahler series
  `(1 + (κ(u) - 1)) ^ z`.
* `eval_addCharExpansion_eq_orbitChar`: if `‖κ(u) - 1‖ < r_h`, the orbit character is analytic on
  the discs of level `h`.
* `eventually_exists_eval_eq_orbitChar`: for `u` close enough to `1`, the orbit character is
  analytic at every level.
* `exists_eval_eq_orbitChar_of_principalCharacterRadius_lt`: if `T(κ) < r_h`, every orbit
  character along `H_depth` is analytic at level `h`.
* `exists_forall_le_exists_eval_eq_orbitChar`: for a power-multiplicative norm, all orbit
  characters along `H_depth` are analytic at a common level.

## References

* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2, Proposition 2.8.
* C. Birkbeck, B. Heuer, C. Williams, *Overconvergent Hilbert modular forms via perfectoid
  modular varieties*, Ann. Inst. Fourier 73 (2023), §6.1.
* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964).
-/

public section

open Filter Topology

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

section OrbitChar

variable {R : Type*} [Monoid R] [TopologicalSpace R]

/-- **The orbit character** of a continuous character `κ : O_pˣ → Rˣ` at a principal unit
`u ∈ H_1`: the additive character `z ↦ κ(u ^ z)` of `ℤ_p`, where `u ^ z` is the `p`-adic power in
the pro-`p` group `H_1`. -/
noncomputable def orbitChar (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1) :
    AddChar ℤ_[p] R where
  toFun z := ((κ ((isProP_principalUnits K p one_ne_zero).padicPow u z :
    (PadicIntegralAlgebra K p)ˣ) : Rˣ) : R)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp

/-- The defining formula of the orbit character. -/
theorem orbitChar_apply (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1)
    (z : ℤ_[p]) :
    orbitChar κ u z = ((κ ((isProP_principalUnits K p one_ne_zero).padicPow u z :
      (PadicIntegralAlgebra K p)ˣ) : Rˣ) : R) :=
  (rfl)

/-- On natural numbers the orbit character is the sequence of powers `κ(u) ^ n`. -/
@[simp]
theorem orbitChar_natCast (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1)
    (n : ℕ) : orbitChar κ u n = ((κ u : Rˣ) : R) ^ n := by
  simp [orbitChar_apply]

/-- The orbit character takes the value `κ(u)` at `1`. -/
@[simp]
theorem orbitChar_apply_one (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1) :
    orbitChar κ u 1 = ((κ u : Rˣ) : R) := by
  simpa using orbitChar_natCast κ u 1

/-- The orbit character is continuous. -/
theorem continuous_orbitChar (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1) :
    Continuous (orbitChar κ u) :=
  Units.continuous_val.comp <| κ.continuous.comp <| continuous_subtypeVal.comp <|
    (isProP_principalUnits K p one_ne_zero).continuous_padicPow.comp
      (continuous_id.prodMk continuous_const)

end OrbitChar

section Mahler

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R]

/-- For a continuous character `κ` with values in an ultrametric normed ring over `ℤ_p`, the
element `κ(u) - 1` is topologically nilpotent for every principal unit `u ∈ H_1`. -/
theorem tendsto_apply_sub_one_pow (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (u : principalUnits K p 1) :
    Tendsto (fun n ↦ (((κ u : Rˣ) : R) - 1) ^ n) atTop (𝓝 0) := by
  simpa using AddChar.tendsto_eval_one_sub_pow (continuous_orbitChar κ u)

variable [CompleteSpace R]

/-- **The orbit character is a Mahler series.** For `R` complete, the orbit character of `κ` at
`u ∈ H_1` is the character `z ↦ (1 + t) ^ z = ∑ₙ (z choose n) tⁿ` with `t = κ(u) - 1`. -/
theorem orbitChar_eq_addChar_of_value_at_one (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (u : principalUnits K p 1)
    (hr : Tendsto (fun n ↦ (((κ u : Rˣ) : R) - 1) ^ n) atTop (𝓝 0)) :
    orbitChar κ u = PadicInt.addChar_of_value_at_one (((κ u : Rˣ) : R) - 1) hr :=
  PadicInt.eq_addChar_of_value_at_one hr (continuous_orbitChar κ u) (by simp)

end Mahler

section Analytic

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [Module ℚ_[p] R]
  [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]

/-- **Analyticity of an orbit character.** If `‖κ(u) - 1‖ < r_h`, the orbit character
`z ↦ κ(u ^ z)` is analytic on the discs `a + pʰ ℤ_p` of level `h`: it is the evaluation of the
expansion in `LA_h(R)` of the character `(1 + t) ^ z`, `t = κ(u) - 1`. -/
theorem eval_addCharExpansion_eq_orbitChar (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (u : principalUnits K p 1) {h : ℕ} (hu : ‖((κ u : Rˣ) : R) - 1‖ < amiceRadius p h) :
    ⇑(AnalyticStage.eval S (AnalyticStage.addCharExpansion p h _ hu)) = orbitChar κ u := by
  rw [AnalyticStage.eval_addCharExpansion S hu (tendsto_apply_sub_one_pow κ u),
    orbitChar_eq_addChar_of_value_at_one]

variable [NormOneClass R]

/-- **Eventual analyticity of a continuous weight.** For a continuous character `κ` of `O_pˣ`
with values in a complete ultrametric normed `ℚ_p`-algebra `R`, every principal unit `u` close
enough to `1` has an orbit character `z ↦ κ(u ^ z)` analytic on `ℤ_p` at every level `h`: it is the
evaluation of a coefficient vector of norm one in `LA_h(R)`. Since the `H_s` form a basis of
neighbourhoods of `1`, this holds for all `u ∈ H_s` for some depth `s`. -/
theorem eventually_exists_eval_eq_orbitChar (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∀ᶠ u in 𝓝 (1 : principalUnits K p 1),
      ∀ h, ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u := by
  -- Near `1` the values of `κ` are within `r_0 ≤ r_h` of `1`.
  have hV : ∀ᶠ u : principalUnits K p 1 in 𝓝 1,
      ‖((κ (u : (PadicIntegralAlgebra K p)ˣ) : Rˣ) : R) - 1‖ < amiceRadius p 0 := by
    have hc : Continuous fun u : principalUnits K p 1 ↦
        ‖((κ (u : (PadicIntegralAlgebra K p)ˣ) : Rˣ) : R) - 1‖ :=
      continuous_norm.comp ((Units.continuous_val.comp
        (κ.continuous.comp continuous_subtypeVal)).sub continuous_const)
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using amiceRadius_pos 0)
  filter_upwards [hV] with u hu h
  have hu' : ‖((κ u : Rˣ) : R) - 1‖ < amiceRadius p h :=
    lt_of_lt_of_le hu (strictMono_amiceRadius.monotone (Nat.zero_le h))
  exact ⟨_, AnalyticStage.norm_addCharExpansion hu', eval_addCharExpansion_eq_orbitChar S κ u hu'⟩

/-- **A common level from the principal character radius.** If the principal character radius
`T(κ)` of a continuous weight `κ` is less than `r_h`, then for every `u ∈ H_depth` the orbit
character `z ↦ κ(u ^ z)` is analytic on the discs of level `h`, with an expansion of norm one. -/
theorem exists_eval_eq_orbitChar_of_principalCharacterRadius_lt
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {h : ℕ}
    (hT : principalCharacterRadius κ < amiceRadius p h) (u : principalUnits K p 1)
    (hu : (u : (PadicIntegralAlgebra K p)ˣ) ∈ principalUnits K p (principalCharacterDepth p)) :
    ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u := by
  have hu' : ‖((κ u : Rˣ) : R) - 1‖ < amiceRadius p h :=
    lt_of_le_of_lt (norm_sub_one_le_principalCharacterRadius κ hu) hT
  exact ⟨_, AnalyticStage.norm_addCharExpansion hu', eval_addCharExpansion_eq_orbitChar S κ u hu'⟩

/-- **Weights on a uniform algebra are analytic at a common level.** If the norm of `R` is
power-multiplicative, as on a uniform Banach `ℚ_p`-algebra, then for every continuous weight `κ`
there is a level `h` such that for every `k ≥ h` and every `u ∈ H_depth` the orbit character
`z ↦ κ(u ^ z)` is analytic on the discs of level `k`, with an expansion of norm one. -/
theorem exists_forall_le_exists_eval_eq_orbitChar (hR : IsPowMul (‖·‖ : R → ℝ))
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ h, ∀ k, h ≤ k → ∀ u : principalUnits K p 1,
      (u : (PadicIntegralAlgebra K p)ˣ) ∈ principalUnits K p (principalCharacterDepth p) →
        ∃ f : AnalyticStage p k R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u := by
  -- `p = p • 1` has norm at most `‖p‖_p = p⁻¹ < 1` in the normed `ℚ_p`-module `R`.
  have hpR : ‖(p : R)‖ < 1 := by
    have hp : (p : R) = (p : ℚ_[p]) • (1 : R) := by rw [Nat.cast_smul_eq_nsmul, nsmul_one]
    calc ‖(p : R)‖ ≤ ‖(p : ℚ_[p])‖ * ‖(1 : R)‖ := hp ▸ norm_smul_le _ _
      _ = (p : ℝ)⁻¹ := by rw [Padic.norm_p, norm_one, mul_one]
      _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨h, hh⟩ := exists_lt_amiceRadius (p := p) (principalCharacterRadius_lt_one hR hpR κ)
  exact ⟨h, fun k hk ↦ exists_eval_eq_orbitChar_of_principalCharacterRadius_lt S κ
    (lt_of_lt_of_le hh (strictMono_amiceRadius.monotone hk))⟩

end Analytic

end TauCeti.NumberField.PadicIntegralAlgebra
